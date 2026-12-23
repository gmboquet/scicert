"""Scoped policy decisions over checked proofs and authenticated empirical warrants."""
from .gates import gate,decision
from ..core.errors import VerificationError,require
from ..core.codec import digest,decode
from ..evidence.attestations import attachment_bytes,verify_attestation
from ..evidence.validation import validate_evidence
from ..numerics.rational import probability,rational

SYSTEM_GATE_PREFIXES=('mandatory.','withdrawn.','assumption.','compatibility.','contradiction.')

class Assessment:
    def __init__(self,verifier,trust_snapshot,attachments):
        self.verifier=verifier;self.snapshot=trust_snapshot;self.attachments=attachments
        self.incidents=trust_snapshot.withdrawn|trust_snapshot.advisories

    def _affected_references(self,ref):
        if not self.incidents:
            return set()
        return self.verifier.graph.dependency_identities(ref)&self.incidents

    def _checked_candidate(self,ref):
        v=self.verifier
        require(v.check_root(ref)['status']=='ACCEPTED','PREMISE_NOT_ACCEPTED')
        checked=v.result(ref)
        require(not self._affected_references(ref),'WITHDRAWN_SUPPORT')
        require(not checked.trust&self.incidents,'AFFECTED_TRUST_DEPENDENCY')
        return checked

    def assess(self,case_ref):
        v=self.verifier;case=v.payload(case_ref);self.case=case;policy=v.payload(case['policy']);now=case['evaluation_time'];gates=[];selected_assumptions=set();selected_trust=set();accepted_warrants=[];selected_refs=[]
        snapshot=v.payload(case['trust_snapshot'])
        try:
            require(snapshot['as_of']==self.snapshot.as_of and snapshot['expires_at']==self.snapshot.expires_at,'SNAPSHOT_MISMATCH')
            require(decode(attachment_bytes(snapshot['issuers'],self.attachments))==self.snapshot.issuers,'SNAPSHOT_MISMATCH')
            require(set(snapshot['withdrawn'])==set(self.snapshot.withdrawn),'SNAPSHOT_MISMATCH')
            advisories=decode(attachment_bytes(snapshot['advisories'],self.attachments))
            require(type(advisories) is list and all(type(item) is str for item in advisories)
                    and set(advisories)==self.snapshot.advisories,'SNAPSHOT_MISMATCH')
        except VerificationError as e:gates.append(gate('mandatory.trust-binding','INADMISSIBLE',e.code))
        if not self.snapshot.fresh(now,min((g['max_age_seconds'] for g in policy['gates']),default=0)):gates.append(gate('mandatory.trust-freshness','STALE','Trust snapshot is unavailable at assessment time'))
        affected_policy={case_ref['digest'],case['policy']['digest'],policy['requirement_inventory']['sha256']} & self.incidents
        if affected_policy:
            gates.append(gate('mandatory.policy-current','INADMISSIBLE','A selected policy input is withdrawn or advised',
                              affected=sorted(affected_policy)))
        declared_ids=[g['id'] for g in policy['gates']]
        valid_gate_ids=len(declared_ids)==len(set(declared_ids)) and not any(
            name.startswith(SYSTEM_GATE_PREFIXES) for name in declared_ids
        )
        if not valid_gate_ids:
            gates.append(gate('mandatory.policy-gate-identities','INADMISSIBLE','Policy gate IDs must be unique and outside system namespaces'))
        try:
            inventory=decode(attachment_bytes(policy['requirement_inventory'],self.attachments));require(type(inventory) is dict and set(inventory)=={'requirements'},'REQUIREMENT_INVENTORY')
            requirements=inventory['requirements'];covered=[r for g in policy['gates'] for r in g['requirement_ids']]
            require(type(requirements) is list and bool(requirements)
                    and all(type(item) is str and bool(item) for item in requirements)
                    and len(requirements)==len(set(requirements)) and set(covered)==set(requirements),'REQUIREMENT_COVERAGE')
        except VerificationError as e:gates.append(gate('mandatory.requirement-coverage','MISSING',e.code))
        # A nonempty formal parameter class is necessary and is never inferred from
        # the success of a universally quantified theorem.
        nonempty=v.check_root(case['nonempty_witness'])
        if nonempty['status']!='ACCEPTED':gates.append(gate('mandatory.nonempty','INADMISSIBLE','No accepted nonempty parameter-class witness'))
        else:
            witness=v.result(case['nonempty_witness'])
            if witness.metadata.get('kind')!='nonempty' or witness.assumptions:
                gates.append(gate('mandatory.nonempty','INADMISSIBLE','Nonempty witness must be unconditional; it cannot assume the class is inhabited'))
            if not witness.trust<=set(policy['allowed_trust']):gates.append(gate('mandatory.nonempty-trust','INADMISSIBLE','Nonempty witness exceeds the adopted trust allowlist'))
            if case['nonempty_witness']['digest'] in self.snapshot.withdrawn:gates.append(gate('mandatory.nonempty-withdrawn','INADMISSIBLE','Nonempty witness has been withdrawn'))
            affected=self._affected_references(case['nonempty_witness'])
            if affected-{case['nonempty_witness']['digest']} or (affected & self.snapshot.advisories):
                gates.append(gate('mandatory.nonempty-support','INADMISSIBLE','An input to the class witness is withdrawn or advised',
                                  affected=sorted(affected)))
            selected_trust.update(witness.trust)
        fossil_allocations = []
        offered_coverage = {}
        for specification in policy['gates'] if valid_gate_ids else ():
            candidates=[]
            for ref in sorted(specification['candidates'],key=lambda x:x['digest']):
                evaluated=self.evaluate_candidate(specification,ref,policy,now)
                candidates.append((ref,evaluated))
                if (specification['kind']=='coverage' and specification['method'] in ('fixed-n-coverage/v1','threshold-upper/v1')
                        and ref['kind']=='coverage-report'
                        and evaluated['state'] in {'SATISFIED','VIOLATED','UNRESOLVED'}):
                    offered_coverage[ref['digest']]=v.result(ref).metadata['delta']
            if specification['method'] == 'source-calibrated-fossil-history/v1':
                fossil_allocations.extend(res['calibration_selection'] for _, res in candidates if 'calibration_selection' in res)
            successful=[(ref,res) for ref,res in candidates if res['state']=='SATISFIED']
            if successful:
                ref,res=successful[0];res=dict(res,id=specification['id'],selected=ref);gates.append(res);selected_refs.append(ref)
                if ref['kind'] in ['certificate','coverage-report']:
                    checked=v.result(ref);selected_assumptions.update(checked.assumptions);selected_trust.update(checked.trust)
            elif candidates:
                # Invalid optional alternatives do not invalidate an admissible
                # selected proof; when none works, report all blockers.
                precedence={'VIOLATED':0,'MISSING':1,'STALE':2,'INADMISSIBLE':3,'UNRESOLVED':4};ref,res=min(candidates,key=lambda p:precedence.get(p[1]['state'],5));gates.append(dict(res,id=specification['id'],alternatives=[r for _,r in candidates]))
            else:gates.append(gate(specification['id'],'MISSING','No candidate evidence supplied'))
        # Case roots cannot hide assumptions by omitting a policy gate.
        for ref in case['roots']:
            if ref['kind'] in ['certificate','coverage-report']:
                receipt=v.check_root(ref)
                if receipt['status']=='ACCEPTED':
                    checked=v.result(ref);selected_assumptions.update(checked.assumptions);selected_trust.update(checked.trust)
                    affected=self._affected_references(ref)
                    if affected-{ref['digest']} or (affected & self.snapshot.advisories):
                        gates.append(gate('mandatory.root-support.'+ref['digest'][7:19],'INADMISSIBLE',
                                          'An input to a declared proof or report is withdrawn or advised',
                                          affected=sorted(affected)))
                else:gates.append(gate('mandatory.root.'+ref['digest'][7:19],'INADMISSIBLE','Declared case root is not accepted'))
            else:gates.append(gate('mandatory.root.'+ref['digest'][7:19],'INADMISSIBLE','No qualified evaluator for this declared root kind'))
            if ref['digest'] in self.snapshot.withdrawn:gates.append(gate('withdrawn.root.'+ref['digest'][7:19],'INADMISSIBLE','Declared root has been withdrawn for current use'))
        warrants=[v.object_ref(key) for key in sorted(v.graph.objects) if v.graph.objects[key]['kind']=='warrant']
        from .compatibility import physical_compatibility
        gates.extend(physical_compatibility(v,selected_assumptions))
        for assumption in sorted(selected_assumptions):
            a=v.graph.objects[assumption]['payload'];matches=[]
            proposition=v.payload(a['statement'])['proposition']
            if proposition['tag']=='false':
                gates.append(gate('contradiction.'+assumption[7:19],'VIOLATED','Explicitly false assumption makes this qualification case vacuous'));continue
            for wr in warrants:
                w=v.payload(wr)
                if w['assumption']['digest']==assumption:matches.append((wr,self.warrant(wr,policy,now)))
            success=next(((wr,res) for wr,res in matches if res['state']=='SATISFIED'),None)
            if success:accepted_warrants.append(success[0]);gates.append(dict(success[1],id='assumption.'+assumption[7:19]))
            else:gates.append(gate('assumption.'+assumption[7:19],'MISSING' if not matches else matches[0][1]['state'],'No admissible scoped warrant for explicit premise',assumption=assumption))
        if not selected_trust<=set(policy['allowed_trust']):gates.append(gate('mandatory.trust-policy','INADMISSIBLE','Proof trust closure exceeds policy allowlist'))
        incidents=selected_trust & self.incidents
        if incidents:gates.append(gate('mandatory.trust-advisory','INADMISSIBLE','A selected trust dependency is affected by the supplied snapshot',affected=sorted(incidents)))
        intended=v.payload(policy['intended_use'])
        if not any(getattr(v.checked.get(r['digest']),'statement',None)==intended for r in case['roots']+selected_refs):
            gates.append(gate('mandatory.intended-use-scope','MISSING','No selected derivation has the exact intended-use statement'))
        witness=v.checked.get(case['nonempty_witness']['digest'])
        experiments=set().union(*(checked.experiment_scopes for r in case['roots']+selected_refs if (checked:=v.checked.get(r['digest'])) is not None and hasattr(checked,'experiment_scopes')))
        from ..core.compartment_domain import current_dependencies,matches_gate
        from .reduction_requirement import METHODS as reduction_methods
        reductions=[g for g in gates if g.get('method') in reduction_methods and g['state']=='SATISFIED']
        if witness is not None and ((experiments and experiments!=witness.experiment_scopes)
                or any(not matches_gate(witness.metadata,g) for g in reductions)):
            gates.append(gate('mandatory.nonempty-scope','INADMISSIBLE','Nonempty witness does not match the selected model or experiment'))
        if witness is not None and witness.metadata.get('model_domain_inhabited') is True:
            affected=current_dependencies(v,case['nonempty_witness'],witness.metadata) & self.incidents
            if affected:
                gates.append(gate('mandatory.nonempty-current','INADMISSIBLE','An input to the class witness is withdrawn or advised',affected=sorted(affected)))
        risks=dict(offered_coverage)
        for reference in case['roots']+selected_refs:
            checked=v.checked.get(reference['digest'])
            if checked is not None and hasattr(checked,'metadata') and 'delta' in checked.metadata:
                risks[reference['digest']]=checked.metadata['delta']
        if fossil_allocations:
            from .fossil_history_requirement import compose
            fossil_risk, selection_failure = compose(fossil_allocations)
            risks['fossil-calibration-family'] = fossil_risk
            if selection_failure:
                gates.append(selection_failure)
            # A composed case can select a successful fixed-sample coverage report.
            # Reserve every offered run's stated failure level, including failures.
            for spec in policy['gates']:
                if spec['kind'] == 'coverage':
                    for ref in spec['candidates']:
                        if ref['kind'] == 'coverage-report':
                            try:
                                proc = v.payload(v.payload(ref)['procedure'])
                                delta = probability(proc['failure_upper'])
                                require(0 < delta < 1, 'RISK_RANGE')
                                risks[ref['digest']] = delta
                            except VerificationError as error:
                                gates.append(gate('mandatory.coverage-allocation','INADMISSIBLE',error.code))
        try:
            cap=rational('1/1')
            total_risk=rational('0/1')
            for _, amount in sorted(risks.items()):
                total_risk=v.budget.fraction(min(cap,total_risk+amount))
                if total_risk==cap:break
            if total_risk>probability(policy['maximum_risk']):
                gates.append(gate('mandatory.risk-budget','VIOLATED','Conservative risk accounting exceeds the adopted policy budget'))
        except VerificationError as error:
            gates.append(gate('mandatory.risk-budget','INADMISSIBLE',error.code))
        result={'format':'scicert-assessment/0.2','case':case_ref,'policy':case['policy'],'intended_use':policy['intended_use'],'evaluation_time':now,'trust_snapshot':self.snapshot.identity(),'decision':decision(gates),'gates':gates,'accepted_assumptions':sorted(selected_assumptions),'accepted_warrants':accepted_warrants,'trust':sorted(selected_trust),'authority':'qualification-policy','mathematical_truth_asserted':False}
        risk_reports=[v.object_ref(key) for key in sorted(risks)
                      if key in v.graph.objects and v.graph.objects[key]['kind']=='coverage-report']
        if risk_reports:
            result['risk_accounted_reports']=risk_reports
        return result
    def evaluate_candidate(self,spec,ref,policy,now):
        v=self.verifier;kind=spec['kind'];method=spec['method']
        try:
            if ref['digest'] in self.snapshot.withdrawn:return gate('candidate','INADMISSIBLE','Candidate withdrawn')
            if ref['digest'] in self.snapshot.advisories:return gate('candidate','INADMISSIBLE','Candidate affected by advisory')
            if (kind, method, ref['kind']) == ('validation', 'source-calibrated-fossil-history/v1', 'evidence'):
                from .fossil_history_requirement import assess_evidence
                return assess_evidence(v, spec, ref, policy, self.attachments, self.snapshot, now)
            if (kind, method, ref['kind']) == ('validation', 'source-acquisition-heldout-excess/v1', 'evidence'):
                from .acquisition_requirement import assess_evidence
                return assess_evidence(v, spec, ref, policy, self.attachments, self.snapshot, now)
            if kind == 'process' and ref['kind'] == 'evidence' and method in (
                    'source-routed-inventory-endpoint/v1', 'source-compartment-memory-error/v1',
                    'source-compartment-memory-error/strict-lean/v1', 'source-dissipative-window-mean/v1',
                    'source-dissipative-window-mean/strict-lean/v1', 'source-dissipative-window-net-rate/v1',
                    'source-dissipative-window-net-rate/strict-lean/v1', 'source-dissipative-forcing-intervention/v1',
                    'source-dissipative-forcing-intervention/strict-lean/v1', 'source-calibration-family-event/strict-lean/v1'):
                from .numerical_requirement import assess_evidence
                return assess_evidence(v, spec, ref, policy, self.attachments, self.snapshot, now, case=getattr(self,'case',None))
            if kind in ['mathematical','nonempty'] and ref['kind']!='certificate':return gate('candidate','INADMISSIBLE','Mathematical gates require mathematical certificates')
            if kind in ['mathematical','nonempty'] and ref['kind']=='certificate':
                if (kind,method) not in [('mathematical','checked-proposition/v1'),('nonempty','parameter-nonempty/v1')]:return gate('candidate','INADMISSIBLE','Unsupported mathematical gate method')
                checked=self._checked_candidate(ref)
                if spec['required_statement'] is not None:require(checked.statement==v.payload(spec['required_statement']),'STATEMENT_MISMATCH')
                require(checked.trust<=set(policy['allowed_trust']),'TRUST_POLICY')
                if kind=='nonempty':require(checked.metadata.get('kind')=='nonempty','NONEMPTY_WITNESS')
                return gate('candidate','SATISFIED','Checked mathematical derivation')
            if kind=='coverage' and ref['kind']=='coverage-report' and method=='fixed-n-coverage/v1':
                checked=self._checked_candidate(ref)
                if spec['required_statement'] is not None:require(v.result(v.payload(ref)['coverage']).statement==v.payload(spec['required_statement']),'STATEMENT_MISMATCH')
                from ..campaign.eligibility import eligibility
                run=v.payload(ref)['run'];eligible=eligibility(v,run,self.attachments,self.snapshot,now)
                if eligible['status']!='ELIGIBLE_UNDER_ATTESTATIONS':
                    return gate('candidate','MISSING' if eligible['status']=='UNESTABLISHED' else 'INADMISSIBLE',eligible['reason'])
                return gate('candidate','SATISFIED','Procedure and eligible run match')
            if kind=='coverage' and ref['kind']=='coverage-report' and method=='threshold-upper/v1':
                from ..campaign.eligibility import eligibility
                from .gates import threshold_interval
                checked=self._checked_candidate(ref);report=v.payload(ref)
                proof=None
                for root in self.case['roots']:
                    if root['kind']!='certificate':continue
                    result=v.check_root(root)
                    if result['status']=='ACCEPTED':
                        candidate=v.result(root)
                        if candidate.metadata.get('kind')=='false-acceptance' and spec['required_statement'] is not None and candidate.statement==v.payload(spec['required_statement']):proof=candidate;break
                require(proof is not None,'UNRESOLVED_OBLIGATION','No matching predeclared threshold theorem')
                require(proof.metadata['procedure']==report['procedure'],'PROTOCOL_MISMATCH')
                run=v.payload(report['run']);protocol=v.payload(run['protocol']);require(proof.metadata['threshold']==rational(protocol['threshold']),'PROTOCOL_THRESHOLD_MISMATCH')
                eligible=eligibility(v,report['run'],self.attachments,self.snapshot,now)
                if eligible['status']!='ELIGIBLE_UNDER_ATTESTATIONS':
                    return gate('candidate','MISSING' if eligible['status']=='UNESTABLISHED' else 'INADMISSIBLE',eligible['reason'])
                lower,upper=checked.metadata['interval'];d=proof.metadata.get('discrepancy',rational('0/1'))
                return threshold_interval(lower-d,upper+d,proof.metadata['threshold'])
            if ref['kind']=='warrant':
                require(kind in ['validation','replication','sampling','scope','process'],'AUTHORITY_MISMATCH')
                # A recognized warrant is not a universal evaluator for arbitrary
                # gate methods. Observation records alone do not implement a
                # validation metric or an independent replication protocol.
                require(kind not in ['validation','replication'],'UNSUPPORTED_EVIDENCE_METHOD','No quantitative validation or replication gate is qualified in this profile')
                require((kind,method) in [('scope','reviewed-assumption/v1'),('process','reviewed-assumption/v1'),('sampling','reviewed-sampling-model/v1')],'UNSUPPORTED_GATE_METHOD')
                warrant=v.payload(ref);assumption=v.payload(warrant['assumption'])
                if spec['required_statement'] is not None:require(assumption['statement']==spec['required_statement'],'STATEMENT_MISMATCH')
                if kind=='sampling':require(warrant['method']=='reviewed-sampling-model/v1','WARRANT_METHOD')
                return self.warrant(ref,policy,now,max_age=spec['max_age_seconds'])
            if ref['kind']=='evidence' and kind in ['validation','replication']:
                ev=v.payload(ref);validate_evidence(ev,v.graph);require(ev['evidence_type']==kind,'EVIDENCE_TYPE')
                return gate('candidate','MISSING','Evidence record requires an adopted scoped validation warrant')
            return gate('candidate','INADMISSIBLE','Unsupported gate method')
        except VerificationError as e:return gate('candidate','STALE' if e.code=='STALE_ATTESTATION' else 'INADMISSIBLE',e.code)
    def warrant(self,reference,policy,now,max_age=None):
        v=self.verifier;w=v.payload(reference)
        try:
            assumption=v.payload(w['assumption']);v.statement_checker.check(v.payload(assumption['statement']));v._semantic('assumption',assumption)
            dependencies=v.graph.dependency_identities(reference)
            require(not dependencies&self.incidents,'WITHDRAWN_SUPPORT')
            require(w['method'] in policy['accepted_warrant_methods'],'WARRANT_METHOD');require(w['valid_from']<=now<=w['valid_until'],'STALE_ATTESTATION')
            require(w['method'] in ['reviewed-discrepancy/v1','reviewed-sampling-model/v1','reviewed-physical-domain/v1'],'UNSUPPORTED_WARRANT_METHOD')
            assumption=v.payload(w['assumption']);require(w['scope']==assumption['statement'] or w['scope']==self._scope_statement(assumption),'SCOPE_MISMATCH')
            require(assumption['category']!='mathematical','AUTHORITY_MISMATCH')
            for ev in w['evidence']:
                evidence=v.payload(ev);require(evidence['scope']==w['scope'],'SCOPE_MISMATCH');validate_evidence(evidence,v.graph)
            review=v.payload(w['review']);body=verify_attestation(review,self.attachments,self.snapshot.issuers,subject=w['assumption']['digest'],purpose='review',evaluation_time=now,max_age=max_age,withdrawn=self.incidents)
            require(type(body) is dict and set(body)=={'method','scope','evidence','decision'} and body['decision']=='ACCEPT','REVIEW_DECISION')
            require(body.get('method')==w['method'] and body.get('scope')==w['scope']['digest'] and body.get('evidence')==sorted(e['digest'] for e in w['evidence']),'REVIEW_BINDING')
            return gate('warrant','SATISFIED','Authenticated reviewer warrant accepted under policy; empirical premise remains explicit')
        except VerificationError as e:return gate('warrant','STALE' if e.code=='STALE_ATTESTATION' else 'INADMISSIBLE',e.code)
    @staticmethod
    def _scope_statement(assumption):
        # Scope transport requires a mathematical proof; no label-based subsumption.
        return assumption['statement']
