"""Assumption/cut and event proof DAGs over concrete scientific propositions."""
from .errors import require
from .lean_denotation import Denotation
from .lean_numeric import qsource
from ..numerics.rational import rational


class LogicalReplay:
    def __init__(self,verifier):
        self.v=verifier;self.denote=Denotation(verifier);self.nodes={};self.leaves=[];self.proofs=[];self.normalized={}
    def hypothesis(self,key):return 'h'+key[7:]
    def claim(self,reference):return self.denote.claim(reference)
    def assumptions(self,reference):return sorted(self.v.result(reference).assumptions)
    def application(self,reference,*,discharge=None):
        node=self.nodes[reference['digest']];args=['targets']
        for a in self.assumptions(reference):args.append(discharge[1] if discharge and a==discharge[0] else self.hypothesis(a))
        return '('+node+' '+' '.join(args)+')'
    def binders(self,reference):
        out=f'(targets : {self.denote.world})'
        for key in self.assumptions(reference):
            assumption=self.v.payload(self.v.object_ref(key));claim=self.claim(assumption['statement']);out+=f' ({self.hypothesis(key)} : {claim} targets)'
        return out
    def canonical(self,reference):
        self.node(reference)
        original=self.v.payload(self.v.payload(reference)['conclusion'])
        from .semantic_metadata import normalize
        normalized=normalize(self.v,original);require(normalized is not None,'PREMISE_TYPE','Scientific rules require a closed primitive proposition')
        if normalized==original:return self.application(reference),normalized
        key=reference['digest']
        if key not in self.normalized:
            name=f'IRNormalized{len(self.normalized)}';self.normalized[key]=name
            claim=self.denote.claim_payload(normalized);actual=self.claim(self.v.payload(reference)['conclusion'])
            self.proofs.append(f'theorem {name} {self.binders(reference)} : {claim} targets := by\n  have proof := {self.application(reference)}\n  norm_num [{actual},{claim}] at proof ⊢\n  exact proof\n')
        args=' '.join(['targets']+[self.hypothesis(a) for a in self.assumptions(reference)])
        return f'({self.normalized[key]} {args})',normalized
    def node(self,reference):
        self.v.budget.tick();key=reference['digest']
        if key in self.nodes:return self.nodes[key]
        payload=self.v.payload(reference);rule=payload['rule'];w=payload['witness'];name=f'IRProof{len(self.nodes)}';self.nodes[key]=name
        claim=self.claim(payload['conclusion'])
        if rule=='assume/v1':body='  exact '+self.hypothesis(w['assumption']['digest'])
        elif rule=='cut/v1':
            self.node(w['source']);self.node(w['replacement']);a=self.v.payload(w['assumption']);cut_claim=self.claim(a['statement'])
            source=self.application(w['source'],discharge=(w['assumption']['digest'],'cutHypothesis'));replacement=self.application(w['replacement'])
            body=f'  exact SciCert.Semantics.cut ({cut_claim} targets) ({claim} targets) (fun cutHypothesis ↦ {source}) {replacement}'
        elif rule in ['linear-residual/v1','coordinate-qoi/v1','bernoulli-enclosure/v1','bounded-mean/v1','physical-transport/v1','false-accept/v1']:
            from .lean_scientific import elaborate
            body=elaborate(self,reference)
        elif rule=='event-implication/v1':
            atom=self.v.payload(w['source']);self.node(atom['bound_certificate']);self.node(w['implication']);source,N=self.denote.event(atom['event']);destination,_=self.denote.event(w['destination']);delta=self.denote.real(atom['failure_upper'])
            body=f'''  intro θ scope
  exact SciCert.EventBounds.success_inclusion (SciCert.Bernoulli.law {N} θ)
    {{ω | {source}Good targets θ ω}} {{ω | {destination}Good targets θ ω}} {delta}
    (fun ω success ↦ {self.application(w['implication'])} θ scope ω success)
    ({self.application(atom['bound_certificate'])} θ scope)'''
        elif rule=='coverage-event/v1':
            self.node(w['coverage']);P=self.v.payload(self.v.payload(w['coverage'])['conclusion'])['proposition']['args'][1]['value'];procedure,E,M,model,n=self.denote.procedure(P);N=E['sample_count'];event,_=self.denote.event(w['event']);a=self.denote.real(M['output_range']['lower']);b=self.denote.real(M['output_range']['upper']);radius=self.denote.real(procedure['radius']);delta=self.denote.real(procedure['failure_upper'])
            body=f'''  intro θ scope
  have bound := SciCert.Procedure.simultaneous_of_uniform (SciCert.Bernoulli.law {N} θ)
    {a} {b} {radius} (θ.val*{model}.q) {delta} ({self.application(w['coverage'])} θ)
  simpa only [{event}Good,SciCert.Semantics.membership_encode,not_forall] using bound'''
        elif rule=='event-union/v1':
            chosen={}
            for ar in w['atoms']:
                atom=self.v.payload(ar);event=atom['event']['digest'];order=(rational(atom['failure_upper']),atom['bound_certificate']['digest'])
                if event not in chosen or order<chosen[event][0]:chosen[event]=(order,atom)
            atoms=[chosen[k][1] for k in sorted(chosen)]
            for atom in atoms:self.node(atom['bound_certificate'])
            events=[self.denote.event(a['event']) for a in atoms];N=events[0][1];count=len(events);sets='![ '+', '.join('{ω | ¬ '+event+'Good targets θ ω}' for event,_ in events)+' ]';deltas='![ '+', '.join(qsource(a['failure_upper']) for a in atoms)+' ]';alpha=self.v.payload(payload['conclusion'])['proposition']['args'][-1]['value']['value'];aq=qsource(alpha)
            body=f'''  intro θ scope
  let bad : Fin {count} → Set (Fin {N} → Bool) := {sets}
  let δ : Fin {count} → ℚ := {deltas}
  have bounds : ∀ i : Fin {count}, (SciCert.Bernoulli.law {N} θ).real (bad i) ≤ (δ i:ℝ) := by
    intro i
    fin_cases i
'''
            for atom in atoms:body+='    · exact '+self.application(atom['bound_certificate'])+' θ scope\n'
            body+=f'''  have formulaQ : {aq} = min (1:ℚ) (∑ i : Fin {count}, δ i) := by decide +kernel
  have formula : (({aq}:ℚ):ℝ) = min 1 (∑ i : Fin {count}, (δ i:ℝ)) := by
    have lifted := congrArg (fun z : ℚ ↦ (z:ℝ)) formulaQ
    simpa only [Rat.cast_min,Rat.cast_one,Rat.cast_sum] using lifted
  have composed := SciCert.EventBounds.finite_union (SciCert.Bernoulli.law {N} θ) bad (fun i ↦ (δ i:ℝ)) bounds
  rw [← formula] at composed
  exact composed'''
        else:
            from .lean_numeric import reconstruct_primitive
            leaf=f'IRLeaf{len(self.leaves)}';self.leaves.append(reconstruct_primitive(self.v,reference).replace('SciCertReplay',f'SciCertReplay.{leaf}').replace('#print axioms certified\n',''));proof=f'{leaf}.certified'
            if rule=='spd-gershgorin/v1':body=f'  exact ⟨{leaf}.s_positive,{proof}⟩'
            else:body=f'  exact {proof}'
        self.proofs.append(f'theorem {name} {self.binders(reference)} : {claim} targets := by\n{body}\n');return name
    def source(self,root):
        if root['kind']=='coverage-report':
            from .lean_reports import elaborate
            public=elaborate(self,root)
        else:
            require(root['kind']=='certificate','UNRESOLVED_OBLIGATION')
            self.node(root);claim=self.claim(self.v.payload(root)['conclusion']);binders=self.binders(root);application=self.application(root)
            public=f'theorem certified {binders} : {claim} targets := {application}\n#print axioms certified\n'
        prefix='import SciCert.Composition\nimport SciCert.RecordedRun\nimport Mathlib.Data.Rat.BigOperators\nopen scoped BigOperators\n'
        admission=''
        from .canonical_admission import selected
        if selected(self.v,root) if root['kind']=='certificate' else False:
            prefix+='import SciCert.CanonicalAdmission\n'
            from .canonical_admission import replay as admission_replay
            admission=admission_replay(self,root)
        body='namespace SciCertReplay\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n'+''.join(self.denote.declarations)+''.join(self.proofs)+public+admission+'end SciCertReplay\n'
        from .lean_source import hoist_imports
        source=hoist_imports(prefix+''.join(self.leaves)+body);require(len(source.encode())<=self.v.budget.limits.bytes,'RESOURCE_LIMIT','Reconstructed source exceeds the declared byte budget');return source


def reconstruct(verifier,root):return LogicalReplay(verifier).source(root)
