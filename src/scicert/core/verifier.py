"""Offline certificate composition with explicit backend trust.

The exact backend trusts these registered Python rule implementations. Strict Lean
mode additionally requires a qualified theorem backend; it never falls back.
"""
from fractions import Fraction as Q
from .codec import ingress,digest,raw_digest
from .schema import validate_bundle
from .graph import ObjectGraph,references
from .errors import require,VerificationError
from .budget import Budget,Limits
from .statements import StatementChecker,statement,object_arg as O,quantity_arg as R,nat_arg as N
from .closure import Checked,cut
from .lean_audit import ALLOWED
from .identity import build_identity,registry_identity
from .risk import union
from ..numerics.rational import rational as q,probability,interval,format_q
from ..numerics.csr import CSR
from ..numerics.spd import residual_bound,exact_solve
from ..numerics.exp_witness import exp_lower,hoeffding_exponent
from contextlib import nullcontext,contextmanager

RESULT_FORMAT = 'scicert-result/0.2'
SUPPORTED_BACKENDS = ('strict-lean', 'exact-rational')
SUPPORTED_BUNDLE_PROFILES = frozenset({
    'spd-bernoulli-mean/v1', 'spd-bernoulli-mean-admission/v1', 'compartment-box-trajectory/v1',
})


def require_verification_backend(backend):
    require(isinstance(backend, str) and backend in SUPPORTED_BACKENDS, 'UNSUPPORTED_BACKEND')


class Verifier:
    def __init__(self,bundle,*,backend='strict-lean',limits=None,attachments=None,proof_backend=None,requested_claim=None,admission_source=None):
        require_verification_backend(backend)
        self.budget=Budget(limits);value=ingress(bundle,self.budget.limits)
        if type(value) is dict and type(value.get('format')) is str:
            wire_format = value['format']
            if wire_format.startswith('scicert-bundle/'):
                require(wire_format=='scicert-bundle/0.2','UNSUPPORTED_VERSION')
            elif wire_format.startswith('scicert-'):
                require(wire_format in {'scicert-common/0.3','scicert-common/0.4','scicert-model-mean/0.1'},
                        'UNSUPPORTED_PROFILE',wire_format)
        self.bundle=validate_bundle(value);self.graph=ObjectGraph(self.bundle,self.budget)
        self.graph.inventory_reachable(self.bundle['roots']);self.backend=backend;self.attachments=attachments or {}
        require(requested_claim is None or type(requested_claim) is bytes,'ADMISSION_REQUEST_TYPE')
        require(admission_source is None or type(admission_source) is bytes,'ADMISSION_SOURCE_TYPE')
        self.requested_claim=requested_claim;self.admission_source=admission_source
        self.checked={};self.node_errors={};self.matrix_cache={};self.statement_checker=StatementChecker(self.graph)
        self.build=build_identity();self.registry=registry_identity();self.environment_ids=set();self.admission_packets={}
        if proof_backend is not None:
            from .lean_bridge import LeanInstallation
            require(type(proof_backend) is LeanInstallation,'UNSUPPORTED_PROOF_BACKEND')
        self.proof_backend=proof_backend;self.kernel_proofs={}
    def payload(self,ref):return self.graph.resolve(ref)
    def object_ref(self,key):
        obj=self.graph.objects[key];return {'digest':key,'kind':obj['kind'],'schema_version':obj['schema_version']}
    def matrix(self,ref):
        key=ref['digest']
        if key not in self.matrix_cache:
            a=self.payload(ref);s=self.payload(a['space']);self.matrix_cache[key]=CSR(s['dimension'],a['rows'],a['columns'],a['values'],self.budget)
        return self.matrix_cache[key]
    def vector(self,ref):
        v=self.payload(ref);space=self.payload(v['space']);require(len(v['values'])==space['dimension'],'VECTOR_LENGTH');return [q(x) for x in v['values']]
    def compatible_vector(self,ref,space):require(self.payload(ref)['space']==space,'SPACE_MISMATCH')
    def result(self,ref):
        key=ref['digest'];require(key in self.checked,'PREMISE_NOT_ACCEPTED',key)
        result=self.checked[key];require(isinstance(result,Checked),'PREMISE_NOT_ACCEPTED');return result
    def expected_statement(self,ref,expected):require(self.payload(ref)==expected,'STATEMENT_MISMATCH',ref['digest'])
    def _require_model_range(self,model,coefficient_interval=None):
        lower,upper=interval(model['output_range'])
        require(lower<=0<=upper,'MODEL_RANGE')
        if coefficient_interval is None or not (lower<=coefficient_interval[0]<=coefficient_interval[1]<=upper):
            solution=exact_solve(self.matrix(model['operator']),self.vector(model['rhs_coefficient']))
            require(lower<=solution[model['coordinate']]<=upper,'MODEL_RANGE')
        return lower,upper
    def _environment(self,p):
        require(p['lean_commit']=='797c613eb9b6d4ec95db23e3e00af9ac6657f24b','UNSUPPORTED_ENVIRONMENT')
        require(p['mathlib_commit']=='f897ebcf72cd16f89ab4577d0c826cd14afaafc7','UNSUPPORTED_ENVIRONMENT')
        require(p['profile'] in SUPPORTED_BUNDLE_PROFILES,'UNSUPPORTED_PROFILE')
        from .canonical_admission import validate_environment
        validate_environment(p)
        require(p['dependency_lock']['sha256']=='sha256:d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8' and p['dependency_lock']['bytes']==2786,'UNSUPPORTED_DEPENDENCY_LOCK')
        require(p['checker_build']==self.build,'UNSUPPORTED_CHECKER_BUILD','Bundle environment must bind the installed implementation')
        require(p['registry_digest']==self.registry,'UNSUPPORTED_REGISTRY')
        require(set(p['axiom_allowlist'])==ALLOWED and len(p['axiom_allowlist'])==len(ALLOWED),'AXIOM_POLICY')
        if self.backend=='strict-lean' and self.proof_backend is not None:
            self.proof_backend.proof_environment.require_declared_lock(p['dependency_lock'])
    def _semantic(self,kind,p):
        if kind=='environment':self._environment(p)
        elif kind=='space':require(p['norm']=='euclidean/v1','UNSUPPORTED_NORM')
        elif kind=='matrix':self.matrix({'digest':self.current,'kind':kind,'schema_version':'0.2'})
        elif kind=='vector':self.vector({'digest':self.current,'kind':kind,'schema_version':'0.2'})
        elif kind=='model':
            a=self.payload(p['operator']);self.compatible_vector(p['rhs_coefficient'],a['space']);s=self.payload(a['space'])
            require(p['coordinate']<s['dimension'],'COORDINATE_RANGE');require(p['output_unit']==s['unit'],'UNIT_MISMATCH')
            require(p['input_support']==['0/1','1/1'],'UNSUPPORTED_INPUT_SUPPORT');interval(p['output_range'])
        elif kind=='experiment':
            require(p['parameter_range']=={'lower':'0/1','upper':'1/1'},'UNSUPPORTED_PARAMETER_SCOPE')
            require(p['support']==[0,1] and all(type(x) is int for x in p['support']),'SUPPORT_TYPE')
        elif kind=='procedure':
            E=self.payload(p['experiment']);m=self.payload(E['model']);a=self.payload(m['operator']);self.compatible_vector(p['candidate_coefficient'],a['space'])
            require(0<probability(p['failure_upper'])<1,'RISK_RANGE');require(q(p['radius'])>=0 and q(p['numerical_bound'])>=0,'ERROR_BOUND_RANGE')
            require(p['allowed_information']==['Observed:'+E['information_id']],'INFORMATION_FLOW')
        elif kind=='statement':self.statement_checker.check(p)
        elif kind=='protocol':
            P=self.payload(p['procedure']);E=self.payload(P['experiment']);require(p['sample_count']==E['sample_count'] and p['model']==E['model'],'PROTOCOL_MISMATCH');q(p['threshold'])
        elif kind=='physical-target':pass
        elif kind=='assumption':
            expected={'physical':'physical-target','sampling':'experiment','process':'protocol'}
            if p['category'] in expected:require(p['scope']['kind']==expected[p['category']],'SCOPE_MISMATCH')
            claim=self.payload(p['statement']);prop=claim['proposition']
            physical=claim['context']==[] and prop['tag']=='predicate' and prop['symbol']=='mean_discrepancy/v1'
            # Check the full proposition, including any event or certificate it names.
            if p['category']=='physical':require(physical,'AUTHORITY_MISMATCH')
            elif p['category']=='mathematical':require(self.statement_checker.world_invariant(claim),'AUTHORITY_MISMATCH')
            elif physical:require(False,'AUTHORITY_MISMATCH')
            elif p['category'] in ['sampling','process']:raise VerificationError('UNSUPPORTED_ASSUMPTION_CATEGORY','This profile has no registered predicate for the requested empirical category')
            if physical:
                require(p['scope']==prop['args'][1]['value'],'SCOPE_MISMATCH')
                bound=prop['args'][2]['value'];require(bound['tag']=='literal','OPEN_GUARD','Physical discrepancy budget needs an admitted nonnegative witness')
                require(q(bound['value'])>=0,'DISCREPANCY_RANGE')
        elif kind=='run':self._run(p)
        elif kind=='event':
            from .events import check_event_context
            check_event_context(self,p)
        elif kind=='risk-atom':pass
        elif kind in ['observation','evidence','warrant','attestation','trust-snapshot','policy','case','compartment-domain']:pass
        else:raise VerificationError('UNSUPPORTED_OBJECT_KIND',kind)
        return None
    def _check_certificate(self,p):
        w=p['witness'];rule=p['rule'];expected=None;meta={};assumptions=set();used=[];closure_used=None
        if rule not in ('assume/v1','cut/v1'):
            if rule in ('nonempty-compartment-box/v1','compartment-memory-error/v1'):
                require(self.payload(p['environment'])['profile']=='compartment-box-trajectory/v1','UNSUPPORTED_PROFILE')
            else:
                require(self.payload(p['environment'])['profile'] in ('spd-bernoulli-mean/v1','spd-bernoulli-mean-admission/v1'),'UNSUPPORTED_PROFILE')
        def premise(ref):
            require(ref['kind']=='certificate','AUTHORITY_MISMATCH');r=self.result(ref);used.append(ref);return r
        def make(symbol,*args):return statement(symbol,*args)
        if rule=='assume/v1':
            a=self.payload(w['assumption']);expected=self.payload(a['statement']);assumptions.add(w['assumption']['digest']);meta={'kind':'assumed'}
        elif rule=='cut/v1':
            source=premise(w['source']);replacement=premise(w['replacement']);a=self.payload(w['assumption'])
            require(replacement.statement==self.payload(a['statement']),'STATEMENT_MISMATCH')
            expected=source.statement;assumptions=cut(source.assumptions,w['assumption']['digest'],replacement.assumptions);meta=dict(source.metadata)
            if replacement.statement==expected and (
                replacement.metadata.get('model_domain_inhabited') is True or 'enclosure' in replacement.metadata
            ):
                meta.update(replacement.metadata)
        elif rule=='spd-gershgorin/v1':
            s=q(w['stability_lower']);self.matrix(w['matrix']).stability(s);expected=make('matrix_stable/v1',O(w['matrix']),R(s));meta={'kind':'stability','matrix':w['matrix'],'lower':s}
        elif rule=='linear-residual/v1':
            st=premise(w['stability']);require(st.metadata.get('kind')=='stability','PREMISE_TYPE')
            require(st.metadata['lower']>0,'STABILITY_LOWER','The residual method needs a positive numerical stability lower bound')
            m=self.payload(w['model']);a=self.payload(m['operator']);require(st.metadata['matrix']==m['operator'],'OPERATOR_MISMATCH')
            self.compatible_vector(w['candidate'],a['space']);self.compatible_vector(w['rhs'],a['space']);r=q(w['residual_upper'])
            residual_bound(self.matrix(m['operator']),self.vector(w['candidate']),self.vector(w['rhs']),r);e=self.budget.fraction(r/st.metadata['lower'])
            u=self.payload(a['space'])['unit'];expected=make('vector_error/v1',O(w['model']),O(w['candidate']),O(w['rhs']),R(e,u))
            meta={'kind':'vector-error','model':w['model'],'candidate':w['candidate'],'rhs':w['rhs'],'error':e}
        elif rule=='coordinate-qoi/v1':
            source=premise(w['solution_bound']);m=self.payload(w['model']);e=q(w['error_upper']);src=source.metadata
            require(src.get('kind')=='vector-error' and src['model']==w['model'] and src['candidate']==w['candidate'],'PREMISE_TYPE')
            require(w['coordinate']==m['coordinate'],'COORDINATE_MISMATCH');require(e>=src['error'],'ERROR_BOUND_RANGE')
            expected=make('qoi_error/v1',O(w['model']),O(w['candidate']),O(src['rhs']),N(w['coordinate']),R(e,m['output_unit']))
            meta={'kind':'qoi-error','model':w['model'],'candidate':w['candidate'],'rhs':src['rhs'],'coordinate':w['coordinate'],'error':e}
        elif rule=='bernoulli-enclosure/v1':
            source=premise(w['qoi_bound']);m=self.payload(w['model']);e=q(w['error_upper']);src=source.metadata
            require(src.get('kind')=='qoi-error' and src['model']==w['model'] and src['candidate']==w['candidate_coefficient'] and src['rhs']==m['rhs_coefficient'],'PREMISE_TYPE')
            require(src['coordinate']==m['coordinate'],'COORDINATE_MISMATCH')
            require(e>=src['error'],'ERROR_BOUND_RANGE')
            v=self.vector(w['candidate_coefficient'])[m['coordinate']]
            a,b=self._require_model_range(m,(v-e,v+e))
            lower=max(a,v-e);upper=min(b,v+e);require(lower<=upper,'ENCLOSURE_EMPTY')
            expected=make('pointwise_enclosure/v1',O(w['model']),O(w['candidate_coefficient']),R(e,m['output_unit']))
            meta={'kind':'pointwise-enclosure','model':w['model'],'candidate':w['candidate_coefficient'],'error':e,'one_interval':(lower,upper),'zero_interval':(Q(0),Q(0))}
        elif rule=='exp-lower/v1':
            z=q(w['argument']);lower=q(w['lower']);exp_lower(z,w['degree'],lower,self.budget);expected=make('exp_lower/v1',R(z),R(lower));meta={'kind':'exp-lower','argument':z,'lower':lower}
        elif rule=='bounded-mean/v1':
            enc=premise(w['pointwise_enclosure']);tail=premise(w['tail']);E=self.payload(w['experiment']);P=self.payload(w['procedure']);m=self.payload(E['model'])
            require(P['experiment']==w['experiment'] and enc.metadata.get('kind')=='pointwise-enclosure' and enc.metadata['model']==E['model'] and enc.metadata['candidate']==P['candidate_coefficient'],'PREMISE_TYPE')
            require(enc.metadata['error']<=q(P['numerical_bound']),'ERROR_BOUND_RANGE')
            a,b=interval(m['output_range']);h=q(P['radius']);delta=probability(P['failure_upper']);require(a<b and h>=0 and 0<delta<1,'STATISTICAL_PARAMETERS')
            z=hoeffding_exponent(E['sample_count'],b-a,h,self.budget)
            minimum=self.budget.fraction(2/delta)
            require(tail.metadata.get('kind')=='exp-lower' and tail.metadata['argument']==z and tail.metadata['lower']>=minimum,'TAIL_WITNESS')
            expected=make('mean_coverage/v1',O(w['experiment']),O(w['procedure']))
            meta={'kind':'mean-coverage','procedure':w['procedure'],'experiment':w['experiment'],'delta':delta,'enclosure':enc.metadata,'target':E['model']}
        elif rule=='physical-transport/v1':
            coverage=premise(w['coverage']);src=coverage.metadata;require(src.get('kind')=='mean-coverage' and src['procedure']==w['procedure'],'PREMISE_TYPE')
            a=self.payload(w['discrepancy']);s=self.payload(a['statement']);d=q(w['discrepancy_upper']);require(d>=0 and a['category']=='physical','DISCREPANCY_PREMISE')
            prop=s['proposition'];require(s['context']==[] and prop['tag']=='predicate' and prop['symbol']=='mean_discrepancy/v1','DISCREPANCY_PREMISE')
            require(len(prop['args'])==3 and prop['args'][1]['tag']=='object' and prop['args'][1]['value']['kind']=='physical-target','DISCREPANCY_PREMISE')
            target=prop['args'][1]['value'];model=self.payload(self.payload(src['experiment'])['model']);T=self.payload(target)
            require(T['unit']==model['output_unit'],'UNIT_MISMATCH');require(a['scope']==target,'SCOPE_MISMATCH')
            require(s==make('mean_discrepancy/v1',O(src['target']),O(target),R(d,model['output_unit'])),'STATEMENT_MISMATCH')
            assumptions.add(w['discrepancy']['digest']);expected=make('physical_mean_coverage/v1',O(w['procedure']),O(target),R(d,model['output_unit']))
            meta=dict(src,kind='physical-coverage',target=target,discrepancy=d)
        elif rule=='false-accept/v1':
            source=premise(w['coverage']);src=source.metadata;require(src.get('kind') in ['mean-coverage','physical-coverage'],'PREMISE_TYPE')
            tau=q(w['threshold']);model=self.payload(self.payload(src['experiment'])['model'])
            expected=make('false_acceptance_upper/v1',O(w['coverage']),R(tau,model['output_unit']),R(src['delta']))
            meta=dict(src,kind='false-acceptance',threshold=tau)
        elif rule=='nonempty-compartment-box/v1':
            from .compartment_domain import PREDICATE,prove
            meta=prove(self,w['domain'])
            expected=make(PREDICATE,O(w['domain']))
        elif rule=='compartment-memory-error/v1':
            from .compartment_domain import ERROR_PREDICATE,prove_error
            meta=prove_error(self,w['domain'])
            expected=make(ERROR_PREDICATE,O(w['domain']))
        elif rule=='nonempty-bernoulli/v1':
            E=self.payload(w['experiment']);theta=q(w['parameter_witness']);a,b=interval(E['parameter_range']);require(a<=theta<=b,'NONEMPTY_WITNESS')
            expected=make('parameter_class_nonempty/v1',O(w['experiment']));meta={'kind':'nonempty','experiment':w['experiment']}
        elif rule=='coverage-event/v1':
            from .events import check_coverage_event
            source=premise(w['coverage']);src=source.metadata;require(src.get('kind')=='mean-coverage','PREMISE_TYPE')
            check_coverage_event(self,w['event'],src['experiment'],src['procedure'])
            expected=make('event_failure_upper/v1',O(w['event']),R(src['delta']));meta={'kind':'event-bound','event':w['event'],'experiment':src['experiment'],'delta':src['delta']}
        elif rule=='event-union/v1':
            atoms=[]
            for ar in w['atoms']:
                atom=self.payload(ar);ev=self.payload(atom['event']);bound=premise(atom['bound_certificate']);d=probability(atom['failure_upper'])
                require(bound.statement==make('event_failure_upper/v1',O(atom['event']),R(d)),'STATEMENT_MISMATCH')
                atoms.append(dict(event=atom['event']['digest'],event_ref=atom['event'],delta=d,certificate=atom['bound_certificate']['digest'],experiment=ev['experiment']['digest'],conditioning=ev['conditioning'],parameter_scope=ev['parameter_scope']['digest']))
            alpha,chosen=union(atoms,budget=self.budget);expected=make('joint_event_failure_upper/v1',*[O(a['event_ref']) for a in chosen],R(alpha));meta={'kind':'joint-event-bound','delta':alpha}
            chosen_keys={a['certificate'] for a in chosen};closure_used=[r for r in used if r['digest'] in chosen_keys]
        elif rule=='event-implication/v1':
            atom=self.payload(w['source']);source=premise(atom['bound_certificate']);imp=premise(w['implication']);d=probability(atom['failure_upper'])
            require(source.statement==make('event_failure_upper/v1',O(atom['event']),R(d)),'STATEMENT_MISMATCH')
            E=self.payload(atom['event']);F=self.payload(w['destination']);require(all(E[k]==F[k] for k in ['experiment','parameter_scope','conditioning']),'JOINT_LAW_MISMATCH')
            require(imp.statement==make('event_inclusion/v1',O(atom['event']),O(w['destination'])),'STATEMENT_MISMATCH')
            expected=make('event_failure_upper/v1',O(w['destination']),R(d));meta={'kind':'event-bound','event':w['destination'],'delta':d}
        else:raise VerificationError('UNSUPPORTED_RULE',rule)
        # Redundant fields must agree exactly, including all rule-used premises.
        required=sorted({x['digest'] for x in used});declared=[x['digest'] for x in p['premises']]
        require(declared==required,'PREMISE_SET_MISMATCH')
        self.expected_statement(p['conclusion'],expected)
        from .semantic_metadata import describe
        descriptor=describe(self,expected)
        if descriptor is not None:meta.update(descriptor)
        result=Checked(expected,assumptions,{'scicert.python.exact-rational/v1',self.build},meta)
        result.experiment_scopes=self.statement_checker.experiment_scopes(expected)
        if rule=='cut/v1':
            # Do not re-add the source assumption discharged by cut.
            result.trust.update(self.result(w['source']).trust);result.trust.update(self.result(w['replacement']).trust)
        else:result.inherited(*(self.result(x) for x in (used if closure_used is None else closure_used)))
        return result
    def _run(self,p):
        protocol=self.payload(p['protocol']);P=self.payload(protocol['procedure']);E=self.payload(P['experiment']);M=self.payload(E['model']);Ndraw=E['sample_count']
        require(p['sealed'] and len(p['draws'])==Ndraw,'INCOMPLETE_RUN')
        for i,d in enumerate(p['draws']):
            self.budget.tick();require(d['index']==i,'DRAW_ORDER');x=q(d['input']);require(x in [0,1],'SUPPORT_TYPE')
            require(d['input_digest']==digest({'input':d['input']}),'INPUT_HASH');require(len(d['attempts'])<=protocol['retry_limit']+1,'RETRY_LIMIT')
            for j,a in enumerate(d['attempts']):
                require(a['index']==j,'ATTEMPT_ORDER')
                if a['status']=='FAILED':require(a['diagnostic'] is not None,'FAILURE_DIAGNOSTIC')
                else:
                    require(a['candidate'] is not None and a['certificate'] is not None and a['diagnostic'] is None,'ATTEMPT_FIELDS')
                    source=self.result(a['certificate']);meta=source.metadata
                    require(meta.get('kind')=='qoi-error' and meta['model']==E['model'] and meta['candidate']==a['candidate'],'PREMISE_TYPE')
                    require(meta['coordinate']==M['coordinate'],'COORDINATE_MISMATCH')
                    coefficient=self.vector(M['rhs_coefficient']);rhs=self.vector(meta['rhs']);require(rhs==[x*b for b in coefficient],'DRAW_RHS_MISMATCH')
                    require(0<=meta['error']<=q(P['numerical_bound']),'ERROR_BOUND_RANGE')
            lo,hi=interval(d['enclosure'])
            if d['final']=='FALLBACK':require(d['selected_attempt'] is None and (lo,hi)==interval(M['output_range']),'FALLBACK_RANGE')
            else:
                valid=[j for j,a in enumerate(d['attempts']) if a['status']=='VERIFIED']
                require(valid and d['selected_attempt']==min(valid),'ATTEMPT_SELECTION')
                a=d['attempts'][d['selected_attempt']];meta=self.result(a['certificate']).metadata;v=self.vector(a['candidate'])[M['coordinate']];e=meta['error'];lower,upper=interval(M['output_range'])
                require((lo,hi)==(max(lower,v-e),min(upper,v+e)),'DRAW_ENCLOSURE_MISMATCH')
    def _report(self,p):
        coverage=self.result(p['coverage']);src=coverage.metadata;require(src.get('kind')=='mean-coverage' and src['procedure']==p['procedure'],'PREMISE_TYPE')
        run=self.payload(p['run']);protocol=self.payload(run['protocol']);require(protocol['procedure']==p['procedure'],'PROTOCOL_MISMATCH')
        require(p['target']==src['experiment'],'TARGET_MISMATCH')
        # The coverage proposition itself only bounds the probability of
        # missing the mean. Clipping and full-support fallback also need a
        # range for both Bernoulli outcomes.
        if 'enclosure' not in src:
            self._require_model_range(self.payload(src['target']))
        # The accepted procedure uses the per-draw certificate enclosure. Every
        # failure has its total support interval, so numerical failure never drops N.
        n=len(run['draws']);lo=Q(0);hi=Q(0)
        for d in run['draws']:
            a,b=interval(d['enclosure']);lo=self.budget.fraction(lo+a);hi=self.budget.fraction(hi+b)
        h=q(self.payload(p['procedure'])['radius']);actual=(lo/n-h,hi/n+h);require(interval(p['interval'])==actual,'REPORT_INTERVAL_MISMATCH')
        result=Checked(None,metadata={'kind':'coverage-report','interval':actual,'experiment':src['experiment'],'procedure':p['procedure'],'delta':src['delta'],'coverage':p['coverage'],'realized_target_membership_asserted':False,'run_eligibility':'INELIGIBLE_SYNTHETIC_FIXTURE' if run['origin']=='synthetic-fixture' else 'UNESTABLISHED','physical_qualification':'NOT_ASSESSABLE'})
        result.inherited(coverage)
        result.experiment_scopes={p['target']['digest']}
        # Run certificate assumptions also matter; they must not disappear behind
        # a producer-supplied VERIFIED flag.
        for d in run['draws']:
            if d['final']=='VERIFIED':result.inherited(self.result(d['attempts'][d['selected_attempt']]['certificate']))
        return result
    def _discard_kernel_proofs(self):
        self.kernel_proofs.clear()
        for checked in self.checked.values():
            if isinstance(checked,Checked):
                checked.kernel_checked=False
                checked.metadata.pop('proof',None)
    @contextmanager
    def proof_session(self):
        selected=self.proof_backend.session(self.budget) if self.backend=='strict-lean' and self.proof_backend is not None else nullcontext()
        try:
            with selected:yield
        except BaseException:
            self._discard_kernel_proofs()
            raise
    def check_root(self,root):
        try:
            with self.proof_session():return self._check_root(root)
        except VerificationError as e:
            self._discard_kernel_proofs()
            return {'root':root,'status':e.status,'authority':None,'conclusion':None,'assumptions':[],'trust':[],'experiment_scopes':[],'kernel_checked':False,'details':{},'diagnostics':[e.diagnostic()]}
    def _check_root(self,root):
        try:
            order=self.graph.order(root)
            for key in order:
                self.budget.tick()
                if key in self.node_errors:raise self.node_errors[key]
                if key in self.checked:continue
                obj=self.graph.objects[key];self.current=key
                try:
                    if obj['kind']=='certificate':self.checked[key]=self._check_certificate(obj['payload'])
                    elif obj['kind']=='coverage-report':self.checked[key]=self._report(obj['payload'])
                    else:self.checked[key]=self._semantic(obj['kind'],obj['payload'])
                except VerificationError as e:
                    if not e.path:e.path='/objects/'+key+'/payload'
                    self.node_errors[key]=e;raise
            result=self.checked[root['digest']]
            require(isinstance(result,Checked),'UNSUPPORTED_ROOT_KIND',root['kind'])
            from .canonical_admission import selected,prepare
            admission=selected(self,root) if root['kind']=='certificate' else False
            if admission:
                packet=prepare(self,root,result);self.admission_packets[root['digest']]=packet
                result.metadata['admission']=packet['receipt']
            else:
                require(self.requested_claim is None and self.admission_source is None,'UNSUPPORTED_PROFILE_REQUEST')
            if self.backend=='strict-lean':
                if any(self.graph.objects[key]['kind']=='compartment-domain' for key in order):
                    from .compartment_domain_native import direct
                    require(direct(self,root),'UNRESOLVED_OBLIGATION',
                            'Native compartment reconstruction requires a supported direct primitive root')
                require(self.proof_backend is not None,'UNRESOLVED_OBLIGATION','Configure the pinned local Lean installation to reconstruct proofs')
                if root['digest'] not in self.kernel_proofs:
                    self.kernel_proofs[root['digest']]=self.proof_backend.prove_numeric(self,root)
                proof=self.kernel_proofs[root['digest']];self.budget.tick()
                require(build_identity()==self.build,'CHECKER_BUILD_CHANGED','Checker sources changed during verification')
                result.kernel_checked=True
                result.trust={'Lean.kernel/v4.24.0','SciCert.host-semantic-bridge/v0.2',self.build,self.proof_backend.proof_environment.trust_token}
                result.metadata['proof']={k:v for k,v in proof.items() if k!='source'}
            return {'root':root,'status':'ACCEPTED','authority':'mathematical' if result.statement is not None else 'coverage-report','conclusion':digest({'kind':'statement','schema_version':'0.2','payload':result.statement}) if result.statement is not None else None,'assumptions':sorted(result.assumptions),'trust':sorted(result.trust),'experiment_scopes':sorted(result.experiment_scopes),'kernel_checked':result.kernel_checked,'details':json_values(result.metadata),'diagnostics':[]}
        except VerificationError as e:
            self._discard_kernel_proofs()
            return {'root':root,'status':e.status,'authority':None,'conclusion':None,'assumptions':[],'trust':[],'experiment_scopes':[],'kernel_checked':False,'details':{},'diagnostics':[e.diagnostic()]}
        except Exception as e:
            self._discard_kernel_proofs()
            return {'root':root,'status':'INTERNAL_ERROR','authority':None,'conclusion':None,'assumptions':[],'trust':[],'experiment_scopes':[],'kernel_checked':False,'details':{},'diagnostics':[{'code':'INTERNAL_ERROR','message':type(e).__name__,'path':''}]}
    def verify(self):
        with self.proof_session():
            return {'format':RESULT_FORMAT,'bundle_digest':digest(self.bundle,self.budget.limits),'checker_build':self.build,'registry_digest':self.registry,'backend':self.backend,'limits':self.budget.limits.to_dict(),'roots':[self.check_root(root) for root in sorted(self.bundle['roots'],key=lambda r:r['digest'])]}

def json_values(value):
    if isinstance(value,Q):return format_q(value)
    if isinstance(value,dict):return {k:json_values(v) for k,v in value.items()}
    if isinstance(value,(list,tuple)):return [json_values(v) for v in value]
    return value
