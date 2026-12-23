from .types import type_key,ZERO
from .terms import TermChecker
from .errors import require,VerificationError
from ..numerics.rational import format_q

# O: object argument, Q: quantity argument, N: natural argument, V: vector argument.
SIGNATURES={
'matrix_stable/v1':['O:matrix','Q'],
'vector_error/v1':['O:model','O:vector','O:vector','Q'],
'qoi_error/v1':['O:model','O:vector','O:vector','N','Q'],
'pointwise_enclosure/v1':['O:model','O:vector','Q'],
'exp_lower/v1':['Q','Q'],
'mean_coverage/v1':['O:experiment','O:procedure'],
'physical_mean_coverage/v1':['O:procedure','O:physical-target','Q'],
'mean_discrepancy/v1':['O:model','O:physical-target','Q'],
'false_acceptance_upper/v1':['O:certificate','Q','Q'],
'parameter_class_nonempty/v1':['O:experiment'],
'compartment_domain_nonempty/v1':['O:compartment-domain'],
'compartment_reduction_error/v1':['O:compartment-domain'],
'event_failure_upper/v1':['O:event','Q'],
'event_inclusion/v1':['O:event','O:event'],
'parameter_in_class/v1':['O:experiment','Q'],
'coverage_membership/v1':['O:experiment','O:procedure','Q','V'],
}

# Classify each admitted predicate explicitly. New predicates must have an
# authority rule before they can occur in a mathematical assumption.
_WORLD_INVARIANT_ATOMS = frozenset({
    'matrix_stable/v1', 'vector_error/v1', 'qoi_error/v1', 'pointwise_enclosure/v1',
    'exp_lower/v1', 'mean_coverage/v1', 'parameter_class_nonempty/v1',
    'compartment_domain_nonempty/v1', 'compartment_reduction_error/v1',
    'parameter_in_class/v1', 'coverage_membership/v1',
})
_INHERITS_AUTHORITY = frozenset({
    'false_acceptance_upper/v1', 'event_failure_upper/v1', 'event_inclusion/v1',
    'joint_event_failure_upper/v1',
})

def object_arg(reference):return {'tag':'object','value':reference}
def quantity_arg(value,unit=None):return {'tag':'term','value':{'tag':'literal','value':format_q(value),'unit':[0]*7 if unit is None else unit}}
def nat_arg(value):return {'tag':'term','value':{'tag':'nat','value':value}}
def statement(symbol,*args,context=None):return {'context':context or [],'proposition':{'tag':'predicate','symbol':symbol,'args':list(args)}}

class StatementChecker:
    def __init__(self,graph):self.graph=graph;self.terms=TermChecker(graph.budget);self._defined_means=set()

    def world_invariant(self, statement):
        """Conservatively classify an already typed proposition and its semantic references."""
        pending = [statement['proposition']]
        seen = set()
        while pending:
            self.graph.budget.tick()
            proposition = pending.pop()
            tag = proposition['tag']
            if tag in ('true', 'false'):
                continue
            if tag in ('forall', 'exists'):
                pending.append(proposition['body'])
            elif tag in ('and', 'or'):
                pending.extend(proposition['items'])
            elif tag == 'implies':
                pending.extend((proposition['premise'], proposition['conclusion']))
            elif tag == 'predicate':
                symbol = proposition['symbol']
                if symbol in _WORLD_INVARIANT_ATOMS:
                    continue
                if symbol not in _INHERITS_AUTHORITY:
                    return False
                for argument in proposition['args']:
                    self.graph.budget.tick()
                    if argument['tag'] != 'object':
                        continue
                    reference = argument['value']
                    if reference['digest'] in seen:
                        continue
                    related = self.graph.resolve(reference)
                    if reference['kind'] == 'event':
                        statements = (related['parameter_scope'], related['predicate'])
                    elif reference['kind'] == 'certificate':
                        statements = (related['conclusion'],)
                    else:
                        return False
                    seen.add(reference['digest'])
                    pending.extend(self.graph.resolve(child)['proposition'] for child in statements)
            else:
                return False
        return True

    def experiment_scopes(self,payload):
        """Principal experiment indices of an already checked statement.

        These are claim indices, not all experiments reachable through unrelated
        evidence or proof alternatives. Certificate-valued predicate arguments
        inherit the indices of their referenced mathematical conclusion.
        """
        pending=[payload['proposition']];seen=set();scopes=set()
        while pending:
            self.graph.budget.tick();node=pending.pop()
            if type(node) is dict:
                if node.get('tag')=='object':
                    reference=node['value'];key=reference['digest']
                    if key in seen:continue
                    seen.add(key);kind=reference['kind']
                    if kind in ('experiment','compartment-domain'):scopes.add(key)
                    elif kind in ['procedure','event']:scopes.add(self.graph.resolve(reference)['experiment']['digest'])
                    elif kind=='certificate':
                        certificate=self.graph.resolve(reference);pending.append(self.graph.resolve(certificate['conclusion'])['proposition'])
                else:pending.extend(node.values())
            elif type(node) is list:pending.extend(node)
        return scopes
    def require_model_mean(self,model):
        from ..numerics.csr import CSR
        from fractions import Fraction
        key=model['operator']['digest']
        if key in self._defined_means:return
        data=self.graph.resolve(model['operator']);space=self.graph.resolve(data['space']);A=CSR(space['dimension'],data['rows'],data['columns'],data['values'],self.graph.budget)
        margins=[]
        for i in range(A.n):
            diagonal=Fraction(0);off=Fraction(0)
            for k in range(A.rows[i],A.rows[i+1]):
                if A.columns[k]==i:diagonal=A.values[k]
                else:off=self.graph.budget.fraction(off+abs(A.values[k]))
            margins.append(self.graph.budget.fraction(diagonal-off))
        lower=min(margins)
        require(lower>0,'OPEN_GUARD','Model-mean existence needs an admitted well-posedness proof')
        # Symmetry is a decidable requirement of this admitted model profile.
        # Preserve a known violation instead of disguising it as missing evidence.
        A.stability(lower)
        self._defined_means.add(key)
    def check(self,payload):
        from .effects import information
        for binder in payload['context']:type_key(binder['type']);information(binder['information'])
        self.proposition(payload['proposition'],payload['context'])
    def proposition(self,p,context):
        self.graph.budget.tick();tag=p['tag']
        if tag in ['true','false']:return
        if tag in ['forall','exists']:
            from .effects import information
            type_key(p['binder']['type']);information(p['binder']['information']);return self.proposition(p['body'],[p['binder']]+list(context))
        if tag in ['and','or']:
            for child in p['items']:self.proposition(child,context)
            return
        if tag=='implies':self.proposition(p['premise'],context);self.proposition(p['conclusion'],context);return
        require(tag=='predicate','UNSUPPORTED_PROPOSITION');symbol=p['symbol'];args=p['args']
        if symbol=='joint_event_failure_upper/v1':
            require(len(args)>=2,'PREDICATE_ARITY');sig=['O:event']*(len(args)-1)+['Q']
        else:
            require(symbol in SIGNATURES,'UNSUPPORTED_PREDICATE',symbol);sig=SIGNATURES[symbol]
        require(len(sig)==len(args),'PREDICATE_ARITY',symbol)
        inferred={}
        for position,(expected,arg) in enumerate(zip(sig,args)):
            if expected.startswith('O:'):
                require(arg['tag']=='object' and arg['value']['kind']==expected[2:],'TYPE_MISMATCH');self.graph.resolve(arg['value'])
            else:
                require(arg['tag']=='term','TYPE_MISMATCH');result=self.terms.infer(arg['value'],context)
                require(not result.guards,'OPEN_GUARD','A predicate contains an undischarged term refinement')
                require((expected=='Q' and result.type[0]=='quantity') or (expected=='N' and result.type[0] in ['nat','index']) or (expected=='V' and result.type[0]=='vector'),'TYPE_MISMATCH')
                inferred[position]=result.type
        def payload(i):return self.graph.resolve(args[i]['value'])
        def quantity(i,unit=ZERO):require(inferred[i]==('quantity',tuple(unit)),'UNIT_MISMATCH')
        def model_from_procedure(reference):
            procedure=self.graph.resolve(reference);experiment=self.graph.resolve(procedure['experiment']);return self.graph.resolve(experiment['model'])
        def matching_procedure(e,p):require(payload(p)['experiment']==args[e]['value'],'EXPERIMENT_MISMATCH')
        if symbol=='matrix_stable/v1':quantity(1)
        elif symbol in ['vector_error/v1','qoi_error/v1','pointwise_enclosure/v1']:
            model=payload(0);matrix=self.graph.resolve(model['operator']);space=matrix['space']
            require(payload(1)['space']==space,'SPACE_MISMATCH')
            if symbol!='pointwise_enclosure/v1':require(payload(2)['space']==space,'SPACE_MISMATCH')
            quantity(len(args)-1,model['output_unit'])
            if symbol=='pointwise_enclosure/v1':self.require_model_mean(model)
            if symbol=='qoi_error/v1':
                n=self.graph.resolve(space)['dimension'];index=args[3]['value']
                if index['tag']=='nat':require(index['value']<n,'COORDINATE_RANGE')
                else:require(inferred[3]==('index',n),'OPEN_GUARD','Coordinate index needs a matching finite-index type')
        elif symbol=='exp_lower/v1':quantity(0);quantity(1)
        elif symbol=='mean_coverage/v1':
            matching_procedure(0,1);self.require_model_mean(self.graph.resolve(payload(0)['model']))
        elif symbol in ['mean_discrepancy/v1','physical_mean_coverage/v1']:
            model=payload(0) if symbol=='mean_discrepancy/v1' else model_from_procedure(args[0]['value'])
            require(payload(1)['unit']==model['output_unit'],'UNIT_MISMATCH');quantity(2,model['output_unit']);self.require_model_mean(model)
        elif symbol=='false_acceptance_upper/v1':
            source=payload(0);claim=self.graph.resolve(source['conclusion'])['proposition']
            require(claim['tag']=='predicate' and claim['symbol'] in ['mean_coverage/v1','physical_mean_coverage/v1'],'PREMISE_TYPE')
            procedure=claim['args'][1 if claim['symbol']=='mean_coverage/v1' else 0]['value']
            quantity(1,model_from_procedure(procedure)['output_unit']);quantity(2)
        elif symbol=='event_failure_upper/v1':quantity(1)
        elif symbol in ['event_inclusion/v1','joint_event_failure_upper/v1']:
            events=[payload(i) for i in range(len(args)-(1 if symbol=='joint_event_failure_upper/v1' else 0))]
            require(all(all(e[k]==events[0][k] for k in ['experiment','parameter_scope','conditioning']) for e in events),'JOINT_LAW_MISMATCH')
            if symbol=='joint_event_failure_upper/v1':quantity(len(args)-1)
        elif symbol=='parameter_in_class/v1':quantity(1)
        elif symbol=='coverage_membership/v1':
            matching_procedure(0,1);quantity(2);E=payload(0);identity=args[0]['value']['digest']
            require(inferred[3]==('vector',E['sample_count'],ZERO,identity,identity),'OBSERVATION_TYPE')
            self.require_model_mean(self.graph.resolve(E['model']))
        elif symbol in ('parameter_class_nonempty/v1','compartment_domain_nonempty/v1','compartment_reduction_error/v1'):
            # The resolved object's kind is the full typing rule. The claim's
            # proof and scientific assumptions belong to the verifier.
            return
        else:
            raise VerificationError('UNSUPPORTED_PREDICATE_RULE',symbol)
