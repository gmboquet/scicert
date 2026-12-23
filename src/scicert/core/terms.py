from dataclasses import dataclass
from fractions import Fraction
from .types import type_key,unit_type
from .effects import information,allowed
from .errors import require,VerificationError
from .codec import digest
from .budget import Budget
from ..numerics.rational import rational

TERM_OPERATORS = frozenset({'q.add/v1', 'q.sub/v1', 'q.le/v1', 'q.mul/v1', 'q.div/v1', 'if/v1'})

@dataclass(frozen=True)
class Inference:
    type: tuple
    information: frozenset = frozenset()
    guards: tuple = ()

class TermChecker:
    def __init__(self,budget=None):self.budget=budget or Budget()
    def infer(self,term,context=()):
        self.budget.tick();require(type(term) is dict,'TERM_SHAPE');tag=term.get('tag')
        if tag=='literal':
            require(set(term)=={'tag','value','unit'},'TERM_FIELDS');rational(term['value']);return Inference(('quantity',unit_type(term['unit'])))
        if tag=='bool':
            require(set(term)=={'tag','value'} and type(term['value']) is bool,'TERM_FIELDS');return Inference(('bool',))
        if tag=='nat':
            require(set(term)=={'tag','value'} and type(term['value']) is int and term['value']>=0,'TERM_FIELDS');return Inference(('nat',))
        if tag=='var':
            require(set(term)=={'tag','index'},'TERM_FIELDS');i=term['index']
            require(type(i) is int and 0<=i<len(context),'VARIABLE_SCOPE')
            return Inference(type_key(context[i]['type']),information(context[i]['information']))
        require(tag=='call' and set(term)=={'tag','symbol','args'} and type(term['args']) is list,'TERM_FIELDS')
        require(type(term['symbol']) is str and term['symbol'] in TERM_OPERATORS,
                'UNSUPPORTED_SYMBOL',str(term['symbol']))
        parts=[self.infer(a,context) for a in term['args']];types=[a.type for a in parts]
        effects=frozenset().union(*(a.information for a in parts));guards=tuple(g for a in parts for g in a.guards);op=term['symbol']
        if op in ['q.add/v1','q.sub/v1','q.le/v1']:
            require(len(types)==2 and types[0]==types[1] and types[0][0]=='quantity','TYPE_MISMATCH')
            return Inference(('bool',) if op=='q.le/v1' else types[0],effects,guards)
        if op in ['q.mul/v1','q.div/v1']:
            require(len(types)==2 and all(t[0]=='quantity' for t in types),'TYPE_MISMATCH')
            exponents=tuple(a+(b if op=='q.mul/v1' else -b) for a,b in zip(types[0][1],types[1][1]));unit_type(list(exponents))
            if op=='q.div/v1' and not self.closed_nonzero(term['args'][1],parts[1].guards):
                guards+=({'predicate':'nonzero','term_digest':digest(term['args'][1])},)
            return Inference(('quantity',exponents),effects,guards)
        if op=='if/v1':
            require(len(types)==3 and types[0]==('bool',) and types[1]==types[2],'TYPE_MISMATCH');return Inference(types[1],effects,guards)
        raise VerificationError('UNSUPPORTED_SYMBOL',str(op))
    def closed_nonzero(self,term,guards):
        if guards:return False
        pending=[term]
        while pending:
            self.budget.tick();node=pending.pop()
            if node['tag']=='var':return False
            if node['tag']=='call':pending.extend(node['args'])
        return self.evaluate(term)!=0
    def procedure(self,term,context,permitted):
        result=self.infer(term,context);allowed(result.information,permitted);require(not result.guards,'OPEN_GUARD');return result
    def evaluate(self,term,values=()):
        """Evaluate the exact rational fragment; arbitrary real oracles are excluded."""
        self.budget.tick();tag=term['tag']
        if tag=='literal':return rational(term['value'])
        if tag in ['bool','nat']:return term['value']
        if tag=='var':
            i=term['index'];require(type(i) is int and 0<=i<len(values),'VARIABLE_SCOPE');return values[i]
        op=term['symbol'];args=term['args']
        if op=='if/v1':return self.evaluate(args[1] if self.evaluate(args[0],values) else args[2],values)
        v=[self.evaluate(x,values) for x in args]
        if op=='q.add/v1':out=v[0]+v[1]
        elif op=='q.sub/v1':out=v[0]-v[1]
        elif op=='q.mul/v1':out=v[0]*v[1]
        elif op=='q.div/v1':require(v[1]!=0,'OPEN_GUARD');out=v[0]/v[1]
        elif op=='q.le/v1':return v[0]<=v[1]
        else:raise VerificationError('UNSUPPORTED_SYMBOL',op)
        return self.budget.fraction(out) if isinstance(out,Fraction) else out
