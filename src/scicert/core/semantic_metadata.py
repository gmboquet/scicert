"""Derive scientific descriptors from a checked proposition, never its proof tag.

Descriptors are indices and exact values, not proof witnesses. Every conditional
certificate retains its assumptions; qualification cannot adopt arithmetic claims.
"""
from fractions import Fraction
from copy import deepcopy
from .terms import TermChecker
from .errors import require
from ..numerics.rational import rational,format_q,interval


def normalize(verifier,statement):
    if statement['context'] or statement['proposition']['tag']!='predicate':return None
    out=deepcopy(statement);terms=TermChecker(verifier.budget)
    for argument in out['proposition']['args']:
        if argument['tag']!='term':continue
        term=argument['value'];inferred=terms.infer(term,[]);require(not inferred.guards,'OPEN_GUARD')
        value=terms.evaluate(term,[])
        if inferred.type[0]=='quantity':
            require(type(value) in [int,Fraction],'TYPE_MISMATCH')
            argument['value']={'tag':'literal','value':format_q(value),'unit':list(inferred.type[1])}
        elif inferred.type[0] in ['nat','index']:
            require(type(value) is int and value>=0,'TYPE_MISMATCH');argument['value']={'tag':'nat','value':value}
        else:return None
    return out


def describe(verifier,statement):
    normalized=normalize(verifier,statement)
    if normalized is None:return None
    p=normalized['proposition'];symbol=p['symbol'];args=p['args'];obj=lambda i:args[i]['value'];q=lambda i:rational(args[i]['value']['value'])
    def payload(reference):return verifier.payload(reference)
    def coverage(procedure):
        P=payload(procedure);E=payload(P['experiment'])
        return {'kind':'mean-coverage','procedure':procedure,'experiment':P['experiment'],'delta':rational(P['failure_upper']),'target':E['model']}
    if symbol=='matrix_stable/v1':return {'kind':'stability','matrix':obj(0),'lower':q(1)}
    if symbol in ['vector_error/v1','qoi_error/v1']:
        out={'kind':'vector-error' if symbol=='vector_error/v1' else 'qoi-error','model':obj(0),'candidate':obj(1),'rhs':obj(2),'error':q(len(args)-1)}
        if symbol=='qoi_error/v1':out['coordinate']=args[3]['value']['value']
        return out
    if symbol=='pointwise_enclosure/v1':
        M=payload(obj(0));candidate=verifier.vector(obj(1))[M['coordinate']];e=q(2);a,b=interval(M['output_range'])
        return {'kind':'pointwise-enclosure','model':obj(0),'candidate':obj(1),'error':e,'one_interval':(max(a,candidate-e),min(b,candidate+e)),'zero_interval':(Fraction(0),Fraction(0))}
    if symbol=='exp_lower/v1':return {'kind':'exp-lower','argument':q(0),'lower':q(1)}
    if symbol=='mean_coverage/v1':return coverage(obj(1))
    if symbol=='physical_mean_coverage/v1':return dict(coverage(obj(0)),kind='physical-coverage',target=obj(1),discrepancy=q(2))
    if symbol=='false_acceptance_upper/v1':
        source=describe(verifier,payload(payload(obj(0))['conclusion']));require(source is not None and source['kind'] in ['mean-coverage','physical-coverage'],'PREMISE_TYPE')
        return dict(source,kind='false-acceptance',threshold=q(1),delta=q(2))
    if symbol=='parameter_class_nonempty/v1':return {'kind':'nonempty','experiment':obj(0)}
    if symbol=='compartment_domain_nonempty/v1':return {'kind':'nonempty','compartment_domain':obj(0)}
    if symbol=='compartment_reduction_error/v1':return {'kind':'compartment-reduction-error','compartment_domain':obj(0)}
    if symbol=='event_failure_upper/v1':return {'kind':'event-bound','event':obj(0),'experiment':payload(obj(0))['experiment'],'delta':q(1)}
    if symbol=='joint_event_failure_upper/v1':return {'kind':'joint-event-bound','delta':q(len(args)-1)}
    if symbol=='event_inclusion/v1':return {'kind':'event-inclusion','source':obj(0),'destination':obj(1)}
    return None
