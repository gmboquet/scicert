from .statements import statement,object_arg as O
from .errors import require

def event_statements(graph,experiment,procedure):
    E=graph.resolve(experiment);identifier=E['information_id']
    theta={'type':{'tag':'quantity','unit':[0]*7},'information':['Latent:'+identifier]}
    data={'type':{'tag':'vector','length':E['sample_count'],'unit':[0]*7,'frame':experiment['digest'],'domain':experiment['digest']},'information':['Observed:'+identifier]}
    variable=lambda i:{'tag':'term','value':{'tag':'var','index':i}}
    parameter=statement('parameter_in_class/v1',O(experiment),variable(0),context=[theta])
    predicate=statement('coverage_membership/v1',O(experiment),O(procedure),variable(1),variable(0),context=[data,theta])
    return parameter,predicate

def check_event_context(verifier,payload):
    # Context types depend on the experiment, not on a particular procedure.
    scope,predicate=event_statements(verifier.graph,payload['experiment'],None)
    require(verifier.payload(payload['parameter_scope'])['context']==scope['context'],
            'EVENT_BINDER_CONTEXT','Event parameter context does not match its experiment')
    require(verifier.payload(payload['predicate'])['context']==predicate['context'],
            'EVENT_BINDER_CONTEXT','Event observation context does not match its experiment')

def check_coverage_event(verifier,event,experiment,procedure):
    payload=verifier.payload(event);require(payload['experiment']==experiment and payload['conditioning']=='unconditional','JOINT_LAW_MISMATCH')
    parameter,predicate=event_statements(verifier.graph,experiment,procedure)
    verifier.expected_statement(payload['parameter_scope'],parameter);verifier.expected_statement(payload['predicate'],predicate)
