from ..core.errors import require
STATES={'SATISFIED','VIOLATED','MISSING','STALE','INADMISSIBLE','UNRESOLVED'}
def decision(gates):
    require(bool(gates) and all(g['state'] in STATES for g in gates),'GATE_STATE')
    states={g['state'] for g in gates}
    if 'VIOLATED' in states:return 'NOT_QUALIFIED'
    if states&{'MISSING','STALE','INADMISSIBLE'}:return 'NOT_ASSESSABLE'
    if 'UNRESOLVED' in states:return 'INCONCLUSIVE'
    return 'QUALIFIED_FOR_USE'

def gate(identifier,state,reason,**details):
    require(state in STATES,'GATE_STATE');return {'id':identifier,'state':state,'reason':reason,**details}

def threshold_interval(lower,upper,threshold):
    require(lower<=upper,'INTERVAL_ORDER')
    if upper<=threshold:return gate('threshold','SATISFIED','The admissible upper endpoint meets the predeclared threshold')
    if lower>threshold:return gate('threshold','VIOLATED','The admissible interval lies beyond the predeclared threshold')
    return gate('threshold','UNRESOLVED','The admissible interval straddles the threshold')
