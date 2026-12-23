from ..core.errors import require

EVIDENCE_TYPES={'code-verification','solution-verification','validation','calibration','replication','falsification','sensitivity','review'}
def validate_evidence(payload,graph):
    require(payload['evidence_type'] in EVIDENCE_TYPES,'UNSUPPORTED_EVIDENCE_METHOD')
    for reference in payload['observations']:
        observation=graph.resolve(reference)
        if payload['evidence_type']=='validation':require(observation['partition']=='validation','VALIDATION_PARTITION')
        if payload['evidence_type']=='replication':require(observation['partition']=='replication','REPLICATION_PARTITION')
    return {'type':payload['evidence_type'],'authority':'empirical-evidence','mathematical_premises_discharged':[]}
