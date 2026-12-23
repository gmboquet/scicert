from contextlib import contextmanager
from contextvars import ContextVar
import re

from ..core.codec import canonical, digest, raw_digest
from ..core.errors import require,VerificationError
from ..evidence.attestations import verify_attestation


_RECORDER_ASSESSMENT = ContextVar("scicert_authenticated_recorder_assessment", default=None)


@contextmanager
def recorder_assessment_context(campaign, *, max_age, receipts, expected_heads=None, expected_scope=None):
    """Bind one host-owned strict recorder client to this assessment context."""
    from .recorder import AuthenticatedRecorderCampaign
    require(type(campaign) is AuthenticatedRecorderCampaign, "AUTHENTICATED_RECORDER_REQUIRED")
    if expected_heads is not None:
        require(type(expected_heads) is dict, "EXPECTED_RECORDER_HEADS")
        pinned = {}
        for run, heads in expected_heads.items():
            require(type(run) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", run) is not None
                    and type(heads) is dict, "EXPECTED_RECORDER_HEADS")
            pinned[run] = dict(heads)
        expected_heads = pinned
    scope = dict(expected_scope) if expected_scope is not None else None
    token = _RECORDER_ASSESSMENT.set((campaign, max_age, receipts, expected_heads, scope))
    try:
        yield
    finally:
        _RECORDER_ASSESSMENT.reset(token)


def run_subject(run):
    # Exclude attestations themselves to avoid a content-address dependency cycle.
    return digest({'protocol':run['protocol'],'origin':run['origin'],'draw_manifest':digest(run['draws']),'sealed':run['sealed']})


def eligibility(verifier,run_ref,attachments,snapshot,evaluation_time):
    run=verifier.payload(run_ref)
    if run['origin']=='synthetic-fixture':return {'status':'INELIGIBLE','reason':'SYNTHETIC_FIXTURE'}
    if any(run.get(k) is None for k in ['commitment','allocation','origin_attestation']):return {'status':'UNESTABLISHED','reason':'MISSING_PROCESS_ATTESTATION'}
    protocol=verifier.payload(run['protocol']);procedure=verifier.payload(protocol['procedure'])
    try:
        incidents=snapshot.withdrawn|snapshot.advisories
        require(run['sealed'] is True,'INCOMPLETE_RUN')
        require(protocol['sampling_algorithm']=='external-iid-bernoulli/v1','UNSUPPORTED_SAMPLING_ORIGIN')
        require(all(r['digest'] not in incidents for r in [run_ref,run['protocol'],run['commitment'],run['allocation'],run['origin_attestation']]),'WITHDRAWN_PROCESS_EVIDENCE')
        issuers=snapshot.issuers
        origin=verifier.payload(run['origin_attestation'])
        body=verify_attestation(origin,attachments,issuers,subject=run_subject(run),purpose='origin',evaluation_time=evaluation_time,withdrawn=incidents)
        require(type(body) is dict,'ORIGIN_FIELDS')
        require(type(body.get('first_outcome_at')) is int and type(body.get('sealed_at')) is int
                and 0<=body['first_outcome_at']<=body['sealed_at']<=origin['issued_at'],'ORIGIN_TIMELINE')
        require(body.get('draw_manifest')==digest(run['draws']) and body.get('sampling_algorithm')==protocol['sampling_algorithm'],'ORIGIN_BINDING')
        first=body['first_outcome_at'];subject=run['protocol']['digest']
        commitment=verifier.payload(run['commitment'])
        locked=verify_attestation(commitment,attachments,issuers,subject=subject,purpose='protocol-commitment',evaluation_time=first,withdrawn=incidents)
        require(type(locked) is dict and locked.get('locked_before_outcome_access') is True
                and commitment['issued_at']<first,'PROTOCOL_NOT_PRECOMMITTED')
        allocation=verifier.payload(run['allocation'])
        risk=verify_attestation(allocation,attachments,issuers,subject=subject,purpose='risk-allocation',evaluation_time=first,withdrawn=incidents)
        require(type(risk) is dict and risk.get('family')==protocol['family_id'] and risk.get('allocation')==protocol['allocation_id']
                and risk.get('failure_upper')==procedure['failure_upper'],'ALLOCATION_BINDING')
        require(allocation['issued_at']<first,'ALLOCATION_NOT_PRECOMMITTED')
        require(risk.get('ledger_complete') is True,'LEDGER_COMPLETENESS_UNESTABLISHED')
        context = _RECORDER_ASSESSMENT.get()
        if context is not None:
            campaign, max_age, receipts, expected_heads, expected_scope = context
            heads = None
            if expected_heads is not None:
                run_digest = raw_digest(canonical(run))
                require(run_digest in expected_heads, 'RECORDER_ANCHOR_REQUIRED')
                heads = expected_heads[run_digest]
            receipts.append(campaign.verify_assessment_run(
                run, snapshot, now=evaluation_time, max_age=max_age, expected_heads=heads,
                attested_first_outcome_at=first, expected_scope=expected_scope,
            ))
        return {'status':'ELIGIBLE_UNDER_ATTESTATIONS','reason':'Authenticated origin, precommitment and risk allocation','remaining_process_premises':['Trusted issuers accurately report outcome-access order and ledger completeness']}
    except VerificationError as e:
        status = 'UNESTABLISHED' if e.code in {'ATTACHMENT_MISSING','UNSUPPORTED_CRYPTO','RECORDER_ANCHOR_REQUIRED'} else 'INELIGIBLE'
        return {'status':status,'reason':e.code}
