"""Exact conformal order-statistic producer; exchangeability stays an assumption."""
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..evidence.conformal import check_cutoff, cutoff_record
from ..evidence.historical_identification import HISTORICAL_IDENTIFICATION_FORMAT
from ..evidence.polynomial_ouq import FORMAT as POLYNOMIAL_OUQ_FORMAT
from ..evidence.statistical_procedures import ADAPTIVE_FORMAT
from ..numerics.rational import format_q, probability
from .mixle_discrete import exact_scalar


SPLIT_SOURCE = 'scicert-mixle-split-conformal-source/0.1'
SPLIT_SELECTION = 'scicert-mixle-split-conformal-selection/1'
_SPLIT_FIELDS = {'format', 'calibration_predictions', 'calibration_targets', 'test_predictions', 'alpha'}

def split_conformal_record(calibration_predictions, calibration_targets, test_predictions, alpha):
    return _split_record(calibration_predictions, calibration_targets, test_predictions, alpha, Budget())


def _split_record(calibration_predictions, calibration_targets, test_predictions, alpha, budget):
    risk = probability(alpha)
    n = len(calibration_predictions)
    require(n == len(calibration_targets) and n > 0, 'CALIBRATION_SHAPE')
    scores = sorted(budget.fraction(abs(exact_scalar(target) - exact_scalar(prediction)))
                    for prediction, target in zip(calibration_predictions, calibration_targets, strict=True))
    predictions = [budget.fraction(exact_scalar(value)) for value in test_predictions]
    rank = ((n + 1) * (1 - risk)).__ceil__()
    if rank == 0:
        intervals = [{'empty': True} for _ in predictions]
    elif rank > n:
        intervals = [{'lower': None, 'upper': None} for _ in predictions]
    else:
        radius = scores[rank - 1]
        intervals = [{'lower': format_q(budget.fraction(value - radius)),
                      'upper': format_q(budget.fraction(value + radius))} for value in predictions]
    return {'format': 'scicert-conformal-proposal/0.2', 'calibration_count': n, 'alpha': format_q(risk),
            'rank': rank, 'scores': [format_q(score) for score in scores], 'intervals': intervals,
            'authority': 'producer-only', 'assumptions': ['Calibration and future score are exchangeable',
            'Predictor was fixed without calibration/test leakage'], 'kernel_checked': False}


def _bound_input(source, expected_source, limits):
    require(type(source) is bytes, 'BYTE_INPUT_REQUIRED')
    packet = decode(source, limits)
    require(type(expected_source) is str and raw_digest(source) == expected_source, 'MIXLE_SOURCE_BINDING')
    require(type(packet) is dict and type(packet.get('format')) is str, 'MIXLE_INFERENCE_FORMAT')
    return packet


def replay_split_conformal_cutoff(source, proposal, procedure=None, *, expected_source, limits=None):
    """Replay producer arithmetic and optionally construct a claim for the owned cutoff rule."""
    budget = Budget(limits)
    packet = _bound_input(source, expected_source, limits)
    require(set(packet) == _SPLIT_FIELDS and packet['format'] == SPLIT_SOURCE, 'MIXLE_CONFORMAL_FIELDS')
    require(all(type(packet[key]) is list for key in
                ('calibration_predictions', 'calibration_targets', 'test_predictions')), 'CONFORMAL_INPUT_TYPE')
    if procedure is not None:
        require(len(packet['calibration_predictions']) <= 1024, 'CONFORMAL_SCORE_RECORD')
    reconstructed = _split_record(packet['calibration_predictions'], packet['calibration_targets'],
                                  packet['test_predictions'], packet['alpha'], budget)
    proposal_identity = digest(reconstructed, limits)
    require(type(proposal) is dict and digest(proposal, limits) == proposal_identity, 'CONFORMAL_WITNESS')
    cutoff = None
    if procedure is not None:
        require(type(procedure) is dict and all(procedure.get(field) == reconstructed[field] for field in
                ('calibration_count', 'rank')) and procedure.get('risk') == reconstructed['alpha'],
                'MIXLE_CONFORMAL_PROCEDURE')
        cutoff = cutoff_record(procedure, reconstructed['scores'])
        check_cutoff(cutoff, budget)
    return {
        'source_sha256': expected_source,
        'proposal_sha256': proposal_identity,
        'cutoff_claim': cutoff,
        'authority': 'producer-only' if cutoff is None else 'producer-data-and-checked-cutoff-arithmetic',
        'kernel_checked': False,
    }


def prepare_adopted_split_conformal_cutoff(selection_raw, source_raw, proposal_raw, procedure_raw, *,
                                           adopted_digest, limits=None):
    """Produce the cutoff proof request from the separately selected original artifacts."""
    from ..proof import ProofBuilder, proof_request

    limits = limits or Limits()
    originals = {'source': source_raw, 'proposal': proposal_raw, 'procedure': procedure_raw}
    sources = (selection_raw, *originals.values())
    require(all(type(raw) is bytes for raw in sources), 'BYTE_INPUT_REQUIRED')
    require(sum(map(len, sources)) <= limits.bytes, 'BYTE_LIMIT')
    require(raw_digest(selection_raw) == adopted_digest, 'MIXLE_CONFORMAL_SELECTION')
    selection = decode(selection_raw, limits)
    pins = {role: raw_digest(raw) for role, raw in originals.items()}
    require(type(selection) is dict and selection == {'format': SPLIT_SELECTION, 'originals': pins},
            'MIXLE_CONFORMAL_ORIGINALS')

    procedure = decode(procedure_raw, limits)
    require(type(procedure) is dict, 'MIXLE_CONFORMAL_PROCEDURE')
    replayed = replay_split_conformal_cutoff(source_raw, decode(proposal_raw, limits), procedure,
                                           expected_source=pins['source'], limits=limits)
    builder = ProofBuilder()
    root = builder.conformal_cutoff(replayed['cutoff_claim'])
    proof = canonical(builder.bundle([root]), limits)
    request = canonical(proof_request(proof), limits)
    roster = procedure['calibration_count'] + 1
    return {
        **replayed,
        'selection_sha256': adopted_digest,
        'originals': pins,
        'procedure_digest': digest(procedure, limits),
        'proof_packet': proof,
        'proof_request': request,
        'exchangeable_rank_noncoverage_upper': format_q(Fraction(roster - procedure['rank'], roster)),
        'study_exchangeability_established': False,
    }


def replay_inference_evidence(source, *, expected_source, requested_claim=None,
                              attachments=None, proof_backend=None, limits=None):
    """Replay a typed inference submission through its existing SciCert profile."""
    from ..api import verify

    packet = _bound_input(source, expected_source, limits)
    format_name = packet['format']
    if format_name == 'scicert-statistical-procedure/0.1':
        procedure = packet.get('procedure')
        supported = type(procedure) is dict and procedure.get('method') == 'declared-dependence/v1'
    elif format_name == 'scicert-uq-certificate/0.1':
        supported = packet.get('mode') in ('continuous-posterior/v2', 'robust-global-dual/v2')
    else:
        supported = format_name in (ADAPTIVE_FORMAT, HISTORICAL_IDENTIFICATION_FORMAT, POLYNOMIAL_OUQ_FORMAT)
    require(supported, 'UNSUPPORTED_MIXLE_INFERENCE_PROFILE')
    if format_name == POLYNOMIAL_OUQ_FORMAT or (
            format_name == 'scicert-uq-certificate/0.1' and packet.get('mode') == 'robust-global-dual/v2'):
        require(type(requested_claim) is bytes, 'MIXLE_OUQ_REQUEST_REQUIRED')
    return verify(source, requested_claim=requested_claim, attachments=attachments,
                  proof_backend=proof_backend, limits=limits)
