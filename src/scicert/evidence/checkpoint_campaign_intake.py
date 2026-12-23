"""Prepare the exact checkpoint campaign journal for the GeoLean proof consumer."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index

REQUEST = "geolean-checkpoint-campaign-request/1"
REPORT = "geolean-checkpoint-campaign-report/1"
RESULT = "scicert-checkpoint-campaign-preparation/1"
INTAKE = "GEOLEAN-IN-W44-RSI01"
ORIGINALS_THEOREM = "GeoLean.Statistics.CheckpointCampaignSource.OriginalCertificate.original_documents"
BOUND_THEOREM = "GeoLean.Statistics.CheckpointCampaignSource.OriginalCertificate.conditional_issued_bound"
PREFIX = "CHECKPOINT_CAMPAIGN"
SUPPORT = ("footprint", "time_window", "event", "instrument")
COMPARISON = ("original", "prompt", "baseline_checkpoint", "candidate_checkpoint", "task_family",
              "source_family", "generation", "evaluation_rule", "prior_history_validity")
DISPOSITIONS = ("reserved", "completed", "failed", "rolled_back", "withdrawn", "withheld")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _sequence(value, code, upper=2**63 - 1):
    require(type(value) is int and 0 <= value <= upper, code)
    return value


def _array(value, budget, code, *, nonempty=False):
    require(type(value) is list and int(nonempty) <= len(value) <= budget.limits.objects, code)
    budget.tick(len(value))
    return value


def check_checkpoint_block_roster(value, material, budget):
    """Resolve disjoint development observations and original protected physical blocks."""
    code = "CHECKPOINT_CAMPAIGN_ROSTER"
    roster = fields(value, ("original", "development", "protected_blocks"), code)
    material(roster["original"])
    development = [material(index) for index in _array(roster["development"], budget, code)]
    observations = set(development)
    require(len(observations) == len(development), "CHECKPOINT_CAMPAIGN_OBSERVATION_REUSE")
    blocks, dependences, supports = set(), set(), set()
    for row in _array(roster["protected_blocks"], budget, code, nonempty=True):
        block = fields(row, ("original", "dependence", "support", "observations"), code)
        original, dependence = material(block["original"]), material(block["dependence"])
        support = fields(block["support"], SUPPORT, code)
        physical = tuple(material(support[role]) for role in SUPPORT)
        require(original not in blocks and dependence not in dependences and physical not in supports,
                "CHECKPOINT_CAMPAIGN_BLOCK_REUSE")
        blocks.add(original)
        dependences.add(dependence)
        supports.add(physical)
        for index in _array(block["observations"], budget, code, nonempty=True):
            pin = material(index)
            require(pin not in observations, "CHECKPOINT_CAMPAIGN_OBSERVATION_REUSE")
            observations.add(pin)
    return blocks, len(observations) - len(development)


def _reservation(value, material, budget, blocks, ordinal, previous, local_level):
    code = "CHECKPOINT_CAMPAIGN_RESERVATION"
    row = fields(value, ("original", "comparison", "ordinal", "blocks", "frozen_at", "reserved_at",
                         "first_exposure", "disposition", "reserved_risk"), code)
    original = material(row["original"])
    comparison = fields(row["comparison"], COMPARISON, "CHECKPOINT_CAMPAIGN_COMPARISON")
    for role in COMPARISON:
        material(comparison[role])
    require(_sequence(row["ordinal"], code, 2**31 - 1) == ordinal, "CHECKPOINT_CAMPAIGN_ORDINAL")
    requested = [material(index) for index in _array(row["blocks"], budget, code, nonempty=True)]
    unique = set(requested)
    require(len(unique) == len(requested) and unique <= blocks, "CHECKPOINT_CAMPAIGN_WHOLE_BLOCK")
    frozen, reserved = (_sequence(row[role], code) for role in ("frozen_at", "reserved_at"))
    require(frozen < reserved and previous < reserved, "CHECKPOINT_CAMPAIGN_FREEZE_ORDER")
    first_exposure = row["first_exposure"]
    if first_exposure is not None:
        require(reserved < _sequence(first_exposure, code), "CHECKPOINT_CAMPAIGN_EXPOSURE_ORDER")
    disposition = row["disposition"]
    require(disposition in DISPOSITIONS, "CHECKPOINT_CAMPAIGN_DISPOSITION")
    require((disposition != "completed" or first_exposure is not None)
            and (disposition not in ("reserved", "withheld") or first_exposure is None),
            "CHECKPOINT_CAMPAIGN_EXPOSURE_STATE")
    allocated = budget.fraction(local_level / ((ordinal + 1) * (ordinal + 2)))
    require(_q(row["reserved_risk"], budget) == allocated, "CHECKPOINT_CAMPAIGN_ORDINAL_RISK")
    return original, disposition, reserved, allocated


def _journal(value, material, budget):
    code = "CHECKPOINT_CAMPAIGN_JOURNAL"
    journal = fields(value, ("family", "law", "selection_rule", "maximum_risk", "roster", "campaigns"), code)
    for role in ("family", "law", "selection_rule"):
        material(journal[role])
    maximum = _q(journal["maximum_risk"], budget)
    require(0 <= maximum <= 1, "CHECKPOINT_CAMPAIGN_RISK_LIMIT")
    blocks, observations = check_checkpoint_block_roster(journal["roster"], material, budget)
    campaigns, reservations = set(), {}
    weight_sum = charged = Fraction(0)
    for row in _array(journal["campaigns"], budget, code, nonempty=True):
        campaign = fields(row, ("original", "protocol", "weight", "reservations"), code)
        original = material(campaign["original"])
        material(campaign["protocol"])
        require(original not in campaigns, "CHECKPOINT_CAMPAIGN_DUPLICATE")
        campaigns.add(original)
        weight = _q(campaign["weight"], budget)
        require(0 <= weight <= 1, "CHECKPOINT_CAMPAIGN_WEIGHT")
        weight_sum = budget.fraction(weight_sum + weight)
        require(weight_sum <= 1, "CHECKPOINT_CAMPAIGN_WEIGHT")
        local_level = budget.fraction(maximum * weight)
        previous = -1
        for ordinal, value in enumerate(_array(campaign["reservations"], budget, code)):
            pin, disposition, previous, charge = _reservation(value, material, budget, blocks, ordinal,
                                                              previous, local_level)
            require(pin not in reservations, "CHECKPOINT_CAMPAIGN_DUPLICATE")
            reservations[pin] = disposition
            charged = budget.fraction(charged + charge)
    return reservations, charged, maximum, len(blocks), observations


def prepare_original_checkpoint_campaign(request_raw, report_raw, *, adopted_request_sha256, originals,
                                         budget=None):
    """Bind the original journal, receipts, dispositions and risk to the independently selected request."""
    budget = budget or Budget()
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes and isinstance(originals, Mapping),
            "CHECKPOINT_CAMPAIGN_ORIGINALS")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, "CHECKPOINT_CAMPAIGN_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "journal"), "CHECKPOINT_CAMPAIGN_REQUEST")
    report = fields(decode(report_raw, limits),
                    ("format", "journal", "receipts", "charged_risk", "conditional_family_limit", "issued"),
                    "CHECKPOINT_CAMPAIGN_REPORT")
    require(request["format"] == REQUEST and report["format"] == REPORT, "CHECKPOINT_CAMPAIGN_FORMAT")
    journal = request["journal"]
    require(canonical(journal, limits) == canonical(report["journal"], limits), "CHECKPOINT_CAMPAIGN_SCOPE")
    read = original_reader(originals.__getitem__, frozenset((request_pin, report_pin)), prefix=PREFIX)

    def material(index):
        return verify_source_index(index, read, budget, prefix=PREFIX)

    reservations, charged, maximum, block_count, observation_count = _journal(journal, material, budget)
    code = "CHECKPOINT_CAMPAIGN_RECEIPTS"
    receipts = _array(report["receipts"], budget, code)
    require(len(receipts) == len(reservations), code)
    for value, (reservation, disposition) in zip(receipts, reservations.items()):
        row = fields(value, ("reservation", "disposition", "outcome_original"), code)
        require(material(row["reservation"]) == reservation and row["disposition"] == disposition, code)
        material(row["outcome_original"])
    require(_q(report["charged_risk"], budget) == charged, "CHECKPOINT_CAMPAIGN_CHARGED_RISK")
    require(_q(report["conditional_family_limit"], budget) == maximum, "CHECKPOINT_CAMPAIGN_RISK_LIMIT")
    issued = report["issued"]
    if issued is not None:
        require(reservations.get(material(issued)) == "completed", "CHECKPOINT_CAMPAIGN_ISSUANCE")
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": request_pin, "report_sha256": report_pin,
        "journal": journal, "receipts": receipts, "issued_reservation": issued,
        "charged_risk": format_q(charged), "conditional_family_limit": format_q(maximum),
        "whole_blocks": block_count, "protected_observations": observation_count,
        "formal_intake": INTAKE, "producer": "GL-W44-RSI01-HANDOFF",
        "required_theorems": [ORIGINALS_THEOREM, BOUND_THEOREM],
        "remaining_premises": [
            "The declared law is the shared probability law and every false-promotion event is measurable.",
            "Each reservation's original validity warrant applies conditional on its actual prior filtration.",
            "Independent originals establish the block identities, physical dependence, W49 exposure and issued comparison.",
        ],
        "kernel_checked": False, "conditional_risk_established": False, "promotion_authorized": False,
    }
