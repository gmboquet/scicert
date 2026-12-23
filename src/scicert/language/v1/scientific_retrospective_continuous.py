"""Conditional continuous-law error for the witnessed retrospective compartment model."""

from dataclasses import dataclass
from fractions import Fraction as Q

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.numerics.compartment_continuous_error import InputAmount, continuous_enclosure
from scicert.numerics.rational import format_q

from .scientific_compartment_continuous import adopted_readout_supports
from .scientific_retrospective_compartment_producer import FREEZE, _record, _slabs, _supply_sums

WARRANT = "scicert-retrospective-compartment-continuous-warrant/1"
COMPARISON = "scicert-retrospective-compartment-continuous-comparison/1"
_CODE = "SCI_RSI_RETROSPECTIVE_CONTINUOUS"


@dataclass(frozen=True)
class ContinuousReview:
    reviewer: str
    procedure: str
    applicability_originals: tuple[str, ...]
    proof: tuple[dict, dict]


def continuous_warrant_statement(freeze, *, procedure, applicability_originals):
    """Fix the numerical counterpart before examining the modern replay result."""
    require(type(freeze) is dict and freeze.get("format") == FREEZE and is_pin(procedure)
            and type(applicability_originals) in (tuple, list) and 1 <= len(applicability_originals) <= 128
            and all(map(is_pin, applicability_originals)) and list(applicability_originals) == sorted(set(applicability_originals))
            and set(applicability_originals) <= set(freeze["originals"]), _CODE + "_APPLICABILITY")
    return {
        "format": WARRANT, "model_freeze": raw_digest(canonical(freeze)), "prepared_freeze": freeze["prepared_freeze"],
        "evaluation": freeze["evaluation"], "target": freeze["target"], "plan": freeze["plan"],
        "historical_cutoff_utc_s": freeze["historical_cutoff_utc_s"], "procedure": procedure,
        "applicability_originals": list(applicability_originals), "forcing_claim": freeze.get("forcing_claim"),
        "premises": {
            "opening_and_rates": "same_opening_and_rate_world_as_sample_held_ledger",
            "transfer_law": "constant_nonnegative_transfer_coefficients_per_slab",
            "supply_law": "locally_integrable_nonnegative_same_amount_per_port_and_slab",
            "supply_timing": "amount_only_with_unrestricted_within_slab_arrival",
            "domain": "solution_exists_within_declared_closure_domain_without_unregistered_transfers_or_jumps",
        },
    }


def _supply_ceiling(index, amounts, sums, budget):
    """Use shared upper bounds without assuming a particular split or timing."""
    budget.tick(1 + len(amounts) + len(sums))
    upper = {name: band[1] for name, band in amounts.items()}
    marginal = budget.fraction(sum(upper.values(), Q(0)))
    candidates = []
    for ordinals, ports, (_, ceiling) in sums:
        if index in ordinals:
            # Other slabs contribute nonnegative amounts to this same sum.
            remaining = sum((value for name, value in upper.items() if name not in ports), Q(0))
            candidates.append(budget.fraction(ceiling + remaining))
    return min(marginal, *candidates) if candidates else marginal


def _comparison(plan, ready, rollout, *, prepared_derivation, warrant, budget):
    """Compare the checked discrete rollout to the reviewed continuous law."""
    body = {"format": COMPARISON, "plan": plan["identity"], "input_subject": rollout["input_subject"],
            "prepared_derivation": prepared_derivation, "warrant": warrant}
    try:
        # The caller has already checked the native Ready value and the discrete rollout.
        fields = _record(ready["values"][0] if ready["kind"] == "enum" else ready)
        slabs, issued = _slabs(plan, fields["slabs"], budget)
        sums = _supply_sums(plan, fields["supply_sums"], budget) if "supply_sums" in fields else ()
        evidence, amounts = [], []
        for index, (slab, stage) in enumerate(zip(slabs, issued, strict=True)):
            upper = _supply_ceiling(index, stage.amounts, sums, budget)
            row = {"slab_index": index, "support_utc_s": [slab.start, slab.end],
                   "prepared_derivation": prepared_derivation, "amount_only_upper_si": format_q(upper)}
            evidence.append(row)
            amounts.append(InputAmount(digest(row), Q(0), upper))
        edge, = (row for row in plan["transfers"] if row["id"] == plan["outlet"])
        report = continuous_enclosure(rollout, amounts, readouts=adopted_readout_supports(plan),
                                      outlet=edge["id"], outlet_stock=edge["source"], warrant=warrant, budget=budget)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        result = {**body, "status": "OPEN_CONTINUOUS_BUDGET", "reason": error.code,
                  "amount_ceilings": [], "comparison": None}
    else:
        result = {**body, "status": report["status"], "amount_ceilings": evidence, "comparison": report}
    return {**result, "identity": digest(result)}
