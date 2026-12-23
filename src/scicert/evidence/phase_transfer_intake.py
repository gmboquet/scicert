"""Check the selected clock and conservative implicit phase-transfer steps."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import q, unit
from ..numerics.rational import format_q
from .geolean_handoff_common import fields, original_reader


SELECTION = "scicert-implicit-phase-transfer-selection/1"
MODEL = "scicert-implicit-phase-transfer-model/1"
CLOCK = "scicert-implicit-phase-transfer-clock/1"
SCHEDULE = "scicert-implicit-phase-transfer-schedule/1"
REPORT = "scicert-implicit-phase-transfer-report/1"
PROOF_INPUT = "scicert-implicit-phase-transfer-proof-input/1"
_SCOPE = ("model_sha256", "clock_sha256", "schedule_sha256")
_PREFIX = "IMPLICIT_PHASE"
_GEOLEAN = "GeoLean.General.ImplicitPhaseTransfer."


def _amounts(raw, budget):
    fields(raw, ("donor", "recipient"), _PREFIX + "_STATE")
    values = tuple(q(raw[key], budget) for key in ("donor", "recipient"))
    require(min(values) >= 0, _PREFIX + "_NEGATIVE_AMOUNT")
    return values


def _wire_amounts(donor, recipient):
    return {"donor": format_q(donor), "recipient": format_q(recipient)}


def _ordered_switches(schedule, rates, clock_sha256, start, finish, budget):
    require(type(schedule["switches"]) is list, _PREFIX + "_SWITCHES")
    previous_time, current = None, schedule["initial_regime"]
    require(type(current) is str and current in rates, _PREFIX + "_REGIME")
    switches = {}
    events = set()
    for raw in schedule["switches"]:
        fields(raw, ("id", "clock_sha256", "time", "prior_regime", "next_regime"), _PREFIX + "_SWITCH")
        key, following = raw["id"], raw["next_regime"]
        when = q(raw["time"], budget)
        require(raw["clock_sha256"] == clock_sha256, _PREFIX + "_SWITCH_CLOCK")
        require(type(key) is str and bool(key.strip()) and key not in events
                and start <= when <= finish and (previous_time is None or previous_time < when),
                _PREFIX + "_SWITCH_ORDER")
        require(raw["prior_regime"] == current and type(following) is str
                and following in rates and following != current, _PREFIX + "_SWITCH_REGIME")
        switches[when] = raw
        events.add(key)
        previous_time, current = when, following
    return switches


def prepare_implicit_phase_transfer(selection_raw, report_raw, original, *, adopted_digest, budget=None):
    """Bind every conservative candidate update to the selected rate and events."""
    budget = budget or Budget()
    limits = budget.limits
    require(callable(original) and type(selection_raw) is bytes and type(report_raw) is bytes,
            _PREFIX + "_ORIGINAL")
    require(len(selection_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, _PREFIX + "_SELECTION")
    selected = fields(decode(selection_raw, limits), ("format", *_SCOPE, "initial", "maximum_terminal_error"),
                      _PREFIX + "_SELECTION")
    require(selected["format"] == SELECTION, _PREFIX + "_SELECTION")
    report = fields(decode(report_raw, limits), ("format", "selection_sha256", "steps"), _PREFIX + "_REPORT")
    require(report["format"] == REPORT and report["selection_sha256"] == adopted_digest,
            _PREFIX + "_REPORT_SELECTION")

    read = original_reader(original, (), prefix=_PREFIX)
    originals = {key: selected[key] for key in _SCOPE}
    clock = fields(decode(read(selected["clock_sha256"], limits.bytes), limits),
                   ("format", "origin", "start", "finish"), _PREFIX + "_CLOCK")
    start, finish = q(clock["start"], budget), q(clock["finish"], budget)
    require(clock["format"] == CLOCK and type(clock["origin"]) is str and clock["origin"].strip()
            and start < finish, _PREFIX + "_CLOCK")
    model = fields(decode(read(selected["model_sha256"], limits.bytes), limits), (
        "format", "clock_sha256", "phase_names", "amount_unit", "rates_per_clock_unit",
    ), _PREFIX + "_MODEL")
    require(model["format"] == MODEL and model["clock_sha256"] == selected["clock_sha256"],
            _PREFIX + "_MODEL")
    names = fields(model["phase_names"], ("donor", "recipient"), _PREFIX + "_PHASE_NAMES")
    require(all(type(name) is str and bool(name.strip()) for name in names.values())
            and names["donor"] != names["recipient"], _PREFIX + "_PHASE_NAMES")
    amount_type, _, _ = unit(model["amount_unit"], budget)
    require(amount_type[0] == "difference", _PREFIX + "_AMOUNT_UNIT")
    raw_rates = model["rates_per_clock_unit"]
    require(type(raw_rates) is dict and raw_rates, _PREFIX + "_RATES")
    rates = {name: q(raw, budget) for name, raw in raw_rates.items()}
    require(all(name.strip() and rate >= 0 for name, rate in rates.items()), _PREFIX + "_RATES")

    schedule = fields(decode(read(selected["schedule_sha256"], limits.bytes), limits), (
        "format", "model_sha256", "clock_sha256", "initial_regime", "switches", "steps",
    ), _PREFIX + "_SCHEDULE")
    require(schedule["format"] == SCHEDULE
            and all(schedule[key] == selected[key] for key in ("model_sha256", "clock_sha256")),
            _PREFIX + "_SCHEDULE_BINDING")
    switches = _ordered_switches(schedule, rates, selected["clock_sha256"], start, finish, budget)
    upcoming = iter(switches)
    next_switch = next(upcoming, None)
    planned, observed = schedule["steps"], report["steps"]
    require(type(planned) is list and type(observed) is list and len(planned) == len(observed) > 0,
            _PREFIX + "_STEP_ROSTER")

    before = _amounts(selected["initial"], budget)
    total = budget.fraction(sum(before))
    maximum = q(selected["maximum_terminal_error"], budget)
    require(maximum >= 0, _PREFIX + "_TERMINAL_TOLERANCE")
    exact_donor, radius = before[0], Fraction(0)
    current, regime = start, schedule["initial_regime"]
    checked = []
    step_ids = set()
    for step, row in zip(planned, observed, strict=True):
        fields(step, ("id", "start", "finish", "regime", "residual_tolerance"), _PREFIX + "_STEP")
        fields(row, ("id", "before", "after", "signed_residual"), _PREFIX + "_STEP_REPORT")
        identifier = step["id"]
        ending = q(step["finish"], budget)
        require(type(identifier) is str and bool(identifier.strip()) and identifier not in step_ids
                and row["id"] == identifier and q(step["start"], budget) == current < ending <= finish,
                _PREFIX + "_STEP_CLOCK")
        step_ids.add(identifier)
        if next_switch == current:
            regime = switches[current]["next_regime"]
            next_switch = next(upcoming, None)
        require(next_switch is None or ending <= next_switch, _PREFIX + "_INTERIOR_SWITCH", identifier)
        require(step["regime"] == regime, _PREFIX + "_STEP_REGIME", identifier)

        require(_amounts(row["before"], budget) == before, _PREFIX + "_STEP_STATE_LINK", identifier)
        after = _amounts(row["after"], budget)
        require(budget.fraction(sum(after)) == total, _PREFIX + "_CONSERVATION", identifier)
        tolerance = q(step["residual_tolerance"], budget)
        denominator = budget.fraction(1 + (ending - current) * rates[regime])
        signed = budget.fraction(denominator * after[0] - before[0])
        require(q(row["signed_residual"], budget) == signed and abs(signed) <= tolerance,
                _PREFIX + "_RESIDUAL", identifier)
        radius = budget.fraction((tolerance + radius) / denominator)
        exact_donor = budget.fraction(exact_donor / denominator)
        exact_recipient = budget.fraction(total - exact_donor)
        checked.append({
            "id": identifier, "regime": regime, "start": step["start"], "finish": step["finish"],
            "before": _wire_amounts(*before), "after": _wire_amounts(*after),
            "rate_per_clock_unit": format_q(rates[regime]), "denominator": format_q(denominator),
            "signed_residual": format_q(signed), "residual_tolerance": format_q(tolerance),
            "exact_discrete_state": _wire_amounts(exact_donor, exact_recipient),
            "phase_error_radius": format_q(radius),
        })
        before, current = after, ending
    require(current == finish and next_switch in (None, finish), _PREFIX + "_CLOCK_COVERAGE")
    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "report_sha256": raw_digest(report_raw),
        "originals": originals,
        "phase_names": names,
        "amount_unit": model["amount_unit"],
        "total_amount": format_q(total),
        "checked_steps": checked,
        "events": schedule["switches"],
        "terminal_radius": format_q(radius),
        "within_terminal_radius": radius <= maximum,
        "formal_intake": "GEOLEAN-IN-W41-PIL01",
        "required_theorems": [_GEOLEAN + name for name in (
            "CheckedScheduledStep.no_interior_switch", "CheckedCandidate.propagated_phase_error",
            "Step.unique_update", "Step.exact_nonnegative",
        )],
        "formal_intake_complete": False,
        "physical_error_established": False,
    }
