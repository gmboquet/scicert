"""Evaluate a separately adopted replication criterion on exact held-out observations."""
from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .discrepancy_transfer import prepare_original_discrepancy_transfer
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


REQUEST_FORMAT = "scicert-replicated-validation-request/1"
_PREFIX = "VALIDATION_REPLICATION"
_ROLES = ("calibration", "validation", "replication")


def _interval(rows, budget):
    available = [row for row in rows if row.get("missing_data") != "unassessed"]
    missing = len(rows) - len(available)
    intervals = []
    for row in available:
        allowance = rational(row["total_allowance"], budget.limits.input_integer_bits)
        if "absolute_discrepancy_lower" in row:
            raw = (row["absolute_discrepancy_lower"], row["absolute_discrepancy_upper"])
        else:
            raw = (row["absolute_discrepancy"],) * 2
        intervals.append(tuple(budget.fraction(max(Fraction(), rational(endpoint) - allowance)) for endpoint in raw))
    interval = (max(lo for lo, _ in intervals), max(hi for _, hi in intervals)) if intervals else None
    return interval, missing


def _distance(left, right, budget):
    lo, hi = (budget.fraction(left[0] - right[1]), budget.fraction(left[1] - right[0]))
    return max(Fraction(), lo, -hi), max(abs(lo), abs(hi))


def _wire(interval):
    return None if interval is None else [format_q(part) for part in interval]


def _groups(rows):
    return {name for row in rows for name in row["bias_groups"]}


def _transport(transport, *, source, target, candidate, unit, observed, protected, original, read, budget):
    code = _PREFIX + "_APPLICABILITY"
    if source == target:
        require(transport is None, code)
        return Fraction(), True
    selected = fields(transport, ("request", "report"), code)
    request_raw, report_raw = (original(selected[role]) for role in ("request", "report"))
    report = prepare_original_discrepancy_transfer(
        request_raw, report_raw, adopted_request_sha256=selected["request"]["sha256"],
        originals=read, restricted=protected, budget=budget,
    )["outcome"]
    warrant = decode(request_raw, budget.limits)
    require(warrant["candidate"] == candidate and warrant["anchor"]["regime"] == source
            and warrant["target"]["regime"] == target, code)
    declared_unit = fields(decode(original(warrant["quantity"]["unit"]), budget.limits),
                           ("format", "dimensions"), code)
    require(declared_unit["format"] == "scicert-replication-unit/1"
            and canonical(declared_unit["dimensions"]) == canonical(unit), code)
    evidence = {row["evidence"]["sha256"] for row in warrant["observations"] if row["scope"]["regime"] == source}
    require(observed <= evidence, code)
    return rational(report["upper"]), report["conditional"] == "within-limit"


def verify_replicated_validation(value, *, request, selection, attachments, budget=None):
    """Reopen the adopted observation contract and bound residual sensitivity across two partitions."""
    from .validation_allowances import FORMAT, verify_adopted_validation

    code = _PREFIX + "_REQUEST"
    require(isinstance(attachments, Mapping), code)
    fields(selection, ("format", "allowance_request", "candidate", "validation_regime",
                       "replication_regime", "maximum_excess_gap", "transport"), code)
    budget = budget or Budget(LIMITS)
    request_pin = raw_digest(request)
    read = original_reader(attachments.__getitem__, {request_pin}, prefix=_PREFIX)

    def original(reference):
        return read(verify_source_index(reference, read, budget, prefix=_PREFIX), budget.limits.bytes)

    base_request = original(selection["allowance_request"])
    adopted = decode(base_request, budget.limits)
    require(type(adopted) is dict and adopted.get("format") == FORMAT, code)
    original(selection["candidate"])
    source, target = selection["validation_regime"], selection["replication_regime"]
    require(all(type(regime) is str and regime for regime in (source, target)), code)
    gap_limit = rational(selection["maximum_excess_gap"], budget.limits.input_integer_bits)
    require(gap_limit >= 0, code)

    result = verify_adopted_validation(value, request=base_request, attachments=attachments, budget=budget)
    rows = {role: [] for role in _ROLES}
    for observation in result["observation_records"]:
        rows[observation["partition"]].append(observation)
    require(all(rows.values()), _PREFIX + "_PARTITIONS")
    sources = {role: {row["source_digest"] for row in readings} for role, readings in rows.items()}
    require(sources["replication"].isdisjoint(sources["calibration"] | sources["validation"]),
            _PREFIX + "_PARTITION_LEAKAGE")
    groups = {role: _groups(readings) for role, readings in rows.items()}
    require(groups["replication"].isdisjoint(groups["calibration"]), _PREFIX + "_PARTITION_LEAKAGE")
    require({row["regime"] for row in rows["validation"]} == {source}
            and {row["regime"] for row in rows["replication"]} == {target}
            and value["scope"]["regimes"] == [target], _PREFIX + "_APPLICABILITY")
    observed_regimes = {row["regime"] for row in result["observation_records"] if row.get("missing_data") != "unassessed"}
    require(set(value["scope"]["observed_regimes"]) == observed_regimes, _PREFIX + "_APPLICABILITY")

    protected = sources["replication"]
    nonconfirmation = set(result["allowance_support"])
    nonconfirmation.update(row["basis"] for row in adopted["observations"].values())
    nonconfirmation.add(adopted["threshold_basis"])
    require(protected.isdisjoint(nonconfirmation), _PREFIX + "_PARTITION_LEAKAGE")
    allowance, applicable = _transport(
        selection["transport"], source=source, target=target, candidate=selection["candidate"],
        unit=adopted["threshold_unit"], observed=sources["validation"], protected=protected,
        original=original, read=read, budget=budget,
    )
    if value["scope"]["transport_warrant"] is not None:
        require(selection["transport"] is not None
                and value["scope"]["transport_warrant"] == selection["transport"]["request"]["sha256"],
                _PREFIX + "_APPLICABILITY")

    validation, missing_validation = _interval(rows["validation"], budget)
    replication, missing_replication = _interval(rows["replication"], budget)
    transported = None if validation is None else (
        budget.fraction(max(Fraction(), validation[0] - allowance)),
        budget.fraction(validation[1] + allowance),
    )
    gap = None
    if applicable and transported is not None and replication is not None and not (missing_validation or missing_replication):
        gap = _distance(replication, transported, budget)
    threshold = rational(adopted["threshold"])
    status = "OPEN"
    if (result["status"] == "REJECTED" or (replication is not None and replication[0] > threshold)
            or (gap is not None and gap[0] > gap_limit)):
        status = "REJECTED"
    elif (result["status"] == "LOCAL_DECISION_VERIFIED" and gap is not None
          and transported[1] <= threshold and replication[1] <= threshold and gap[1] <= gap_limit):
        status = "LOCAL_DECISION_VERIFIED"
    return {
        **result, "status": status, "empirical_decision": status,
        "replication_request_sha256": request_pin, "original_candidate_sha256": selection["candidate"]["sha256"],
        "validation_decision": result["empirical_decision"], "replication_excess": _wire(replication),
        "transported_validation_excess": _wire(transported), "absolute_replication_gap": _wire(gap),
        "gap_identification": ("unresolved" if gap is None
                               else "point" if gap[0] == gap[1] else "set-valued"),
        "maximum_excess_gap": selection["maximum_excess_gap"],
        "replication_observation_count": len(rows["replication"]), "missing_replication_count": missing_replication,
        "shared_validation_replication_bias_groups": sorted(groups["validation"] & groups["replication"]),
        "transport_radius": format_q(allowance), "transport_within_adopted_limit": applicable,
        "independent_acquisition_established": False,
    }
