"""Exact model-conditional risks for observable stops and simultaneous finite looks."""
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type, q
from ..numerics.rational import format_q


FORMAT = "scicert-finite-stopping-law/1"
REQUEST = "scicert-finite-stopping-request/1"
PROFILE = "finite-observable-stopping/v1"
MAX_HORIZON = 64


def _fields(value, names, code):
    require(type(value) is dict and set(value) == set(names), code)


def _prefix(values, size=None):
    require(type(values) is list and (size is None or len(values) == size)
            and all(type(value) is str and value for value in values), "STOPPING_OBSERVATIONS")
    return tuple(values)


def _risk_sum(values, budget):
    total = Fraction()
    for value in values:
        total = budget.fraction(total + value)
    return total


def _reports(request, counts, budget):
    reports = {}
    rows = request["reports"]
    require(type(rows) is list and rows, "STOPPING_REPORTS")
    for row in rows:
        budget.tick()
        _fields(row, ("prefix", "interval"), "STOPPING_REPORT_FIELDS")
        prefix = _prefix(row["prefix"])
        require(len(prefix) in counts and prefix not in reports, "STOPPING_REPORT_PREFIX")
        interval = row["interval"]
        if interval is None:
            reports[prefix] = None
            continue
        require(type(interval) is list and len(interval) == 2, "STOPPING_REPORT_INTERVAL")
        lower, upper = (q(value, budget) for value in interval)
        require(lower <= upper, "STOPPING_REPORT_INTERVAL")
        reports[prefix] = (lower, upper)
    return reports


def _law_risk(law, counts, reports, used, budget):
    """Compare prefix decisions and independently count failures at any look."""
    worlds = law["worlds"]
    require(type(worlds) is list and worlds, "STOPPING_WORLDS")
    failures = [{} for _ in counts]
    total_mass = Fraction()
    simultaneous = Fraction()
    for world in worlds:
        _fields(world, ("mass", "target", "observations"), "STOPPING_WORLD_FIELDS")
        mass, target = q(world["mass"], budget), q(world["target"], budget)
        require(0 < mass <= 1, "STOPPING_WORLD_MASS")
        total_mass = budget.fraction(total_mass + mass)
        observations = _prefix(world["observations"], counts[-1])
        failed_at_any_look = False
        for count, level in zip(counts, failures, strict=True):
            budget.tick()
            prefix = observations[:count]
            require(prefix in reports, "STOPPING_MISSING_REPORT")
            used.add(prefix)
            bad = level.setdefault(prefix, Fraction())
            interval = reports[prefix]
            if interval is None or not interval[0] <= target <= interval[1]:
                level[prefix] = budget.fraction(bad + mass)
                failed_at_any_look = True
        if failed_at_any_look:
            simultaneous = budget.fraction(simultaneous + mass)
    require(total_mass == 1, "STOPPING_LAW_NORMALIZATION")

    fixed = [_risk_sum(level.values(), budget) for level in failures]
    continuation = failures[-1]
    for index in range(len(counts) - 2, -1, -1):
        look = counts[index]
        child_risks = {}
        for child, risk in continuation.items():
            parent = child[:look]
            child_risks[parent] = budget.fraction(child_risks.get(parent, Fraction()) + risk)
        # The choice to stop is constant on the prefix group. Its loss is the
        # sum over all compatible worlds before comparing it with continuation.
        continuation = {prefix: max(failure, child_risks[prefix])
                        for prefix, failure in failures[index].items()}
    worst = _risk_sum(continuation.values(), budget)
    return {
        "law": law["id"],
        "fixed_look_failure_probabilities": [
            {"count": count, "probability": format_q(risk)}
            for count, risk in zip(counts, fixed, strict=True)
        ],
        "worst_stopping_failure_probability": format_q(worst),
        "simultaneous_failure_probability": format_q(simultaneous),
    }, worst, simultaneous


def verify_finite_stopping(source, *, requested_claim, budget=None):
    """Recompute the risks over the same declared laws and registered looks."""
    budget = budget or Budget()
    require(type(source) is bytes and type(requested_claim) is bytes, "STOPPING_ORIGINAL_BYTES")
    model = decode(source, budget.limits)
    request = decode(requested_claim, budget.limits)
    _fields(model, ("format", "output_type", "horizon", "laws"), "STOPPING_LAW_FIELDS")
    _fields(request, ("format", "law_sha256", "output_type", "allowed_counts", "reports", "maximum_risk"),
            "STOPPING_REQUEST_FIELDS")
    require(model["format"] == FORMAT and request["format"] == REQUEST, "STOPPING_FORMAT")
    source_digest = raw_digest(source)
    require(request["law_sha256"] == source_digest, "STOPPING_LAW_BINDING")
    require(measure_type(model["output_type"]) == measure_type(request["output_type"]), "STOPPING_OUTPUT_TYPE")
    horizon = model["horizon"]
    require(type(horizon) is int and 1 <= horizon <= MAX_HORIZON, "STOPPING_HORIZON")
    counts = request["allowed_counts"]
    require(type(counts) is list and counts and all(type(n) is int and 1 <= n <= horizon for n in counts)
            and counts == sorted(set(counts)) and counts[-1] == horizon, "STOPPING_LOOKS")
    maximum_risk = q(request["maximum_risk"], budget)
    require(0 <= maximum_risk <= 1, "STOPPING_RISK")
    reports = _reports(request, counts, budget)

    laws = model["laws"]
    require(type(laws) is list and laws, "STOPPING_LAWS")
    law_ids = set()
    used = set()
    results = []
    worst = Fraction()
    simultaneous = Fraction()
    for law in laws:
        _fields(law, ("id", "worlds"), "STOPPING_LAW_FIELDS")
        name = law["id"]
        require(type(name) is str and name and name not in law_ids, "STOPPING_LAW_ID")
        law_ids.add(name)
        result, risk, simultaneous_risk = _law_risk(law, counts, reports, used, budget)
        results.append(result)
        worst = max(worst, risk)
        simultaneous = max(simultaneous, simultaneous_risk)
    require(used == reports.keys(), "STOPPING_UNREACHABLE_REPORT")
    covered = worst <= maximum_risk
    return {
        "status": "VERIFIED" if covered else "REJECTED",
        "law_sha256": source_digest,
        "request_sha256": raw_digest(requested_claim),
        "output_type": model["output_type"],
        "scope": "exact-risk-under-declared-finite-laws-and-observable-prefix-stopping",
        "allowed_counts": counts,
        "laws": results,
        "worst_stopping_failure_probability": format_q(worst),
        "minimum_coverage_probability": format_q(budget.fraction(1 - worst)),
        "simultaneous_failure_probability": format_q(simultaneous),
        "minimum_simultaneous_coverage_probability": format_q(budget.fraction(1 - simultaneous)),
        "simultaneous_within_risk_budget": simultaneous <= maximum_risk,
        "maximum_risk": format_q(maximum_risk),
        "within_risk_budget": covered,
        "unavailable_reports_counted_as_failures": True,
        "actual_study_sampling_established": False,
        "independence_assumed": False,
        "empirical_risk_established": False,
        "kernel_checked": False,
        "qualification_status": "NOT_QUALIFIED",
    }
