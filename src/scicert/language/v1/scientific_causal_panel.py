"""Conditional finite-panel contrasts on an adopted, issue-time scientific original."""
from collections import defaultdict
from fractions import Fraction

from scicert.core.budget import Budget
from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require

from .compiler import canonical, decode_json, digest, validate_compilation
from .exact_wire import format_rational, parse_rational
from .scientific_access import scientific_asset_reader
from .scientific_archive import _CUSTODY, _CUSTODY_OPEN


def _wire(values):
    return None if values is None else list(map(format_rational, values))


def _subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def _threshold(band, tolerance):
    if band is None:
        return "MISSING"
    if band[0] > tolerance or band[1] < -tolerance:
        return "CONFLICT"
    if band[0] < -tolerance or band[1] > tolerance:
        return "UNRESOLVED"
    return "WITHIN_DECLARED_LIMIT"


def _panel(contract, raw, work):
    """The adopted original must contain a complete row for every enrolled unit."""
    require(type(raw) is bytes and raw_digest(raw) == contract["original"], "CAUSAL_ORIGINAL")
    data = decode_json(raw)
    columns = [contract[k] for k in ("treatment", "outcome", "negative", "early", "late")] + contract["adjust"]
    require(type(data) is dict and data.keys() == {"format", "support", "unit", "columns", "rows"}
            and data["format"] == "scicert-binary-panel/1" and data["columns"] == columns
            and data["support"] == contract["support"] and data["unit"] == contract["unit"]["expression"]
            and type(data["rows"]) is list and len(data["rows"]) == len(contract["enrolled"])
            and raw == canonical(data), "CAUSAL_LAYOUT")
    scale = parse_rational(contract["unit"]["scale"])
    limits = tuple(map(parse_rational, contract["bounds_si"]))

    def band(value):
        if value is None:
            return None
        require(type(value) is list and len(value) == 2, "CAUSAL_BAND")
        values = tuple(work.fraction(parse_rational(x) * scale) for x in value)
        require(values[0] <= values[1], "CAUSAL_BAND")
        return values

    groups = defaultdict(lambda: [[], []])
    for expected, row in zip(contract["enrolled"], data["rows"], strict=True):
        work.tick()
        require(type(row) is list and len(row) == 1 + len(columns) and row[0] == expected
                and row[1] in (contract["control"], contract["active"]), "CAUSAL_ROSTER")
        result, negative, early, late = map(band, row[2:6])
        require(result is None or limits[0] <= result[0] <= result[1] <= limits[1], "CAUSAL_RANGE")
        trend = None if early is None or late is None else _subtract(late, early)
        controls = tuple(row[6:])
        require(all(type(key) is str and key.strip() and len(key) <= 128 for key in controls), "CAUSAL_CONTROLS")
        groups[controls][int(row[1] == contract["active"])].append((result, negative, trend))
    return groups, limits


def _summaries(contract, raw, *, budget=None):
    """Empirical standardization. Neither a sampling interval nor a test of identification."""
    work = budget or Budget()
    groups, limits = _panel(contract, raw, work)
    count = len(contract["enrolled"])
    radii = {key: parse_rational(value) for key, value in contract["radii_si"].items()}

    def mean(group, column):
        if not group or any(row[column] is None for row in group):
            return None
        def end(side):
            total = Fraction(0)
            for row in group:
                total = work.fraction(total + row[column][side])
            return work.fraction(total / len(group))
        return end(0), end(1)

    def contrast(left, right):
        return None if left is None or right is None else _subtract(left, right)

    def accumulate(total, weight, bounds):
        return tuple(work.fraction(x + weight * y) for x, y in zip(total, bounds, strict=True))

    zero = (Fraction(0), Fraction(0))
    descriptive, factual = zero, zero
    eligible, overlap = 0, 0
    blockers = set(contract["source_blockers"])
    strata = []
    for keys, (control, active) in sorted(groups.items()):
        n = len(control) + len(active)
        paired = bool(control and active)
        if not paired:
            blockers.add("ABSENT_OVERLAP")
        else:
            overlap += n
        # No hidden extrapolation. Bound the unobserved counterfactual
        # in the full support, even for a unit with an observed outcome.
        for row in control:
            factual = accumulate(factual, 1, _subtract(limits, row[0] or limits))
        for row in active:
            factual = accumulate(factual, 1, _subtract(row[0] or limits, limits))
        baseline, treated = mean(control, 0), mean(active, 0)
        difference = contrast(treated, baseline)
        diagnostics = {}
        if difference is not None:
            descriptive = accumulate(descriptive, n, difference)
            eligible += n
        if any(row[0] is None for row in control + active):
            blockers.add("MISSING_OUTCOME")
        for index, name in enumerate(("negative", "trend"), start=1):
            signal = contrast(mean(active, index), mean(control, index))
            status = _threshold(signal, radii[name + "_limit"])
            diagnostics[name] = {"contrast_si": _wire(signal), "status": status}
            if status != "WITHIN_DECLARED_LIMIT":
                blockers.add(name.upper() + "_" + status)
        strata.append({"levels": list(keys), "control_count": len(control), "active_count": len(active),
                       "control_mean_si": _wire(baseline), "active_mean_si": _wire(treated),
                       "conditional_difference_si": _wire(difference), "diagnostics": diagnostics})

    by_arm = [[unit for group in groups.values() for unit in group[index]] for index in (0, 1)]
    unadjusted = contrast(mean(by_arm[1], 0), mean(by_arm[0], 0))
    estimate = tuple(work.fraction(x / eligible) for x in descriptive) if eligible else None
    factual = tuple(work.fraction(x / count) for x in factual)
    sensitivity = None
    if estimate is not None and eligible == count:
        # Additive bias can have either sign. Do not impute missing strata.
        sensitivity = estimate[0] - radii["bias"], estimate[1] + radii["bias"]
    intervention = contract["operation"] == "intervene"
    assumptions = contract["assumptions"]
    if not intervention:
        blockers.add("CONDITIONING_ONLY")
    factual_ok = intervention and assumptions["consistency"] == assumptions["no_interference"] == "assumed"
    source = estimate if intervention and not blockers and eligible == count else None
    target = source if not contract["transport_blockers"] else None
    return {"status": "CONDITIONAL_ESTIMATE" if target is not None else
            ("DESCRIPTIVE_ONLY" if not intervention and eligible == count else "OPEN_IDENTIFICATION"),
            "n_enrolled": count, "n_overlap": overlap, "n_complete_paired": eligible, "strata": strata,
            "unadjusted_difference_si": _wire(unadjusted),
            "conditional_on_supported_units_si": _wire(estimate),
            "all_enrolled_bias_sensitivity_si": _wire(sensitivity),
            "sensitivity_sign": ("UNAVAILABLE" if sensitivity is None else "POSITIVE" if sensitivity[0] > 0
                                 else "NEGATIVE" if sensitivity[1] < 0 else "UNRESOLVED"),
            "enrolled_potential_outcome_bounds_si": _wire(factual) if factual_ok else None,
            "source_intervention_under_assumptions_si": _wire(source),
            "target_intervention_under_assumptions_si": _wire(target),
            "identification_limits": sorted(blockers), "transport_limits": contract["transport_blockers"],
            "sampling_uncertainty": "UNASSESSED", "causal_effect_established": False}


def selected_inference(nodes, experiment):
    selected = [nodes[r["producer"]] for r in nodes[experiment]["reference_sites"]
                if r["field"] == "inference" and "causal" in nodes[r["producer"]]]
    return selected[0] if selected else None


def execute_causal(source, artifact, *, custody=None, dependencies=()):
    """No raw data channel. An ordinary host uses the existing authenticated predict reader."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    experiment, = (r["producer"] for r in nodes[graph["study"]]["reference_sites"] if r["field"] == "prediction")
    inference = selected_inference(nodes, experiment)
    require(inference is not None, "CAUSAL_NOT_DECLARED")
    plan = inference["causal"]
    record = {"format": "scicert-stratified-report/1", "compilation": compiled["identity"],
              "experiment": experiment, "inference": inference["identity"], "plan": plan,
              "causal_effect_established": False}

    def receipt(details):
        report = {**record, **details}
        return {**report, "receipt_sha256": digest(report)}

    if custody is None:
        return receipt({"status": "OPEN_CUSTODY"})
    require(type(custody) is dict and custody.keys() == _CUSTODY, "CAUSAL_CUSTODY")
    try:
        read = scientific_asset_reader(source, compiled, dependencies=dependencies,
                                       phase="predict", root=experiment, **custody)
        raw, evidence = read(plan["dataset"])
    except VerificationError as exc:
        if exc.code not in _CUSTODY_OPEN:
            raise
        return receipt({"status": "OPEN_INPUT_AVAILABILITY", "reason": exc.code})
    result = _summaries(plan, raw)
    return receipt({**result, "input": {key: evidence[key] for key in (
        "selection", "original", "node", "access_head", "phase", "forecast_readiness")}})
