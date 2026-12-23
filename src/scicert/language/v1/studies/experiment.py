"""Source-driven balance studies. Observation values never participate in refinement."""
import csv
from fractions import Fraction as Q
from io import StringIO
import re

from scicert.core.codec import raw_digest
from .. import physical_models as pm
from ..ast import LanguageError
from ..physical_source import _literal, _record, _text
from ..types import unit_info
from .balance import first_passage, integrate, invariants, prepare, require, wire

PROFILE = "affine-balance/v1"


def fields(node, keys):
    if node.kind == "scientific":
        require(all(m.kind == "property" for m in node["members"]), "Expected named fields", node)
    else:
        require(node.kind == "record_value", "Expected a record", node)
    items = list(node["members"])
    result = {m["name"]: m["value"] for m in items}
    require(len(result) == len(items) and result.keys() == set(keys.split()), "Expected fields " + keys, node)
    return result


def ref(node, *names):
    for key in reversed(names[1:]):
        require(node.kind == "field" and node["name"] == key, "Expected " + ".".join(names), node)
        node = node["value"]
    require(node.kind == "name" and node["name"] == names[0], "Expected " + ".".join(names), node)


def roster(node, names):
    require(node.kind == "array" and len(node["items"]) == len(names), "Wrong study roster", node)
    for entry, name in zip(node["items"], names):
        ref(entry, name)


def count(node, low, high):
    require(node.kind == "number" and re.fullmatch(r"[0-9]{1,4}", node["text"]),
            "Expected a bounded integer", node)
    value = int(node["text"])
    require(low <= value <= high, f"Expected a value from {low} through {high}", node)
    return value


def threshold(node, dimension):
    value = _literal(node)
    require(value.dimension == dimension and value.reference_value >= 0, "Invalid tolerance or units", node)
    return value.reference_value


def compile_plan(module):
    """Resolve each edge and reject unconsumed declarations, fields or references."""
    groups = {}
    names = set()
    for node in module.declarations:
        require(node.kind == "scientific" and node["name"] not in names,
                "Use distinct scientific blocks in a balance study", node)
        names.add(node["name"])
        groups.setdefault(node["category"], []).append(node)
    require({k: len(v) for k, v in groups.items()} ==
            dict(model=1, experiment=1, dataset=1, observation=1, validation=1, claim=2, study=1),
            "Need a model, experiment, dataset, observation, validation, numerical and empirical claims and a study")
    def block(key):
        return groups[key][0]

    model_name, run_name, data_name, obs_name, validation_name = [
        block(k)["name"] for k in ("model", "experiment", "dataset", "observation", "validation")]
    exp = fields(block("experiment"), "model solver initial interval inputs resources target")
    ref(exp["model"], model_name)
    ref(exp["initial"], model_name, "initial")
    ref(exp["interval"], model_name, "domain")
    forcing = _record(exp["inputs"])
    model, states, initial, rates, laws = prepare(module.source, block("model"), forcing)
    dimension = model.states[0].dimension
    require(exp["target"].kind == "field" and exp["target"]["name"] in states,
            "Select one state of this model", exp["target"])
    state = exp["target"]["name"]
    ref(exp["target"], model_name, state)
    require(any(row.get(state) for _, row in laws.values()), "Include the observed state in a balance")
    solver = _text(exp["solver"])
    require(solver in {"euler", "midpoint"}, "Choose euler or midpoint", exp["solver"])
    resources = fields(exp["resources"], "steps refinements")
    steps = count(resources["steps"], 1, 256)
    refinements = count(resources["refinements"], 0, 8)
    require(steps * (2 ** refinements) <= 256, "At most 256 steps on the finest mesh")

    dataset = fields(block("dataset"), "source schema role")
    val = fields(block("validation"), "prediction observation reference protocol")
    event = "first_at_or_above" in _record(val["protocol"])
    schema = fields(dataset["schema"], "time" if event else "time value")
    key = _text(dataset["source"])
    require(re.fullmatch("[a-zA-Z][a-zA-Z0-9_]{0,63}", key), "Use a data identifier, not a file path")
    time_dim, time_scale = unit_info(_text(schema["time"]))
    data_dim, data_scale = (dimension, Q(1)) if event else unit_info(_text(schema["value"]))
    require(time_dim == pm.TIME and dimension == data_dim, "Instrument units do not match the model")
    obs = fields(block("observation"), "source operator errors role")
    ref(obs["source"], data_name)
    ref(obs["operator"], model_name, state)
    require(_text(obs["errors"]) == "absolute" and
            _text(obs["role"]) == _text(dataset["role"]) == "confirmation",
            "Use independent confirmation rows with absolute uncertainties")
    ref(val["prediction"], run_name)
    ref(val["observation"], obs_name)
    ref(val["reference"], data_name)
    start = model.domains[0].lower.reference_value
    stop = model.domains[0].upper.reference_value
    schedule, passage = [], None
    if event:
        protocol = fields(val["protocol"], "first_at_or_above max_width tolerance")
        level = _literal(protocol["first_at_or_above"])
        require(level.dimension == dimension and level.reference_value > initial[state],
                "First passage requires a threshold above the initial value in the state units")
        width = threshold(protocol["max_width"], pm.TIME)
        require(width > 0, "Supply a positive maximum time bracket width")
        tolerance = threshold(protocol["tolerance"], pm.TIME)
        passage = {"level_si": wire(level.reference_value), "max_width_s": wire(width)}
    else:
        protocol = fields(val["protocol"], "times tolerance")
        tolerance = threshold(protocol["tolerance"], dimension)
        times = protocol["times"]
        require(times.kind == "array" and 1 <= len(times["items"]) <= steps,
                "Declare the observation schedule on the initial mesh", times)
        mesh = {start + (stop - start) * i / steps for i in range(1, steps + 1)}
        for entry in times["items"]:
            instant = _literal(entry)
            t = instant.reference_value
            require(instant.dimension == pm.TIME and t in mesh and (not schedule or schedule[-1] < t),
                    "Use increasing, distinct times on the initial grid after the start", entry)
            schedule.append(t)
    claims = {}
    for claim in groups["claim"]:
        props = _record_for_claim(claim)
        kind = _text(props["kind"])
        require(kind not in claims, "Duplicate claim kind", claim)
        claims[kind] = claim["name"]
        if kind == "numerical":
            ref(props["subject"], run_name)
            ref(props["target"], model_name, state)
            ref(props["evidence"], run_name, "error_certificate")
            budget = threshold(props["bound"], dimension)
        else:
            ref(props["subject"], validation_name)
            ref(props["protocol"], validation_name, "protocol")
    study = fields(block("study"), "assurance execute claims use report")
    require(_text(study["assurance"]) == PROFILE, "Choose the affine balance assurance profile")
    roster(study["execute"], [run_name, validation_name])
    roster(study["claims"], [claims["numerical"], claims["empirical"]])
    use, label = _text(study["use"]), _text(study["report"])
    require(use.strip() and label.strip(), "State the intended use and report name")
    plan = dict(profile=PROFILE, observation_times_s=list(map(wire, schedule)), study=block("study")["name"], report=label, use=use,
                model=model_name, state=state, time_s=[wire(start), wire(stop)], solver=solver,
                initial_si={k: wire(v) for k, v in initial.items()},
                forcing_si={k: wire(_literal(v).reference_value) for k, v in forcing.items()},
                dimension=list(dimension), steps=steps, refinements=refinements, claims=claims,
                error_budget_si=wire(budget), tolerance_si=wire(tolerance), data=key,
                first_passage=passage, value_unit=None if event else _text(schema["value"]), time_unit=_text(schema["time"]))
    return plan, (states, initial, rates, laws, start, stop, budget, tolerance, time_scale, data_scale)


def _record_for_claim(claim):
    require(all(m.kind == "property" for m in claim["members"]), "Expected claim properties", claim)
    props = {m["name"]: m["value"] for m in claim["members"]}
    require("kind" in props and _text(props["kind"]) in {"numerical", "empirical"},
            "Specify an empirical or numerical claim", claim)
    return fields(claim, "kind subject target bound evidence" if _text(props["kind"]) == "numerical"
                  else "kind subject protocol")


def predict(module):
    plan, values = compile_plan(module)
    names, initial, rates, laws, start, stop, budget, *_ = values
    checks = invariants(names, initial, rates, laws)
    result = dict(plan=plan, balances=checks, trials=[], prediction=[], status="BALANCE_FAILED")
    if not all(row["preserved"] for row in checks.values()):
        return result, values
    for level in range(plan["refinements"] + 1):
        n = plan["steps"] * 2 ** level
        trace, review = integrate(names, initial, rates, stop - start, n, 1 if plan["solver"] == "euler" else 2)
        result["trials"].append(review)
        resolved = trace[-1][1] <= budget
        event = plan["first_passage"]
        if event:
            hit = first_passage(trace, plan["state"], initial, rates, start, stop, Q(event["level_si"]))
            review["first_passage"] = hit
            result["first_passage"] = hit
            resolved = (resolved and hit["status"] == "BRACKETED"
                        and Q(hit["width_s"]) <= Q(event["max_width_s"]))
            if hit["status"] == "EXCLUDED" and trace[-1][1] <= budget:
                break
        if resolved:
            break
    result["status"] = "VERIFIED" if resolved else "ERROR_BUDGET_UNRESOLVED"
    if (plan["first_passage"] and result["first_passage"]["status"] == "EXCLUDED"
            and trace[-1][1] <= budget):
        result["status"] = "NO_PASSAGE"
    result["prediction"] = [
        {"time_s": wire(start + (stop-start)*i/n), "value_si": wire(row[plan["state"]]),
         "error_upper_si": wire(e)} for i, (row, e) in enumerate(trace, 1)
    ]
    return result, values


def _decimal(text):
    require(re.fullmatch(r"-?[0-9]{1,18}(?:\.[0-9]{1,18})?", text), "Use a finite decimal in the CSV")
    return Q(text)


def _decision(low, high, tolerance):
    return "REFUTED" if low > tolerance else "SUPPORTED" if high <= tolerance else "INCONCLUSIVE"


def compare(forecast, values, data):
    """Bound absolute mismatch under the supplied instrument and numerical error sets."""
    plan = forecast["plan"]
    require(data.keys() == {plan["data"]}, "Expected only --data " + plan["data"] + "=PATH")
    raw = data[plan["data"]]
    require(type(raw) is bytes and 0 < len(raw) <= 65536, "CSV exceeds the permitted size")
    _, _, _, _, start, stop, _, tolerance, time_scale, data_scale = values
    try:
        rows = list(csv.reader(StringIO(raw.decode("ascii")), strict=True))
    except (UnicodeError, csv.Error) as error:
        raise LanguageError("STUDY_CONTRACT", "Expected well-formed ASCII CSV") from error
    if plan["first_passage"]:
        require(len(rows) == 2 and rows[0] == ["time", "uncertainty"] and len(rows[1]) == 2,
                "Supply one observed first passage under time,uncertainty")
        instant, radius = (time_scale * _decimal(x) for x in rows[1])
        require(radius >= 0 and start <= instant - radius <= instant + radius <= stop,
                "The observation interval must be within the model domain")
        if forecast["status"] == "NO_PASSAGE":
            row = dict(time_s=wire(instant), uncertainty_s=wire(radius), decision="REFUTED",
                       discrepancy_si=None, reason="No model passage in the observation window")
            return {"decision": "REFUTED", "rows": [row], "data_sha256": raw_digest(raw)}
        left, right = map(Q, forecast["first_passage"]["interval_s"])
        low = max(Q(0), left - instant - radius, instant - radius - right)
        high = max(abs(left - instant), abs(right - instant)) + radius
        verdict = _decision(low, high, tolerance)
        row = dict(time_s=wire(instant), uncertainty_s=wire(radius), decision=verdict,
                   discrepancy_si=[wire(low), wire(high)])
        return {"decision": verdict, "rows": [row], "data_sha256": raw_digest(raw)}
    require(2 <= len(rows) <= 257 and rows[0] == ["time", "value", "uncertainty"],
            "Use 1 to 256 rows under time,value,uncertainty")
    by_time = {Q(row["time_s"]): row for row in forecast["prediction"]}
    compared = []
    previous = start
    for row in rows[1:]:
        require(len(row) == 3, "Expected exactly three columns")
        time, measured, radius = map(_decimal, row)
        time, measured, radius = time * time_scale, measured * data_scale, radius * data_scale
        require(time > previous and time in by_time and radius >= 0,
                "Use increasing prediction grid times and nonnegative uncertainty")
        previous = time
        prediction = by_time[time]
        distance = abs(Q(prediction["value_si"]) - measured)
        spread = Q(prediction["error_upper_si"]) + radius
        low, high = max(Q(0), distance - spread), distance + spread
        verdict = _decision(low, high, tolerance)
        compared.append(dict(time_s=wire(time), observed_si=wire(measured), uncertainty_si=wire(radius),
                             discrepancy_si=[wire(low), wire(high)], decision=verdict))
    require([r["time_s"] for r in compared] == plan["observation_times_s"],
            "Supply every declared observation time exactly once and no others")
    outcomes = {row["decision"] for row in compared}
    overall = next(key for key in ("REFUTED", "INCONCLUSIVE", "SUPPORTED") if key in outcomes)
    return {"decision": overall, "rows": compared, "data_sha256": raw_digest(raw)}
