"""Freeze one comparison across nested numerical settings on a typed mean."""

from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_schedule import ExactInterval, quantity_bounds
from .scientific_support import budget, elements, fields, label, need
from .scientific_temporal_scalar import Unavailable, _bounded, scalar_plan

FORMAT = "scicert-frozen-refinement/1"
AXES = ("space", "time", "iteration", "precision")
_TERMS = ("opening", "temporal", "algebraic", "arithmetic", "within_step_projection")


def _bound(body):
    return {**body, "identity": digest(body)}


def _levels(node, axis):
    controls = []
    for item in elements(node):
        raw = fields(item, set(AXES))
        level = {key: budget(raw[key], positive=True, maximum=32 if key == "iteration" else 128) for key in AXES}
        controls.append(level)
    need(3 <= len(controls) <= 6, "REFINEMENT_LEVELS", "declare three to six committed refinement levels", node)
    changed = set()
    for previous, next_ in zip(controls, controls[1:]):
        need(all(previous[key] <= next_[key] for key in AXES) and previous != next_,
             "REFINEMENT_ORDER", "each successive level must strictly refine at least one coordinate", node)
        need(next_["time"] % previous["time"] == 0 and next_["space"] % previous["space"] == 0,
             "REFINEMENT_NESTING", "space and time subdivisions must retain all preceding edges", node)
        changed |= {key for key in AXES if previous[key] != next_[key]}
    need((axis == "joint" and len(changed) >= 2) or changed == {axis}, "REFINEMENT_AXIS",
         "an independent series changes only its selected coordinate; a joint series changes at least two", node)
    return controls


def _output(node, rows, observables):
    spec = fields(node, {"observation", "threshold"})
    path = _expression_path(spec["observation"])
    need(path and len(path) == 1 and path[0] in observables, "REFINEMENT_OBSERVABLE",
         "select an observation on the same experiment", spec["observation"])
    selected = rows[path[0]]
    observation = selected["observation"]
    measured = observation.get("measurement")
    sampling = (measured or {}).get("sampling", {})
    need(measured is not None and sampling.get("kind") == "mean", "REFINEMENT_OBSERVABLE",
         "refinement uses a typed mean with its original observation support", node)
    clock = measured["support"]["time"]
    need(clock["kind"] == "point", "REFINEMENT_OBSERVABLE",
         "select one exact clock label for each output mean", node)
    mark = read(clock["seconds"][0])
    pieces = []
    for piece in sampling["pieces"]:
        start, stop = (mark + read(edge) for edge in piece["relative_s"])
        pieces.append({"seconds": [wire(start), wire(stop)], "mass": piece["mass"]})
    threshold = quantity_bounds(spec["threshold"], measured["unit"]["dimension"], "REFINEMENT_THRESHOLD")
    return _bound({"observation": selected["identity"], "source_contract": observation["source_contract"],
                   "operator": measured["method"], "support": measured["support"], "unit": measured["unit"], "pieces": pieces,
                   "threshold_si": list(map(wire, threshold)), "decision": "at_or_above"})


def _numerical_rows(plan, implicit):
    """Reconstruct the signed numerical trace and separate radius contributions."""
    prior_time, prior_solve = Q(0), Q(0)
    rows = []
    for index in plan["accepted"]:
        step = plan["attempts"][index]
        a, b = map(read, (step["from_s"], step["to_s"]))
        amp, local = map(read, (step["amplification"], step["local_defect_si"]))
        start, end = map(read, (step["start_value_si"], step["candidate_si"]))
        algebraic = read(step["iterations"][-1]["algebraic_error_si"]) if implicit else Q(0)
        next_time = _bounded(amp * (prior_time + local) if implicit else amp * prior_time + local)
        next_solve = _bounded(amp * prior_solve + algebraic)
        if (prior_time + prior_solve != read(step["start_error_si"])
                or next_time + next_solve != read(step["end_error_si"])):
            raise Unavailable("OPEN_REFINEMENT_RADIUS_CORRESPONDENCE")
        rows.append((a, b, start, end, prior_time, next_time, prior_solve, next_solve, step["identity"]))
        prior_time, prior_solve = next_time, next_solve
    return rows


def _decision(lower, upper, output):
    threshold_low, threshold_high = map(read, output["threshold_si"])
    margin = _bounded(lower - threshold_high), _bounded(upper - threshold_low)
    direction = ("AT_OR_ABOVE" if margin[0] >= 0 else "BELOW" if margin[1] < 0 else "OPEN_DECISION")
    return {"margin_si": list(map(wire, margin)), "decision": direction}


def _outward_publication(lower, upper, quantum):
    """Round both edges to the declared observable's dyadic lattice, including signed values."""
    return _bounded((lower // quantum) * quantum), _bounded(-(-upper // quantum) * quantum)


def _publish(output, result, bits):
    """Keep the rational trajectory and separately quantify publication padding."""
    if "centre_si" not in result:
        return result
    unrounded = result["enclosure_si"]
    rules = {"format": "dyadic-observable-publication/1", "fractional_bits": bits,
             "unit": output["unit"], "integrator_arithmetic": "exact_rational"}
    try:
        quantum = _bounded(read(output["unit"]["scale"]) / (1 << bits))
        low, high = map(read, unrounded)
        nominal = read(result["centre_si"])
        lower, upper = _outward_publication(low, high, quantum)
        padding = _bounded(lower - low), _bounded(upper - high)
        return {**result, "numerical_enclosure_si": unrounded, "enclosure_si": list(map(wire, (lower, upper))),
                "publication": {**rules, "status": "OUTWARD_ROUNDED", "quantum_si": wire(quantum),
                                "reported_mean_si": list(map(wire, _outward_publication(nominal, nominal, quantum))),
                                "enclosure_padding_si": list(map(wire, padding)),
                                "absolute_padding_bound_si": wire(max(abs(q) for q in padding))},
                **_decision(lower, upper, output)}
    except Unavailable as failure:
        return {**result, "status": "OPEN_PUBLICATION_PRECISION", "reason": str(failure),
                "numerical_enclosure_si": unrounded, "enclosure_si": None, "margin_si": None, "decision": "OPEN_DECISION",
                "publication": {**rules, "status": "OPEN"}}


def _mean(plan, rows, output):
    """Project the same normalized kernel over every piece of the admitted trace."""
    base = {"target": output["identity"], "physical_discrepancy": "OPEN_INDEPENDENT_OBSERVATION"}
    if not plan["accepted"]:
        return {**base, "status": "OPEN_NUMERICAL_MEAN", "reason": plan["status"]}
    try:
        centre = Q(0)
        terms = dict.fromkeys(_TERMS, Q(0))
        provenance = []
        curvature = read(plan["curvature_bound_si"])
        index = 0
        for piece in output["pieces"]:
            start, end = map(read, piece["seconds"])
            density = read(piece["mass"]) / (end - start)
            cursor = start
            while index < len(rows) and rows[index][1] <= start:
                index += 1
            while index < len(rows) and rows[index][0] < end:
                a, b, x, y, time0, time1, solve0, solve1, original = rows[index]
                lo, hi = max(a, start), min(b, end)
                if lo != cursor:
                    return {**base, "status": "OPEN_NUMERICAL_MEAN", "reason": "OPEN_MEAN_SUPPORT"}
                h = b - a
                theta = ((lo + hi) / 2 - a) / h
                mass = density * (hi - lo)
                centre = _bounded(centre + mass * ((1 - theta) * x + theta * y))
                terms["temporal"] = _bounded(terms["temporal"] + mass * ((1 - theta) * time0 + theta * time1))
                terms["algebraic"] = _bounded(terms["algebraic"] + mass * ((1 - theta) * solve0 + theta * solve1))
                terms["within_step_projection"] = _bounded(terms["within_step_projection"] + mass * h * h * curvature / 8)
                provenance.append(original)
                cursor = hi
                if b > end:
                    break
                index += 1
            if cursor != end:
                return {**base, "status": "OPEN_NUMERICAL_MEAN", "reason": "OPEN_MEAN_SUPPORT"}
        radius = _bounded(sum(terms.values(), Q(0)))
        low, high = _bounded(centre - radius), _bounded(centre + radius)
        return {**base, "status": "CONDITIONAL_SOURCE_MEAN_ENCLOSURE", "centre_si": wire(centre),
                "enclosure_si": [wire(low), wire(high)], "error_terms_si": {key: wire(value) for key, value in terms.items()},
                **_decision(low, high, output), "steps": list(dict.fromkeys(provenance))}
    except Unavailable as error:
        return {**base, "status": "OPEN_NUMERICAL_MEAN", "reason": str(error)}


def _differences(levels, output):
    samples = [level["outputs"][output] for level in levels]
    points = [read(row["centre_si"]) if "centre_si" in row else None for row in samples]
    differences = []
    for left, right in zip(points, points[1:]):
        try:
            differences.append(None if left is None or right is None else _bounded(right - left))
        except Unavailable:
            differences.append(None)
    margins = []
    for left, right in zip(differences, differences[1:]):
        if left is None or right is None:
            margins.append({"status": "OPEN_DISCRETE_CONTRACTION", "margin_si": None})
        else:
            try:
                margin = _bounded(abs(left) - abs(right))
                status = "STRICT_CONTRACTION" if margin > 0 else "NO_STRICT_CONTRACTION"
                margins.append({"status": status, "margin_si": wire(margin)})
            except Unavailable:
                margins.append({"status": "OPEN_DISCRETE_CONTRACTION", "margin_si": None})
    return {"adjacent_fine_minus_coarse_si": [None if q is None else wire(q) for q in differences],
            "triplet_discrete_contraction": margins, "asymptotic_order": "OPEN_UNIFORM_REFINEMENT_ARGUMENT",
            "finite_differences_bound_continuum_error": False}


def _publication_changes(levels, target):
    changes = []
    for coarse, fine in zip(levels, levels[1:]):
        previous, current = (level["outputs"][target] for level in (coarse, fine))
        same = coarse["trajectory_sha256"] == fine["trajectory_sha256"]
        old, new = previous.get("publication", {}), current.get("publication", {})
        if old.get("status") != "OUTWARD_ROUNDED" or new.get("status") != "OUTWARD_ROUNDED":
            changes.append({"status": "OPEN_PUBLICATION_COMPARISON", "same_trajectory": same})
            continue
        try:
            old_mean, new_mean = (tuple(map(read, item["reported_mean_si"])) for item in (old, new))
            old_bound, new_bound = (tuple(map(read, row["enclosure_si"])) for row in (previous, current))
            mean_delta = tuple(_bounded(b - a) for a, b in zip(old_mean, new_mean, strict=True))
            bound_delta = tuple(_bounded(b - a) for a, b in zip(old_bound, new_bound, strict=True))
            nested = (old_mean[0] <= new_mean[0] <= new_mean[1] <= old_mean[1]
                      and old_bound[0] <= new_bound[0] <= new_bound[1] <= old_bound[1])
            status = "JOINT_PATH_CHANGE"
            if same:
                status = "SAME_PATH_NESTED_PUBLICATION" if nested else "OPEN_PUBLICATION_NESTING"
            changes.append({"status": status, "same_trajectory": same,
                            "fine_minus_coarse_reported_mean_endpoints_si": list(map(wire, mean_delta)),
                            "fine_minus_coarse_enclosure_endpoints_si": list(map(wire, bound_delta)),
                            "fine_minus_coarse_published_width_si": wire(_bounded(bound_delta[1] - bound_delta[0]))})
        except Unavailable:
            changes.append({"status": "OPEN_PUBLICATION_COMPARISON", "same_trajectory": same})
    return changes


def _series(controls, axis, quota, method, model, inputs, outputs):
    def unavailable(status):
        return {"status": status, "levels": [{"settings": level, "status": status} for level in controls]}

    rounded = len({level["precision"] for level in controls}) > 1
    if any(level["space"] != 1 for level in controls) or (not rounded and controls[0]["precision"] != 1):
        return unavailable("OPEN_SPATIAL_OR_PRECISION_REFINEMENT_METHOD")
    temporal = method.get("temporal", {})
    scheme = temporal.get("scheme")
    if model is None or scheme not in {"forward_euler", "backward_euler"}:
        return unavailable("OPEN_REFINEMENT_METHOD")
    if inputs["inputs"] or inputs["untyped_data"] or inputs["unresolved_ports"]:
        return unavailable("OPEN_RUNTIME_INPUT_BINDINGS")
    implicit = scheme == "backward_euler"
    if not implicit and any(level["iteration"] != 1 for level in controls):
        return unavailable("OPEN_ITERATION_REFINEMENT_METHOD")
    law = next(item for item in model["conservation"] if item["identity"] == temporal["law"])
    request = next(item for item in model["variations"]["requests"] if item["identity"] == temporal["request"])
    if any(output["operator"] != "temporal_kernel" or output["source_contract"] != temporal["state"] for output in outputs):
        return unavailable("OPEN_REFINEMENT_OBSERVATION_OPERATOR")
    span = ExactInterval.read(temporal["clock"])
    base_step = read(temporal["maximum_step_s"])
    n0 = -((span.start - span.end) // base_step)
    if n0 <= 0:
        return unavailable("OPEN_REFINEMENT_CLOCK")
    numerical_settings = {(level["time"], level["iteration"]) for level in controls}
    if sum(n0 * steps * (1 + iterations if implicit else 1) for steps, iterations in numerical_settings) > quota:
        return unavailable("OPEN_REFINEMENT_WORK_BUDGET")
    fixed_options = {"scheme": scheme, "state_error": read(temporal["state_error_si"]), "halvings": 0}
    if implicit:
        nl = temporal["nonlinear"]
        fixed_options["nonlinear"] = {"solver": nl["solver"], "residual": read(nl["residual_si"]),
                                      "algebraic_error": read(nl["algebraic_error_si"])}
    levels, paths = [], {}
    for control in controls:
        count = n0 * control["time"]
        share = count * (1 + control["iteration"] if implicit else 1)
        options = dict(fixed_options)
        if implicit:
            options["nonlinear"] = {**fixed_options["nonlinear"], "limit": control["iteration"]}
        h = (span.end - span.start) / count
        configuration = {"law": law["identity"], "variation": request["identity"], "update": temporal["update_identity"],
                         "step_s": wire(h)}
        numerical_key = (control["time"], control["iteration"])
        reused = numerical_key in paths
        level = _bound({"settings": control, **configuration, "reserved_work": 0 if reused else share})
        if not reused:
            parent = (_bound({**configuration, "time": control["time"], "iteration": control["iteration"],
                              "reserved_work": share})["identity"] if rounded else level["identity"])
            plan = scalar_plan(model, law, request, span, h, options, share, parent)
            try:
                numerical = _numerical_rows(plan, implicit)
                observed = {target["identity"]: _mean(plan, numerical, target) for target in outputs}
            except Unavailable as failure:
                observed = {target["identity"]: {"target": target["identity"], "status": "OPEN_NUMERICAL_MEAN",
                                                 "reason": str(failure), "physical_discrepancy": "OPEN_INDEPENDENT_OBSERVATION"}
                            for target in outputs}
            paths[numerical_key] = parent, plan, observed
        parent, plan, observed = paths[numerical_key]
        report = {**level, "work_used": 0 if reused else plan["work"], "plan": plan, "outputs": observed}
        if rounded:
            report.update(trajectory_request_sha256=parent,
                          trajectory_sha256=digest({"request": parent, "plan": plan}), trajectory_reused=reused,
                          outputs={target["identity"]: _publish(target, observed[target["identity"]], control["precision"])
                                   for target in outputs})
        levels.append(report)
    complete = all(row["status"] == "CONDITIONAL_SOURCE_MEAN_ENCLOSURE"
                   for level in levels for row in level["outputs"].values()) and all(
                       level["plan"]["status"] == "CONDITIONAL_COMPLETE_GRID" for level in levels)
    comparisons = {row["identity"]: _differences(levels, row["identity"]) for row in outputs}
    if rounded:
        for key, comparison in comparisons.items():
            comparison["publication_changes"] = _publication_changes(levels, key)
    return {"status": "CONDITIONAL_REFINEMENT_SERIES" if complete else "OPEN_REFINEMENT_SERIES",
            "levels": levels, "numerical_method": scheme, "axis": axis, "local_temporal_defect_order": 2,
            "per_output": comparisons}


def lower(node, experiment, props, rows):
    """Lower and evaluate only source-fixed numeric series, with no outcome read."""
    from . import scientific_column_series as columns

    system = rows[_expression_path(props["system"])[0]]
    method = rows[_expression_path(props["method"])[0]]["method"]
    observables = {_expression_path(item)[0] for item in elements(props["observables"])}
    if columns.selected(node):
        need(not observables and not any(experiment[k] for k in ("inputs", "untyped_data", "unresolved_ports"))
             and "archive" not in props and "inference" not in props, "SERIES_BINDING",
             "the closed column uses fixed endpoint windows and source-bound rates", node)
        return columns.lower(node, method, system)
    raw = fields(node, {"series"})
    cases = elements(raw["series"])
    need(0 < len(cases) <= 5, "REFINEMENT_ROSTER", "declare one to five bounded refinement series", node)
    common = {"system": experiment["system"], "method": experiment["method"],
              "law": method.get("temporal", {}).get("law"),
              "inputs": digest({key: experiment[key] for key in ("inputs", "untyped_data", "unresolved_ports")})}
    seen, series = set(), []
    total = 0
    for item in cases:
        spec = fields(item, {"axis", "levels", "observables", "work"})
        axis = label(spec["axis"])
        need(axis in {*AXES, "joint"} and axis not in seen, "REFINEMENT_ROSTER",
             "select each independent axis or joint series once", spec["axis"])
        seen.add(axis)
        controls = _levels(spec["levels"], axis)
        quota = budget(spec["work"], positive=True, maximum=512)
        total += quota
        need(total <= method["budget"], "REFINEMENT_BUDGET", "reserve all series work inside the declared method budget", node)
        declared = elements(spec["observables"])
        need(0 < len(declared) <= 16, "REFINEMENT_OBSERVABLE", "select one to sixteen common output means", item)
        outputs = [_output(entry, rows, observables) for entry in declared]
        need(len({row["observation"] for row in outputs}) == len(outputs), "REFINEMENT_OBSERVABLE",
             "do not repeat an observation in one refinement series", item)
        subject = _bound({**common, "axis": axis, "settings": controls, "reserved_work": quota, "outputs": outputs})
        result = _series(controls, axis, quota, method, system.get("model"), experiment, outputs)
        series.append({"subject": subject, "result": result})
    return _bound({"format": FORMAT, **common, "series": series, "execution_authorized": False,
                   "empirical_validation": "OPEN_INDEPENDENT_OBSERVATIONS", "asymptotic_convergence": "OPEN"})
