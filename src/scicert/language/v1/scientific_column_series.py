"""A fixed physical inventory and endpoint support across five refinement paths."""
from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_column_flux import _dim
from .scientific_column_iteration import Unavailable, solve, steady_error
from .scientific_column_stationary import derive as stationary_diffusion
from .scientific_schedule import ExactInterval
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .types import unit_info


FORMAT = "column_series/1"
_LENGTH = list(unit_info("m")[0])


def selected(node):
    return node is not None and node.kind == "record_value" and any(
        item["name"] == "kind" and item["value"].kind == "string" and
        item["value"]["value"].startswith("column_series/") for item in node["members"])


def _point(bounds):
    if not bounds or bounds[0] != bounds[1]:
        raise Unavailable("OPEN_NONPOINT_CONTINUOUS_DATA")
    return read(bounds[0])


def _data(model, grid, law, slope, regime):
    if len(model["conservation"]) != 1 or sum(port["role"] == "state" for port in model["ports"]) != 1:
        raise Unavailable("OPEN_INTERACTING_INVENTORIES")
    if law["cuts"] or model["boundary_contract"]["transitions"]["guarded_segments"]:
        raise Unavailable("OPEN_CUT_OR_GUARDED_SOURCE")
    total = _point(law["opening"]["value_si"])
    first, last = map(read, grid["physical_edges_m"])
    area = read(grid["section_m2"])
    faces = {f["face"]: f for f in model["boundary_contract"]["faces"]}
    exterior, ends, supply = {}, {}, Q(0)
    for term in law["terms"]:
        calendar = term.get("rate_calendar", [])
        if len(calendar) != 1 or not ExactInterval.read(calendar[0]["time"]).covers(ExactInterval.read(grid["time"])):
            raise Unavailable("OPEN_UNSUPPORTED_SOURCE_CALENDAR")
        q = _point(calendar[0]["value_si"])
        exterior[term["port"]] = q
        if "face" in term:
            face = faces[term["face"]]
            if face["outward_cartesian_axis"] == grid["physical_axis"]:
                side = face["outward_cartesian_sign"]
                if side in ends:
                    raise Unavailable("OPEN_MULTIPLE_END_FLUXES")
                ends[side] = q
            elif q:
                raise Unavailable("OPEN_NONZERO_LATERAL_TRACE")
        else:
            supply += term["coefficient"] * q
    if set(ends) != {-1, 1}:
        raise Unavailable("OPEN_END_TRACES")
    if regime == "stationary_quadratic":
        return exterior, stationary_diffusion(grid, ends, supply, total)
    c0 = total / read(grid["total_volume_m3"]) - slope*(last-first)/2
    c1 = c0 + slope*(last-first)
    if min(c0, c1) < 0:
        raise Unavailable("REJECT_NEGATIVE_PROFILE")
    speed, diffusion = read(grid["velocity_m_s"]), read(grid["diffusivity_m2_s"])
    # A smooth solution needs compatible end traces at the initial instant.
    mismatch = (ends[-1] != -area*(speed*c0-diffusion*slope) or
                ends[1] != area*(speed*c1-diffusion*slope))
    if regime == "smooth" and mismatch:
        raise Unavailable("OPEN_INITIAL_BOUNDARY_COMPATIBILITY")
    # C = c0 + slope*(x-first). The derivative of A*(u*C-D*C') equals A*u*slope.
    if regime == "stationary_linear" and (mismatch or supply != area*speed*slope*(last-first)):
        raise Unavailable("OPEN_MANUFACTURED_SOLUTION_MISMATCH")
    return exterior, (slope, first, c0)


def _outputs(node, grid, dim):
    result, names = [], set()
    for term in elements(node):
        row = fields(term, {"id", "left", "right", "threshold", "direction"})
        name, direction = label(row["id"]), label(row["direction"])
        left, right = [_coordinate(row[k], _LENGTH) for k in ("left", "right")]
        need(name not in names and left < right and direction in {"at_or_above", "at_or_below"},
             "SERIES_WINDOW", "choose a distinct name, positive width and inclusive side", term)
        for level in grid["levels"]:
            edges = {read(c[key]) for c in level["cells"] for key in ("start_m", "end_m")}
            need({left, right} <= edges, "SERIES_SUPPORT",
                 "both physical sampling edges must be present on every level", term)
        names.add(name)
        result.append({"id": name, "direction": direction, "left_m": wire(left), "right_m": wire(right),
                       "threshold_si": wire(_coordinate(row["threshold"], dim))})
    need(1 <= len(result) <= 16, "SERIES_WINDOW", "request one to sixteen fixed windows", node)
    return result


def _observe(output, cells, state, radius, reference):
    left, right = read(output["left_m"]), read(output["right_m"])
    indices = [i for i, c in enumerate(cells) if left <= read(c["start_m"]) and read(c["end_m"]) <= right]
    quantity = sum((state[i] for i in indices), Q(0))
    sign = 1 if output["direction"] == "at_or_above" else -1
    margin = sign * (quantity-read(output["threshold_si"]))
    result = {"value_si": wire(quantity), "signed_margin_si": wire(margin),
              "decision": "OPEN_ERROR", "physical_discrepancy": "NO_INDEPENDENT_MEASUREMENT"}
    if reference is not None:
        expected = sum((reference[i] for i in indices), Q(0))
        result.update(analytic_si=wire(expected), signed_error_si=wire(quantity-expected))
    if radius is not None:
        r = read(radius)
        result.update(conditional_margin_si=[wire(margin-r), wire(margin+r)],
                      decision="CONDITIONAL_YES" if margin >= r else
                      "CONDITIONAL_NO" if margin < -r else "OPEN_THRESHOLD")
    return result


def _run(grid, external, profile, regime, curvature, duration, settings, outputs):
    level = grid["levels"][settings["mesh"]]
    reference = comparison = None
    error = (None, None)
    if regime == "stationary_quadratic":
        x0, radius, comparison = profile.comparison(level, external, duration)
        reference = x0
        error = (radius, Q(0))
    else:
        slope, first, c0 = profile
        x0 = [(c0 + slope*(read(c["centroid_m"])-first))*read(c["volume_m3"]) for c in level["cells"]]
        if regime == "stationary_linear":
            reference = x0
            error = (steady_error(level, x0, external, duration), Q(0))
        elif regime == "smooth" and level["spatial_rate_l1_si"] is not None:
            error = (duration * read(level["spatial_rate_l1_si"]), duration**2 * curvature / (2*settings["steps"]))
    y, report = solve(level, x0, external, settings, duration, error)
    result = {"mesh": level["identity"], "error": report,
              "status": "CONDITIONAL" if None not in error else "EMPIRICAL_ONLY",
              "outputs": {o["id"]: _observe(o, cells, y, report["total_radius_si"], reference) for o in outputs}}
    if comparison is not None:
        result["independent_spatial_reference"] = comparison
    return result


def compare(first, second):
    """A changed continuous problem cannot manufacture a numerical refinement."""
    if first["fixed"] != second["fixed"]:
        return {"status": "CHANGED_CONTINUOUS_DATA_OR_SUPPORT"}
    if "outputs" not in first or "outputs" not in second:
        return {"status": "OPEN_PAIR"}
    return {"status": "EMPIRICAL_DIFFERENCE", "delta_si": {
        name: wire(read(second["outputs"][name]["value_si"])-read(item["value_si"]))
        for name, item in first["outputs"].items()}}


def _series(path, records, expected):
    trials = [records[key] for key in path]
    pairs = [compare(a, b) for a, b in zip(trials, trials[1:])]
    ratios = []
    for previous, current in zip(pairs, pairs[1:]):
        if not ("delta_si" in previous and "delta_si" in current):
            ratios.append(None)
            continue
        indicators = {}
        for name, value in current["delta_si"].items():
            before, after = read(previous["delta_si"][name]), read(value)
            indicators[name] = {"signed_ratio": wire(before/after) if after else None,
                                "oscillating": before*after < 0, "shrinking": abs(after) < abs(before)}
        ratios.append(indicators)
    return {"trials": path, "pairs": pairs, "ratios": ratios, "order_hypothesis": expected,
            "observed_order": "UNIDENTIFIED", "difference_is_bound": False}


def lower(node, method, system):
    raw = fields(node, {"kind", "regime", "sweeps", "fraction_bits", "outputs"}, {"slope", "time_curvature"})
    grid = method.get("spatial", {})
    need(label(raw["kind"]) == FORMAT and grid.get("format") == "conservative_columns/1"
         and len(grid["levels"]) >= 3, "SERIES_GRID", "use three or more nested conservative column meshes", node)
    model = system["model"]
    law = next(x for x in model["conservation"] if x["identity"] == grid["law"])
    dim = law["storage_unit"]["dimension"]
    outputs = _outputs(raw["outputs"], grid, dim)
    regime = label(raw["regime"])
    quadratic = regime == "stationary_quadratic"
    need(regime in {"stationary_linear", "stationary_quadratic", "smooth", "nonsmooth"} and
         ("time_curvature" in raw) == (regime == "smooth") and ("slope" in raw) != quadratic, "SERIES_REGIME",
         "declare curvature only for the smooth route and derive slope from the quadratic end fluxes", node)
    slope = None if quadratic else _coordinate(raw["slope"], _dim(dim, 4))
    curvature = None
    if regime == "smooth":
        curvature = _coordinate(raw["time_curvature"], [d-2*t for d, t in zip(dim, unit_info("s")[0], strict=True)])
        need(curvature >= 0, "SERIES_RATE", "supply a nonnegative L1 bound on the second derivative", node)
    clock = ExactInterval.read(grid["time"])
    duration = clock.end-clock.start
    n = duration / read(grid["trial_step_s"])
    need(clock.left and clock.right and n.denominator == 1 and 1 <= n <= 64, "SERIES_CLOCK",
         "the base time step must tile a closed interval in 1 to 64 steps", node)
    sweeps = budget(raw["sweeps"], positive=True, maximum=32)
    bits = budget(raw["fraction_bits"], positive=True, maximum=128)
    fixed = {"model": method["system"], "law": law["identity"], "support": law["support"],
             "time": grid["time"], "unit": law["storage_unit"], "outputs": outputs,
             "slope_si": None if slope is None else wire(slope), "clock_rule": "end_of_interval", "regime": regime,
             "temporal_curvature_si": None if curvature is None else wire(curvature),
             "regularity": grid["regularity_si"], "velocity_m_s": grid["velocity_m_s"],
             "diffusivity_m2_s": grid["diffusivity_m2_s"], "opening": law["opening"],
             "boundary_and_sources": digest(law["terms"])}
    pin = digest(fixed)
    base = {"format": FORMAT, "fixed": pin, "continuous_problem": fixed,
            "operator": "backward_euler_shared_flux_jacobi", "rounding": "nearest_even_binary_fraction_si",
            "execution_authorized": False, "field_skill": "OPEN_INDEPENDENT_OBSERVATION",
            "premises": ["fixed_section_constant_coefficients", "adopted_opening_profile",
                         "uniform_external_loading", "admissible_continuous_solution",
                         "regularity_on_full_interval_for_smooth_route", "operator_to_execution_correspondence"]}
    try:
        if any(m["kind"] in {"constraint", "equation"} for m in system["model_members"]):
            raise Unavailable("OPEN_ADDITIONAL_CONSTRAINTS")
        external, profile = _data(model, grid, law, slope, regime)
        gradient = grid["regularity_si"]["gradient"]
        if gradient is not None and slope is not None and abs(slope) > read(gradient):
            raise Unavailable("OPEN_INCONSISTENT_OPENING_GRADIENT")
        if quadratic:
            base["manufactured_reference"] = profile.request
    except Unavailable as error:
        body = {**base, "status": str(error), "records": {}, "series": {}}
        return {**body, "identity": digest(body)}
    records, series = {}, {}
    work = 0
    allowance = min(method["budget"], 100_000)
    hypotheses = {"space": ("no_order_assumed_for_nonuniform_diffusive_face_differences" if quadratic
                            else "first_order_upwind_given_regular_field_and_similar_mesh"),
                  "time": "first_order_backward_euler_given_bounded_second_derivative",
                  "iteration": "weighted_l1_contraction_before_rounding",
                  "precision": "nearest_round_per_sweep_no_monotonicity",
                  "joint": "no_single_order_assumed"}
    for axis, hypothesis in hypotheses.items():
        path = []
        for level in range(len(grid["levels"])):
            def refine(name):
                return level if axis in {name, "joint"} else 0

            settings = {"mesh": refine("space"), "steps": int(n) << refine("time"),
                        "sweeps": sweeps << refine("iteration"), "fraction_bits": bits+4*refine("precision")}
            key = digest({"fixed": pin, "resolution": settings, "operator": grid["identity"]})
            path.append(key)
            if key in records:
                continue
            cost = settings["steps"] * (1+settings["sweeps"]) * len(grid["levels"][settings["mesh"]]["cells"])
            item = {"fixed": pin, "settings": settings, "requested_work": cost}
            if cost+work > allowance:
                item.update(status="OPEN_COLUMN_BUDGET", charged=0)
            else:
                work += cost
                item["charged"] = cost
                try:
                    item.update(_run(grid, external, profile, regime,
                                     curvature, duration, settings, outputs))
                except Unavailable as error:
                    item["status"] = str(error)
            records[key] = {**item, "identity": digest(item)}
        series[axis] = _series(path, records, hypothesis)
    complete = all("outputs" in r for r in records.values())
    body = {**base, "records": records, "series": series, "budget": allowance, "charged": work,
            "status": "COMPLETE_CONDITIONAL_SERIES" if all(r["status"] == "CONDITIONAL" for r in records.values())
                      else "DIFFERENCES_ONLY" if complete else "OPEN_INCOMPLETE_SERIES"}
    return {**body, "identity": digest(body)}
