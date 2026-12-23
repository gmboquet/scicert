"""Predict a preregistered proxy and condition the scientific target after a dated release."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import affine_projection, continuous_forward, proxy_calibration
from ..numerics.closed_intervals import union
from ..numerics.rational import rational
from ..packages.evidence import original_bytes
from . import affine_worlds, calibrated_originals, calibrated_proxy_history as calibrated, continuous_forward_worlds
from . import finite_world_measurements as model, forward_worlds, history_discrimination, measurement_context


REQUEST = "scicert-prospective-proxy-request/1"
ACQUISITION = "scicert-prospective-proxy-acquisition/1"
RESULT = "scicert-prospective-proxy-result/1"
EXACT = "exact-attainable-set"
OUTER = "outer-enclosure"
_FRACTION_ZERO = Fraction(0)
_FRACTION_ONE = Fraction(1)


def _pin(value):
    return type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def _expanded(pair, radius, budget):
    return budget.fraction(pair[0] - radius), budget.fraction(pair[1] + radius)


def _radius(response, budget):
    return budget.fraction(response.structural_error + response.reduction_error)


def _extent(projection):
    return projection["lower"][0], projection["upper"][0]


def _number(value, budget):
    return affine_worlds._wire_fraction(value, budget)


def _intervals(values, budget):
    return forward_worlds.wire_intervals(values, budget)


def _branch_rows(prior, branch, channels, bands, budget):
    rows = dict(prior)
    for name, index in branch["bands"].items():
        _add_rows(rows, name, channels[name][0], bands[name]["nominal_bands"][index], budget)
    require(tuple(rows) == branch["row_labels"], "PROSPECTIVE_PROXY_BRANCH_ROWS")
    return rows


def _add_rows(rows, name, response, interval, budget):
    lo, hi = interval
    rows["channel", name, "lower"] = (
        tuple(-c for c in response.coefficients), budget.fraction(response.constant - lo))
    rows["channel", name, "upper"] = response.coefficients, budget.fraction(hi - response.constant)


def _account(size, rows, dimension, budget):
    size[0] += 4 * (len(rows) + dimension + 1)
    require(size[0] <= budget.limits.nodes, "RESOURCE_LIMIT", "Prospective projection certificates")
    budget.tick()


def _request(value, request, budget):
    from ..packages.measurement_inference import PROSPECTIVE, check_arguments
    check_arguments(PROSPECTIVE, value)
    q = decode(request, budget.limits)
    keys = ("model_digest", "target_id", "acquisition_digest")
    model._fields(q, ("format", *keys, "trajectory_reduction"))
    require(q["format"] == REQUEST and all(q[k] == value[k] for k in keys), "PROSPECTIVE_PROXY_REQUEST")
    require(q["trajectory_reduction"] in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
            "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
    return q


def _acquisition(doc, budget):
    model._fields(doc, ("format", "channel", "quantity", "support", "unit", "time_datum", "time_unit", "age",
                        "absolute_error", "probe", "calibration_digest", "family", "collection"))
    require(doc["format"] == ACQUISITION and all(model._name(doc[k]) for k in ("channel", "support", "quantity"))
            and all(_pin(doc[k]) for k in ("calibration_digest", "family", "collection", "time_datum"))
            and doc["time_unit"] == "s", "PROSPECTIVE_PROXY_ACQUISITION")
    p = doc["probe"]
    model._fields(p, ("state", "support", "time_datum", "age", "structural_error", "calibration"))
    require(p["support"] == doc["support"] and p["time_datum"] == doc["time_datum"] and model._name(p["state"]),
            "PROSPECTIVE_PROXY_PROBE")
    chart = unit(doc["unit"], budget)
    width = budget.fraction(chart[1] * rational(doc["absolute_error"], 256))
    require(width >= 0, "PROSPECTIVE_PROXY_ABSOLUTE_ERROR")
    return model._interval(doc["age"]), chart, width


def _released_reading(doc, acq, age, chart, width, budget):
    model._fields(doc, ("format", "channel", "quantity", "support", "unit", "value", "absolute_error",
                        "age", "time_datum", "time_unit"))
    require(doc["format"] == measurement_context.DATED_CHANNEL_FORMAT
            and all(doc[k] == acq[k] for k in ("channel", "quantity", "support", "time_datum", "time_unit"))
            and model._interval(doc["age"]) == age, "PROSPECTIVE_PROXY_RELEASE_BINDING")
    kind, scale, offset = unit(doc["unit"], budget)
    require(kind == chart[0] and budget.fraction(scale * rational(doc["absolute_error"], 256)) == width,
            "PROSPECTIVE_PROXY_RELEASE_UNIT_OR_ERROR")
    return budget.fraction(budget.fraction(scale * rational(doc["value"], 256)) + offset)


def _is_unresolved(error):
    return error.status == "RESOURCE_LIMIT" or error.code == "UNRESOLVED_OBLIGATION"


def _diagnostic(error):
    return {"status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic()}


def _aliases(pin, raw, budget):
    require(len(raw) <= budget.limits.bytes, "BYTE_LIMIT")
    try:
        doc = decode(raw, budget.limits)
    except VerificationError as error:
        if error.status == "RESOURCE_LIMIT":
            raise
        return {pin}
    return {pin, raw_digest(canonical(doc, budget.limits))}


def _check_roles(q, request, acq, wrapper, ref, original, budget):
    # Exact bytes and the strict JSON identity carry the same role across changes in whitespace.
    groups = [
        {q["model_digest"]}, {q["acquisition_digest"]}, {wrapper["physical_model"]}, {acq["collection"]},
        {acq["calibration_digest"], *wrapper["calibrations"].values()},
        {row["source"] for row in ref["channels"].values()},
        {row["dynamics"] for row in ref["worlds"].values()},
    ]
    used = _aliases(raw_digest(request), request, budget)
    require(acq["family"] not in used, "PROSPECTIVE_PROXY_ORIGINAL_ROLES")
    used.add(acq["family"])
    for pins in groups:
        ids = set()
        for pin in pins:
            ids.update(_aliases(pin, original(pin), budget))
        require(ids.isdisjoint(used), "PROSPECTIVE_PROXY_ORIGINAL_ROLES")
        used.update(ids)
    return used


@dataclass
class _World:
    baseline: tuple
    future: tuple
    curve: proxy_calibration.Curve
    kind: str
    prediction: dict
    centers: list | None


def _future_input(baseline, probe, axes, budget, size):
    prior, target, channels, fit, observations, curves = baseline
    radius = _radius(probe, budget)
    branches = []
    for branch in fit["branches"]:
        _account(size, branch["row_labels"], len(axes), budget)
        if probe.coefficients == target.coefficients:
            delta = budget.fraction(probe.constant - target.constant)
            certificate = {side: (budget.fraction(v + delta), pt, w)
                           for side, (v, pt, w) in branch["projection"].items()}
        else:
            rows = _branch_rows(prior, branch, channels, fit["channels"], budget)
            certificate = affine_projection.project(tuple(rows.values()), len(axes), probe.constant,
                                                    probe.coefficients, budget=budget)
        branches.append({**branch, "projection": certificate, "interval": _expanded(_extent(certificate), radius, budget)})
    raw = {"channels": fit["channels"], "branches": branches, "exclusions": fit["exclusions"],
           "channel_order": sorted(channels, key=lambda k: (len(fit["channels"][k]["nominal_bands"]), k)),
           "conditioned_intervals": union(b["interval"] for b in branches)}
    return prior, probe, channels, raw, observations, curves


def _registered_response(law, bounds, acq, age, chart, curve_doc, method, budget, *, prepared_chains=None):
    n = acq["channel"]
    probe = continuous_forward.evaluate(law, bounds, {n: acq["probe"]}, {n: age}, budget,
                                        trajectory_reduction=method)[n]
    curve = proxy_calibration.read_curve(
        curve_doc, state=acq["probe"]["state"], quantity=acq["quantity"], support=acq["support"],
        time_datum=acq["time_datum"], input_kind=probe.kind, output_kind=chart[0], budget=budget,
        original_pin=acq["calibration_digest"], prepared_chains=prepared_chains)
    return probe, curve


def _predict(baseline, probe, curve, axes, width, budget, size):
    future = _future_input(baseline, probe, axes, budget, size)
    _, _, fitted_channels, raw, _, _ = future
    exact = (probe.structural_error == probe.reduction_error == curve.discrepancy == 0 and all(
        r.structural_error == r.reduction_error == c.discrepancy == 0 for r, c in fitted_channels.values()))
    kind = EXACT if exact else OUTER
    report = {**continuous_forward_worlds._response_details(probe, budget),
              "input_support": _intervals(raw["conditioned_intervals"], budget),
              "calibration_domain": _intervals([curve.domain], budget)[0],
              "calibration_output_discrepancy": _number(curve.discrepancy, budget),
              "fitted_input_branches": [
                  {"bands": b["bands"], "nominal_input_extrema": forward_worlds._extrema(
                      b["row_labels"], axes, b["projection"], budget), "input_interval": _intervals([b["interval"]], budget)[0]}
                  for b in raw["branches"]]}
    try:
        nominal = curve.image(raw["conditioned_intervals"], budget)
    except VerificationError as error:
        if error.code != "UNRESOLVED_OBLIGATION":
            raise
        return _World(baseline, future, curve, "unresolved", {**report, **_diagnostic(error)}, None)
    width_with_discrepancy = budget.fraction(width + curve.discrepancy)
    centers = union(_expanded(component, width_with_discrepancy, budget) for component in nominal)
    report.update(result_kind=kind, nominal_output_support=_intervals(nominal, budget),
                  reading_center_support=_intervals(centers, budget))
    return _World(baseline, future, curve, kind, report, centers)


def _narrowing(before, after, exact):
    if not after and before:
        return "excluded" if exact else "empty-enclosure"
    if before == after:
        return "unchanged" if exact else "unchanged-enclosure"
    return "proper-subset" if exact else "narrower-enclosure"


def _discrimination(worlds, world_laws, budget):
    fitted = [name for name, pin in world_laws.items() if worlds[pin].future[3]["conditioned_intervals"]]
    pairs = []
    for a, b in combinations(fitted, 2):
        budget.tick()
        left, right = worlds[world_laws[a]], worlds[world_laws[b]]
        pair = {"worlds": [a, b]}
        if left.centers is None or right.centers is None:
            pair["status"] = "unresolved-calibration-coverage"
        else:
            gap = history_discrimination._distance(left.centers, right.centers, budget)
            if gap > 0:
                pair.update(status="disjoint", separation_margin_lower_bound=_number(gap, budget))
            elif left.kind == right.kind == EXACT:
                pair["status"] = "overlapping-attainable-readings"
            else:
                pair["status"] = "unresolved-overlapping-enclosures"
        require(6 * (len(pairs) + 1) <= budget.limits.nodes, "RESOURCE_LIMIT", "Prospective world comparisons")
        pairs.append(pair)
    return {"pair_scope": "worlds-with-nonempty-original-fit-or-fit-enclosure",
            "reading_units": "canonical-registered-instrument-output", "pairs": pairs}


def _after_certificate(rows, branch, input_branch, band, target, budget):
    lo, hi = band
    projected = input_branch["projection"]
    bottom, top = _extent(projected)
    # The input-range dual and one newly added inequality already prove a contradiction.
    if hi < bottom:
        return {"multipliers": (*projected["lower"][2], _FRACTION_ZERO, _FRACTION_ONE)}
    if top < lo:
        return {"multipliers": (*projected["upper"][2], _FRACTION_ONE, _FRACTION_ZERO)}
    if lo <= bottom and top <= hi:
        return {side: (v, pt, (*w, _FRACTION_ZERO, _FRACTION_ZERO))
                for side, (v, pt, w) in branch["projection"].items()}
    return affine_projection.project_or_exclude(tuple(rows.values()), len(target.coefficients),
                                                target.constant, target.coefficients, budget=budget)


def _after_world(world, acq, curve_doc, age, chart, measured, axes, budget, size):
    prior, target, channels, fit, observations, curves = world.baseline
    _, probe, _, future, _, _ = world.future
    n = acq["channel"]
    preimage = world.curve.preimage(measured, budget)
    probe_radius = _radius(probe, budget)
    bands = union(_expanded(component, probe_radius, budget) for component in preimage)
    target_radius = _radius(target, budget)
    branches = []
    exclusions = list(fit["exclusions"]) if bands else []
    order = [*future["channel_order"], n] if bands else [n, *future["channel_order"]]
    for branch, input_branch in zip(fit["branches"], future["branches"], strict=True):
        if not bands:
            break
        rows = _branch_rows(prior, branch, channels, fit["channels"], budget)
        for index, band in enumerate(bands):
            _add_rows(rows, n, probe, band, budget)
            _account(size, rows, len(axes), budget)
            cert = _after_certificate(rows, branch, input_branch, band, target, budget)
            selection = {"row_labels": tuple(rows), "bands": {**branch["bands"], n: index}}
            if "multipliers" in cert:
                exclusions.append({**selection, "multipliers": cert["multipliers"]})
            else:
                branches.append({**selection, "projection": cert, "interval": _expanded(_extent(cert), target_radius, budget)})
    after = union(b["interval"] for b in branches)
    before = fit["conditioned_intervals"]
    exact = world.kind == EXACT and target_radius == 0
    raw = {**fit, "channels": {**fit["channels"], n: {"preimage": preimage, "nominal_bands": bands}},
           "branches": branches, "exclusions": exclusions, "conditioned_intervals": after, "channel_order": order}
    report = {"result_kind": EXACT if exact else OUTER, "baseline_target_intervals": _intervals(before, budget),
              "identified_target_intervals" if exact else "target_enclosure_intervals": _intervals(after, budget),
              "narrowing": _narrowing(before, after, exact),
              "calibration_preimage": _intervals(preimage, budget), "nominal_input_bands": _intervals(bands, budget),
              "branches": [
                  {"bands": b["bands"], "nominal_target_extrema": forward_worlds._extrema(
                      b["row_labels"], axes, b["projection"], budget), "target_interval": _intervals([b["interval"]], budget)[0]}
                  for b in branches],
              "infeasible_prefixes": [
                  {"bands": b["bands"], "contradiction": forward_worlds._weights(
                      b["row_labels"], b["multipliers"], budget)} for b in exclusions]}
    data = (prior, target, {**channels, n: (probe, world.curve)}, raw,
            {**observations, n: (age, chart[1], chart[2], *measured)}, {**curves, n: (acq["calibration_digest"], curve_doc)})
    return report, data


def _read_release(released, store, reserved, acq, age, chart, width, budget):
    raw = original_bytes(store, released, error_code="PROSPECTIVE_PROXY_RELEASE_ORIGINAL", nonempty=True)
    require(_aliases(released, raw, budget).isdisjoint(reserved), "PROSPECTIVE_PROXY_RELEASE_REUSE")
    center = _released_reading(decode(raw, budget.limits), acq, age, chart, width, budget)
    measured = _expanded((center, center), width, budget)
    details = {"released": released, "observed_center": _number(center, budget),
               "observed_bounds": _intervals([measured], budget)[0]}
    return details, center, measured


def _after_release(details, center, measured, worlds, world_laws, acq, curve_doc, age, chart, axes,
                   budget, size, raw_followup):
    cache = {}
    before, after, kinds = [], [], set()
    for pin, world in worlds.items():
        if world.kind == "unresolved":
            cache[pin] = {k: world.prediction[k] for k in ("result_kind", "status", "diagnostic")}
            cache[pin].update(center_comparison="unresolved", target_compatibility="unresolved")
        else:
            report, data = _after_world(world, acq, curve_doc, age, chart, measured, axes, budget, size)
            inside = False
            for lo, hi in world.centers:
                budget.tick()
                if lo <= center <= hi:
                    inside = True
                    break
            report["center_comparison"] = ("inside-attainable-support" if world.kind == EXACT else
                                           "inside-outer-enclosure") if inside else "outside-predicted-support"
            if not data[3]["conditioned_intervals"]:
                report["target_compatibility"] = "excluded"
            elif report["result_kind"] == EXACT:
                report["target_compatibility"] = "attainable-with-shared-witness"
            else:
                report["target_compatibility"] = "permitted-by-outer-enclosure"
            cache[pin] = report
            if raw_followup is not None:
                raw_followup[pin] = data
            after.extend(data[3]["conditioned_intervals"])
        kinds.add(cache[pin]["result_kind"])
        before.extend(world.baseline[3]["conditioned_intervals"])
    details["worlds"] = {name: {"dynamics": pin, **cache[pin]} for name, pin in world_laws.items()}
    if "unresolved" in kinds:
        return {**details, "status": "OPEN", "result_kind": "unresolved", "diagnostic": next(
            r["diagnostic"] for r in cache.values() if r["result_kind"] == "unresolved")}
    before, after = union(before), union(after)
    exact = OUTER not in kinds
    return {**details, "status": "OPEN", "result_kind": EXACT if exact else OUTER,
            "baseline_target_intervals": _intervals(before, budget),
            "identified_target_intervals" if exact else "target_enclosure_intervals": _intervals(after, budget),
            "narrowing": _narrowing(before, after, exact)}


def evaluate_source(value, store, request, *, released=None, budget=None, raw_projections=None, raw_followup=None,
                    raw_baseline=None):
    """Issue from fit originals only. A released dated reading can subsequently condition the same worlds."""
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    q = _request(value, request, budget)
    if released is not None:
        require(_pin(released), "PROSPECTIVE_PROXY_RELEASE_ORIGINAL")
    opened = set()
    result = {"format": RESULT, **{k: q[k] for k in ("model_digest", "acquisition_digest", "target_id", "trajectory_reduction")},
              "request_sha256": raw_digest(request), "reported_units": "canonical-reference-coordinates-of-registered-charts",
              "kernel_checked": False, "empirical_qualification_established": False,
              "independent_acquisition_established": False, "causal_identification_established": False,
              "training_reward_eligible": False,
              "scope": "Bounded future reading centers and scientific targets conditional on the registered worlds, "
                       "original fit channels, shared nuisance coordinates and adopted measurement errors."}

    def original(pin):
        budget.tick()
        data = original_bytes(store, pin, error_code="PROSPECTIVE_PROXY_ORIGINAL", nonempty=True)
        opened.add(pin)
        return data

    def document(pin):
        return decode(original(pin), budget.limits)

    try:
        acq = document(q["acquisition_digest"])
        age, chart, width = _acquisition(acq, budget)
        result.update({k: acq[k] for k in ("family", "collection", "channel", "quantity", "support", "calibration_digest",
                                            "time_datum", "time_unit", "unit")})
        result.update(absolute_error=_number(width, budget), registered_age=_intervals([age], budget)[0])
        wrapper = document(q["model_digest"])
        ref, _, _, bounds, _, _ = calibrated.read_study(wrapper, q["target_id"], document, budget)
        require(acq["channel"] not in ref["channels"], "PROSPECTIVE_PROXY_NEW_CHANNEL")
        reserved = _check_roles(q, request, acq, wrapper, ref, original, budget)
        curve_doc = document(acq["calibration_digest"])
        world_laws = {name: row["dynamics"] for name, row in sorted(ref["worlds"].items())}
        prepared_chains = proxy_calibration.PreparedChains(budget)
        registered = {pin: _registered_response(document(pin), bounds, acq, age, chart, curve_doc,
                                                q["trajectory_reduction"], budget, prepared_chains=prepared_chains)
                      for pin in sorted(set(world_laws.values()))}
        base_value = {k: q[k] for k in ("model_digest", "target_id")}
        base_request = canonical({"format": calibrated.REQUEST, **base_value, "trajectory_reduction": q["trajectory_reduction"]},
                                 budget.limits)
        raw_base = {} if raw_baseline is None else raw_baseline
        base = calibrated.evaluate_source(base_value, store, base_request, budget=budget, raw_projections=raw_base)
        opened.update(base["originals"])
        result.update(baseline_finding=base, baseline_result_kind=base["result_kind"], physical_model=wrapper["physical_model"])
        if base["result_kind"] == "unresolved":
            result.update({k: base[k] for k in ("result_kind", "status", "diagnostic")})
            result["originals"] = sorted(opened)
            if released is not None:
                try:
                    details, _, _ = _read_release(released, store, reserved, acq, age, chart, width, budget)
                    result["followup"] = {**details, **{k: base[k] for k in ("result_kind", "status", "diagnostic")}}
                except VerificationError as error:
                    if not _is_unresolved(error):
                        raise
                    result["followup"] = {"released": released, **_diagnostic(error)}
            return result
        worlds, size = {}, [0]
        for pin, baseline in raw_base.items():
            probe, curve = registered[pin]
            w = _predict(baseline, probe, curve, tuple(bounds), width, budget, size)
            worlds[pin] = w
            if raw_projections is not None:
                raw_projections[pin] = w.future
        kinds = {w.kind for w in worlds.values()}
        prediction = {"worlds": {name: {"dynamics": pin, **worlds[pin].prediction} for name, pin in world_laws.items()},
                      "discrimination": _discrimination(worlds, world_laws, budget)}
        if "unresolved" in kinds:
            result.update(result_kind="unresolved", diagnostic=next(
                w.prediction["diagnostic"] for w in worlds.values() if w.kind == "unresolved"))
        else:
            result["result_kind"] = OUTER if OUTER in kinds else EXACT
            prediction["reading_center_support"] = _intervals(union(pair for w in worlds.values() for pair in w.centers), budget)
            chains = dict(base.get("calibration_chains", {}))
            future_pin = acq["calibration_digest"]
            if future_pin not in wrapper["calibrations"].values() and curve_doc["format"] == proxy_calibration.CHAIN_FORMAT:
                documents = {future_pin: curve_doc}
                chains.update(calibrated_originals.calibration_chains(documents, documents.__getitem__, budget))
            if chains:
                result["calibration_chains"] = chains
        result.update(status="OPEN", originals=sorted(opened), prediction=prediction)
        canonical(result, budget.limits)
    except VerificationError as error:
        if not _is_unresolved(error):
            raise
        result.pop("prediction", None)
        result.pop("calibration_chains", None)
        result.update(**_diagnostic(error), originals=sorted(opened))
        if released is not None:
            result["followup"] = {"released": released, **_diagnostic(error)}
        return result
    if released is not None:
        try:
            details, center, measured = _read_release(released, store, reserved, acq, age, chart, width, budget)
            result["followup"] = _after_release(details, center, measured, worlds, world_laws, acq, curve_doc,
                                                 age, chart, tuple(bounds), budget, size, raw_followup)
            canonical(result, budget.limits)
        except VerificationError as error:
            if not _is_unresolved(error):
                raise
            result["followup"] = {"released": released, **_diagnostic(error)}
    return result
