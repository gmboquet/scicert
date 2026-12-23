"""Terminal state enclosure for one reset at first threshold attainment in a fitted ODE history."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import affine_projection, closed_intervals, continuous_forward, coupled_history as flow
from . import coupled_threshold_passage as passage, finite_world_measurements as model


REQUEST = "scicert-coupled-guarded-response-request/1"
RESULT = "scicert-coupled-guarded-response-result/1"


def passage_request(q, budget):
    """Canonical original passage question, before applying the terminal response."""
    return canonical({"format": passage.REQUEST, **{k: q[k] for k in ("model_digest", "target_id", "steps", "window", "guard")}},
                     budget.limits)


@dataclass(frozen=True)
class _Response:
    gain: Fraction
    offset: Fraction
    rate: Fraction

    def at(self, state, duration, budget):
        reset = budget.fraction(budget.fraction(self.gain * state) + self.offset)
        return budget.fraction(reset + budget.fraction(self.rate * duration))


def _read(q, selected, budget):
    model._fields(q, ("format", "model_digest", "target_id", "steps", "window", "guard", "response"))
    require(q["format"] == REQUEST and all(q[k] == v for k, v in selected.items())
            and type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_GUARDED_REQUEST")
    guard, window, response = q["guard"], q["window"], q["response"]
    model._fields(window, ("lower", "upper", "time_unit", "time_datum"))
    model._fields(guard, ("direction", "unit", "threshold"))
    model._fields(response, ("unit", "time_unit", "reset_scale", "reset_offset", "rate_per_second"))
    require(model._name(response["unit"]) and response["unit"] == guard["unit"]
            and response["time_unit"] == window["time_unit"] == "s"
            and guard["direction"] in ("at-or-above", "at-or-below"), "COUPLED_GUARDED_RESPONSE")
    start, end = (continuous_forward._number(window[k], budget) for k in ("lower", "upper"))
    require(start < end, "COUPLED_HORIZON_MEAN_WINDOW")
    level = continuous_forward._number(guard["threshold"], budget)
    reset = _Response(*(continuous_forward._number(response[k], budget) for k in ("reset_scale", "reset_offset", "rate_per_second")))
    return start, end, level, reset


def _wire(band, budget):
    return None if band is None else [flow._wire(x, budget) for x in band]


class _Pretrigger:
    """Check dated probe ages on the physical prior shared by all original laws."""

    def __init__(self, cutoff, budget, replay, fit_capture=None, mesh_capture=None):
        self.cutoff = cutoff
        self.budget = budget
        self.ages = {}
        self.roots = {}
        self.constrained = set()
        self.certificates = {} if replay else None
        self.fit_capture = fit_capture
        self.mesh_capture = mesh_capture

    def _project(self, rows, dimension, form, workspace):
        cert = affine_projection.project(rows, dimension, *form, budget=self.budget)
        lo, hi = cert["lower"][0], cert["upper"][0]
        require(hi <= self.cutoff, "COUPLED_GUARDED_READING_TIME",
                "The registered physical prior permits a fitted reading after the switch window starts")
        if self.certificates is not None:
            for value, point, weights in cert.values():
                workspace.retain(chain((value,), point, weights))
        return _wire((lo, hi), self.budget), cert if self.certificates is not None else None

    def dated_fit(self, axes, prior, probes, traces, workspace):
        require(traces, "COUPLED_GUARDED_WORLD_ROSTER")
        first = next(iter(traces.values()))["channels"]
        require(first.keys() == probes.keys(), "COUPLED_GUARDED_WORLD_ROSTER")
        box_ages = {name: channel["age_bounds"] for name, channel in first.items()}
        bounds = dict(box_ages)
        by_form = {}
        axis_order = dict.fromkeys(axes)
        rows = None
        for name, band in box_ages.items():
            self.budget.tick()
            if closed_intervals.endpoint(band[1]) <= self.cutoff:
                continue
            # The original measurement age declaration contains the box.
            # The projected rows contain only the original prior inequalities.
            if rows is None:
                rows = tuple(prior.values())
            form = continuous_forward._form(probes[name]["age"], axis_order, self.budget)
            if form not in by_form:
                by_form[form] = self._project(rows, len(axes), form, workspace)
            bounds[name], certificate = by_form[form]
            self.constrained.add(name)
            if self.certificates is not None:
                self.certificates[name] = certificate
        bounds_size = len(canonical(bounds, self.budget.limits))
        age_bytes = 0
        for pin, trace in traces.items():
            channels = trace["channels"]
            if channels is not first:
                self.budget.tick(len(channels))
                require(channels.keys() == probes.keys() and
                        all(channel["age_bounds"] == box_ages[name] for name, channel in channels.items()),
                        "COUPLED_GUARDED_SHARED_PROBE_AGE")
            age_bytes += len(canonical(pin, self.budget.limits)) + bounds_size + 3
            require(age_bytes <= self.budget.limits.bytes, "BYTE_LIMIT", "Fitted probe ages across original dynamics")
            self.ages[pin] = bounds

    def passage_roots(self, pin, early, sure, axes, material):
        self.roots[pin] = early, sure
        if self.fit_capture is not None:
            self.fit_capture(pin, axes, material)


def _terminal(regions, inhabited, budget):
    if not inhabited:
        return {"terminal_bounds": None, "terminal_regions": None}
    require(regions, "COUPLED_GUARDED_PASSAGE_BOUNDS")
    budget.tick(len(regions))
    components = [_wire(band, budget) for band in regions]
    return {"terminal_bounds": [components[0][0], components[-1][1]], "terminal_regions": components}


def _branches(rows, early, sure, start, end, level, signed_scale, reset, budget):
    result = {"immediate": None, "delayed": None, "no_hit": None}
    if not rows:
        return result
    first_low, first_high = map(closed_intervals.endpoint, rows[0]["signed_start"])
    last_low, last_high = map(closed_intervals.endpoint, rows[-1]["signed_end"])

    # A signed margin is a canonical difference from the threshold. The chart offset
    # cancels against that of the adopted threshold in both guard directions.
    def display(margin):
        return budget.fraction(level + budget.fraction(margin / signed_scale))

    if first_high >= 0:
        duration = budget.fraction(end - start)
        a, b = (reset.at(display(x), duration, budget) for x in (max(flow.ZERO, first_low), first_high))
        result["immediate"] = min(a, b), max(a, b)
    latest = end if sure is None else sure
    if first_low < 0 and early is not None and latest > start:
        # Continuity gives exact equality to the level for any strictly later first hit.
        a, b = (reset.at(level, budget.fraction(end - t), budget) for t in (early, latest))
        result["delayed"] = min(a, b), max(a, b)
    if sure is None:
        require(last_low < 0, "COUPLED_GUARDED_PASSAGE_BOUNDS")
        a, b = display(last_low), display(min(flow.ZERO, last_high))
        result["no_hit"] = min(a, b), max(a, b)
    return result


def _summarize(finding, roots, start, end, level, reset, result, budget):
    _, scale, _ = unit(finding["target_coordinate"]["chart"], budget)
    signed_scale = scale if finding["guard"]["direction"] == "at-or-above" else -scale
    roster = finding["registered_worlds"]
    require(set(roster.values()) == roots.keys() == finding["segments_by_law"].keys(),
            "COUPLED_GUARDED_WORLD_ROSTER")
    by_law, regions, terminals, worlds = {}, {}, {}, {}
    for pin, rows in finding["segments_by_law"].items():
        budget.tick()
        early, sure = roots[pin]
        branches = _branches(rows, early, sure, start, end, level, signed_scale, reset, budget)
        by_law[pin] = {branch: _wire(bounds, budget) for branch, bounds in branches.items()}
        regions[pin] = closed_intervals.union(band for band in branches.values() if band is not None)
        require(bool(regions[pin]) == bool(rows), "COUPLED_GUARDED_PASSAGE_BOUNDS")
    for name, pin in roster.items():
        budget.tick()
        original = finding["worlds"][name]
        fit = original["fit_status"]
        require(original["dynamics"] == pin and (fit == "excluded") == (not regions[pin]),
                "COUPLED_GUARDED_WORLD_ROSTER")
        if pin not in terminals:
            terminals[pin] = _terminal(regions[pin], fit == "inhabited", budget)
        worlds[name] = {"dynamics": pin, "fit_status": fit, "passage_status": original["passage_status"],
                        **terminals[pin]}
    fit = finding["fit_status"]
    combined = closed_intervals.union(band for bands in regions.values() for band in bands)
    result.update(worlds=worlds, branches_by_law=by_law, fit_status=fit, passage_status=finding["passage_status"],
                  **_terminal(combined, fit == "inhabited", budget),
                  result_kind={"inhabited": "outer-enclosure", "excluded": "empty-world-class", "unresolved": "unresolved"}[fit])


def evaluate_source(value, store, request, *, budget=None, materials=None, _passage_roots=None, _fit_capture=None, _mesh_capture=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("coupled_guarded_response", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "COUPLED_GUARDED_REQUEST")
    selected = {k: value[k] for k in ("model_digest", "target_id")}
    result = {"format": RESULT, **selected, "request_sha256": raw_digest(request), "unit": None, "time_unit": "s",
              "time_datum": None, "fit_request_sha256": None, "fit_finding_sha256": None, "passage_request_sha256": None,
              "passage_finding_sha256": None, "originals": [], "reading_error_bounds": None,
              "kernel_checked": False, "training_reward_eligible": False}
    try:
        q = decode(request, budget.limits)
        start, end, level, reset = _read(q, selected, budget)
        result.update(steps=q["steps"], window=q["window"], guard=q["guard"], response=q["response"],
                      time_datum=q["window"]["time_datum"])
        pretrigger = _Pretrigger(start, budget, materials is not None, _fit_capture, _mesh_capture)
        original = passage_request(q, budget)
        result["passage_request_sha256"] = raw_digest(original)
        finding = passage.evaluate_source(selected, store, original, budget=budget, materials=materials, _observer=pretrigger)
        if materials is not None:
            materials.update(passage_request=original, passage_finding=finding, prior_age_projections=pretrigger.certificates)
        for k in ("physical_model", "target_coordinate", "target_state", "unit", "registered_worlds", "calibrations",
                  "fit_request_sha256", "fit_finding_sha256", "reading_error_bounds", "originals", "calibration_chains"):
            if k in finding:
                result[k] = finding[k]
        result["passage_finding_sha256"] = raw_digest(canonical(finding, budget.limits))
        if finding["unit"] is not None:
            require(q["response"]["unit"] == finding["unit"], "COUPLED_GUARDED_RESPONSE_UNIT")
        if "diagnostic" in finding:
            diagnostic = finding["diagnostic"]
            raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
        _summarize(finding, pretrigger.roots, start, end, level, reset, result, budget)
        result.update(status="OPEN", reading_age_bounds=pretrigger.ages)
        if pretrigger.constrained:
            result["prior_constrained_reading_ages"] = sorted(pretrigger.constrained)
        canonical(result, budget.limits)
        if _passage_roots is not None:
            _passage_roots.update(pretrigger.roots)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("calibration_chains", None)
        result.pop("prior_constrained_reading_ages", None)
        return {**result, "status": error.status, "diagnostic": error.diagnostic(), "result_kind": "unresolved",
                "passage_status": "unresolved", "fit_status": "unresolved", "terminal_bounds": None, "terminal_regions": None, "worlds": None,
                "branches_by_law": None, "reading_age_bounds": None}
