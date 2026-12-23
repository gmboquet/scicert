"""First inclusive threshold attainment of a fitted continuous coupled state on a finite window."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import closed_intervals, continuous_forward, coupled_history as flow
from ..numerics.threshold_time import _first_nonnegative
from . import calibrated_originals, coupled_history, coupled_horizon_mean, finite_world_measurements as model
from .dissipative_window_mean import fit_request, project_objective


REQUEST = "scicert-coupled-threshold-passage-request/1"
RESULT = "scicert-coupled-threshold-passage-result/1"


class _Workspace:
    """Account for endpoint forms and optional LP certificates retained across the whole study."""

    def __init__(self, budget):
        self.budget = budget
        self.nodes = self.bytes = 0

    def retain(self, numbers, entries=1):
        self.nodes += entries
        self.bytes += 48 * entries
        for number in numbers:
            self.nodes += 1
            self.bytes += 48 + (number.numerator.bit_length() + number.denominator.bit_length() + 15) // 8
        self.budget.tick()
        require(self.nodes <= self.budget.limits.nodes and self.bytes <= self.budget.limits.bytes,
                "RESOURCE_LIMIT", "Combined threshold endpoint forms and projection certificates")


class _Endpoints:
    def __init__(self, window, workspace):
        self.window = window
        self.workspace = workspace
        self.laws = {}

    def collect(self, pin):
        require(pin not in self.laws, "COUPLED_THRESHOLD_DUPLICATE_LAW")
        spans, forms = [], {}
        self.laws[pin] = spans, forms

        def add(step, left, right, first, last, error):
            self.workspace.retain((left, right, error))
            if left not in forms:
                self.workspace.retain(first.values())
                forms[left] = first
            self.workspace.retain(last.values())
            forms[right] = last
            spans.append((step, left, right, error))

        return self.window[0], self.window[1], add


def _wire_interval(a, b, budget):
    return [flow._wire(a, budget), flow._wire(b, budget)]


def _signed(pair, threshold, above, error, budget):
    lo, hi = pair
    if above:
        a, b = budget.fraction(lo - threshold), budget.fraction(hi - threshold)
    else:
        a, b = budget.fraction(threshold - hi), budget.fraction(threshold - lo)
    return budget.fraction(a - error), budget.fraction(b + error)


def _multiplier(coefficients, source, budget):
    """Return k when the new nonconstant objective vector is exactly k times the source."""
    budget.tick(len(coefficients) + 1)
    if coefficients == source:
        return flow.ONE
    if any(bool(x) != bool(y) for x, y in zip(coefficients, source, strict=True)):
        return None
    pivot = next((i for i, x in enumerate(source) if x), None)
    if pivot is None:
        return None
    factor = budget.fraction(coefficients[pivot] / source[pivot])
    return factor if all(x == budget.fraction(factor * y) for x, y in zip(coefficients, source, strict=True)) else None


def _scaled_value(value, original_offset, offset, factor, budget):
    return budget.fraction(offset + budget.fraction(factor * budget.fraction(value - original_offset)))


def _scaled_projection(source, original_offset, offset, factor, budget):
    """Transform nominal extrema on the identical prior and each identical fitted branch."""
    magnitude = abs(factor)
    sides = ("lower", "upper") if factor > 0 else ("upper", "lower")

    def rescale(certificate):
        result = {}
        for side, old_side in zip(("lower", "upper"), sides, strict=True):
            value, point, dual = certificate[old_side]
            value = _scaled_value(value, original_offset, offset, factor, budget)
            if magnitude != 1:
                # Each dual bounds a signed objective. Swapping the extrema for a negative
                # multiplier lets both sets of original nonnegative weights scale by |k|.
                dual = tuple(budget.fraction(magnitude * weight) for weight in dual)
            result[side] = (value, point, dual)
        return result, (result["lower"][0], result["upper"][0])

    prior, prior_interval = rescale(source["prior_projection"])
    branches = []
    for branch in source["branches"]:
        budget.tick()
        certificate, interval = rescale(branch["projection"])
        branches.append({**branch, "projection": certificate, "interval": interval})
    # A dated target's published intervals may include its own measurement/model radius.
    # The passage objective uses only nominal endpoint extrema before the step error is added.
    return {"prior_projection": prior, "prior_interval": prior_interval, "branches": branches,
            "conditioned_intervals": closed_intervals.union(b["interval"] for b in branches),
            "channels": source["channels"], "exclusions": source["exclusions"]}


@dataclass(frozen=True)
class _EndpointProjection:
    constant: Fraction
    coefficients: tuple
    hull: tuple
    projection: dict | None


def _project_endpoint(material, axes, form, budget, workspace, for_replay, previous, dated):
    constant = form.get(0, flow.ZERO)
    coefficients = tuple(form.get(j, flow.ZERO) for j in range(1, len(axes) + 1))
    if previous is not None and constant == previous.constant and coefficients == previous.coefficients:
        return previous
    projection = hull = None
    if any(coefficients):
        for basis in (previous, dated):
            if basis is None:
                continue
            try:
                factor = _multiplier(coefficients, basis.coefficients, budget)
                if factor is not None:
                    if for_replay:
                        projection = _scaled_projection(basis.projection, basis.constant, constant, factor, budget)
                    ends = basis.hull if factor > 0 else reversed(basis.hull)
                    hull = tuple(_scaled_value(v, basis.constant, constant, factor, budget) for v in ends)
                    break
            except VerificationError as error:
                # An optional multiplier or its scaled dual may exceed the arithmetic bound
                # even though directly solving the new objective has a smaller certificate.
                if error.code != "ARITHMETIC_LIMIT":
                    raise
    if hull is None:
        projection = project_objective(material, axes, constant, coefficients, flow.ZERO, budget)
        values = projection["conditioned_intervals"]
        require(values, "COUPLED_THRESHOLD_EMPTY_PROJECTION")
        hull = values[0][0], values[-1][1]
    if for_replay:
        workspace.retain(coefficients)
        certificates = chain((projection["prior_projection"],), (b["projection"] for b in projection["branches"]))
        for cert in certificates:
            for value, point, weights in cert.values():
                workspace.retain(chain((value,), point, weights))
    return _EndpointProjection(constant, coefficients, hull, projection if for_replay else None)


def _envelopes(material, axes, mesh, threshold, above, byte_count, budget, workspace, projections, *, keep_forms=False):
    spans, forms = mesh
    require(spans, "COUPLED_THRESHOLD_EMPTY_WINDOW")
    rows = []
    earliest = guaranteed = last_time = None
    previous = basis = None
    old, fit = material[1], material[3]
    # The dated projection may include a nonzero target radius. Only its certified
    # nominal branch endpoints transform into extrema of a new affine objective.
    branches = fit["branches"]
    require(branches, "COUPLED_THRESHOLD_EMPTY_PROJECTION")
    budget.tick(len(branches))
    dated = _EndpointProjection(old.constant, old.coefficients,
                                (min(b["projection"]["lower"][0] for b in branches),
                                 max(b["projection"]["upper"][0] for b in branches)), fit)
    for step, left, right, radius in spans:
        budget.tick()
        intervals = []
        for at in (left, right):
            if at != last_time:
                form = forms[at] if keep_forms else forms.pop(at)
                projected = _project_endpoint(material, axes, form, budget, workspace,
                                              projections is not None, basis, dated)
                previous = projected.hull
                if any(projected.coefficients):
                    basis = projected
                if projections is not None:
                    projections[at] = (projected.constant, projected.coefficients, projected.projection)
                last_time = at
            intervals.append(previous)
        first, last = intervals
        a, b = _signed(first, threshold, above, radius, budget), _signed(last, threshold, above, radius, budget)
        if earliest is None:
            earliest = _first_nonnegative(a[1], b[1], left, right, budget=budget)
        if guaranteed is None:
            guaranteed = _first_nonnegative(a[0], b[0], left, right, budget=budget)
        record = {"step": step, "start": flow._wire(left, budget), "end": flow._wire(right, budget),
                  "solver_error": flow._wire(radius, budget), "nominal_start": _wire_interval(*first, budget),
                  "nominal_end": _wire_interval(*last, budget), "signed_start": _wire_interval(*a, budget),
                  "signed_end": _wire_interval(*b, budget)}
        byte_count += len(canonical(record, budget.limits)) + 1
        require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Combined threshold passage envelopes")
        rows.append(record)
    require(guaranteed is None or earliest is not None and earliest <= guaranteed, "COUPLED_THRESHOLD_ENVELOPE_ORDER")
    return rows, earliest, guaranteed, byte_count


def _summary(cases, budget):
    active = [(fit, early, sure) for fit, early, sure in cases if fit != "excluded"]
    inhabited = [(early, sure) for fit, early, sure in active if fit == "inhabited"]
    fit = "inhabited" if inhabited else "unresolved" if active else "excluded"
    early = min((e for _, e, _ in active if e is not None), default=None)
    bounds = None
    if fit != "inhabited":
        passage = fit
    elif early is None:
        passage = "no-attainment"
    elif all(sure is not None for _, _, sure in active):
        passage = "attainment-enclosed"
        bounds = _wire_interval(early, max(sure for _, _, sure in active), budget)
    elif any(sure is not None for _, sure in inhabited) and any(e is None for e, _ in inhabited):
        passage = "mixed-attainment"
    else:
        passage = "unresolved"
    return {"fit_status": fit, "passage_status": passage, "first_attainment_time_bounds": bounds,
            "earliest_possible_time_lower_bound": flow._wire(early, budget) if early is not None else None}


def _evaluate(selected, q, level, originals, result, budget, materials, observer):
    wrapper, ref, axes, window, scale, offset = coupled_horizon_mean._study(selected, q["window"], originals, result, budget,
                                                                          subwindow=True)
    guard = q["guard"]
    require(guard["unit"] == result["unit"], "COUPLED_THRESHOLD_GUARD")
    threshold = budget.fraction(budget.fraction(level * scale) + offset)
    above = guard["direction"] == "at-or-above"
    result["canonical_threshold"] = flow._wire(threshold, budget)
    fit = fit_request(selected, q["steps"], budget)
    result["fit_request_sha256"] = raw_digest(fit)
    workspace = _Workspace(budget)
    capture = _Endpoints(window, workspace)
    raw = {}
    child = coupled_history.evaluate_source(selected, originals.opened, fit, budget=budget, raw_projections=raw,
                                            target_segments=capture.collect)
    result["fit_finding_sha256"] = raw_digest(canonical(child, budget.limits))
    projections = {}
    if materials is not None:
        materials.update(child=child, raw=raw, projections=projections)
    if "diagnostic" in child:
        d = child["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    roster = result["registered_worlds"]
    require(child["format"] == coupled_history.SET_BOUNDS_RESULT and child["request_sha256"] == result["fit_request_sha256"]
            and child["steps"] == q["steps"] and all(child[k] == v for k, v in selected.items())
            and all(child[k] == result[k] for k in ("physical_model", "target_coordinate", "calibrations"))
            and child["originals"] == sorted(originals.documents) and raw.keys() == capture.laws.keys() == set(roster.values())
            and {n: row["dynamics"] for n, row in child["worlds"].items()} == roster, "COUPLED_THRESHOLD_FIT_ROSTER")
    calibrated_originals.inherit_calibration_chains(result, child, wrapper["calibrations"])
    result["reading_error_bounds"], byte_count = coupled_history.reading_errors(child, ref, wrapper, budget)
    if observer is not None:
        # project_study supplies the same original physical prior to every law.
        prior = next(iter(raw.values()))[0]
        observer.dated_fit(axes, prior, ref["probes"]["channels"], child["ode_traces"], workspace)
    segments, cases, by_law = {}, {}, {}
    for name, pin in roster.items():
        budget.tick()
        if pin not in by_law:
            material = raw[pin] if materials is not None else raw.pop(pin)
            mesh = capture.laws.pop(pin)
            endpoints = {} if materials is not None else None
            if endpoints is not None:
                projections[pin] = endpoints
            status = child["attainment_by_world"][name]["physical_fit_status"]
            if material[3]["conditioned_intervals"]:
                require(status in ("attained", "unresolved"), "COUPLED_THRESHOLD_FIT_STATUS")
                fit_status = "inhabited" if status == "attained" else "unresolved"
                keep_forms = observer is not None and observer.mesh_capture is not None
                rows, early, sure, byte_count = _envelopes(
                    material, axes, mesh, threshold, above, byte_count, budget, workspace, endpoints, keep_forms=keep_forms)
                if keep_forms:
                    observer.mesh_capture(pin, early, mesh, rows, threshold, above)
            else:
                require(status in ("excluded", "individually-attainable-jointly-incompatible"), "COUPLED_THRESHOLD_FIT_STATUS")
                rows, fit_status, early, sure = [], "excluded", None, None
            if observer is not None:
                observer.passage_roots(pin, early, sure, axes, material)
            segments[pin] = rows
            case = fit_status, early, sure
            by_law[pin] = case, {"dynamics": pin, **_summary([case], budget)}
        cases[name] = by_law[pin][1]
    summary = _summary([case for case, _ in by_law.values()], budget)
    passage = summary["passage_status"]
    kind = {"excluded": "empty-world-class", "unresolved": "unresolved"}.get(passage, "model-conditional-passage")
    result.update(**summary, worlds=cases, segments_by_law=segments, result_kind=kind)


def evaluate_source(value, store, request, *, budget=None, materials=None, _observer=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("coupled_threshold_passage", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "COUPLED_THRESHOLD_REQUEST")
    selected = {k: value[k] for k in ("model_digest", "target_id")}
    result = {"format": RESULT, **selected, "request_sha256": raw_digest(request), "unit": None, "time_unit": "s",
              "time_datum": None, "reading_error_bounds": None, "fit_request_sha256": None, "fit_finding_sha256": None,
              "kernel_checked": False, "training_reward_eligible": False}
    originals = None
    try:
        q = decode(request, budget.limits)
        model._fields(q, ("format", "model_digest", "target_id", "steps", "window", "guard"))
        require(q["format"] == REQUEST and all(q[k] == v for k, v in selected.items()), "COUPLED_THRESHOLD_REQUEST")
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096 and type(q["window"]) is dict,
                "COUPLED_THRESHOLD_REQUEST")
        model._fields(q["guard"], ("direction", "threshold", "unit"))
        require(model._name(q["guard"]["unit"]) and q["guard"]["direction"] in ("at-or-above", "at-or-below"),
                "COUPLED_THRESHOLD_GUARD")
        level = continuous_forward._number(q["guard"]["threshold"], budget)
        result.update(steps=q["steps"], window=q["window"], guard=q["guard"], time_datum=q["window"].get("time_datum"))
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="COUPLED_THRESHOLD")
        _evaluate(selected, q, level, originals, result, budget, materials, _observer)
        result.update(status="OPEN", originals=sorted(originals.documents))
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("calibration_chains", None)
        return {**result, "worlds": None, "segments_by_law": None, "first_attainment_time_bounds": None,
                "earliest_possible_time_lower_bound": None, "canonical_threshold": None, "fit_status": "unresolved",
                "passage_status": "unresolved", "result_kind": "unresolved", "status": error.status,
                "diagnostic": error.diagnostic(), "originals": sorted(originals.documents) if originals is not None else []}
