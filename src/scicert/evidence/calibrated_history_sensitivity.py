"""Compare attainable targets across registered structural alternatives for one observed study."""
from dataclasses import dataclass

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import closed_intervals, continuous_forward
from ..numerics.closed_intervals import intersection as _intersection
from ..packages.evidence import original_bytes
from . import affine_worlds, calibrated_proxy_history as calibrated, finite_world_measurements as model, forward_worlds


PROTOCOL = "scicert-calibrated-history-alternatives/1"
REQUEST = "scicert-calibrated-history-sensitivity-request/1"
RESULT = "scicert-calibrated-history-sensitivity-result/1"
COUPLED_PROTOCOL = "scicert-calibrated-history-alternatives/2"
COUPLED_REQUEST = "scicert-calibrated-history-sensitivity-request/2"
COUPLED_RESULT = "scicert-calibrated-history-sensitivity-result/2"
EXACT = "exact-attainable-set"
OUTER = "outer-enclosure"


class _Originals:
    def __init__(self, store, request, budget):
        self.store = store
        self.budget = budget
        self.documents = {}
        self.aliases = {}
        self.roles = {}
        self.byte_count = 0
        self.roles[raw_digest(request)] = "request"
        self.roles[raw_digest(canonical(decode(request, budget.limits), budget.limits))] = "request"

    def document(self, pin):
        self.budget.tick()
        require(type(pin) is str, "SENSITIVITY_ORIGINAL")
        if pin not in self.documents:
            raw = original_bytes(self.store, pin, error_code="SENSITIVITY_ORIGINAL", nonempty=True)
            self.byte_count += len(raw)
            require(self.byte_count <= self.budget.limits.bytes, "BYTE_LIMIT", "Structural alternative originals")
            doc = decode(raw, self.budget.limits)
            self.aliases[pin] = raw_digest(canonical(doc, self.budget.limits))
            self.documents[pin] = doc
        return self.documents[pin]

    def adopt(self, pin, role):
        doc = self.document(pin)
        for identity in (pin, self.aliases[pin]):
            require(self.roles.setdefault(identity, role) == role, "SENSITIVITY_ORIGINAL_ROLE_ALIAS")
        return doc


def _contract(wrapper, target_id, originals, budget):
    ref, kind, observations, bounds, readings, curves = calibrated.read_study(
        wrapper, target_id, originals.document, budget)
    originals.adopt(wrapper["physical_model"], "physical-model")
    for pin in readings:
        originals.adopt(pin, "reading")
    for pin in set(wrapper["calibrations"].values()):
        originals.adopt(pin, "calibration")

    probe = ref["probes"]["target"]
    model._fields(probe, ("state", "support", "time_datum", "age", "structural_error"))
    age_offset, age_coefficients = continuous_forward._form(probe["age"], bounds, budget)
    age_bounds = continuous_forward._age_range(age_offset, age_coefficients, bounds, budget)
    coefficients = {axis: affine_worlds._wire_fraction(q, budget)
                    for axis, q in zip(bounds, age_coefficients, strict=True) if q}
    coord = ref["target_coordinate"]
    target = {"target_id": target_id, "canonical_meaning": coord["canonical_meaning"],
              "unit_type": coord["chart"]["type"], "state": probe["state"], "support": probe["support"],
              "time_datum": probe["time_datum"], "time_unit": "s",
              "age": {"constant": affine_worlds._wire_fraction(age_offset, budget), "coefficients": coefficients}}
    measurements = {}
    for name, channel in sorted(ref["channels"].items()):
        reading = originals.document(channel["source"])
        measurements[name] = {k: channel[k] for k in ("source", "quantity", "support")}
        measurements[name].update(unit_type=channel["unit"]["type"], time_datum=reading["time_datum"],
                                  time_unit=reading["time_unit"])
    laws = {e["dynamics"] for e in ref["worlds"].values()}
    for pin in sorted(laws):
        originals.adopt(pin, "dynamics")
    return target, measurements, age_bounds, (ref, kind, observations, bounds, curves, laws)


@dataclass
class _Bounds:
    lower: list
    upper: list | None

    def wire(self, budget):
        return {"attainable_lower_bound": forward_worlds.wire_intervals(self.lower, budget),
                "attainable_upper_bound": None if self.upper is None else forward_worlds.wire_intervals(self.upper, budget),
                "exact": self.upper is not None and self.lower == self.upper}


def _any_each(sets, budget):
    lower_parts, upper_parts = [], []
    any_unknown = False
    every_lo = every_hi = None
    for bounds in sets:
        budget.tick(1 + len(bounds.lower))
        lower_parts.extend(bounds.lower)
        every_lo = bounds.lower if every_lo is None else _intersection(every_lo, bounds.lower, budget)
        if bounds.upper is None:
            # An unknown upper contributes the whole line to an intersection.
            any_unknown = True
        else:
            budget.tick(1 + len(bounds.upper))
            upper_parts.extend(bounds.upper)
            every_hi = bounds.upper if every_hi is None else _intersection(every_hi, bounds.upper, budget)
    return (_Bounds(closed_intervals.union(lower_parts), None if any_unknown else closed_intervals.union(upper_parts)),
            _Bounds(every_lo, every_hi))


def _outside(left, right, budget):
    """Find a rational point in the left set outside the closed right set, including interior gaps."""
    if right is None:
        return None
    j = 0
    for a, b in left:
        budget.tick()
        while j < len(right) and right[j][1] < a:
            budget.tick()
            j += 1
        if j == len(right) or a < right[j][0]:
            return a
        if right[j][1] < b:
            end = min(b, right[j + 1][0]) if j + 1 < len(right) else b
            return budget.fraction((right[j][1] + end) / 2)
    return None


def _contains(intervals, value, budget):
    for lo, hi in intervals:
        budget.tick()
        if value < lo:
            return False
        if value <= hi:
            return True
    return False


def _bounds(finding, budget):
    if finding["result_kind"] == "unresolved":
        return _Bounds([], None), {}
    attained = {}
    for name, world in sorted(finding["worlds"].items()):
        budget.tick()
        if world["result_kind"] == EXACT:
            pieces = world["identified_target_intervals"]
            budget.tick(len(pieces))
            attained[name] = closed_intervals.components(pieces)
    lower = closed_intervals.union(interval for pieces in attained.values() for interval in pieces)
    field = "identified_target_intervals" if finding["result_kind"] == EXACT else "target_enclosure_intervals"
    budget.tick(len(finding[field]))
    return _Bounds(lower, closed_intervals.components(finding[field])), attained


def _physical_groups(alternatives, cache, budget, method_key="trajectory_reduction"):
    """Combine bounds from numerical methods for each original physical wrapper."""
    members = {}
    for name, method in alternatives.items():
        members.setdefault(method["model_digest"], []).append(name)
    bounds, reports = {}, {}
    for pin, names in sorted(members.items()):
        methods = sorted({alternatives[name][method_key] for name in names})
        fits = [cache[pin, method][0][0] for method in methods]
        if len(fits) == 1:
            physical = fits[0]
        else:
            any_fit, every_fit = _any_each(fits, budget)
            physical = _Bounds(any_fit.lower, every_fit.upper)
            require(_outside(physical.lower, physical.upper, budget) is None, "SENSITIVITY_INCONSISTENT_REDUCTIONS")
        bounds[pin] = physical
        reports[pin] = {"alternatives": names, **physical.wire(budget)}
    return bounds, reports


def _contrast(cases, any_set, every_set, budget):
    value = _outside(any_set.lower, every_set.upper, budget)
    if value is None:
        identical = any_set.upper is not None and any_set.upper == every_set.lower
        return ("identical-attainable-sets" if identical else "inconclusive"), None
    attained = excluded = world_name = None
    for name, (bounds, worlds) in cases.items():
        if attained is None and _contains(bounds.lower, value, budget):
            attained = name
            world_name = next(w for w, support in worlds.items() if _contains(support, value, budget))
        if excluded is None and bounds.upper is not None and not _contains(bounds.upper, value, budget):
            excluded = name
        if attained is not None and excluded is not None:
            break
    require(attained is not None and excluded is not None, "SENSITIVITY_CONTRAST")
    return "demonstrated-difference", {"value": affine_worlds._wire_fraction(value, budget),
                                      "attainable_in": attained, "attaining_world": world_name,
                                      "excluded_in": excluded}


def evaluate_source(value, store, request, *, budget=None, findings=None, raw_projections=None):
    """Compare the same target and dated originals across registered model and method selections."""
    from ..packages.measurement_inference import check_arguments

    check_arguments("calibrated_history_sensitivity", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    q = decode(request, budget.limits)
    model._fields(q, ("format", "protocol_digest", "target_id"))
    require(q["format"] in (REQUEST, COUPLED_REQUEST) and all(q[k] == value[k] for k in ("protocol_digest", "target_id")),
            "SENSITIVITY_REQUEST")
    coupled = q["format"] == COUPLED_REQUEST
    from . import calibrated_originals
    if coupled:
        from . import coupled_calibration_sensitivity, coupled_history
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="SENSITIVITY")
        case_store = originals.opened
        method_key, case_format = "steps", coupled_history.SET_BOUNDS_REQUEST
        evaluate_case, case_bounds = coupled_history.evaluate_source, coupled_calibration_sensitivity.case_bounds
    else:
        originals = _Originals(store, request, budget)
        case_store = store
        method_key, case_format = "trajectory_reduction", calibrated.REQUEST
        evaluate_case, case_bounds = calibrated.evaluate_source, _bounds
    result = {"format": COUPLED_RESULT if coupled else RESULT, "protocol_digest": q["protocol_digest"],
              "target_id": q["target_id"], "request_sha256": raw_digest(request),
              "reported_units": "canonical-registered-target-coordinate",
              "scope": "Set comparison conditional on the named structural alternatives and the shared original readings.",
              "probabilities_pooled": False, "empirical_qualification_established": False,
              "causal_identification_established": False, "kernel_checked": False, "training_reward_eligible": False}
    try:
        protocol = originals.adopt(q["protocol_digest"], "protocol")
        fields = {"format", "target_id", "alternatives"}
        if coupled:
            fields.add("physical_model")
        model._fields(protocol, fields)
        selections = protocol["alternatives"]
        require(protocol["format"] == (COUPLED_PROTOCOL if coupled else PROTOCOL) and protocol["target_id"] == q["target_id"]
                and type(selections) is dict and len(selections) >= 2 and all(model._name(n) for n in selections),
                "SENSITIVITY_PROTOCOL")
        if coupled:
            require(len(selections) <= 64, "SENSITIVITY_PROTOCOL")
            originals.adopt(protocol["physical_model"], "physical-model")
            result["physical_model"] = protocol["physical_model"]
        common = None
        models = {}
        for _, selection in sorted(selections.items()):
            model._fields(selection, ("model_digest", method_key))
            pin, method = selection["model_digest"], selection[method_key]
            admitted = (type(method) is int and 1 <= method <= 4096 if coupled else
                        method in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION))
            require(type(pin) is str and admitted, "SENSITIVITY_ALTERNATIVE")
            if pin not in models:
                wrapper = originals.adopt(pin, "wrapper")
                if coupled:
                    require(type(wrapper) is dict and wrapper.get("physical_model") == protocol["physical_model"],
                            "SENSITIVITY_INCOMPARABLE_STUDIES")
                target, measurements, age, study = _contract(wrapper, q["target_id"], originals, budget)
                if common is None:
                    common = target, measurements
                require((target, measurements) == common, "SENSITIVITY_INCOMPARABLE_STUDIES")
                models[pin] = (wrapper["physical_model"], age, study)
        result.update(common_target=common[0], common_measurements=common[1])
        if coupled:
            admitted = coupled_calibration_sensitivity.admit(models, originals, budget)
            equivalents = coupled_calibration_sensitivity.representation_equivalences(models, admitted, budget)
            if equivalents:
                result["calibration_representation_equivalences"] = equivalents

        cache, cases, alternatives = {}, {}, {}
        retained_bytes = 0
        exhausted = False
        for name, selection in sorted(selections.items()):
            budget.tick()
            pin, method = selection["model_digest"], selection[method_key]
            key = pin, method
            if key not in cache:
                physical, age, study = models[pin]
                v = {"model_digest": pin, "target_id": q["target_id"]}
                case_request = canonical({"format": case_format, **v, method_key: method}, budget.limits)
                raw = {} if raw_projections is not None else None
                finding = evaluate_case(v, case_store, case_request, budget=budget, raw_projections=raw)
                if not coupled and finding["result_kind"] == "unresolved" and finding["status"] != "RESOURCE_LIMIT":
                    # A failed coverage obligation on one world must not hide a malformed original law on a later world.
                    ref, kind, observations, bounds, curves, laws = study
                    for law in sorted(laws):
                        calibrated.responses_for(originals.document(law), ref, bounds, observations, curves, kind,
                                                 method, budget)
                bounds, attained = case_bounds(finding, budget)
                finding_bytes = canonical(finding, budget.limits)
                exhausted |= finding["status"] == "RESOURCE_LIMIT"
                report = {**selection, "physical_model": physical,
                          "modeled_target_age_bounds": forward_worlds.wire_intervals([age], budget)[0],
                          "finding_sha256": raw_digest(finding_bytes),
                          "result_kind": finding["result_kind"], "verification_status": finding["status"],
                          **bounds.wire(budget)}
                if "diagnostic" in finding:
                    report["diagnostic"] = finding["diagnostic"]
                # Every distinct fit contributes to one common material budget, including during native replay.
                retained_bytes += len(finding_bytes)
                require(retained_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Structural alternative findings")
                cache[key] = (bounds, attained), report, finding if findings is not None else None, raw
            cases[name], alternatives[name], finding, raw = cache[key]
            if findings is not None:
                findings[name] = finding
            if raw_projections is not None:
                raw_projections[name] = raw

        by_wrapper = {}
        for pin, (_, _, study) in models.items():
            documents = dict(study[4].values())
            by_wrapper[pin] = calibrated_originals.calibration_chains(documents, documents.__getitem__, budget)
        if any(by_wrapper.values()):
            result["calibration_chains_by_wrapper"] = by_wrapper
            result["calibration_chains"] = {curve: order for curves in by_wrapper.values() for curve, order in curves.items()}

        groups, group_reports = _physical_groups(alternatives, cache, budget, method_key)
        any_set, every_set = _any_each(groups.values(), budget)
        if len(groups) == 1 and not exhausted:
            contrast_status, witness, basis = "identical-attainable-sets", None, "same-original-physical-wrapper"
        else:
            contrast_status, witness = _contrast(cases, any_set, every_set, budget)
            if exhausted and contrast_status == "identical-attainable-sets":
                contrast_status = "inconclusive"
            basis = "inconclusive" if contrast_status == "inconclusive" else "attainable-set-bounds"
        if witness is not None:
            require(alternatives[witness["attainable_in"]]["model_digest"] !=
                    alternatives[witness["excluded_in"]]["model_digest"], "SENSITIVITY_INCONSISTENT_REDUCTIONS")
        unknown_groups = {pin for pin, physical in groups.items() if physical.upper is None}
        exact = all(physical.lower == physical.upper for physical in groups.values())
        resource_limited = [n for n, r in alternatives.items() if r["verification_status"] == "RESOURCE_LIMIT"]
        result.update(status="RESOURCE_LIMIT" if exhausted else "OPEN",
                      result_kind="unresolved" if unknown_groups or exhausted else EXACT if exact else OUTER,
                      alternatives=alternatives, physical_groups=group_reports, any_alternative=any_set.wire(budget),
                      every_alternative=every_set.wire(budget), sensitivity_status=contrast_status,
                      sensitivity_witness=witness, sensitivity_basis=basis, resource_limited_alternatives=resource_limited,
                      comparison_credit_eligible=not exhausted and not unknown_groups and contrast_status != "inconclusive",
                      originals=sorted(originals.documents))
        if exhausted:
            result["diagnostic"] = alternatives[resource_limited[0]]["diagnostic"]
        elif unknown_groups:
            result["diagnostic"] = next(r["diagnostic"] for r in alternatives.values() if r["model_digest"] in unknown_groups)
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        # The shared work limit can prevent the comparison itself, independently of a single alternative's fit.
        result.pop("alternatives", None)
        result.pop("physical_groups", None)
        result.pop("calibration_representation_equivalences", None)
        unknown = {"attainable_lower_bound": [], "attainable_upper_bound": None, "exact": False}
        return {**result, "status": error.status, "result_kind": "unresolved",
                "any_alternative": unknown, "every_alternative": unknown,
                "sensitivity_status": "inconclusive", "sensitivity_witness": None, "sensitivity_basis": "inconclusive",
                "comparison_credit_eligible": False,
                "originals": sorted(originals.documents), "diagnostic": error.diagnostic()}
