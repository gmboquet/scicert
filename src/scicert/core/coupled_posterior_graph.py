"""Replay a typed probability bound or evidence comparison from a coupled physical posterior."""
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require


PROFILE = "coupled-posterior/v1"
CLAIM = "scicert-native-coupled-posterior-claim/1"
_PREFIX = "NATIVE_GRAPH_COUPLED"
_OPERATOR = "measurement_inference.coupled_history_posterior"
_JOINT_OPERATOR = "measurement_inference.calibration_mixture_posterior"
JOINT_FORECAST_RELATION = "forecasts-from-joint-chronology-fit/v1"
_JOINT_FIT = "NATIVE_GRAPH_JOINT_CHRONOLOGY_FIT"


def _operator(request_format):
    from ..evidence import calibration_chronology_refinement, calibration_mixture_posterior, coupled_posterior_refinement

    if request_format in (calibration_mixture_posterior.CHRONOLOGY_REQUEST, calibration_mixture_posterior.CHRONOLOGY_JOINT_REQUEST,
                          calibration_chronology_refinement.REQUEST):
        return _JOINT_OPERATOR
    if request_format == coupled_posterior_refinement.REQUEST:
        return "measurement_inference." + coupled_posterior_refinement.OPERATOR
    return _OPERATOR


def _quantity(spec, request):
    from ..language.v1 import answer_reference_profiles as profiles
    from ..packages import measurement_inference as measurement
    from ..packages.answer_outputs import AttainableBounds, Category, Enclosure, reference_endpoint

    require(type(request) is dict and type(spec) is dict and type(spec.get("output")) is str, _PREFIX + "_QUANTITY")
    output = spec["output"]
    operator = _operator(request.get("format"))
    receipt_format, flags = profiles.check_requested(operator, output, request)
    descriptor = measurement.ANSWER_OUTPUTS[operator.rsplit(".", 1)[1]].get(output)
    if isinstance(descriptor, Category):
        require(spec.keys() == {"output", "value"} and (spec["value"] is None or spec["value"] in descriptor.available),
                _PREFIX + "_QUANTITY")
        if spec["value"] is not None:
            flags += profiles.assessable_flags(operator, output, request["format"])
        return descriptor, receipt_format, flags
    if isinstance(descriptor, AttainableBounds):
        require(spec.keys() == {"output", "unit", "intervals", "result_kind"} and spec["unit"] == "1",
                _PREFIX + "_QUANTITY")
        intervals, kind = spec["intervals"], spec["result_kind"]
        if kind == "exact":
            require(type(intervals) is list and len(intervals) == 1
                    and type(intervals[0]) is list and len(intervals[0]) == 2
                    and 0 <= reference_endpoint(intervals[0][0]) <= reference_endpoint(intervals[0][1]) <= 1,
                    _PREFIX + "_BOUNDS")
        elif kind == "zero-evidence":
            require(intervals == [], _PREFIX + "_BOUNDS")
        else:
            require(kind in ("bounded", "unresolved", "positivity-unresolved") and intervals is None, _PREFIX + "_BOUNDS")
        if intervals is not None:
            flags += profiles.assessable_flags(operator, output, request["format"])
        return descriptor, receipt_format, flags
    require(isinstance(descriptor, Enclosure), _PREFIX + "_QUANTITY")
    fields = {"output", "unit", "bounds", "result_kind"}
    if descriptor.member_slot:
        fields.add(descriptor.member_slot)
        descriptor.selected_member(spec)
    if descriptor.secondary_slot:
        fields.add(descriptor.secondary_slot)
        descriptor.secondary_member(spec)
    require(spec.keys() == fields and spec["unit"] == descriptor.unit
            and type(spec["result_kind"]) is str and spec["result_kind"], _PREFIX + "_QUANTITY")
    bounds = spec["bounds"]
    if bounds is not None:
        require(type(bounds) is dict and bounds.keys() == {"lower", "upper"}
                and 0 <= reference_endpoint(bounds["lower"]) <= reference_endpoint(bounds["upper"]) <= 1,
                _PREFIX + "_BOUNDS")
        if output == "planned_brier_improvement":
            require(4 * reference_endpoint(bounds["upper"]) <= 1, _PREFIX + "_BOUNDS")
        if output == "planned_balanced_accuracy":
            require(2 * reference_endpoint(bounds["lower"]) >= 1, _PREFIX + "_BOUNDS")
        flags += profiles.assessable_flags(operator, output, request["format"])
    return descriptor, receipt_format, flags


def _project(descriptor, spec, finding):
    if descriptor.kind == "category":
        return {"output": spec["output"], "value": descriptor.read(finding, slot=spec)}
    if descriptor.kind == "interval_set":
        return {"output": spec["output"], "unit": "1", "intervals": descriptor.read(finding),
                "result_kind": finding[descriptor.result_kind_field]}
    phase = finding.get(descriptor.phase) if descriptor.phase else finding
    require(type(phase) is dict and descriptor.field in phase, _PREFIX + "_PROJECTION")
    kind = phase.get(descriptor.result_kind_field or "result_kind")
    require(type(kind) is str and kind, _PREFIX + "_PROJECTION")
    member = {}
    if descriptor.member_slot:
        name = descriptor.selected_member(spec)
        roster, values = finding.get(descriptor.roster_field), phase[descriptor.field]
        require(type(roster) is dict and name in roster and
                (values is None or (type(values) is dict and name in values)), _PREFIX + "_ROSTER")
        member[descriptor.member_slot] = name
    if descriptor.secondary_slot:
        name = descriptor.secondary_member(spec)
        roster_name = descriptor.secondary_roster
        if isinstance(roster_name, tuple):
            collection, field = roster_name
            roster = finding.get(collection)
            key = member[descriptor.member_slot]
            require(type(roster) is dict and type(roster.get(key)) is dict, _PREFIX + "_ROSTER")
            roster = roster[key].get(field)
        else:
            roster = finding.get(roster_name)
        require(type(roster) is dict and name in roster, _PREFIX + "_ROSTER")
        member[descriptor.secondary_slot] = name
    value = descriptor.read(finding, slot=spec)
    require(kind not in ("unresolved", "zero-evidence") or value["bounds"] is None, _PREFIX + "_PROJECTION")
    return {"output": spec["output"], "result_kind": kind, **member, **value}


def replay(node, source, claim, attachments, installation, budget):
    """Bind the requested projection and original roster before checking the fresh per-input proof."""
    from .native_evidence_graph import _checked_source_receipt, _posterior_inputs
    from ..evidence import coupled_history
    from ..language.v1 import answer_reference_profiles as profiles, coupled_history_native as flow, coupled_posterior_native
    from ..language.v1.answer_reference_native import _proof_file
    from ..language.v1.ast import LanguageError
    from ..language.v1.scientific import bind_source

    require(node.get("profile") == PROFILE, _PREFIX + "_PROFILE")
    adopted, request, evidence, modules = _posterior_inputs(
        node, claim, attachments, budget, claim_format=CLAIM, code_prefix=_PREFIX, extra_fields=("quantity",))
    doc = decode(request, budget.limits)
    require(type(doc) is dict and type(doc.get("format")) is str, _PREFIX + "_REQUEST")
    descriptor, native_format, flags = _quantity(adopted["quantity"], doc)
    operator = _operator(doc["format"])
    driver = coupled_posterior_native
    binding_fields = ("model_digest", "target_id")
    if operator == _JOINT_OPERATOR:
        from ..evidence import calibration_chronology_posterior as joint_chronology
        from ..language.v1.joint_identification_native import calibration_mixture_driver

        driver = calibration_mixture_driver(doc["format"])
        binding_fields = ("protocol_digest", "target_id")
        if "future_reading" in doc:
            flags += profiles.recipe(operator, "future_reading_probability", doc["format"])[1]
        if joint_chronology.JOINT_QUERY in doc:
            flags += profiles.recipe(operator, "joint_future_reading_probability", doc["format"])[1]
        if joint_chronology.ORDER_QUERY in doc:
            flags += profiles.recipe(operator, "first_before_second", doc["format"])[1]
        if "prior_family" in doc:
            flags += profiles.recipe(operator, "family_status", doc["format"])[1]
        if "probability_range_query" in doc:
            flags += profiles.recipe(operator, "probability_range_status", doc["format"])[1]
    elif operator != _OPERATOR:
        from ..language.v1 import coupled_posterior_refinement_native as driver
    if doc["format"] in coupled_history.PLANNED_FORMATS:
        flags += profiles.recipe(_OPERATOR, "planned_brier_improvement", doc["format"])[1]
        if doc["format"] == coupled_history.PLANNED_COMPARISON_REQUEST:
            flags += profiles.recipe(_OPERATOR, "planned_balanced_accuracy", doc["format"])[1]
    elif doc["format"] == coupled_history.COMPARISON_REQUEST:
        flags += profiles.recipe(_OPERATOR, "world_comparison_status", doc["format"])[1]
    elif doc["format"] == coupled_history.CENSORED_REQUEST:
        flags += profiles.recipe(_OPERATOR, "coarsened_target_probability", doc["format"])[1]
    if doc["format"] in (coupled_history.JOINT_FORECAST_REQUEST, coupled_history.CHRONOLOGY_JOINT_REQUEST):
        flags += profiles.recipe(_OPERATOR, "joint_future_reading_probability", doc["format"])[1]
        if doc["format"] == coupled_history.CHRONOLOGY_JOINT_REQUEST and doc.get("report_temporal_order") is True:
            flags += profiles.recipe(_OPERATOR, "first_before_second", doc["format"])[1]

    try:
        selected = bind_source(source, dependencies=modules).binding(adopted["binding"])
        require(selected.category == "inference" and selected.profile == operator
                and selected.language_source_sha256 == node["source_sha256"]
                and selected.module_lock_sha256 == adopted["module_lock_sha256"], _PREFIX + "_SOURCE")
        value = selected.value
        require(all(doc.get(key) == value[key] for key in binding_fields), _PREFIX + "_REQUEST")
        code, audits, finding, lock = driver.render_study(
            selected, request, adopted["request_sha256"], evidence, budget)
        require(type(finding) is dict and finding.get("status") == "OPEN" and "diagnostic" not in finding
                and finding.get("format") == profiles.result_format(operator, doc["format"])
                and all(finding.get(k) == value[k] for k in binding_fields)
                and finding.get("originals") == sorted(evidence), _PREFIX + "_STUDY")

        result = {"format": CLAIM, "binding": selected.name, "request_sha256": finding["request_sha256"],
                  "module_lock_sha256": lock, "finding_sha256": raw_digest(canonical(finding, budget.limits)),
                  "quantity": _project(descriptor, adopted["quantity"], finding)}
        require(result == adopted, "NATIVE_GRAPH_CLAIM_BINDING")
        if operator != _OPERATOR:
            theorem = f"{driver.NAMESPACE}.{driver.ORIGINAL_THEOREM}"
        else:
            suffix = ("originalChronologyPosterior" if doc["format"] in coupled_history.CHRONOLOGY_FORMATS
                      else "originalCoupledPosterior")
            theorem = f"{flow.NAMESPACE}.{suffix}"
        require(theorem in audits, _PREFIX + "_ORIGINAL_THEOREM")
        with _proof_file(installation) as path:
            receipt = driver.certify_rendered(
                source, binding=selected.name, adopted_digest=adopted["request_sha256"], installation=installation,
                proof_path=path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    except LanguageError as error:
        raise VerificationError(error.code, error.message, node["node_id"]) from error

    _checked_source_receipt(node, receipt, result, finding, lock, native_format, flags, code, audits, _PREFIX + "_RECEIPT")
    return result, receipt


def joint_forecast_requests(forecast, fitted, attachments, budget):
    """Require a forecast to extend the identical original fitted request."""
    from ..evidence import calibration_chronology_refinement as refined, calibration_mixture_posterior as mixture
    from ..evidence import coupled_history
    from ..evidence.calibration_chronology_posterior import JOINT_QUERY
    from .native_evidence_graph import _attachment_digests

    a, b = (_attachment_digests(node) for node in (forecast, fitted))
    require("request" in a and "request" in b and forecast["source_sha256"] == fitted["source_sha256"],
            _JOINT_FIT + "_SOURCE")
    a_pin, b_pin = a.pop("request"), b.pop("request")
    require(a == b, _JOINT_FIT + "_MATERIALS")
    issued = decode(attachments[forecast["node_id"]][a_pin], budget.limits)
    reference = decode(attachments[fitted["node_id"]][b_pin], budget.limits)
    require(type(issued) is dict, _JOINT_FIT + "_FORECAST")
    query_and_fit_format = {
        mixture.CHRONOLOGY_REQUEST: ("future_reading", mixture.CHRONOLOGY_REQUEST),
        refined.REQUEST: ("future_reading", refined.REQUEST),
        mixture.CHRONOLOGY_JOINT_REQUEST: (JOINT_QUERY, mixture.CHRONOLOGY_REQUEST),
        coupled_history.CHRONOLOGY_JOINT_REQUEST: (JOINT_QUERY, coupled_history.CHRONOLOGY_REQUEST),
    }
    request_format = issued.get("format")
    require(type(request_format) is str and request_format in query_and_fit_format, _JOINT_FIT + "_FORECAST")
    query, fit_format = query_and_fit_format[request_format]
    require(type(issued.get(query)) is dict, _JOINT_FIT + "_FORECAST")
    restricted = {key: value for key, value in issued.items() if key != query}
    # The physical mode roster assesses the same original clock by default.
    # The joint forecast version has an explicit switch for that assessment.
    if request_format == coupled_history.CHRONOLOGY_JOINT_REQUEST and "report_temporal_order" in restricted:
        require(restricted.pop("report_temporal_order") is True, _JOINT_FIT + "_FORECAST")
        fit_format = coupled_history.MODE_ROSTER_REQUEST
    restricted["format"] = fit_format
    require(canonical(reference, budget.limits) == canonical(restricted, budget.limits), _JOINT_FIT + "_REQUEST")


def _overlap(left, right, budget):
    from ..numerics.closed_intervals import endpoint

    budget.tick()
    if left is None or right is None:
        return
    if isinstance(left, dict):
        require(type(right) is dict and left.keys() == right.keys(), _JOINT_FIT + "_CONTEXT")
        for key in left:
            _overlap(left[key], right[key], budget)
        return
    lo, hi = map(endpoint, left)
    a, b = map(endpoint, right)
    require(max(lo, a) <= min(hi, b), _JOINT_FIT + "_INCONSISTENT_BOUNDS")


def _check_physical_fit(issued, base, budget):
    from ..evidence import coupled_history
    from ..evidence.coupled_chronology_mixture import ORDER_MASS_FIELDS

    ordered = "temporal_order" in issued
    fit_format = coupled_history.MODE_ROSTER_RESULT if ordered else coupled_history.CHRONOLOGY_RESULT
    require(base["format"] == fit_format, _JOINT_FIT + "_SCOPE")
    fields = (
        "model_digest", "physical_model", "target_id", "calibrations", "chronology_prior",
        "originals", "simulation_digests", "measurement_digests", "calibration_digests",
        "law", "steps", "target_coordinate", "target_event", "nuisance_axes",
        "withheld_channels", "instruments", "probe_age_bounds_seconds", "propagated_error_bounds", "ode_traces",
    )
    require(all(issued[key] == base[key] for key in fields)
            and issued.get("calibration_chains") == base.get("calibration_chains")
            and issued["withheld_observations_used_in_likelihood"] is False
            and base["withheld_observations_used_in_likelihood"] is False
            and issued["histories"].keys() == base["histories"].keys(), _JOINT_FIT + "_CONTEXT")
    for name, before in base["histories"].items():
        budget.tick()
        after = issued["histories"][name]
        require(before["dynamics"] == after["dynamics"]
                and before["component_masses"].keys() == after["component_masses"].keys(),
                _JOINT_FIT + "_CONTEXT")
        for key in ("evidence", "event_mass", "complement_mass"):
            _overlap(before[key], after[key], budget)
        for label, component in before["component_masses"].items():
            predicted = after["component_masses"][label]
            require(component["prior_mass"] == predicted["prior_mass"], _JOINT_FIT + "_WINDOW")
            for key in ("evidence", "event", "complement"):
                _overlap(component[key], predicted[key], budget)
            if ordered:
                for key in ORDER_MASS_FIELDS:
                    _overlap(before["component_order_masses"][label][key],
                             after["component_order_masses"][label][key], budget)

    probability_fields = ("evidence", "target_event_probability", "world_probabilities")
    if ordered:
        clock_fields = ("first", "second", "second_minus_first_seconds", "clock")
        require(all(issued["temporal_order"][key] == base["temporal_order"][key] for key in clock_fields),
                _JOINT_FIT + "_CONTEXT")
        probability_fields += tuple(field for _, field in coupled_history.ORDER_FIELDS)
        _overlap(base["temporal_order_probabilities_over_priors"],
                 issued["temporal_order_probabilities_over_priors"], budget)
    require(issued["posteriors"].keys() == base["posteriors"].keys(), _JOINT_FIT + "_PRIOR_ROSTER")
    for prior, before in base["posteriors"].items():
        after = issued["posteriors"][prior]
        require(before["prior"] == after["prior"], _JOINT_FIT + "_REQUEST")
        for key in probability_fields:
            _overlap(before[key], after[key], budget)


def _physical_mode_forecasts(finding, budget):
    from fractions import Fraction

    from ..numerics.closed_intervals import endpoint
    from ..numerics.rational import conditional_probability_band, format_q

    prior = finding["chronology_prior"]
    histories = finding["histories"]
    scenarios = {}
    mass_fields = ("evidence", "event", "complement")
    zero = Fraction(0)
    for scenario, posterior in finding["posteriors"].items():
        modes = scenarios[scenario] = {}
        for mode in prior["windows"]:
            budget.tick()
            bounds = dict.fromkeys(mass_fields, (zero, zero))
            for world, world_prior in posterior["prior"].items():
                budget.tick()
                weight = budget.fraction(endpoint(world_prior) * endpoint(prior["world_weights"][world][mode]))
                if not weight:
                    continue
                # These source masses already condition the original uniform
                # draw on the named window. Weight each by its registered
                # world and mode probabilities before normalizing.
                masses = histories[world]["component_joint_future_reading_masses"][mode]
                require(type(masses) is dict, _JOINT_FIT + "_WINDOW")
                for key, (current_lower, current_upper) in bounds.items():
                    lower, upper = map(endpoint, masses[key])
                    bounds[key] = (
                        budget.fraction(current_lower + budget.fraction(weight * lower)),
                        budget.fraction(current_upper + budget.fraction(weight * upper)),
                    )

            lower, upper = bounds["evidence"]
            probability = None
            status = "ZERO_EVIDENCE" if upper == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
            if lower > 0:
                status = "BOUNDED"
                probability = [
                    format_q(budget.fraction(value))
                    for value in conditional_probability_band(bounds["event"], bounds["complement"])
                ]
            modes[mode] = {
                "evidence": [format_q(lower), format_q(upper)], "status": status,
                "joint_future_reading_probability": probability,
            }
    canonical(scenarios, budget.limits)
    return scenarios


def joint_forecast_dependency(forecast, fitted, dependency_id, budget):
    """Check fitted quantities from both replays in their shared original context."""
    from ..evidence import calibration_mixture_posterior as mixture, coupled_history
    from ..evidence.calibration_chronology_posterior import (
        JOINT_PROBABILITY, JOINT_QUERY, ORDER_MASSES, ORDER_QUERY, probability_fields,
    )
    from ..evidence.calibration_chronology_refinement import PHASES, RESULT as REFINED_RESULT
    from ..language.v1.calibration_chronology_native import RECTANGLE_CLAIM

    a, b = (node["native_receipt"] for node in (forecast, fitted))
    issued, base = a["finding"], b["finding"]
    require(a["binding"] == b["binding"] and a["module_lock_sha256"] == b["module_lock_sha256"]
            and "future_reading" not in base and JOINT_QUERY not in base, _JOINT_FIT + "_SCOPE")
    link = {
        "dependency_id": dependency_id, "forecast_node": forecast["node_id"], "fitted_node": fitted["node_id"],
        "fitted_request_sha256": b["adopted_request_sha256"], "forecast_request_sha256": a["adopted_request_sha256"],
        "physical_model_sha256": base["physical_model"], "target_id": base["target_id"],
    }
    if issued["format"] == coupled_history.CHRONOLOGY_JOINT_RESULT:
        require(forecast["native_result"]["quantity"]["output"] == JOINT_PROBABILITY
                and a.get("original_chronology_component_joint_forecast_masses_kernel_checked") is True,
                _JOINT_FIT + "_SCOPE")
        _check_physical_fit(issued, base, budget)
        return {
            **link, "model_sha256": base["model_digest"],
            "forecast_by_chronology_mode": {
                "basis": "host-weighted-replayed-component-masses/v1",
                "by_prior": _physical_mode_forecasts(issued, budget),
            },
        }
    if issued["format"] == mixture.CHRONOLOGY_JOINT_RESULT:
        output, flag, fitted_format = JOINT_PROBABILITY, RECTANGLE_CLAIM, mixture.CHRONOLOGY_RESULT
    else:
        require(issued["format"] in (mixture.CHRONOLOGY_RESULT, REFINED_RESULT), _JOINT_FIT + "_SCOPE")
        output, flag, fitted_format = (
            "future_reading_probability", "original_joint_chronology_forecast_kernel_checked", issued["format"],
        )
    require(forecast["native_result"]["quantity"]["output"] == output
            and a.get(flag) is True and base["format"] == fitted_format, _JOINT_FIT + "_SCOPE")
    fields = ("protocol_digest", "physical_model", "target_id", "calibrations", "worlds", "chronology",
              "chronology_modes", "common_target", "common_measurements", "originals", "law", "event", "withheld_channels")
    if base["format"] == REFINED_RESULT:
        require(all(issued["mesh_inputs"][phase][k] == base["mesh_inputs"][phase][k]
                    for phase in PHASES for k in ("steps", "propagated_error_bounds")), _JOINT_FIT + "_CONTEXT")
    else:
        fields += ("steps", "propagated_error_bounds")
    require(all(issued[key] == base[key] for key in fields)
            and issued.get("prior_family") == base.get("prior_family"), _JOINT_FIT + "_CONTEXT")

    mass_fields = ("evidence", "event_mass", "complement_mass", *(ORDER_MASSES if ORDER_QUERY in base else ()))
    for label in base["calibrations"]:
        for world in base["worlds"]:
            for mode in base["chronology_modes"]:
                budget.tick()
                left, right = (f["component_masses"][label][world][mode] for f in (issued, base))
                require(left["prior_volume_fraction"] == right["prior_volume_fraction"]
                        and (left["conditional_masses"] is None) == (right["conditional_masses"] is None),
                        _JOINT_FIT + "_WINDOW")
                if left["conditional_masses"] is not None:
                    for key in mass_fields:
                        _overlap(left["conditional_masses"][key], right["conditional_masses"][key], budget)

    require(issued["posteriors"].keys() == base["posteriors"].keys(), _JOINT_FIT + "_PRIOR_ROSTER")
    for prior, before in base["posteriors"].items():
        budget.tick()
        after = issued["posteriors"][prior]
        require(before["prior"] == after["prior"], _JOINT_FIT + "_REQUEST")
        for key in ("evidence", *probability_fields(base)):
            _overlap(before[key], after[key], budget)
    if "prior_family" in base:
        _overlap(issued["family_evidence"], base["family_evidence"], budget)
        for field in probability_fields(base):
            key = "family_" + field
            _overlap(issued[key], base[key], budget)
    return {**link, "protocol_sha256": base["protocol_digest"]}
