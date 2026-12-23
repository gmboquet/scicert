"""Reusable numerical, observational, statistical and computational scientific methods."""
import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.types import unit_type
from scicert.numerics.rational import rational

from scicert.packages.answer_outputs import Category

NAME = "scientific_methods"
VERSION = "1.0"

# Arbitrary axis and level names may match legacy integer-valued field names.
RATIONAL_ARGUMENTS = {"stratified_decision_frame": ("axes",)}

ANSWER_OUTPUTS = {"continuum_observation": {"compatibility": Category("status", unavailable=("OPEN",))}}

# Fields are also the argument order for positional calls in the source language.
CONSTRUCTORS = {
    "acquisition_validation": ("dataset_digest", "study", "regime", "unit", "frame", "transformations"),
    "parallel_computation": ("tasks", "target", "workers"),
    "stratified_decision_frame": ("axes", "cells", "alpha", "minimum_block_gain", "maximum_winning_blocks"),
    "finite_sampling": ("law", "stream", "sample_count", "stop", "limits"),
    "finite_state_window_mean": ("model_digest", "clock_digest", "quantity", "unit", "window",
                                 "risk", "maximum_absolute_error"),
    "predictable_sequential_mean": ("protocol_digest", "stream_digest", "quantity", "output_type", "risk"),
    "guarded_transition": ("before_model_digest", "after_model_digest", "guard_digest", "target", "unit", "time",
                           "maximum_absolute_error"),
    "compartment_memory_reduction": ("model_digest", "forcing_digest", "retained", "memory_steps", "target", "unit",
                                     "window", "maximum_absolute_error"),
    "multirate_enclosure": ("model_digest", "trajectory_digest", "target", "maximum_absolute_error"),
    "first_threshold_time": ("model_digest", "trajectory_digest", "trajectory_request_digest", "state", "unit",
                             "threshold", "direction", "maximum_time_width"),
    "spatial_enclosure": ("model_digest", "data_digest", "trajectory_digest", "field", "operation", "space", "time",
                          "unit", "maximum_absolute_error"),
    "cuboid_enclosure": ("model_digest", "data_digest", "trajectory_digest", "field", "operation", "space", "time",
                         "unit", "maximum_absolute_error"),
    "rectangular_enclosure": ("model_digest", "data_digest", "trajectory_digest", "field", "operation", "space", "time",
                              "unit", "maximum_absolute_error"),
    "scheduled_dae_enclosure": ("model_digest", "trajectory_digest", "target", "unit", "maximum_absolute_error"),
    "recurrent_scheduled_dae_enclosure": ("model_digest", "trajectory_digest", "target", "unit", "maximum_absolute_error"),
    "routed_inventory": ("routing_law_digest", "forcing_schedule_digest", "field", "target", "unit", "window", "maximum_absolute_error"),
    "swept_receiver_mean": ("model_digest", "data_digest", "trajectory_digest", "pde_request_digest", "receiver_grid_digest",
                            "field", "target", "unit", "window", "maximum_absolute_error"),
    "unstructured_transfer": ("domain_digest", "source_grid_digest", "destination_grid_digest", "source_field_digest",
                              "candidate_digest", "quantity", "representation", "target", "unit", "window", "maximum_absolute_error"),
    "tetrahedral_transfer": ("domain_digest", "source_grid_digest", "destination_grid_digest", "source_field_digest",
                             "candidate_digest", "frame_digest", "epoch_digest", "quantity", "representation",
                             "target", "unit", "maximum_absolute_error"),
    "moving_grid_transfer": ("source_grid_digest", "destination_grid_digest", "source_field_digest", "candidate_digest",
                             "quantity", "representation", "target", "unit", "window", "maximum_absolute_error"),
    "continuous_history": ("model_digest", "observations_digest", "target", "target_unit"),
    "verified_history_reduction": ("low_model_digest", "high_model_digest", "observations_digest",
                                   "inference_request_digest", "target", "target_unit", "history",
                                   "maximum_absolute_error"),
    "vector_validation": ("observations_digest", "predictions_digest", "run_digest", "case", "risk"),
    "nonlinear_observation": ("observations_digest", "predictions_digest", "run_digest", "operator_digest",
                              "joint_law_digest", "case", "risk"),
    "calibrated_nonlinear_observation": ("observation_request_digest", "calibration_plan_digest", "trial_register_digest",
                                         "joint_law_digest", "regime", "risk"),
    "block_conformal_validation": ("protocol_digest", "forecasts_digest", "measurements_digest", "target", "risk"),
    "executed_block_conformal_validation": ("protocol_digest", "forecasts_digest", "measurements_digest",
                                            "model_digest", "configuration_digest", "features_digest", "target", "risk"),
    "grid_average_validation": ("grid_digest", "observations_digest", "target", "unit", "risk"),
    "grid_vector_validation": ("grid_digest", "observations_digest", "joint_law_digest", "target", "unit", "risk"),
    "continuum_observation": ("model_digest", "observations_digest", "field", "target", "unit", "risk"),
}
INFERENCE = {
    'compartment_memory_reduction',
    'continuous_history',
    'cuboid_enclosure',
    'finite_sampling',
    'finite_state_window_mean',
    'first_threshold_time',
    'guarded_transition',
    'moving_grid_transfer',
    'multirate_enclosure',
    'parallel_computation',
    'predictable_sequential_mean',
    'rectangular_enclosure',
    'recurrent_scheduled_dae_enclosure',
    'routed_inventory',
    'scheduled_dae_enclosure',
    'spatial_enclosure',
    'swept_receiver_mean',
    'tetrahedral_transfer',
    'unstructured_transfer',
    'verified_history_reduction',
}
VALIDATION = {
    'stratified_decision_frame',
    'acquisition_validation',
    'block_conformal_validation',
    'calibrated_nonlinear_observation',
    'continuum_observation',
    'executed_block_conformal_validation',
    'grid_average_validation',
    'grid_vector_validation',
    'nonlinear_observation',
    'vector_validation',
}


def check_arguments(profile, value):
    if profile == "stratified_decision_frame":
        from scicert.language.v1.decision_frame import lower
        lower(value)
        return
    if profile == "compartment_memory_reduction":
        from scicert.numerics.compartment_memory import source_arguments
        source_arguments(value)
        return
    if profile == "acquisition_validation":
        from scicert.language.v1.acquisition_source import lower
        lower(value)
        return
    if profile == "parallel_computation":
        from scicert.language.v1.task_graph import lower
        lower(value)
        return
    if profile == "finite_sampling":
        from scicert.language.v1.stochastic_source import lower
        lower(value)
        return
    if profile == "finite_state_window_mean":
        from scicert.numerics.finite_state_window import check_arguments
        check_arguments(value)
        return
    if profile == "predictable_sequential_mean":
        from scicert.evidence.predictable_sequential_study import check_arguments
        check_arguments(value)
        return
    for name in CONSTRUCTORS[profile]:
        item = value[name]
        if name.endswith("_digest"):
            require(type(item) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", item), "SCIENTIFIC_SOURCE_DIGEST")
        elif name in {"risk", "maximum_absolute_error", "maximum_time_width"}:
            number = rational(item)
            require(0 < number < 1 if name == "risk" else number >= 0, "SCIENTIFIC_TARGET_RANGE")
        elif name == "unit":
            unit_type(item)
        elif name == "window" and profile in ("moving_grid_transfer", "unstructured_transfer", "swept_receiver_mean", "routed_inventory"):
            require(type(item) is list and len(item) == 2 and rational(item[0]) < rational(item[1]), "MOVING_GRID_TIME_WINDOW")
        elif name == "space":
            operation = value["operation"]
            operations = {
                "spatial_enclosure": {"point": 1, "spatial_mean": 2},
                "rectangular_enclosure": {"point": 2, "area_mean": 4, "area_time_mean": 4},
                "cuboid_enclosure": {"point": 3, "volume_mean": 6, "volume_time_mean": 6},
            }[profile]
            require(type(operation) is str and operation in operations and type(item) is list
                    and len(item) == operations[operation], "SCIENTIFIC_SPATIAL_TARGET")
            coordinates = [rational(x) for x in item]
            require(operation == "point" or all(a < b for a,b in zip(coordinates[::2], coordinates[1::2])),
                    "SCIENTIFIC_SPATIAL_TARGET")
        elif name == "time" and value.get("operation") in ("area_time_mean", "volume_time_mean"):
            require(type(item) is list and len(item) == 2 and rational(item[0]) < rational(item[1]), "SCIENTIFIC_SPATIAL_TARGET")
        elif name in {"time", "threshold"}:
            rational(item)
        elif name == "direction" and profile == "first_threshold_time":
            require(item in ("at-or-above","at-or-below"), "SCIENTIFIC_THRESHOLD_TARGET")
        elif name == "target" and profile == "tetrahedral_transfer" and type(item) is dict:
            from scicert.numerics.tetrahedral_transfer import parse_weighted_target
            parse_weighted_target(item)
        else:
            require(type(item) is str and item.strip() == item and item, "SCIENTIFIC_TARGET_NAME")


def _file(store, key):
    require(type(key) is str and key in store, "SCIENTIFIC_ORIGINAL_REQUIRED")
    return store[key]


def _vector(v, p, request, store):
    from scicert.evidence.vector_observations import evaluate

    require(p.get("case") == v["case"] and p.get("risk") == v["risk"], "SCIENTIFIC_VECTOR_TARGET")
    run = _file(store, v["run_digest"])
    # A module can contain unrelated studies. Select this operator's byte closure
    # from the shared attachment store before invoking its exact-inventory verifier.
    sources = [p.get(k) for k in ("operator", "joint_law", "model", "configuration")]
    for raw, field in [(run, "fit_inputs"), (_file(store, p.get("operator")), "fit_inputs"),
                       (_file(store, p.get("joint_law")), "estimation_inputs")]:
        doc = decode(raw)
        require(type(doc) is dict and type(doc.get(field)) is list, "SCIENTIFIC_VECTOR_INPUTS")
        sources.extend(doc[field])
    material = {key: _file(store, key) for key in sources}
    return evaluate(_file(store, v["observations_digest"]), _file(store, v["predictions_digest"]),
                    protocol=request, expected_protocol_digest=raw_digest(request), run=run, attachments=material)


def _scheduled_dae(v, p, request, store):
    from scicert.numerics.hybrid_coupling import verify_hybrid_coupling

    endpoint = {"name": v["target"], "unit": v["unit"], "maximum_absolute_error": v["maximum_absolute_error"]}
    require(p.get("model_digest") == v["model_digest"] and p.get("endpoint") == endpoint,
            "SCIENTIFIC_DAE_TARGET")
    return verify_hybrid_coupling(_file(store, v["model_digest"]), _file(store, v["trajectory_digest"]),
                                  request=request, expected_request_digest=raw_digest(request))


def _recurrent_scheduled_dae(v, p, request, store):
    from scicert.numerics.hybrid_coupling import verify_recurrent_hybrid_coupling

    endpoint = {"name": v["target"], "unit": v["unit"], "maximum_absolute_error": v["maximum_absolute_error"]}
    require(p.get("model_digest") == v["model_digest"] and p.get("endpoint") == endpoint,
            "SCIENTIFIC_DAE_TARGET")
    return verify_recurrent_hybrid_coupling(
        _file(store, v["model_digest"]), _file(store, v["trajectory_digest"]),
        request=request, expected_request_digest=raw_digest(request))


def _spatial(v, p, request, store, profile):
    from scicert.numerics.spatial_coupling import verify_spatial_coupling

    verify = verify_spatial_coupling
    if profile == "cuboid_enclosure":
        from scicert.numerics.cuboid_coupling import verify_cuboid_coupling
        verify = verify_cuboid_coupling
    elif profile == "rectangular_enclosure":
        from scicert.numerics.rectangular_coupling import verify_rectangular_coupling
        verify = verify_rectangular_coupling
    target = {key: v[key] for key in ("field", "operation", "space", "time", "unit", "maximum_absolute_error")}
    require(p.get("model_digest") == v["model_digest"] and p.get("data_digest") == v["data_digest"]
            and p.get("target") == target, "SCIENTIFIC_SPATIAL_TARGET")
    return verify(_file(store, v["model_digest"]), _file(store, v["trajectory_digest"]),
                  data=_file(store, v["data_digest"]), request=request, expected_request_digest=raw_digest(request))


def _verified_reduction(v, p, request, store):
    from scicert.evidence import continuous_history, verified_history_reduction

    originals = ("low_model", "high_model", "observations", "inference_request")
    require(all(p.get(k) == v[k + "_digest"] for k in originals), "SCIENTIFIC_REDUCTION_SOURCE")
    files = {k: _file(store, p[k]) for k in originals}
    inference = decode(files["inference_request"])
    limits = p.get("max_abs_error")
    require(type(inference) is dict and inference.get("target") == v["target"] and
            inference.get("target_unit") == v["target_unit"] and type(limits) is dict and
            type(limits.get(v["history"])) is dict and
            limits[v["history"]].get("target") == v["maximum_absolute_error"], "SCIENTIFIC_REDUCTION_TARGET")
    try:
        report = verified_history_reduction.evaluate_verified_history_reduction(request=request, **files)
    except VerificationError as error:
        if (inference.get("format") not in (continuous_history.EXACT_REQUEST, continuous_history.BOUNDED_REQUEST)
                or error.status != "RESOURCE_LIMIT"):
            raise
        return {"format": verified_history_reduction.RESULT, "status": error.status,
                "reason": error.code, "request": raw_digest(request), **{k: p[k] for k in originals},
                "bounds": None, "inverse": None, "native_verification_established": False,
                "training_reward_eligible": False}
    return {**report, "selected_response": {"history": v["history"], "target": v["target"], "unit": v["target_unit"],
                                           "error_bound": report["bounds"][v["history"]]["target"]}}


def verify(profile, v, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    p = decode(request)
    require(type(p) is dict, "SCIENTIFIC_VERIFICATION_REQUEST")
    if profile == "stratified_decision_frame":
        from scicert.language.v1.decision_frame import evaluate
        report = evaluate(v, request)
    elif profile == "parallel_computation":
        from scicert.language.v1.task_graph import evaluate
        report = evaluate(v, store, request)
    elif profile == "compartment_memory_reduction":
        from scicert.numerics.compartment_memory import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "finite_sampling":
        from scicert.language.v1.stochastic_source import evaluate
        report = evaluate(v, request)
    elif profile == "multirate_enclosure":
        from scicert.numerics.nonlinear_coupling import verify_nonlinear_coupling

        target = p.get("endpoint", p.get("window"))
        require(type(target) is dict and target.get("name") == v["target"] and
                target.get("maximum_absolute_error") == v["maximum_absolute_error"], "SCIENTIFIC_COUPLING_TARGET")
        report = verify_nonlinear_coupling(_file(store, v["model_digest"]), _file(store, v["trajectory_digest"]),
                                           request=request, expected_request_digest=raw_digest(request))
    elif profile == "guarded_transition":
        from scicert.numerics.guarded_transition import verify_guarded_transition

        require(all(p.get(k) == v[k + "_digest"] for k in ("before_model", "after_model", "guard"))
                and p.get("final_time") == v["time"] and p.get("endpoint") ==
                {"name":v["target"], "unit":v["unit"], "maximum_absolute_error":v["maximum_absolute_error"]},
                "SCIENTIFIC_GUARDED_TARGET")
        report = verify_guarded_transition(request, expected_request_digest=raw_digest(request), attachments=store)
    elif profile == "first_threshold_time":
        from scicert.numerics.threshold_time import verify_threshold_time

        require(p.get("model") == v["model_digest"] and p.get("trajectory_request") == v["trajectory_request_digest"]
                and all(p.get(k) == v[k] for k in ("state", "unit", "threshold", "direction", "maximum_time_width")),
                "SCIENTIFIC_THRESHOLD_TARGET")
        report = verify_threshold_time(_file(store, v["model_digest"]), _file(store, v["trajectory_digest"]),
                                       trajectory_request=_file(store, v["trajectory_request_digest"]),
                                       request=request, expected_request_digest=raw_digest(request))
    elif profile == "continuous_history":
        from scicert.evidence import continuous_history

        require(p.get("target") == v["target"] and p.get("target_unit") == v["target_unit"]
                and p.get("model") == v["model_digest"] and p.get("observations") == v["observations_digest"],
                "SCIENTIFIC_HISTORY_TARGET")
        try:
            report = continuous_history.evaluate_continuous_history(_file(store, v["model_digest"]), request=request,
                                                                     observations=_file(store, v["observations_digest"]))
        except VerificationError as error:
            if (p.get("format") not in (continuous_history.EXACT_REQUEST, continuous_history.BOUNDED_REQUEST)
                    or error.status != "RESOURCE_LIMIT"):
                raise
            report_format = (continuous_history.EXACT_RESULT if p["format"] == continuous_history.EXACT_REQUEST
                             else continuous_history.BOUNDED_RESULT)
            report = {"format": report_format, "request": raw_digest(request),
                      "model": v["model_digest"], "observations": v["observations_digest"],
                      "status": error.status, "reason": error.code, "posteriors": None,
                      "native_verification_established": False, "training_reward_eligible": False}
            return {"status": error.status, "request_sha256": raw_digest(request), profile: report}
    elif profile == "scheduled_dae_enclosure":
        report = _scheduled_dae(v, p, request, store)
    elif profile == "recurrent_scheduled_dae_enclosure":
        report = _recurrent_scheduled_dae(v, p, request, store)
    elif profile in ("spatial_enclosure", "rectangular_enclosure", "cuboid_enclosure"):
        report = _spatial(v, p, request, store, profile)
    elif profile == "verified_history_reduction":
        report = _verified_reduction(v, p, request, store)
        if report["status"] == "RESOURCE_LIMIT":
            return {"status": report["status"], "request_sha256": raw_digest(request), profile: report}
    elif profile == "moving_grid_transfer":
        from scicert.numerics.moving_grid_transfer import evaluate_moving_grid_transfer

        require(all(p.get(k) == v[k+"_digest"] for k in ("source_grid", "destination_grid", "candidate"))
                and p.get("field") == v["source_field_digest"] and all(p.get(k) == v[k] for k in
                    ("quantity","representation","target","unit","window","maximum_absolute_error")), "SCIENTIFIC_MOVING_GRID_TARGET")
        report = evaluate_moving_grid_transfer(request, adopted_digest=raw_digest(request), attachments=store)
    elif profile == "routed_inventory":
        from scicert.numerics.routed_inventory import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "swept_receiver_mean":
        from scicert.numerics.swept_receiver import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "unstructured_transfer":
        from scicert.numerics.unstructured_transfer import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "tetrahedral_transfer":
        from scicert.numerics.tetrahedral_transfer import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "finite_state_window_mean":
        from scicert.numerics.finite_state_window import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "predictable_sequential_mean":
        from scicert.evidence.predictable_sequential_study import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "acquisition_validation":
        from scicert.language.v1.acquisition_source import evaluate
        report = evaluate(v, store, request)
    elif profile == "block_conformal_validation":
        from scicert.evidence.block_conformal import evaluate

        report = evaluate(v, store, request)["block_conformal"]
    elif profile == "executed_block_conformal_validation":
        from scicert.evidence.executed_block_conformal import evaluate

        report = evaluate(v, store, request)
    elif profile == "nonlinear_observation":
        from scicert.evidence.nonlinear_observation import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "calibrated_nonlinear_observation":
        from scicert.evidence.error_law_calibration import evaluate_source
        report = evaluate_source(v, store, request)
    elif profile == "continuum_observation":
        from scicert.evidence.continuum_observation import compare_continuum_observation

        require(p.get("model") == v["model_digest"] and p.get("observation") == v["observations_digest"]
                and all(p.get(k) == v[k] for k in ("field","target","risk")), "SCIENTIFIC_CONTINUUM_TARGET")
        report = compare_continuum_observation(request, adopted_digest=raw_digest(request), attachments=store)
        require(report["reference_dimension"] == v["unit"], "SCIENTIFIC_CONTINUUM_TARGET")
    elif profile == "grid_average_validation":
        from scicert.evidence.grid_observation import evaluate_grid_observation

        require(p.get("grid") == v["grid_digest"] and p.get("observation") == v["observations_digest"]
                and p.get("target") == v["target"] and p.get("risk") == v["risk"], "SCIENTIFIC_GRID_TARGET")
        report = evaluate_grid_observation(request, adopted_digest=raw_digest(request), attachments=store)
        require(report["chart"]["type"]["dimension"] == v["unit"], "SCIENTIFIC_GRID_TARGET")
    elif profile == "grid_vector_validation":
        from scicert.evidence.grid_observation import JOINT_REQUEST, evaluate_grid_observation

        require(p.get("format") == JOINT_REQUEST
                and all(p.get(key) == v[key + "_digest"] for key in ("grid", "observations", "joint_law"))
                and all(p.get(key) == v[key] for key in ("target", "risk")), "SCIENTIFIC_GRID_VECTOR_TARGET")
        report = evaluate_grid_observation(request, adopted_digest=raw_digest(request), attachments=store)
        require(report["chart"]["type"]["dimension"] == v["unit"], "SCIENTIFIC_GRID_VECTOR_TARGET")
    else:
        require(profile == "vector_validation", "SCIENTIFIC_UNSUPPORTED_CONSTRUCTOR")
        report = _vector(v, p, request, store)
    # Each report has its own precision, compatibility or rejection semantics.
    # Only an independent qualification decision can establish intended-use adequacy.
    return {"status": "OPEN", "request_sha256": raw_digest(request), profile: report}
