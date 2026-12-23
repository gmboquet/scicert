"""Source-bound composition of coupled physics, observations and identification.

The profile recomputes every supporting certificate and the maps between them.
It establishes only a model-conditional development contract: source premises,
empirical validation, native replay and scientific reward remain separate.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..core.measures import unit
from ..numerics.multirate_coupling import verify_multirate_coupling
from ..numerics.rational import format_q, rational
from .chronology_inference import verify_chronology_inference
from .chronology_observations import (
    MEASUREMENT_RECORD, _canonical_acquisition_attachment, verify_chronology_observations,
)
from .fossil_observations import verify_fossil_observations
from .historical_identification import verify_historical_identification
from . import scientific_chain_discriminators, scientific_chain_forcing
from .measurement_context import DATED_CHANNEL_FORMAT, label
from .statistical_procedures import _digest, _fields


SCIENTIFIC_CHAIN_FORMAT = "scicert-scientific-chain/0.1"
ALL_MEASUREMENTS = "all-dated-and-fossil-records/v1"
ALL_MEASUREMENTS_WITH_CLIMATE_PROXY = "all-dated-fossil-and-climate-proxy-records/v1"
MEASUREMENT_BINDINGS = {ALL_MEASUREMENTS, ALL_MEASUREMENTS_WITH_CLIMATE_PROXY}
_MAX_DEPENDENCY_EDGES = 256
_UNCERTAINTY_CHANNELS = {
    "numerical", "closure", "chronology", "measurement", "sampling", "structural",
}
_REWARD_SCOPES = {
    "model-conditional-scientific-feedback/v1",
    "empirical-scientific-discovery/v1",
    "production-decision/v1",
    "training-reward/v1",
}


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _document_digest(value: Any) -> str:
    return raw_digest(canonical(value))


def _state_reference(value: Any, stage_count: int) -> tuple[int, int]:
    value = _fields(value, {"stage_index", "micro_state_index"}, "FORCING_STATE_REFERENCE")
    stage, micro = value["stage_index"], value["micro_state_index"]
    require(type(stage) is int and type(micro) is int, "FORCING_STATE_REFERENCE")
    require(0 <= stage < stage_count, "FORCING_STATE_REFERENCE")
    return stage, micro


def _mapped_interval(interval: dict[str, Fraction], scale: Fraction,
                     offset: Fraction) -> dict[str, Fraction]:
    endpoints = [scale * interval[name] + offset for name in ("lower", "upper")]
    return {"lower": min(endpoints), "upper": max(endpoints)}


def _climate_proxy(proxy, held_out, model_time, horizon, attachments, *, propagated_forcing):
    code = "SCIENTIFIC_CLIMATE_PROXY"
    fields = {"support", "time_unit", "reading_unit", "model_unit", "acquisition_attachment"}
    require(type(proxy) is dict and fields <= proxy.keys() <= fields | {"age_window"}, code)
    require(label(proxy["support"]) and proxy["time_unit"] == "s", code + "_CONTEXT")
    reading_kind, reading_scale, reading_offset = unit(proxy["reading_unit"])
    model_kind, model_scale, model_offset = unit(proxy["model_unit"])
    require(reading_kind == model_kind, code + "_UNIT")
    # Compare an affine coordinate for the centre and a difference for the
    # error radius. The temperature origin must agree even for different charts.
    model_value = rational(held_out["observed_value"])
    model_error = rational(held_out["observation_error"])
    reading = (model_value * model_scale + model_offset - reading_offset) / reading_scale
    radius = model_error * model_scale / reading_scale
    window = None
    if "age_window" in proxy:
        require(propagated_forcing, code + "_WINDOW_REQUIRES_PROPAGATION")
        age = proxy["age_window"]
        require(type(age) is list and len(age) == 2, code + "_AGE_WINDOW")
        lower, upper = map(rational, age)
        require(rational(horizon["start"]) <= lower <= upper <= rational(horizon["end"]),
                code + "_AGE_WINDOW")
        window = (lower, upper)
    else:
        age = [format_q(model_time), format_q(model_time)]
    expected = {
        "format": DATED_CHANNEL_FORMAT, "channel": held_out["observation_id"],
        "quantity": held_out["proxy_type"], "support": proxy["support"],
        "time_unit": proxy["time_unit"], "time_datum": horizon["source_digest"],
        "age": age, "unit": proxy["reading_unit"],
        "value": format_q(reading), "absolute_error": format_q(radius),
    }
    ref = proxy["acquisition_attachment"]
    require(type(ref) is dict and ref.get("representation") == MEASUREMENT_RECORD, code + "_ORIGINAL_REQUIRED")
    ids = _canonical_acquisition_attachment(ref, attachments, code + "_ORIGINAL", expected)
    record = {
        "role": "climate-proxy", "record_id": held_out["observation_id"], "partition": "withheld",
        "content_digests": list(ids), "measurement_values_replayed": True, "measurement": expected,
        "model_unit": proxy["model_unit"], "observed_model_interval": {
            "lower": model_value - model_error, "upper": model_value + model_error,
        },
    }
    return record, window


def verify_scientific_chain(
    value: Any, *, attachments: Mapping[str, bytes] | None = None, require_measurements: bool = False,
    require_climate_proxy: bool = False, geolean_report: dict | None = None,
) -> dict[str, Any]:
    """Reverify a complete investigation and all cross-certificate bindings."""
    source_fields = {
        "format", "request", "coupled_physics", "chronology_observations",
        "fossil_observations", "historical_identification", "dependency_edges",
        "scale_maps", "uncertainties", "reward",
    }
    require(type(value) is dict and source_fields <= value.keys() <= source_fields | {"climate_proxy"},
            "SCIENTIFIC_CHAIN_FIELDS")
    require(value["format"] == SCIENTIFIC_CHAIN_FORMAT, "SCIENTIFIC_CHAIN_FORMAT")
    fields = {
        "request_id", "source_digest", "study_sampling", "target_id",
        "target_horizon", "maximum_useful_width",
    }
    request = value["request"]
    require(type(request) is dict and fields <= set(request) <= fields | {
        "measurement_binding", "forcing_propagation", "discriminator_propagation",
    }, "SCIENTIFIC_REQUEST_FIELDS")
    propagated_forcing = "forcing_propagation" in request
    if propagated_forcing:
        method = request["forcing_propagation"]
        require(type(method) is str and method in scientific_chain_forcing.METHODS, "SCIENTIFIC_FORCING_PROPAGATION")
    propagated_discriminators = "discriminator_propagation" in request
    if propagated_discriminators:
        require(propagated_forcing and request["discriminator_propagation"] == scientific_chain_discriminators.METHOD,
                "SCIENTIFIC_DISCRIMINATOR_PROPAGATION")
    if "measurement_binding" in request:
        binding = request["measurement_binding"]
        require(type(binding) is str and binding in MEASUREMENT_BINDINGS, "SCIENTIFIC_MEASUREMENT_BINDING")
        require_climate_proxy = require_climate_proxy or binding == ALL_MEASUREMENTS_WITH_CLIMATE_PROXY
        require_measurements = True
    if require_climate_proxy:
        require("climate_proxy" in value, "W48_CLIMATE_PROXY_BINDING_INCOMPLETE")
        require_measurements = True
    request_id = _text(request["request_id"], "SCIENTIFIC_REQUEST_IDENTITY")
    _digest(request["source_digest"], "SCIENTIFIC_REQUEST_SOURCE")
    require(request["study_sampling"] in {"actual", "hypothetical", "synthetic"},
            "STUDY_SAMPLING")
    target_id = _text(request["target_id"], "SCIENTIFIC_TARGET_IDENTITY")
    maximum_width = rational(request["maximum_useful_width"])
    require(maximum_width >= 0, "SCIENTIFIC_USEFUL_THRESHOLD")

    physics_document = value["coupled_physics"]
    dated_document = value["chronology_observations"]
    fossil_document = value["fossil_observations"]
    identification_document = value["historical_identification"]
    physics = verify_multirate_coupling(physics_document)
    dated = verify_chronology_observations(dated_document, attachments=attachments)
    fossil = verify_fossil_observations(fossil_document, attachments=attachments)
    identification = verify_historical_identification(
        identification_document, attachments=attachments, retain_historical_result=propagated_forcing)
    acquisition_partitions = {}
    acquisition_records = []
    for role, id_key, records in (
        ("dated-chronology", "control_id", dated["dated_controls"]),
        ("fossil-observations", "observation_id", fossil["observations"]),
    ):
        for record in records:
            identities = record.get("acquisition_content_digests")
            if identities is None:
                continue
            partition = record["partition"]
            for identity in identities:
                previous = acquisition_partitions.setdefault(identity, partition)
                require(previous == partition, "SCIENTIFIC_ACQUISITION_PARTITION_LEAKAGE",
                        "The same acquisition content appears in calibration and withheld evidence")
            acquisition_records.append({"role": role, "record_id": record[id_key],
                                        "partition": partition, "content_digests": identities,
                                        **({"measurement_values_replayed": True}
                                           if record.get("measurement_values_replayed") else {})})
    if require_measurements:
        expected = len(dated["dated_controls"]) + len(fossil["observations"])
        require(len(acquisition_records) == expected
                and all(record.get("measurement_values_replayed") is True for record in acquisition_records),
                "W48_MEASUREMENT_BINDING_INCOMPLETE",
                "The requested comparison requires original measurement values for every date and fossil record")
    # This nested dependency is also checked by historical identification. The
    # direct result is needed to recompute the dated-control age remap.
    inference = verify_chronology_inference(
        identification_document["historical_uq"]["chronology"])

    require(identification["target"]["target_id"] == target_id, "SCIENTIFIC_TARGET_IDENTITY")
    sampling = request["study_sampling"]
    require(dated["study_sampling"] == fossil["study_sampling"]
            == identification["study_sampling"] == inference["study_sampling"] == sampling,
            "SCIENTIFIC_STUDY_CONTEXT")
    horizon = _fields(request["target_horizon"], {
        "horizon_id", "start", "end", "source_digest",
    }, "SCIENTIFIC_TARGET_HORIZON")
    horizon_id = _text(horizon["horizon_id"], "SCIENTIFIC_TARGET_HORIZON")
    _digest(horizon["source_digest"], "SCIENTIFIC_TARGET_HORIZON")
    start, end = rational(horizon["start"]), rational(horizon["end"])
    require(start < end and rational(physics_document["initial_time"]) == start
            and physics["final_time"] == end, "SCIENTIFIC_TARGET_HORIZON")

    documents = {
        "coupled-physics": physics_document,
        "dated-chronology": dated_document,
        "fossil-observations": fossil_document,
        "historical-identification": identification_document,
    }
    expected_digests = {role: _document_digest(document)
                        for role, document in documents.items()}
    raw_edges = value["dependency_edges"]
    require(type(raw_edges) is list and 1 <= len(raw_edges) <= _MAX_DEPENDENCY_EDGES,
            "RESOURCE_LIMIT" if type(raw_edges) is list and len(raw_edges) > _MAX_DEPENDENCY_EDGES
            else "SCIENTIFIC_DEPENDENCY_EDGES")
    edges = set()
    edge_groups = set()
    for raw_edge in raw_edges:
        edge = _fields(raw_edge, {
            "dependency_id", "role", "document_digest", "shared_error_groups",
        }, "SCIENTIFIC_DEPENDENCY_FIELDS")
        dependency_id = _text(edge["dependency_id"], "SCIENTIFIC_DEPENDENCY_IDENTITY")
        role = edge["role"]
        require(role in documents, "SCIENTIFIC_DEPENDENCY_ROLE")
        _digest(edge["document_digest"], "SCIENTIFIC_DEPENDENCY_DIGEST")
        require(edge["document_digest"] == expected_digests[role],
                "SCIENTIFIC_DEPENDENCY_DIGEST")
        groups = edge["shared_error_groups"]
        require(type(groups) is list and groups and len(set(groups)) == len(groups)
                and all(type(group) is str and group for group in groups),
                "SCIENTIFIC_SHARED_ERROR_GROUPS")
        signature = (dependency_id, role, edge["document_digest"], tuple(sorted(groups)))
        edges.add(signature)
        edge_groups.update(groups)
    require({edge[1] for edge in edges} == set(documents), "SCIENTIFIC_DEPENDENCY_COVERAGE")

    map_fields = {"chronology", "forcing", "fossil"} | ({"inverse_target"} if propagated_forcing else set())
    if propagated_discriminators:
        map_fields.add("discriminators")
    maps = _fields(value["scale_maps"], map_fields,
                   "SCIENTIFIC_SCALE_MAPS")
    forcing = _fields(maps["forcing"], {
        "scale", "offset", "source_digest", "inverse_state", "held_out_state",
    }, "FORCING_MAP_FIELDS")
    forcing_scale = rational(forcing["scale"])
    require(forcing_scale > 0, "FORCING_MAP_SCALE")
    forcing_offset = rational(forcing["offset"])
    _digest(forcing["source_digest"], "FORCING_MAP_SOURCE")
    history_document = identification_document["historical_uq"]
    forcing_results = {}
    for name in ("inverse_state", "held_out_state"):
        stage_index, micro_index = _state_reference(forcing[name], len(physics["stage_bounds"]))
        stage = physics["stage_bounds"][stage_index]
        require(0 <= micro_index < len(stage["fast_states"]), "FORCING_STATE_REFERENCE")
        state = stage["fast_states"][micro_index]
        expected_source = _document_digest({
            "format": "scicert-forcing-observation-source/0.1",
            "role": name,
            "physics_stage": physics_document["stages"][stage_index],
            "state_reference": forcing[name],
            "remap": forcing,
        })
        forcing_results[name] = {
            "stage_index": stage_index, "micro_state_index": micro_index,
            "fast_state": state, "mapped_forcing": forcing_scale * state + forcing_offset,
            "derived_observation_source_digest": expected_source,
        }
        if propagated_forcing or ("climate_proxy" in value and name == "held_out_state"):
            stage_start = rational(physics_document["stages"][stage_index]["start"])
            forcing_results[name]["state_time"] = stage_start + (
                stage["end_time"] - stage_start) * micro_index / stage["micro_steps"]
        if propagated_forcing:
            forcing_results[name].update(scientific_chain_forcing.forcing_enclosure(
                stage, forcing_results[name]["mapped_forcing"], forcing_scale))
    require(forcing_results["inverse_state"]["mapped_forcing"]
            == rational(history_document["inverse_observation"]["forcing"])
            and forcing_results["held_out_state"]["mapped_forcing"]
            == rational(history_document["held_out"]["forcing"]), "SCIENTIFIC_FORCING_MAP")
    expected_forcing_map_source = _document_digest({
        "format": "scicert-forcing-remap-source/0.1",
        "coupled_physics_digest": expected_digests["coupled-physics"],
        "remap": {key: forcing[key] for key in (
            "scale", "offset", "inverse_state", "held_out_state",
        )},
    })
    require(forcing["source_digest"] == expected_forcing_map_source,
            "SCIENTIFIC_FORCING_REMAP_SOURCE")
    for name, observation_name in (("inverse_state", "inverse_observation"),
                                   ("held_out_state", "held_out")):
        require(history_document[observation_name]["source_digest"]
                == forcing_results[name]["derived_observation_source_digest"],
                "SCIENTIFIC_FORCING_EVIDENCE_SOURCE")

    if "climate_proxy" in value:
        held = forcing_results[scientific_chain_forcing.HELD_OUT]
        proxy, window = _climate_proxy(
            value["climate_proxy"], history_document["held_out"], held["state_time"], horizon, attachments,
            propagated_forcing=propagated_forcing,
        )
        require(acquisition_partitions.keys().isdisjoint(proxy["content_digests"]),
                "SCIENTIFIC_CLIMATE_PROXY_ACQUISITION_REUSED")
        acquisition_records.append(proxy)
        if window is not None:
            held.update(scientific_chain_forcing.forcing_window(
                physics, start, window, held["mapped_forcing"], forcing_scale, forcing_offset,
            ))

    chronology_map = _fields(maps["chronology"], {
        "dated_control_id", "inference_date_id", "scale", "offset", "source_digest",
    }, "CHRONOLOGY_REMAP_FIELDS")
    chronology_scale = rational(chronology_map["scale"])
    require(chronology_scale > 0, "CHRONOLOGY_REMAP_SCALE")
    chronology_offset = rational(chronology_map["offset"])
    _digest(chronology_map["source_digest"], "CHRONOLOGY_REMAP_SOURCE")
    control_id = _text(chronology_map["dated_control_id"], "CHRONOLOGY_REMAP_CONTROL")
    date_id = _text(chronology_map["inference_date_id"], "CHRONOLOGY_REMAP_DATE")
    controls = [control for control in dated["dated_controls"]
                if control["control_id"] == control_id]
    require(len(controls) == 1 and controls[0]["partition"] == "withheld"
            and controls[0]["dependence"] == "independent-of-candidate/v1",
            "CHRONOLOGY_REMAP_CONTROL")
    require(date_id in inference["age_enclosures"], "CHRONOLOGY_REMAP_DATE")
    mapped_chronology = _mapped_interval(
        controls[0]["observed_interval_canonical"], chronology_scale, chronology_offset)
    age_enclosure = inference["age_enclosures"][date_id]
    chronology_supports = (mapped_chronology["lower"] <= age_enclosure["lower"]
                           and age_enclosure["upper"] <= mapped_chronology["upper"])
    require(chronology_supports, "SCIENTIFIC_CHRONOLOGY_REMAP")
    # A common-offset chronology has a second constraint on the linked
    # historical date: its prediction from calibration controls alone. Keep
    # the observation and prediction distinct when checking the age enclosure.
    offset_evidence = {}
    calibrated_age_supported = True
    if dated["compatibility_scope"] == "common-additive/v1":
        prediction = controls[0]["prediction_interval_canonical"]
        mapped_prediction = (None if prediction is None else
                             _mapped_interval(prediction, chronology_scale, chronology_offset))
        calibrated_age_supported = (mapped_prediction is not None and
                                    mapped_prediction["lower"] <= age_enclosure["lower"] and
                                    age_enclosure["upper"] <= mapped_prediction["upper"])
        offset_evidence = {
            "compatibility_scope": dated["compatibility_scope"],
            "chronology_resolution": dated["resolution"],
            "canonical_year_offset_support": dated["canonical_year_offset_support"],
            "mapped_calibration_only_prediction": mapped_prediction,
            "all_controls_compatible": dated["all_controls_compatible"],
            "inference_age_supported_by_calibration": calibrated_age_supported,
        }
    raw_control_matches = [control for control in dated_document["dated_controls"]
                           if control["control_id"] == control_id]
    require(len(raw_control_matches) == 1, "CHRONOLOGY_REMAP_CONTROL")
    expected_chronology_source = _document_digest({
        "format": "scicert-chronology-remap-source/0.1",
        "dated_control": raw_control_matches[0],
        "remap": {key: chronology_map[key] for key in (
            "dated_control_id", "inference_date_id", "scale", "offset",
        )},
    })
    require(chronology_map["source_digest"] == expected_chronology_source,
            "SCIENTIFIC_CHRONOLOGY_EVIDENCE_SOURCE")

    fossil_map = _fields(maps["fossil"], {
        "fossil_observation_id", "identification_observation_id", "scale", "offset",
        "structural_error", "likelihood_digest", "source_digest",
    }, "FOSSIL_REMAP_FIELDS")
    fossil_scale = rational(fossil_map["scale"])
    require(fossil_scale > 0, "FOSSIL_REMAP_SCALE")
    fossil_offset = rational(fossil_map["offset"])
    structural_error = rational(fossil_map["structural_error"])
    require(structural_error >= 0, "FOSSIL_REMAP_ERROR")
    _digest(fossil_map["likelihood_digest"], "FOSSIL_LIKELIHOOD_BINDING")
    _digest(fossil_map["source_digest"], "FOSSIL_REMAP_SOURCE")
    fossil_observation_id = _text(fossil_map["fossil_observation_id"], "FOSSIL_REMAP_OBSERVATION")
    identification_observation_id = _text(
        fossil_map["identification_observation_id"], "FOSSIL_REMAP_TARGET")
    fossil_matches = [observation for observation in fossil["observations"]
                      if observation["observation_id"] == fossil_observation_id]
    require(len(fossil_matches) == 1, "FOSSIL_REMAP_OBSERVATION")
    fossil_observation = fossil_matches[0]
    require(fossil_observation["partition"] == "withheld"
            and fossil_observation["dependence"] == "independent-of-candidate/v1"
            and fossil_observation["recovered"] and fossil_observation["compatible"],
            "FOSSIL_REMAP_OBSERVATION")
    require(fossil_observation["observation_likelihood_digest"]
            == fossil_map["likelihood_digest"], "FOSSIL_LIKELIHOOD_BINDING")
    count_interval = fossil_observation["observed_count_interval"]
    require(count_interval["lower"] == count_interval["upper"], "FOSSIL_REMAP_POINT_COUNT")
    mapped_fossil_center = fossil_scale * count_interval["lower"] + fossil_offset
    encoded_fossil = {"lower": mapped_fossil_center - structural_error,
                      "upper": mapped_fossil_center + structural_error}
    identification_matches = [observation for observation in identification["discriminating_observations"]
                              if observation["observation_id"] == identification_observation_id]
    require(len(identification_matches) == 1, "FOSSIL_REMAP_TARGET")
    mapped_fossil = identification_matches[0]["observed_interval"]
    identification_axis = identification["target"]
    require(encoded_fossil == mapped_fossil or _mapped_interval(
        encoded_fossil, identification_axis["unit_scale"], identification_axis["unit_offset"],
    ) == mapped_fossil, "SCIENTIFIC_FOSSIL_REMAP")
    raw_fossil_matches = [observation for observation in fossil_document["observations"]
                          if observation["observation_id"] == fossil_observation_id]
    require(len(raw_fossil_matches) == 1, "FOSSIL_REMAP_OBSERVATION")
    expected_identification_source = _document_digest({
        "format": "scicert-fossil-identification-source/0.1",
        "fossil_observation": raw_fossil_matches[0],
        "remap": fossil_map,
    })
    expected_fossil_map_source = _document_digest({
        "format": "scicert-fossil-remap-source/0.1",
        "fossil_observation": raw_fossil_matches[0],
        "remap": {key: fossil_map[key] for key in (
            "fossil_observation_id", "identification_observation_id", "scale", "offset",
            "structural_error", "likelihood_digest",
        )},
    })
    require(fossil_map["source_digest"] == expected_fossil_map_source,
            "SCIENTIFIC_FOSSIL_REMAP_SOURCE")
    require(identification_matches[0]["source_digest"] == expected_identification_source,
            "SCIENTIFIC_FOSSIL_EVIDENCE_SOURCE")

    uncertainties = value["uncertainties"]
    require(type(uncertainties) is dict and set(uncertainties) == _UNCERTAINTY_CHANNELS,
            "SCIENTIFIC_UNCERTAINTY_CHANNELS")
    uncertainty_results = {}
    uncertainty_groups = set()
    sampling_source = _document_digest({
        "format": "scicert-study-sampling-source/0.1",
        "request": request,
        "supporting_document_digests": expected_digests,
    })
    structural_source = _document_digest({
        "format": "scicert-structural-uncertainty-source/0.1",
        "worlds": identification_document["worlds"],
        "claim": identification_document["claim"],
        "fossil_remap": fossil_map,
        **({"discriminators": maps["discriminators"]} if propagated_discriminators else {}),
    })
    bound_uncertainty_sources = {
        "numerical": expected_digests["coupled-physics"],
        "closure": expected_digests["coupled-physics"],
        "chronology": expected_chronology_source,
        "measurement": fossil_observation["source_digest"],
        "sampling": sampling_source,
        "structural": structural_source,
    }
    for channel in sorted(_UNCERTAINTY_CHANNELS):
        uncertainty = _fields(uncertainties[channel], {
            "uncertainty_id", "source_digest", "shared_error_group",
        }, "SCIENTIFIC_UNCERTAINTY_FIELDS")
        uncertainty_id = _text(uncertainty["uncertainty_id"], "SCIENTIFIC_UNCERTAINTY_IDENTITY")
        _digest(uncertainty["source_digest"], "SCIENTIFIC_UNCERTAINTY_SOURCE")
        if channel in bound_uncertainty_sources:
            require(uncertainty["source_digest"] == bound_uncertainty_sources[channel],
                    "SCIENTIFIC_UNCERTAINTY_EVIDENCE_SOURCE")
        group = _text(uncertainty["shared_error_group"], "SCIENTIFIC_SHARED_ERROR_GROUPS")
        uncertainty_results[channel] = {"uncertainty_id": uncertainty_id,
                                       "shared_error_group": group}
        uncertainty_groups.add(group)

    reward = _fields(value["reward"], {"requested_scope", "contract_accepted", "kernel_checked"},
                     "SCIENTIFIC_REWARD_FIELDS")
    require(reward["requested_scope"] in _REWARD_SCOPES, "SCIENTIFIC_REWARD_SCOPE")
    require(type(reward["contract_accepted"]) is bool
            and type(reward["kernel_checked"]) is bool, "SCIENTIFIC_REWARD_FIELDS")

    unresolved = []
    if physics["status"] != "BOUND_VERIFIED":
        unresolved.append("coupled_physics_accuracy")
    if not dated["all_controls_compatible"]:
        unresolved.append("chronology_observation_contradiction")
    if not calibrated_age_supported:
        unresolved.append("chronology_calibration_prediction_misses_inference_age")
    if not fossil["all_recovered_observations_compatible"]:
        unresolved.append("fossil_observation_contradiction")
    retained_worlds = identification["retained_worlds"]
    nominal_enclosure = identification["identified_target_enclosure"]
    robust = None
    enclosure = nominal_enclosure
    if propagated_forcing:
        laws = None
        if propagated_discriminators:
            laws = scientific_chain_discriminators.verify_roster(
                maps["discriminators"], identification_document, identification,
            )
        robust = scientific_chain_forcing.compose(
            identification, forcing_results, maps["inverse_target"], method=method, discriminators=laws,
        )
        retained_worlds = robust["possibly_retained_worlds"]
        enclosure = robust["target_enclosure"]
        if robust["nominal_discriminators_requiring_robust_bounds"]:
            unresolved.append("discriminator_bounds_over_propagated_forcing_domain")
    width = None if enclosure is None else enclosure["upper"] - enclosure["lower"]
    if width is None:
        unresolved.append("empty_identified_world_class")
    elif width > maximum_width:
        unresolved.append("task_useful_accuracy_threshold")
    model_conditional_eligible = not unresolved
    eligibility = {
        "model-conditional-scientific-feedback/v1": model_conditional_eligible,
        "empirical-scientific-discovery/v1": False,
        "production-decision/v1": False,
        "training-reward/v1": False,
    }
    outcome = {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED" if not unresolved else "UNMET_SCIENTIFIC_OBLIGATIONS",
        "scheme": "source-request-bound-composed-scientific-investigation/v1",
        "request_id": request_id,
        "request_digest": _document_digest(value["request"]),
        "assumptions": ["SOURCE_PREMISES_REQUIRED"],
        "kernel_scope": "HOST_COMPOSITION_ONLY",
        "study_sampling": sampling,
        "target": {"target_id": target_id, "horizon_id": horizon_id,
                   "start": start, "end": end},
        "supporting_document_digests": expected_digests,
        **({"verified_acquisition_records": acquisition_records} if acquisition_records else {}),
        "dependency_edge_count": len(raw_edges),
        "unique_dependency_edge_count": len(edges),
        "dependency_edges": [
            {"dependency_id": edge[0], "role": edge[1], "document_digest": edge[2],
             "shared_error_groups": list(edge[3])}
            for edge in sorted(edges)
        ],
        "forcing_map": forcing_results,
        "chronology_remap": {"dated_control_id": control_id, "inference_date_id": date_id,
                             "mapped_observed_interval": mapped_chronology,
                             "inference_age_enclosure": age_enclosure, **offset_evidence},
        "fossil_remap": {"fossil_observation_id": fossil_observation_id,
                         "identification_observation_id": identification_observation_id,
                         "mapped_observed_interval": mapped_fossil},
        "uncertainties": uncertainty_results,
        "separate_uncertainty_channel_count": len(uncertainty_results),
        "unique_shared_error_group_count": len(uncertainty_groups),
        "dependency_shared_error_group_count": len(edge_groups),
        "shared_errors_counted_as_independent": False,
        "all_supporting_worlds_reverified": True,
        "retained_worlds": retained_worlds,
        "identified_target_values": identification["identified_target_values"] if robust is None else None,
        "identified_target_enclosure": enclosure,
        "identified_target_width": width,
        "numerical_error_upper": physics["trajectory_error"],
        "maximum_useful_width": maximum_width,
        "task_useful_accuracy_met": width is not None and width <= maximum_width,
        "unmet_obligations": unresolved,
        "reward_eligibility": eligibility,
        "requested_reward_eligible": eligibility[reward["requested_scope"]],
        "contract_or_kernel_status_establishes_scientific_reward": False,
        "empirical_validation_established": False,
        "actual_study_sampling_established": False,
        "native_profile_replay_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "not_established": [
            "empirical_source_likelihood_or_model_premise_validity",
            "empirical_scientific_discovery_or_causal_authority",
            "production_or_training_reward_eligibility",
            "native_original_byte_profile_replay",
            "physical_or_scientific_qualification",
        ],
        "resource_profile": {"maximum_dependency_edges": _MAX_DEPENDENCY_EDGES,
                             "rational_input_max_bits": 4096},
        **({"target_result_kind": "outer-enclosure", "propagated_forcing_target": robust,
            "nominal_identification": {"retained_worlds": identification["retained_worlds"],
                                       "identified_target_enclosure": nominal_enclosure}}
           if robust is not None else {}),
    }
    if geolean_report is not None:
        from .scientific_chain_formal_report import compare_conditional_report

        compare_conditional_report(
            geolean_report, source=value, outcome=outcome, physics=physics, dated=dated,
            calibrated=calibrated_age_supported, fossil=fossil, identification=identification,
        )
    return outcome
