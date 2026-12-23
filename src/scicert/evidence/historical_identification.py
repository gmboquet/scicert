"""Identified historical world sets under source-bound discriminating evidence.

The nested robust-history certificate supplies observation-compatible worlds.
Independent constraints may exclude worlds by interval incompatibility. Target
and mechanism conclusions remain model-conditional and empty sets never qualify.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

from ..core.errors import require
from ..core.scientific_transport import verify_affine_target_transport
from ..numerics.rational import probability, rational
from .historical_uq import verify_historical_uq
from .statistical_procedures import _digest, _fields


HISTORICAL_IDENTIFICATION_FORMAT = "scicert-historical-identification/0.1"
_MAX_WORLDS = 64
_MAX_CONSTRAINTS = 64


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _map(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


def _overlap(first: dict[str, Fraction], second: dict[str, Fraction]) -> bool:
    return first["lower"] <= second["upper"] and second["lower"] <= first["upper"]


def verify_historical_identification(
    value: Any, *, attachments: Mapping[str, bytes] | None = None,
    proof_backend: Any = None, budget: Any = None, retain_historical_result: bool = False,
) -> dict[str, Any]:
    """Recompute compatible worlds and identified target/mechanism conclusions."""
    names = {
        "format", "model", "historical_uq", "worlds", "discriminating_observations",
        "causal_identification", "claim",
    }
    require(type(value) is dict and names <= set(value) <= names | {"target_transport"},
            "IDENTIFICATION_FIELDS")
    require(value["format"] == HISTORICAL_IDENTIFICATION_FORMAT, "IDENTIFICATION_FORMAT")
    model = _fields(value["model"], {"identity", "source_digest", "study_sampling", "target"},
                    "IDENTIFICATION_MODEL_FIELDS")
    model_identity = _text(model["identity"], "IDENTIFICATION_MODEL_IDENTITY")
    model_source = _digest(model["source_digest"], "IDENTIFICATION_MODEL_SOURCE")
    require(model["study_sampling"] in {"actual", "hypothetical", "synthetic"}, "STUDY_SAMPLING")
    target_names = {
        "target_id", "canonical_meaning", "display_unit", "unit_scale", "unit_offset", "source_digest",
    }
    require(type(model["target"]) is dict and
            target_names <= set(model["target"]) <= target_names | {"dimension"},
            "IDENTIFICATION_TARGET_FIELDS")
    target = model["target"]
    target_id = _text(target["target_id"], "IDENTIFICATION_TARGET_IDENTITY")
    _text(target["canonical_meaning"], "IDENTIFICATION_TARGET_MEANING")
    _text(target["display_unit"], "IDENTIFICATION_DISPLAY_UNIT")
    dimension = target.get("dimension")
    if dimension is not None:
        require(type(dimension) is list and len(dimension) == 7 and
                all(type(exponent) is int for exponent in dimension), "IDENTIFICATION_DIMENSION")
    scale = rational(target["unit_scale"])
    require(scale > 0, "IDENTIFICATION_UNIT_SCALE")
    offset = rational(target["unit_offset"])
    _digest(target["source_digest"], "IDENTIFICATION_TARGET_SOURCE")

    def canonical(raw: Any) -> Fraction:
        return rational(raw) * scale + offset

    def interval(center: Any, error: Any, code: str) -> dict[str, Fraction]:
        midpoint = canonical(center)
        radius = _nonnegative(error, code) * scale
        return {"lower": midpoint-radius, "upper": midpoint+radius}

    historical_document = value["historical_uq"]
    historical = verify_historical_uq(historical_document)
    history_by_id = {history["history_id"]: history for history in historical["history_results"]}
    require(len(history_by_id) >= 2, "IDENTIFICATION_HISTORICAL_WORLDS")
    baseline_evidence_sources = {
        historical_document["inverse_observation"]["source_digest"],
        historical_document["held_out"]["source_digest"],
        historical_document["chronology"]["withheld"]["observation_digest"],
    }

    raw_observations = value["discriminating_observations"]
    require(type(raw_observations) is list and 1 <= len(raw_observations) <= _MAX_CONSTRAINTS,
            "RESOURCE_LIMIT" if type(raw_observations) is list and len(raw_observations) > _MAX_CONSTRAINTS
            else "IDENTIFICATION_CONSTRAINTS")
    observations = {}
    for raw_observation in raw_observations:
        observation = _fields(raw_observation, {
            "observation_id", "observed_value", "observation_error", "dependence",
            "source_digest", "exclusion_assumption_digest",
        }, "IDENTIFICATION_OBSERVATION_FIELDS")
        observation_id = _text(observation["observation_id"], "IDENTIFICATION_OBSERVATION_IDENTITY")
        require(observation_id not in observations, "IDENTIFICATION_OBSERVATION_IDENTITY")
        require(observation["dependence"] == "independent-of-candidate/v1",
                "IDENTIFICATION_DEPENDENCE")
        _digest(observation["source_digest"], "IDENTIFICATION_OBSERVATION_SOURCE")
        require(observation["source_digest"] not in baseline_evidence_sources,
                "IDENTIFICATION_EVIDENCE_REUSE")
        _digest(observation["exclusion_assumption_digest"], "IDENTIFICATION_EXCLUSION_PREMISE")
        observations[observation_id] = {
            "observation_id": observation_id,
            "observed_interval": interval(observation["observed_value"],
                                          observation["observation_error"],
                                          "IDENTIFICATION_OBSERVATION_INTERVAL"),
            "dependence": observation["dependence"],
            "source_digest": observation["source_digest"],
            "exclusion_assumption_digest": observation["exclusion_assumption_digest"],
        }
    observation_ids = set(observations)

    raw_worlds = value["worlds"]
    require(type(raw_worlds) is list and 2 <= len(raw_worlds) <= _MAX_WORLDS,
            "RESOURCE_LIMIT" if type(raw_worlds) is list and len(raw_worlds) > _MAX_WORLDS
            else "IDENTIFICATION_WORLDS")
    world_ids = set()
    history_ids = set()
    worlds = []
    for raw_world in raw_worlds:
        world = _fields(raw_world, {
            "world_id", "history_id", "mechanism_id", "target_value", "baseline_likelihood",
            "assumptions", "predictions",
        }, "IDENTIFICATION_WORLD_FIELDS")
        world_id = _text(world["world_id"], "IDENTIFICATION_WORLD_IDENTITY")
        require(world_id not in world_ids, "IDENTIFICATION_WORLD_IDENTITY")
        world_ids.add(world_id)
        history_id = _text(world["history_id"], "IDENTIFICATION_HISTORY_IDENTITY")
        require(history_id not in history_ids and history_id in history_by_id,
                "IDENTIFICATION_HISTORY_BINDING")
        history_ids.add(history_id)
        mechanism_id = _text(world["mechanism_id"], "IDENTIFICATION_MECHANISM")
        baseline_likelihood = probability(world["baseline_likelihood"])
        require(baseline_likelihood > 0, "IDENTIFICATION_BASELINE_LIKELIHOOD")
        assumptions = _fields(world["assumptions"], {
            "chronology_digest", "physics_digest", "observation_digest", "sampling_digest",
        }, "IDENTIFICATION_ASSUMPTION_FIELDS")
        for name in sorted(assumptions):
            _digest(assumptions[name], "IDENTIFICATION_ASSUMPTION_SOURCE")
        predictions = _map(world["predictions"], observation_ids, "IDENTIFICATION_PREDICTIONS")
        parsed_predictions = {}
        for observation_id in sorted(observation_ids):
            prediction = _fields(predictions[observation_id], {
                "predicted_value", "prediction_error", "source_digest",
            }, "IDENTIFICATION_PREDICTION_FIELDS")
            _digest(prediction["source_digest"], "IDENTIFICATION_PREDICTION_SOURCE")
            parsed_predictions[observation_id] = interval(
                prediction["predicted_value"], prediction["prediction_error"],
                "IDENTIFICATION_PREDICTION_INTERVAL")
        history = history_by_id[history_id]
        baseline_compatible = history["held_out_observation_compatible"]
        checks = []
        retained = baseline_compatible
        for observation_id in sorted(observation_ids):
            compatible = _overlap(parsed_predictions[observation_id],
                                  observations[observation_id]["observed_interval"])
            retained = retained and compatible
            checks.append({"observation_id": observation_id, "compatible": compatible,
                           "prediction_interval": parsed_predictions[observation_id],
                           "observed_interval": observations[observation_id]["observed_interval"]})
        worlds.append({
            "world_id": world_id, "history_id": history_id, "mechanism_id": mechanism_id,
            "target_value": canonical(world["target_value"]),
            "baseline_likelihood": baseline_likelihood,
            "baseline_compatible": baseline_compatible,
            "baseline_prediction_enclosure": history["prediction_enclosure"],
            "assumptions": assumptions, "constraint_checks": checks,
            "excluded_by": [check["observation_id"] for check in checks if not check["compatible"]],
            "retained": retained,
        })

    require(all(name in history_ids or not history["held_out_observation_compatible"]
                for name, history in history_by_id.items()),
            "IDENTIFICATION_OMITTED_BASELINE_HISTORY")

    transport = None
    if "target_transport" in value:
        require(dimension is not None and type(value["target_transport"]) is dict and
                value["target_transport"].get("format") in {
                    "scicert-affine-target-set-transport/0.1",
                    "scicert-public-affine-target-set-transport/0.1",
                }, "IDENTIFICATION_TRANSPORT_FORMAT")
        transport = verify_affine_target_transport(
            value["target_transport"], attachments=attachments,
            proof_backend=proof_backend, budget=budget)
        require(transport["status"] == "TRANSPORT_VERIFIED" and
                all(item["kind"] == "affine" for item in transport["context_maps"].values()),
                "IDENTIFICATION_CONTEXT_TRANSPORT")
        destination = value["target_transport"]["destination"]
        require(transport["destination_model_root"] == model_source,
                "IDENTIFICATION_TRANSPORT_MODEL")
        require(destination["target"]["quantity"] == target["canonical_meaning"] and
                destination["target"]["unit"] == dimension, "IDENTIFICATION_TRANSPORT_TARGET")
        candidate_values = {world["target_value"] for world in worlds}
        expected_mode = "unique" if len(candidate_values) == 1 else "set-valued"
        require(destination["target"]["mode"] == expected_mode and
                {rational(member) for member in transport["destination_member_values"]} ==
                candidate_values, "IDENTIFICATION_TRANSPORT_MEMBERSHIP")

    baseline_worlds = [world for world in worlds if world["baseline_compatible"]]
    require(len(baseline_worlds) >= 2, "IDENTIFICATION_BASELINE_WORLDS")
    require(len({world["mechanism_id"] for world in baseline_worlds}) >= 2,
            "IDENTIFICATION_BASELINE_MECHANISMS")
    require(len({world["baseline_likelihood"] for world in baseline_worlds}) == 1,
            "IDENTIFICATION_BASELINE_EQUIVALENCE")
    retained = sorted((world for world in worlds if world["retained"]), key=lambda world: world["world_id"])
    target_values = sorted({world["target_value"] for world in retained})
    mechanisms = sorted({world["mechanism_id"] for world in retained})
    target_enclosure = (None if not target_values else
                        {"lower": target_values[0], "upper": target_values[-1]})
    if not retained:
        mechanism_selection = "empty-world-class"
        target_identification = "empty-world-class"
    elif len(mechanisms) == 1:
        mechanism_selection = "model-conditional-mechanism/v1"
        target_identification = ("point-model-conditional/v1" if len(target_values) == 1
                                 else "set-model-conditional/v1")
    else:
        mechanism_selection = "abstain"
        target_identification = ("point-model-conditional/v1" if len(target_values) == 1
                                 else "set-model-conditional/v1")

    causal = _fields(value["causal_identification"], {
        "argument", "excluded_confounders", "source_digest",
    }, "IDENTIFICATION_CAUSAL_FIELDS")
    require(causal["argument"] in {"none/v1", "intervention-identification/v1"},
            "IDENTIFICATION_CAUSAL_ARGUMENT")
    _digest(causal["source_digest"], "IDENTIFICATION_CAUSAL_SOURCE")
    raw_confounders = causal["excluded_confounders"]
    require(type(raw_confounders) is list and len(set(raw_confounders)) == len(raw_confounders)
            and all(type(item) is str and item for item in raw_confounders),
            "IDENTIFICATION_CONFOUNDERS")
    confounders = set(raw_confounders)
    if causal["argument"] == "none/v1":
        require(not confounders, "IDENTIFICATION_CONFOUNDERS")
    else:
        require(confounders == {"chronology", "preservation", "common-forcing"},
                "IDENTIFICATION_CONFOUNDERS")

    claim = _fields(value["claim"], {
        "baseline_compatible_worlds", "retained_worlds", "identified_target_enclosure",
        "mechanism_selection", "target_identification", "causal_authority",
    }, "IDENTIFICATION_CLAIM_FIELDS")
    require(claim["baseline_compatible_worlds"] == sorted(world["world_id"] for world in baseline_worlds),
            "IDENTIFICATION_BASELINE_CLAIM")
    require(claim["retained_worlds"] == [world["world_id"] for world in retained],
            "IDENTIFICATION_RETAINED_CLAIM")
    claimed_enclosure = claim["identified_target_enclosure"]
    if target_enclosure is None:
        require(claimed_enclosure is None, "IDENTIFICATION_EMPTY_WORLD_CLAIM")
    else:
        claimed = _fields(claimed_enclosure, {"lower", "upper"}, "IDENTIFICATION_TARGET_CLAIM")
        require(rational(claimed["lower"]) == target_enclosure["lower"]
                and rational(claimed["upper"]) == target_enclosure["upper"],
                "IDENTIFICATION_TARGET_CLAIM")
    require(claim["mechanism_selection"] == mechanism_selection, "IDENTIFICATION_MECHANISM_CLAIM")
    require(claim["target_identification"] == target_identification, "IDENTIFICATION_TARGET_AUTHORITY")
    require(claim["causal_authority"] in {"not-established", "model-conditional-intervention/v1"},
            "HISTORICAL_CAUSAL_AUTHORITY")
    model_conditional_causal = claim["causal_authority"] == "model-conditional-intervention/v1"
    if model_conditional_causal:
        require(causal["argument"] == "intervention-identification/v1" and len(mechanisms) == 1,
                "HISTORICAL_CAUSAL_AUTHORITY")
    else:
        require(causal["argument"] == "none/v1", "HISTORICAL_CAUSAL_ARGUMENT_MISMATCH")

    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED" if retained else "WORLD_CLASS_EMPTY",
        "scheme": "source-bound-compatible-historical-world-identification/v1",
        "model_identity": model_identity,
        "study_sampling": model["study_sampling"],
        "target": {"target_id": target_id, "canonical_meaning": target["canonical_meaning"],
                   "display_unit": target["display_unit"], "dimension": dimension,
                   "unit_scale": scale, "unit_offset": offset},
        "target_transport": transport,
        "transported_candidate_targets_checked": transport is not None,
        "transport_establishes_empirical_authority": False,
        "historical_uq_retained_histories": historical["retained_histories"],
        **({"historical_uq_replay": historical} if retain_historical_result else {}),
        "baseline_observation_source_digests": sorted(baseline_evidence_sources),
        "baseline_compatible_worlds": sorted(world["world_id"] for world in baseline_worlds),
        "baseline_observable_likelihoods_equal": True,
        "worlds": sorted(worlds, key=lambda world: world["world_id"]),
        "discriminating_observations": [observations[key] for key in sorted(observations)],
        "retained_worlds": [world["world_id"] for world in retained],
        "identified_target_values": target_values,
        "identified_target_enclosure": target_enclosure,
        "identified_mechanisms": mechanisms,
        "mechanism_selection": mechanism_selection,
        "target_identification": target_identification,
        "causal_argument": causal["argument"],
        "excluded_confounders": sorted(confounders),
        "model_conditional_causal_identification_established": model_conditional_causal,
        "nonempty_world_class": bool(retained),
        "empty_world_vacuous_qualification": False,
        "narrowing_requires_independent_source_bound_exclusion": True,
        "temporal_precedence_establishes_causation": False,
        "predictive_fit_establishes_causation": False,
        "empirical_causal_identification_established": False,
        "empirical_history_selection_or_validation_established": False,
        "actual_study_sampling_established": False,
        "native_profile_replay_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {"maximum_worlds": _MAX_WORLDS, "maximum_constraints": _MAX_CONSTRAINTS,
                             "rational_input_max_bits": 4096},
    }


def replay_native_historical_identification(
    packet: bytes, *, installation: Any, proof_source: Any = None, budget: Any = None,
    attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Replay the bounded two-world certificate from its original bytes.

    The native boundary includes either the complete nested base two-history or
    continuous two-history/four-component historical-UQ certificate, with chronology,
    recomputed enclosures and held-out compatibility. Continuous replay additionally
    covers component retention, moments and model-conditional coverage, never empirical
    coverage, acquisition independence, causation or physical/production qualification.
    """
    from ..core.historical_identification_kernel import replay_historical_identification
    return replay_historical_identification(
        packet, installation, proof_source=proof_source, budget=budget, attachments=attachments)


def verify_selected_historical_identification(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Check the original exclusion evidence for the selected historical inference."""
    from .historical_identification_warrants import verify_adopted_historical_identification

    return verify_adopted_historical_identification(
        request, adopted_digest=adopted_digest, attachments=attachments, restricted=restricted, budget=budget,
    )


def verify_finite_historical_worlds(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Check original finite histories and any selected joint discrepancy or causal premises."""
    from .finite_historical_worlds import verify_finite_historical_worlds as verify

    return verify(request, adopted_digest=adopted_digest, attachments=attachments, restricted=restricted, budget=budget)
