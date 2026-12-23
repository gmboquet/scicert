"""Robust inverse and held-out bounds for competing physical histories.

This profile composes the exact chronology mixture checker with declared affine
history models. It verifies model-conditional enclosures, not empirical model
selection, posterior sampling, continuous-posterior coverage or native replay.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.errors import require
from ..numerics.rational import rational
from .chronology_inference import _integrate_exact, verify_chronology_inference, verify_continuous_age_history
from .statistical_procedures import _digest, _fields


HISTORICAL_UQ_FORMAT = "scicert-historical-uq/0.1"
_MAX_HISTORIES = 64


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _interval(value: Any, code: str) -> tuple[Fraction, Fraction]:
    value = _fields(value, {"lower", "upper"}, code)
    lower, upper = rational(value["lower"]), rational(value["upper"])
    require(lower <= upper, code)
    return lower, upper


def _interval_map(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


def _affine_enclosure(slope: Fraction, intercept: Fraction,
                      state_lower: Fraction, state_upper: Fraction,
                      error: Fraction) -> dict[str, Fraction]:
    values = [slope * point + intercept for point in (state_lower, state_upper)]
    return {"lower": min(values) - error, "upper": max(values) + error}


def _overlap(first: dict[str, Fraction], second: dict[str, Fraction]) -> bool:
    return first["lower"] <= second["upper"] and second["lower"] <= first["upper"]


def _compatible_age_mass(component, slope, intercept, nominal, radius):
    """Integrate the verified age density where the inverse interval covers nominal uplift."""
    lower, upper = component["age_interval"]["lower"], component["age_interval"]["upper"]
    if slope == 0:
        if abs(nominal - intercept) > radius:
            return None, Fraction(0)
    else:
        offset = nominal - intercept
        left, right = sorted(((offset - radius) / slope, (offset + radius) / slope))
        lower, upper = max(lower, left), min(upper, right)
        if lower > upper:
            return None, Fraction(0)
    mass = _integrate_exact(component["unnormalized_density"], lower, upper)
    return {"lower": lower, "upper": upper}, mass


def _verify_continuous_historical(
        reference: Any, claim: Any, histories: list[dict[str, Any]],
        inverse_value: Fraction, inverse_error: Fraction, inverse_forcing: Fraction,
        held_forcing: Fraction, held_observation: dict[str, Fraction]) -> dict[str, Any]:
    """Compose exact continuous age/history components with inverse targets.

    Component coverage uses each history component's full inverse enclosure.
    Pointwise compatibility integrates over the ages that cover the nominal
    history parameter at their own affine state.
    """
    verified = verify_continuous_age_history(
        reference, {history["history_id"] for history in histories}, retain_density=True,
    )
    claim = _fields(claim, {
        "retained_components", "inverse_enclosures", "prediction_enclosures",
        "model_conditional_coverage",
    }, "HISTORICAL_CONTINUOUS_CLAIM_FIELDS")
    component_ids = {component["component_id"] for component in verified["components"]}
    require(claim["retained_components"] == sorted(component_ids),
            "HISTORICAL_CONTINUOUS_MATERIAL_COMPONENTS")
    claimed_inverse = _interval_map(claim["inverse_enclosures"], component_ids,
                                    "HISTORICAL_CONTINUOUS_INVERSE_CLAIMS")
    claimed_prediction = _interval_map(claim["prediction_enclosures"], component_ids,
                                       "HISTORICAL_CONTINUOUS_PREDICTION_CLAIMS")
    history_by_id = {history["history_id"]: history for history in histories}
    integration_error = verified["integration_error"]
    components = []
    coverage_mass = Fraction(0)
    pointwise_coverage_mass = Fraction(0)
    for component in verified["components"]:
        history = history_by_id[component["history_id"]]
        state_lower = component["state_enclosure"]["lower"]
        state_upper = component["state_enclosure"]["upper"]
        inverse_intercept = (inverse_value - history["forcing_gain"] * inverse_forcing
                             - history["preservation"])
        inverse_slope = -history["state_coefficient"]
        inverse_radius = (inverse_error + history["forward_approximation_error"]
                          + history["structural_discrepancy"] + integration_error["inverse"])
        inverse_enclosure = _affine_enclosure(
            inverse_slope, inverse_intercept, state_lower, state_upper, inverse_radius,
        )
        prediction_intercept = (history["uplift"] + history["forcing_gain"] * held_forcing
                                + history["preservation"])
        prediction_enclosure = _affine_enclosure(
            history["state_coefficient"], prediction_intercept, state_lower, state_upper,
            history["forward_approximation_error"] + history["structural_discrepancy"]
            + integration_error["prediction"],
        )
        component_id = component["component_id"]
        require(_interval(claimed_inverse[component_id],
                          "HISTORICAL_CONTINUOUS_INVERSE_ENCLOSURE")
                == (inverse_enclosure["lower"], inverse_enclosure["upper"]),
                "HISTORICAL_CONTINUOUS_INVERSE_ENCLOSURE")
        require(_interval(claimed_prediction[component_id],
                          "HISTORICAL_CONTINUOUS_PREDICTION_ENCLOSURE")
                == (prediction_enclosure["lower"], prediction_enclosure["upper"]),
                "HISTORICAL_CONTINUOUS_PREDICTION_ENCLOSURE")
        nominal_enclosed = (inverse_enclosure["lower"] <= history["uplift"]
                            <= inverse_enclosure["upper"])
        if nominal_enclosed:
            coverage_mass += component["unnormalized_mass"]
        state = component["state"]
        compatible_ages, compatible_mass = _compatible_age_mass(
            component, inverse_slope * state["slope"], inverse_intercept + inverse_slope * state["intercept"],
            history["uplift"], inverse_radius,
        )
        pointwise_coverage_mass += compatible_mass
        components.append({
            **component,
            "inverse_enclosure": inverse_enclosure,
            "prediction_enclosure": prediction_enclosure,
            "nominal_uplift_enclosed": nominal_enclosed,
            "inverse_compatible_ages": compatible_ages,
            "unnormalized_inverse_compatible_mass": compatible_mass,
            "held_out_observation_compatible": _overlap(prediction_enclosure, held_observation),
        })
    coverage = coverage_mass / verified["normalizer"]
    require(rational(claim["model_conditional_coverage"]) == coverage,
            "HISTORICAL_CONTINUOUS_COVERAGE")
    return {
        **verified,
        "components": components,
        "model_conditional_coverage": coverage,
        "coverage_authority": "exact-model-conditional-nominal-history-parameter/v1",
        "coverage_scope": "component-inverse-enclosure",
        "pointwise_model_conditional_coverage": pointwise_coverage_mass / verified["normalizer"],
        "pointwise_coverage_kernel_checked": False,
        "forward_and_integration_errors_retained": True,
        "confirmation_source_independent": True,
        "held_out_observation_compatible_with_any_component": any(
            component["held_out_observation_compatible"] for component in components),
        "frequentist_or_empirical_coverage_established": False,
        "held_out_validation_established": False,
    }


def verify_historical_uq(value: Any) -> dict[str, Any]:
    """Recompute robust inverse/prediction bounds over every declared history."""
    base_fields = {
        "format", "model", "chronology", "histories", "inverse_observation", "held_out", "claim",
    }
    require(type(value) is dict and set(value) in (
        base_fields, base_fields | {"continuous_reference", "continuous_claim"},
    ), "HISTORICAL_FIELDS")
    require(value["format"] == HISTORICAL_UQ_FORMAT, "HISTORICAL_FORMAT")
    model = _fields(value["model"], {
        "identity", "source_digest", "study_sampling", "inference_authority", "sampler_kind",
    }, "HISTORICAL_MODEL_FIELDS")
    _text(model["identity"], "HISTORICAL_MODEL_IDENTITY")
    _digest(model["source_digest"], "HISTORICAL_MODEL_SOURCE")
    require(model["study_sampling"] in {"actual", "hypothetical", "synthetic"}, "STUDY_SAMPLING")
    require(model["inference_authority"] == "robust-model-conditional-enclosure/v1",
            "HISTORICAL_INFERENCE_AUTHORITY")
    require(model["sampler_kind"] == "not-used", "HISTORICAL_SAMPLER_AUTHORITY")

    chronology = verify_chronology_inference(value["chronology"])
    baseline_state = chronology["state_enclosure"]
    prior_state = chronology["prior_sensitivity"]["state_mean"]
    state_error = chronology["integration_error"]["state"]
    state_lower = min(baseline_state["lower"], prior_state["lower"] - state_error)
    state_upper = max(baseline_state["upper"], prior_state["upper"] + state_error)
    analysis_state = {"lower": state_lower, "upper": state_upper}

    inverse = _fields(value["inverse_observation"], {
        "observed_value", "observation_error", "forcing", "source_digest",
    }, "HISTORICAL_INVERSE_OBSERVATION_FIELDS")
    _digest(inverse["source_digest"], "HISTORICAL_INVERSE_OBSERVATION_SOURCE")
    inverse_value = rational(inverse["observed_value"])
    inverse_error = _nonnegative(inverse["observation_error"], "HISTORICAL_INVERSE_OBSERVATION_ERROR")
    inverse_forcing = rational(inverse["forcing"])

    held_out = _fields(value["held_out"], {
        "observation_id", "proxy_type", "forcing", "observed_value", "observation_error",
        "source_digest",
    }, "HISTORICAL_HELD_OUT_FIELDS")
    _text(held_out["observation_id"], "HISTORICAL_HELD_OUT_IDENTITY")
    _text(held_out["proxy_type"], "HISTORICAL_HELD_OUT_PROXY")
    _digest(held_out["source_digest"], "HISTORICAL_HELD_OUT_SOURCE")
    require(held_out["source_digest"] != inverse["source_digest"],
            "HISTORICAL_HELD_OUT_REUSE")
    held_forcing = rational(held_out["forcing"])
    held_value = rational(held_out["observed_value"])
    held_error = _nonnegative(held_out["observation_error"], "HISTORICAL_HELD_OUT_ERROR")
    held_observation = {"lower": held_value - held_error, "upper": held_value + held_error}

    raw_histories = value["histories"]
    require(type(raw_histories) is list and 2 <= len(raw_histories) <= _MAX_HISTORIES,
            "RESOURCE_LIMIT" if type(raw_histories) is list and len(raw_histories) > _MAX_HISTORIES
            else "HISTORICAL_HISTORIES")
    histories = []
    history_ids = set()
    structures = set()
    for raw_history in raw_histories:
        history = _fields(raw_history, {
            "history_id", "uplift", "forcing_gain", "preservation", "state_coefficient",
            "forward_approximation_error", "structural_discrepancy", "model_premise_digest",
        }, "HISTORICAL_HISTORY_FIELDS")
        history_id = _text(history["history_id"], "HISTORICAL_HISTORY_IDENTITY")
        require(history_id not in history_ids, "HISTORICAL_HISTORY_IDENTITY")
        history_ids.add(history_id)
        _digest(history["model_premise_digest"], "HISTORICAL_HISTORY_PREMISE")
        parsed = {
            "history_id": history_id,
            "uplift": rational(history["uplift"]),
            "forcing_gain": rational(history["forcing_gain"]),
            "preservation": rational(history["preservation"]),
            "state_coefficient": rational(history["state_coefficient"]),
            "forward_approximation_error": _nonnegative(
                history["forward_approximation_error"], "HISTORICAL_FORWARD_ERROR"),
            "structural_discrepancy": _nonnegative(
                history["structural_discrepancy"], "HISTORICAL_STRUCTURAL_ERROR"),
        }
        signature = tuple(parsed[key] for key in (
            "uplift", "forcing_gain", "preservation", "state_coefficient",
            "forward_approximation_error", "structural_discrepancy",
        ))
        require(signature not in structures, "HISTORICAL_STRUCTURAL_ALTERNATIVES")
        structures.add(signature)
        histories.append(parsed)

    history_results = []
    for history in histories:
        inverse_intercept = (inverse_value - history["forcing_gain"] * inverse_forcing
                             - history["preservation"])
        inverse_enclosure = _affine_enclosure(
            -history["state_coefficient"], inverse_intercept, state_lower, state_upper,
            inverse_error + history["forward_approximation_error"] + history["structural_discrepancy"],
        )
        prediction_intercept = (history["uplift"] + history["forcing_gain"] * held_forcing
                                + history["preservation"])
        prediction_enclosure = _affine_enclosure(
            history["state_coefficient"], prediction_intercept, state_lower, state_upper,
            history["forward_approximation_error"] + history["structural_discrepancy"],
        )
        history_results.append({
            **history,
            "inverse_enclosure": inverse_enclosure,
            "prediction_enclosure": prediction_enclosure,
            "nominal_uplift_enclosed": (inverse_enclosure["lower"] <= history["uplift"]
                                        <= inverse_enclosure["upper"]),
            "held_out_observation_compatible": _overlap(prediction_enclosure, held_observation),
        })

    claim = _fields(value["claim"], {
        "retained_histories", "selection", "inverse_enclosures", "prediction_enclosures",
        "global_inverse_enclosure", "global_prediction_enclosure",
    }, "HISTORICAL_CLAIM_FIELDS")
    require(claim["selection"] == "none", "HISTORICAL_SELECTION")
    require(claim["retained_histories"] == sorted(history_ids), "HISTORICAL_MATERIAL_HISTORIES")
    claimed_inverse = _interval_map(claim["inverse_enclosures"], history_ids,
                                    "HISTORICAL_INVERSE_CLAIMS")
    claimed_prediction = _interval_map(claim["prediction_enclosures"], history_ids,
                                       "HISTORICAL_PREDICTION_CLAIMS")
    for history in history_results:
        history_id = history["history_id"]
        require(_interval(claimed_inverse[history_id], "HISTORICAL_INVERSE_ENCLOSURE")
                == (history["inverse_enclosure"]["lower"], history["inverse_enclosure"]["upper"]),
                "HISTORICAL_INVERSE_ENCLOSURE")
        require(_interval(claimed_prediction[history_id], "HISTORICAL_PREDICTION_ENCLOSURE")
                == (history["prediction_enclosure"]["lower"], history["prediction_enclosure"]["upper"]),
                "HISTORICAL_PREDICTION_ENCLOSURE")
    global_inverse = {
        "lower": min(history["inverse_enclosure"]["lower"] for history in history_results),
        "upper": max(history["inverse_enclosure"]["upper"] for history in history_results),
    }
    global_prediction = {
        "lower": min(history["prediction_enclosure"]["lower"] for history in history_results),
        "upper": max(history["prediction_enclosure"]["upper"] for history in history_results),
    }
    require(_interval(claim["global_inverse_enclosure"], "HISTORICAL_GLOBAL_INVERSE")
            == (global_inverse["lower"], global_inverse["upper"]), "HISTORICAL_GLOBAL_INVERSE")
    require(_interval(claim["global_prediction_enclosure"], "HISTORICAL_GLOBAL_PREDICTION")
            == (global_prediction["lower"], global_prediction["upper"]), "HISTORICAL_GLOBAL_PREDICTION")

    continuous = None
    if "continuous_reference" in value:
        continuous = _verify_continuous_historical(
            value["continuous_reference"], value["continuous_claim"], histories,
            inverse_value, inverse_error, inverse_forcing, held_forcing, held_observation,
        )

    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED",
        "scheme": "robust-competing-history-inverse-and-held-out-enclosures/v1",
        "model_identity": model["identity"],
        "study_sampling": model["study_sampling"],
        "inference_authority": model["inference_authority"],
        "sampler_kind": model["sampler_kind"],
        "chronology_material_modes": chronology["material_modes"],
        "chronology_prior_sensitivity": chronology["prior_sensitivity"],
        "baseline_state_enclosure": baseline_state,
        "analysis_state_enclosure": analysis_state,
        "retained_histories": sorted(history_ids),
        "selection": "none",
        "history_results": history_results,
        "global_inverse_enclosure": global_inverse,
        "global_prediction_enclosure": global_prediction,
        "held_out_observation": {
            "observation_id": held_out["observation_id"],
            "observed_value": held_value,
            "observation_enclosure": held_observation,
            "compatible_with_any_retained_history": any(
                history["held_out_observation_compatible"] for history in history_results),
        },
        "forward_approximation_error_retained": True,
        "structural_discrepancy_retained": True,
        "prior_and_structural_sensitivity_separate": True,
        "all_declared_histories_retained": True,
        "robust_model_conditional_enclosures_verified": True,
        "best_fit_or_local_optimum_global_authority_established": False,
        "biased_sampler_exact_posterior_established": False,
        "continuous_reference": continuous,
        "continuous_reference_model_conditional_coverage_verified": continuous is not None,
        "continuous_posterior_coverage_established": False,
        "empirical_history_selection_or_validation_established": False,
        "actual_study_sampling_established": False,
        "native_profile_replay_established": False,
        "physical_or_production_qualification_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {"maximum_histories": _MAX_HISTORIES, "rational_input_max_bits": 4096},
    }


def replay_native_historical_uq(
        packet: bytes, *, installation: Any, proof_source: Any = None, budget: Any = None,
) -> dict[str, Any]:
    """Replay the bounded canonical base or continuous certificate from bytes.

    Base replay covers chronology, two-history affine enclosures and held-out
    compatibility. The continuous profile additionally covers component moments
    and model-conditional coverage. Neither establishes empirical coverage,
    acquisition independence, physical validation, or production qualification.
    """
    from ..core.historical_uq_kernel import replay_historical_uq
    return replay_historical_uq(
        packet, installation, proof_source=proof_source, budget=budget)
