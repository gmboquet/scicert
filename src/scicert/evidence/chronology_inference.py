"""Exact joint age/state mixture posterior and chronology sensitivity checks.

The profile verifies submitted finite-mixture arithmetic. It does not sample a
posterior, establish its empirical premises, or replace the continuous-posterior
requirements of W45 with finite-table enumeration.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.errors import require
from ..numerics.rational import probability, rational
from .statistical_procedures import _digest, _fields


CHRONOLOGY_INFERENCE_FORMAT = "scicert-chronology-inference/0.1"
_MAX_DATES = 32
_MAX_MODES = 128
_MAX_ALTERNATIVES = 64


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


def _rational_map(value: Any, keys: set[str], code: str) -> dict[str, Fraction]:
    require(type(value) is dict and set(value) == keys, code)
    return {key: rational(value[key]) for key in keys}


def _prediction(mode: dict[str, Any], date_id: str, withheld: dict[str, Any]) -> Fraction:
    return (withheld["age_coefficient"] * mode["ages"][date_id]
            + withheld["state_coefficient"] * mode["state"]
            + withheld["intercept"])


def _posterior(prior_weights: dict[str, Fraction], modes: list[dict[str, Any]],
               date_ids: set[str], withheld: dict[str, Any], date_id: str,
               first: str, second: str) -> dict[str, Any]:
    masses = {mode["mode_id"]: prior_weights[mode["mode_id"]] * mode["likelihood_weight"]
              for mode in modes}
    normalizer = sum(masses.values(), Fraction(0))
    require(normalizer > 0, "CHRONOLOGY_NORMALIZER")
    weights = {key: mass / normalizer for key, mass in masses.items()}
    age_means = {
        key: sum((weights[mode["mode_id"]] * mode["ages"][key] for mode in modes), Fraction(0))
        for key in date_ids
    }
    state_mean = sum((weights[mode["mode_id"]] * mode["state"] for mode in modes), Fraction(0))
    predictions = {mode["mode_id"]: _prediction(mode, date_id, withheld) for mode in modes}
    prediction_mean = sum((weights[key] * value for key, value in predictions.items()), Fraction(0))
    favorable = sum((weights[mode["mode_id"]] for mode in modes
                     if mode["ages"][first] < mode["ages"][second]), Fraction(0))
    return {
        "normalizer": normalizer,
        "posterior_weights": weights,
        "age_means": age_means,
        "state_mean": state_mean,
        "predictions": predictions,
        "prediction_mean": prediction_mean,
        "prediction_lower": min(predictions.values()),
        "prediction_upper": max(predictions.values()),
        "order_probability": favorable,
    }


def _enclosure(center: Fraction, error: Fraction) -> dict[str, Fraction]:
    return {"lower": center - error, "upper": center + error}


def _claim_map(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


_CONTINUOUS_AGE_HISTORY_KIND = "independently-integrable-affine-age-history/v1"
_MAX_CONTINUOUS_COMPONENTS = 128


def _affine(value: Any, code: str) -> tuple[Fraction, Fraction]:
    value = _fields(value, {"slope", "intercept"}, code)
    return rational(value["slope"]), rational(value["intercept"])


def _evaluate_affine(coefficients: tuple[Fraction, Fraction], point: Fraction) -> Fraction:
    slope, intercept = coefficients
    return slope * point + intercept


def _integrate_exact(coefficients: list[Fraction], lower: Fraction, upper: Fraction) -> Fraction:
    """Integrate a polynomial by evaluating its exact rational antiderivative."""
    return sum((coefficient * (upper ** (degree + 1) - lower ** (degree + 1)) / (degree + 1)
                for degree, coefficient in enumerate(coefficients)), Fraction(0))


def verify_continuous_age_history(
        value: Any, expected_history_ids: set[str] | None = None, *, retain_density: bool = False) -> dict[str, Any]:
    """Verify an integrable continuous age law with separated history components.

    Affine prior and likelihood densities are nonnegative on a strict age
    interval, so their product has an exact quadratic integral.  Age and affine
    state moments are integrated independently as cubic polynomials.  Components
    are never replaced by their age means or pooled across histories.
    Retain the verified quadratic coefficients when a consumer needs to
    integrate over a subset of a component's support.
    """
    value = _fields(value, {
        "kind", "source_digest", "integration_error", "components", "claim",
    }, "CHRONOLOGY_CONTINUOUS_FIELDS")
    require(value["kind"] == _CONTINUOUS_AGE_HISTORY_KIND, "CHRONOLOGY_CONTINUOUS_KIND")
    _digest(value["source_digest"], "CHRONOLOGY_CONTINUOUS_SOURCE")
    errors = _fields(value["integration_error"], {
        "age", "inverse", "prediction", "error_witness",
    }, "CHRONOLOGY_CONTINUOUS_INTEGRATION_FIELDS")
    _digest(errors["error_witness"], "CHRONOLOGY_CONTINUOUS_INTEGRATION_WITNESS")
    errors = {key: _nonnegative(errors[key], "CHRONOLOGY_CONTINUOUS_INTEGRATION_BOUND")
              for key in ("age", "inverse", "prediction")}

    raw_components = value["components"]
    require(type(raw_components) is list and 2 <= len(raw_components) <= _MAX_CONTINUOUS_COMPONENTS,
            "RESOURCE_LIMIT" if type(raw_components) is list
            and len(raw_components) > _MAX_CONTINUOUS_COMPONENTS
            else "CHRONOLOGY_CONTINUOUS_COMPONENTS")
    components = []
    component_ids = set()
    history_ids = set()
    for raw_component in raw_components:
        component = _fields(raw_component, {
            "component_id", "history_id", "age_mode_id", "age_interval",
            "prior_density", "likelihood", "state",
        }, "CHRONOLOGY_CONTINUOUS_COMPONENT_FIELDS")
        component_id = _text(component["component_id"], "CHRONOLOGY_CONTINUOUS_COMPONENT_IDENTITY")
        require(component_id not in component_ids, "CHRONOLOGY_CONTINUOUS_COMPONENT_IDENTITY")
        component_ids.add(component_id)
        history_id = _text(component["history_id"], "CHRONOLOGY_CONTINUOUS_HISTORY_IDENTITY")
        history_ids.add(history_id)
        age_mode_id = _text(component["age_mode_id"], "CHRONOLOGY_CONTINUOUS_AGE_MODE_IDENTITY")
        lower, upper = _interval(component["age_interval"], "CHRONOLOGY_CONTINUOUS_AGE_INTERVAL")
        require(lower < upper, "CHRONOLOGY_CONTINUOUS_AGE_INTERVAL")
        prior = _affine(component["prior_density"], "CHRONOLOGY_CONTINUOUS_PRIOR")
        likelihood = _affine(component["likelihood"], "CHRONOLOGY_CONTINUOUS_LIKELIHOOD")
        for density, code in ((prior, "CHRONOLOGY_CONTINUOUS_PRIOR"),
                              (likelihood, "CHRONOLOGY_CONTINUOUS_LIKELIHOOD")):
            require(all(_evaluate_affine(density, endpoint) >= 0 for endpoint in (lower, upper)), code)
        state = _affine(component["state"], "CHRONOLOGY_CONTINUOUS_STATE")
        density = [
            prior[1] * likelihood[1],
            prior[1] * likelihood[0] + prior[0] * likelihood[1],
            prior[0] * likelihood[0],
        ]
        mass = _integrate_exact(density, lower, upper)
        require(mass > 0, "CHRONOLOGY_CONTINUOUS_NORMALIZER")
        age_numerator = _integrate_exact([Fraction(0), *density], lower, upper)
        state_numerator = _integrate_exact([
            state[1] * density[0],
            state[1] * density[1] + state[0] * density[0],
            state[1] * density[2] + state[0] * density[1],
            state[0] * density[2],
        ], lower, upper)
        state_endpoints = [_evaluate_affine(state, endpoint) for endpoint in (lower, upper)]
        components.append({
            "component_id": component_id,
            "history_id": history_id,
            "age_mode_id": age_mode_id,
            "age_interval": {"lower": lower, "upper": upper},
            "state": {"slope": state[0], "intercept": state[1]},
            **({"unnormalized_density": density} if retain_density else {}),
            "unnormalized_mass": mass,
            "age_numerator": age_numerator,
            "age_mean": age_numerator / mass,
            "state_mean": state_numerator / mass,
            "state_enclosure": {"lower": min(state_endpoints), "upper": max(state_endpoints)},
        })

    require(len(history_ids) >= 2, "CHRONOLOGY_CONTINUOUS_HISTORIES")
    if expected_history_ids is not None:
        require(history_ids == expected_history_ids, "CHRONOLOGY_CONTINUOUS_HISTORY_BINDING")
    for history_id in history_ids:
        retained = [component for component in components if component["history_id"] == history_id]
        require(len(retained) >= 2, "CHRONOLOGY_CONTINUOUS_HISTORY_COMPONENTS")
        require(len({component["age_mode_id"] for component in retained}) == len(retained),
                "CHRONOLOGY_CONTINUOUS_AGE_MODE_IDENTITY")
        ordered = sorted(retained, key=lambda component: component["age_interval"]["lower"])
        for previous, following in zip(ordered, ordered[1:]):
            require(previous["age_interval"]["upper"] < following["age_interval"]["lower"],
                    "CHRONOLOGY_CONTINUOUS_AGE_SEPARATION")

    normalizer = sum((component["unnormalized_mass"] for component in components), Fraction(0))
    require(normalizer > 0, "CHRONOLOGY_CONTINUOUS_NORMALIZER")
    for component in components:
        component["posterior_weight"] = component["unnormalized_mass"] / normalizer
        component["age_enclosure"] = _enclosure(component["age_mean"], errors["age"])

    claim = _fields(value["claim"], {
        "normalizer", "component_weights", "age_means", "age_enclosures",
        "state_means", "retained_components",
    }, "CHRONOLOGY_CONTINUOUS_CLAIM_FIELDS")
    require(rational(claim["normalizer"]) == normalizer, "CHRONOLOGY_CONTINUOUS_NORMALIZER")
    require(claim["retained_components"] == sorted(component_ids),
            "CHRONOLOGY_CONTINUOUS_MATERIAL_COMPONENTS")
    claimed_weights = _rational_map(claim["component_weights"], component_ids,
                                    "CHRONOLOGY_CONTINUOUS_WEIGHTS")
    claimed_ages = _rational_map(claim["age_means"], component_ids,
                                 "CHRONOLOGY_CONTINUOUS_AGE_MEANS")
    claimed_states = _rational_map(claim["state_means"], component_ids,
                                   "CHRONOLOGY_CONTINUOUS_STATE_MEANS")
    claimed_enclosures = _claim_map(claim["age_enclosures"], component_ids,
                                    "CHRONOLOGY_CONTINUOUS_AGE_ENCLOSURES")
    for component in components:
        component_id = component["component_id"]
        require(claimed_weights[component_id] == component["posterior_weight"],
                "CHRONOLOGY_CONTINUOUS_WEIGHTS")
        require(claimed_ages[component_id] == component["age_mean"],
                "CHRONOLOGY_CONTINUOUS_AGE_MEANS")
        require(claimed_states[component_id] == component["state_mean"],
                "CHRONOLOGY_CONTINUOUS_STATE_MEANS")
        enclosure = component["age_enclosure"]
        require(_interval(claimed_enclosures[component_id],
                          "CHRONOLOGY_CONTINUOUS_AGE_ENCLOSURES")
                == (enclosure["lower"], enclosure["upper"]),
                "CHRONOLOGY_CONTINUOUS_AGE_ENCLOSURES")

    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED",
        "scheme": _CONTINUOUS_AGE_HISTORY_KIND,
        "source_digest": value["source_digest"],
        "normalizer": normalizer,
        "components": components,
        "history_ids": sorted(history_ids),
        "retained_components": sorted(component_ids),
        "integration_error": errors,
        "exact_continuous_integrals_verified": True,
        "separated_age_history_modes_retained": True,
        "empirical_prior_or_likelihood_validity_established": False,
        "native_profile_replay_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {
            "maximum_components": _MAX_CONTINUOUS_COMPONENTS, "rational_input_max_bits": 4096,
        },
    }


def verify_chronology_inference(value: Any) -> dict[str, Any]:
    """Recompute a joint chronology posterior and all claimed exact enclosures."""
    value = _fields(value, {
        "format", "model", "dates", "modes", "withheld", "integration_error",
        "prior_alternatives", "claim",
    }, "CHRONOLOGY_FIELDS")
    require(value["format"] == CHRONOLOGY_INFERENCE_FORMAT, "CHRONOLOGY_FORMAT")
    model = _fields(value["model"], {
        "identity", "source_digest", "study_sampling", "calibration_group",
        "calibration_representation_digest", "prior_premise_digest",
        "likelihood_premise_digest", "date_sampling", "material_mass_threshold",
    }, "CHRONOLOGY_MODEL_FIELDS")
    _text(model["identity"], "CHRONOLOGY_MODEL_IDENTITY")
    _digest(model["source_digest"], "CHRONOLOGY_MODEL_SOURCE")
    require(model["study_sampling"] in {"actual", "hypothetical", "synthetic"},
            "STUDY_SAMPLING")
    _text(model["calibration_group"], "CHRONOLOGY_CALIBRATION_GROUP")
    _digest(model["calibration_representation_digest"], "CHRONOLOGY_CALIBRATION_REPRESENTATION")
    _digest(model["prior_premise_digest"], "CHRONOLOGY_PRIOR_PREMISE")
    _digest(model["likelihood_premise_digest"], "CHRONOLOGY_LIKELIHOOD_PREMISE")
    require(model["date_sampling"] == "joint-within-mode/v1", "CHRONOLOGY_DEPENDENCE")
    material_threshold = probability(model["material_mass_threshold"])
    require(0 < material_threshold <= Fraction(1, 2), "CHRONOLOGY_MATERIAL_THRESHOLD")

    raw_dates = value["dates"]
    require(type(raw_dates) is list and 2 <= len(raw_dates) <= _MAX_DATES,
            "RESOURCE_LIMIT" if type(raw_dates) is list and len(raw_dates) > _MAX_DATES
            else "CHRONOLOGY_DATES")
    date_ids = set()
    shared_groups = set()
    for raw_date in raw_dates:
        date = _fields(raw_date, {"date_id", "shared_group"}, "CHRONOLOGY_DATE_FIELDS")
        date_id = _text(date["date_id"], "CHRONOLOGY_DATE_IDENTITY")
        require(date_id not in date_ids, "CHRONOLOGY_DATE_IDENTITY")
        date_ids.add(date_id)
        shared_groups.add(_text(date["shared_group"], "CHRONOLOGY_SHARED_DATE_GROUP"))
    require(len(shared_groups) == 1, "CHRONOLOGY_SHARED_DATE_GROUP")

    raw_modes = value["modes"]
    require(type(raw_modes) is list and 2 <= len(raw_modes) <= _MAX_MODES,
            "RESOURCE_LIMIT" if type(raw_modes) is list and len(raw_modes) > _MAX_MODES
            else "CHRONOLOGY_MODES")
    modes = []
    mode_ids = set()
    for raw_mode in raw_modes:
        mode = _fields(raw_mode, {
            "mode_id", "prior_weight", "likelihood_weight", "ages", "state",
        }, "CHRONOLOGY_MODE_FIELDS")
        mode_id = _text(mode["mode_id"], "CHRONOLOGY_MODE_IDENTITY")
        require(mode_id not in mode_ids, "CHRONOLOGY_MODE_IDENTITY")
        mode_ids.add(mode_id)
        prior = rational(mode["prior_weight"])
        likelihood = _nonnegative(mode["likelihood_weight"], "CHRONOLOGY_LIKELIHOOD")
        require(prior > 0 and likelihood > 0, "CHRONOLOGY_MODE_MASS")
        modes.append({
            "mode_id": mode_id,
            "prior_weight": prior,
            "likelihood_weight": likelihood,
            "ages": _rational_map(mode["ages"], date_ids, "CHRONOLOGY_MODE_DATES"),
            "state": rational(mode["state"]),
        })

    withheld = _fields(value["withheld"], {
        "observation_id", "proxy_type", "date_id", "observed_value", "observation_digest",
        "age_coefficient", "state_coefficient", "intercept",
    }, "CHRONOLOGY_WITHHELD_FIELDS")
    _text(withheld["observation_id"], "CHRONOLOGY_WITHHELD_IDENTITY")
    _text(withheld["proxy_type"], "CHRONOLOGY_PROXY_TYPE")
    prediction_date = withheld["date_id"]
    require(prediction_date in date_ids, "CHRONOLOGY_WITHHELD_DATE")
    _digest(withheld["observation_digest"], "CHRONOLOGY_WITHHELD_SOURCE")
    withheld = dict(withheld)
    for key in ("observed_value", "age_coefficient", "state_coefficient", "intercept"):
        withheld[key] = rational(withheld[key])

    errors = _fields(value["integration_error"], {
        "age", "state", "prediction", "error_witness",
    }, "CHRONOLOGY_INTEGRATION_FIELDS")
    _digest(errors["error_witness"], "CHRONOLOGY_INTEGRATION_WITNESS")
    errors = {key: _nonnegative(errors[key], "CHRONOLOGY_INTEGRATION_BOUND")
              for key in ("age", "state", "prediction")}

    claim = _fields(value["claim"], {
        "normalizer", "age_means", "age_enclosures", "state_mean", "state_enclosure",
        "retained_modes", "temporal_order", "withheld_prediction",
    }, "CHRONOLOGY_CLAIM_FIELDS")
    order = _fields(claim["temporal_order"], {
        "first_date_id", "second_date_id", "model_probability", "status",
    }, "CHRONOLOGY_ORDER_FIELDS")
    first, second = order["first_date_id"], order["second_date_id"]
    require(first in date_ids and second in date_ids and first != second, "CHRONOLOGY_ORDER_DATES")
    baseline = _posterior(
        {mode["mode_id"]: mode["prior_weight"] for mode in modes},
        modes, date_ids, withheld, prediction_date, first, second,
    )

    require(rational(claim["normalizer"]) == baseline["normalizer"], "CHRONOLOGY_NORMALIZER")
    claimed_age_means = _rational_map(claim["age_means"], date_ids, "CHRONOLOGY_AGE_MEANS")
    require(claimed_age_means == baseline["age_means"], "CHRONOLOGY_AGE_MEANS")
    claimed_enclosures = _claim_map(claim["age_enclosures"], date_ids, "CHRONOLOGY_AGE_ENCLOSURES")
    age_enclosures = {key: _enclosure(baseline["age_means"][key], errors["age"])
                      for key in date_ids}
    for key in date_ids:
        require(_interval(claimed_enclosures[key], "CHRONOLOGY_AGE_ENCLOSURES")
                == (age_enclosures[key]["lower"], age_enclosures[key]["upper"]),
                "CHRONOLOGY_AGE_ENCLOSURES")
    require(rational(claim["state_mean"]) == baseline["state_mean"], "CHRONOLOGY_STATE_MEAN")
    state_enclosure = _enclosure(baseline["state_mean"], errors["state"])
    require(_interval(claim["state_enclosure"], "CHRONOLOGY_STATE_ENCLOSURE")
            == (state_enclosure["lower"], state_enclosure["upper"]), "CHRONOLOGY_STATE_ENCLOSURE")
    material_modes = sorted(key for key, weight in baseline["posterior_weights"].items()
                            if weight >= material_threshold)
    require(len(material_modes) >= 2, "CHRONOLOGY_MATERIAL_MODES")
    require(claim["retained_modes"] == material_modes, "CHRONOLOGY_MATERIAL_MODES")
    require(probability(order["model_probability"]) == baseline["order_probability"],
            "CHRONOLOGY_ORDER_PROBABILITY")
    expected_order_status = ("model-conditional" if baseline["order_probability"] == 1
                             else "unestablished")
    require(order["status"] == expected_order_status, "CHRONOLOGY_ORDER_UNESTABLISHED")
    prediction_claim = _fields(claim["withheld_prediction"], {"mean", "lower", "upper"},
                               "CHRONOLOGY_PREDICTION_CLAIM")
    require(rational(prediction_claim["mean"]) == baseline["prediction_mean"],
            "CHRONOLOGY_PREDICTION_MEAN")
    prediction_enclosure = {
        "lower": baseline["prediction_lower"] - errors["prediction"],
        "upper": baseline["prediction_upper"] + errors["prediction"],
    }
    require(_interval({"lower": prediction_claim["lower"], "upper": prediction_claim["upper"]},
                      "CHRONOLOGY_PREDICTION_ENCLOSURE")
            == (prediction_enclosure["lower"], prediction_enclosure["upper"]),
            "CHRONOLOGY_PREDICTION_ENCLOSURE")

    raw_alternatives = value["prior_alternatives"]
    require(type(raw_alternatives) is list and 1 <= len(raw_alternatives) <= _MAX_ALTERNATIVES,
            "RESOURCE_LIMIT" if type(raw_alternatives) is list
            and len(raw_alternatives) > _MAX_ALTERNATIVES else "CHRONOLOGY_PRIOR_ALTERNATIVES")
    alternative_ids = set()
    alternative_results = []
    for raw_alternative in raw_alternatives:
        alternative = _fields(raw_alternative, {
            "alternative_id", "premise_digest", "prior_weights",
        }, "CHRONOLOGY_PRIOR_ALTERNATIVE_FIELDS")
        alternative_id = _text(alternative["alternative_id"], "CHRONOLOGY_PRIOR_ALTERNATIVE_IDENTITY")
        require(alternative_id not in alternative_ids, "CHRONOLOGY_PRIOR_ALTERNATIVE_IDENTITY")
        alternative_ids.add(alternative_id)
        _digest(alternative["premise_digest"], "CHRONOLOGY_PRIOR_ALTERNATIVE_PREMISE")
        weights = _rational_map(alternative["prior_weights"], mode_ids,
                                "CHRONOLOGY_PRIOR_ALTERNATIVE_WEIGHTS")
        require(all(weight >= 0 for weight in weights.values()),
                "CHRONOLOGY_PRIOR_ALTERNATIVE_WEIGHTS")
        result = _posterior(weights, modes, date_ids, withheld, prediction_date, first, second)
        alternative_results.append({
            "alternative_id": alternative_id,
            "premise_digest": alternative["premise_digest"],
            **result,
        })

    population = [baseline, *alternative_results]
    sensitivity = {
        "age_means": {key: {"lower": min(item["age_means"][key] for item in population),
                            "upper": max(item["age_means"][key] for item in population)}
                      for key in date_ids},
        "state_mean": {"lower": min(item["state_mean"] for item in population),
                       "upper": max(item["state_mean"] for item in population)},
        "prediction_mean": {"lower": min(item["prediction_mean"] for item in population),
                            "upper": max(item["prediction_mean"] for item in population)},
        "order_probability": {"lower": min(item["order_probability"] for item in population),
                              "upper": max(item["order_probability"] for item in population)},
    }
    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED",
        "scheme": "joint-finite-mixture-chronology-posterior/v1",
        "model_identity": model["identity"],
        "study_sampling": model["study_sampling"],
        "shared_date_group": next(iter(shared_groups)),
        "date_sampling": model["date_sampling"],
        "calibration_group": model["calibration_group"],
        "calibration_representation_digest": model["calibration_representation_digest"],
        "normalizer": baseline["normalizer"],
        "posterior_weights": baseline["posterior_weights"],
        "material_modes": material_modes,
        "material_mode_count": len(material_modes),
        "age_means": baseline["age_means"],
        "age_enclosures": age_enclosures,
        "state_mean": baseline["state_mean"],
        "state_enclosure": state_enclosure,
        "temporal_order": {
            "first_date_id": first, "second_date_id": second,
            "model_probability": baseline["order_probability"],
            "status": expected_order_status,
        },
        "withheld_prediction": {
            "observation_id": withheld["observation_id"],
            "mean": baseline["prediction_mean"],
            **prediction_enclosure,
            "observed_value": withheld["observed_value"],
            "observation_enclosed": (prediction_enclosure["lower"] <= withheld["observed_value"]
                                     <= prediction_enclosure["upper"]),
        },
        "integration_error": errors,
        "prior_alternatives": alternative_results,
        "prior_sensitivity": sensitivity,
        "numerical_error_separate_from_prior_sensitivity": True,
        "exact_submitted_posterior_arithmetic_verified": True,
        "empirical_prior_or_calibration_validity_established": False,
        "actual_study_sampling_established": False,
        "causal_or_empirical_temporal_order_established": False,
        "continuous_posterior_requirement_established": False,
        "native_profile_replay_established": False,
        "physical_or_production_qualification_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {
            "maximum_dates": _MAX_DATES, "maximum_modes": _MAX_MODES,
            "maximum_prior_alternatives": _MAX_ALTERNATIVES, "rational_input_max_bits": 4096,
        },
    }
