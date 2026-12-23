"""Exact finite fossil observation operators with explicit sampling and classes.

A latent specimen count is transported through declared observation-stage
probabilities to a binomial detected count. A detection limit can censor low
counts, and a calibrated confusion distribution retains an unknown class.
The checker verifies observable predictions, not ecological absence or truth.
"""
from __future__ import annotations

from fractions import Fraction
from math import comb
from typing import Any, Mapping

from ..core.errors import require
from ..numerics.rational import probability, rational
from .chronology_observations import MEASUREMENT_RECORD, _canonical_acquisition_attachment
from .statistical_procedures import _digest, _fields


FOSSIL_OBSERVATIONS_FORMAT = "scicert-fossil-observations/0.1"
_MAX_STATES = 64
_MAX_PROCESSES = 128
_MAX_OBSERVATIONS = 256
_MAX_CLASSES = 32
_MAX_INDIVIDUALS = 128


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _nonnegative_int(value: Any, code: str) -> int:
    require(type(value) is int and value >= 0, code)
    return value


def _map(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


def _probability_map(value: Any, keys: set[str], code: str) -> dict[str, Fraction]:
    raw = _map(value, keys, code)
    result = {key: probability(raw[key]) for key in keys}
    require(sum(result.values(), Fraction(0)) == 1, code)
    return result


def _count_interval(value: Any, code: str) -> tuple[int, int]:
    raw = _fields(value, {"lower", "upper"}, code)
    lower = _nonnegative_int(raw["lower"], code)
    upper = _nonnegative_int(raw["upper"], code)
    require(lower <= upper, code)
    return lower, upper


def _binomial_registered_pmf(individuals: int, detection: Fraction, limit: int) -> list[Fraction]:
    raw = [Fraction(comb(individuals, k)) * detection**k * (1-detection)**(individuals-k)
           for k in range(individuals+1)]
    registered = [Fraction(0) for _ in raw]
    for k, mass in enumerate(raw):
        registered[k if k >= limit else 0] += mass
    require(sum(registered, Fraction(0)) == 1, "FOSSIL_PROBABILITY_NORMALIZATION")
    return registered


def verify_fossil_observations(
    value: Any, *, attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Recompute finite observable predictions and independent observation checks."""
    value = _fields(value, {
        "format", "model", "latent_states", "observation_processes", "taxonomic_model",
        "prediction_coverage", "observations", "claim",
    }, "FOSSIL_DOCUMENT_FIELDS")
    require(value["format"] == FOSSIL_OBSERVATIONS_FORMAT, "FOSSIL_DOCUMENT_FORMAT")
    model = _fields(value["model"], {"identity", "source_digest", "study_sampling"},
                    "FOSSIL_MODEL_FIELDS")
    model_identity = _text(model["identity"], "FOSSIL_MODEL_IDENTITY")
    _digest(model["source_digest"], "FOSSIL_MODEL_SOURCE")
    require(model["study_sampling"] in {"actual", "hypothetical", "synthetic"}, "STUDY_SAMPLING")

    raw_states = value["latent_states"]
    require(type(raw_states) is list and 1 <= len(raw_states) <= _MAX_STATES,
            "RESOURCE_LIMIT" if type(raw_states) is list and len(raw_states) > _MAX_STATES
            else "FOSSIL_STATES")
    states = {}
    for raw_state in raw_states:
        state = _fields(raw_state, {"state_id", "taxon_id", "individual_count", "source_digest"},
                        "FOSSIL_STATE_FIELDS")
        state_id = _text(state["state_id"], "FOSSIL_STATE_IDENTITY")
        require(state_id not in states, "FOSSIL_STATE_IDENTITY")
        taxon_id = _text(state["taxon_id"], "FOSSIL_TAXON_IDENTITY")
        individuals = _nonnegative_int(state["individual_count"], "FOSSIL_INDIVIDUAL_COUNT")
        require(1 <= individuals <= _MAX_INDIVIDUALS,
                "RESOURCE_LIMIT" if individuals > _MAX_INDIVIDUALS else "FOSSIL_INDIVIDUAL_COUNT")
        _digest(state["source_digest"], "FOSSIL_STATE_SOURCE")
        states[state_id] = {"state_id": state_id, "taxon_id": taxon_id,
                            "individual_count": individuals}

    taxonomy = _fields(value["taxonomic_model"], {
        "classes", "unknown_class_policy", "confusion", "source_digest",
    }, "FOSSIL_TAXONOMY_FIELDS")
    raw_classes = taxonomy["classes"]
    require(type(raw_classes) is list and 2 <= len(raw_classes) <= _MAX_CLASSES
            and len(set(raw_classes)) == len(raw_classes)
            and all(type(item) is str and item for item in raw_classes), "FOSSIL_CLASSES")
    require("unknown" in raw_classes, "FOSSIL_UNKNOWN_CLASS")
    require(taxonomy["unknown_class_policy"] == "explicit-retention/v1",
            "FOSSIL_UNKNOWN_CLASS_POLICY")
    _digest(taxonomy["source_digest"], "FOSSIL_TAXONOMY_SOURCE")
    classes = set(raw_classes)
    confusion = _map(taxonomy["confusion"], {state["taxon_id"] for state in states.values()},
                     "FOSSIL_CONFUSION_TAXA")
    class_rows = {taxon: _probability_map(confusion[taxon], classes, "FOSSIL_CONFUSION_ROW")
                  for taxon in confusion}
    for taxon, row in class_rows.items():
        require(row["unknown"] > 0, "FOSSIL_UNKNOWN_CLASS_POLICY", taxon)

    raw_processes = value["observation_processes"]
    require(type(raw_processes) is list and 1 <= len(raw_processes) <= _MAX_PROCESSES,
            "RESOURCE_LIMIT" if type(raw_processes) is list and len(raw_processes) > _MAX_PROCESSES
            else "FOSSIL_PROCESSES")
    coverage = probability(value["prediction_coverage"])
    require(0 < coverage < 1, "FOSSIL_PREDICTION_COVERAGE")
    process_ids = set()
    predictions = []
    prediction_by_id = {}
    stage_names = {"deposition", "transport", "preservation", "diagenesis",
                   "exposure", "collection", "detection"}
    for raw_process in raw_processes:
        process = _fields(raw_process, {
            "process_id", "state_id", "stage_probabilities", "detection_limit",
            "classification_error", "missingness_mechanism", "missingness_source_digest",
            "source_digest",
        }, "FOSSIL_PROCESS_FIELDS")
        process_id = _text(process["process_id"], "FOSSIL_PROCESS_IDENTITY")
        require(process_id not in process_ids, "FOSSIL_PROCESS_IDENTITY")
        process_ids.add(process_id)
        require(process["state_id"] in states, "FOSSIL_PROCESS_STATE")
        state = states[process["state_id"]]
        stages = _map(process["stage_probabilities"], stage_names, "FOSSIL_STAGE_FIELDS")
        stage_values = {name: probability(stages[name]) for name in stage_names}
        detection = Fraction(1)
        for name in sorted(stage_names):
            detection *= stage_values[name]
        individuals = state["individual_count"]
        limit = _nonnegative_int(process["detection_limit"], "FOSSIL_DETECTION_LIMIT")
        require(limit <= individuals, "FOSSIL_DETECTION_LIMIT")
        classification_error = probability(process["classification_error"])
        require(process["missingness_mechanism"] in {
            "mnar-preservation-detection/v1", "missing-completely-at-random/v1",
        }, "FOSSIL_MISSINGNESS_MECHANISM")
        _digest(process["missingness_source_digest"], "FOSSIL_MISSINGNESS_SOURCE")
        _digest(process["source_digest"], "FOSSIL_PROCESS_SOURCE")
        pmf = _binomial_registered_pmf(individuals, detection, limit)
        occurrence = 1-pmf[0]
        expected = sum((Fraction(k)*mass for k, mass in enumerate(pmf)), Fraction(0))
        lower_tail, upper_tail = (1-coverage)/2, (1+coverage)/2
        cumulative = Fraction(0)
        lower = upper = None
        for k, mass in enumerate(pmf):
            cumulative += mass
            if lower is None and cumulative >= lower_tail:
                lower = k
            if upper is None and cumulative >= upper_tail:
                upper = k
                break
        require(lower is not None and upper is not None, "FOSSIL_PREDICTION_INTERVAL")
        row = class_rows[state["taxon_id"]]
        prediction = {
            "process_id": process_id, "state_id": state["state_id"], "taxon_id": state["taxon_id"],
            "latent_individual_count": individuals,
            "stage_probabilities": stage_values,
            "detected_specimen_probability": detection,
            "detection_limit": limit,
            "registered_count_pmf": pmf,
            "occurrence_probability": occurrence,
            "expected_registered_count": expected,
            "central_count_interval": {"lower": lower, "upper": upper},
            "conditional_class_probabilities": row,
            "classification_error": classification_error,
            "missingness_mechanism": process["missingness_mechanism"],
            "missingness_source_digest": process["missingness_source_digest"],
        }
        predictions.append(prediction)
        prediction_by_id[process_id] = prediction

    raw_observations = value["observations"]
    require(type(raw_observations) is list and 2 <= len(raw_observations) <= _MAX_OBSERVATIONS,
            "RESOURCE_LIMIT" if type(raw_observations) is list and len(raw_observations) > _MAX_OBSERVATIONS
            else "FOSSIL_OBSERVATIONS")
    observation_ids = set()
    observations = []
    partitions = set()
    recovered_partitions = set()
    specimen_partitions = {}
    specimen_signatures = {}
    family_partitions = {}
    evidence_partitions = {}
    calibration_regimes = set()
    withheld_regimes = set()
    acquisition_partitions = {}
    attachment_partitions = {}
    for raw_observation in raw_observations:
        require(type(raw_observation) is dict, "FOSSIL_OBSERVATION_FIELDS")
        has_attachment = "acquisition_attachment" in raw_observation
        observation = _fields({
            key: item for key, item in raw_observation.items() if key != "acquisition_attachment"
        }, {
            "observation_id", "process_id", "partition", "dependence", "specimen_group",
            "site_group", "source_family", "deposit", "laboratory", "instrument",
            "preservation_regime", "recovered", "observed_count_interval",
            "observed_class_distribution", "observation_likelihood_digest", "source_digest",
        }, "FOSSIL_OBSERVATION_FIELDS")
        observation_id = _text(observation["observation_id"], "FOSSIL_OBSERVATION_IDENTITY")
        require(observation_id not in observation_ids, "FOSSIL_OBSERVATION_IDENTITY")
        observation_ids.add(observation_id)
        process_id = observation["process_id"]
        require(process_id in prediction_by_id, "FOSSIL_OBSERVATION_PROCESS")
        partition = observation["partition"]
        require(partition in {"calibration", "withheld"}, "FOSSIL_PARTITION")
        require(observation["dependence"] in {"independent-of-candidate/v1", "tuned-to-candidate/v1"},
                "FOSSIL_DEPENDENCE")
        if partition == "withheld":
            require(observation["dependence"] == "independent-of-candidate/v1",
                    "FOSSIL_TUNED_CONFIRMATION")
        specimen = _text(observation["specimen_group"], "FOSSIL_SPECIMEN_GROUP")
        site = _text(observation["site_group"], "FOSSIL_SITE_GROUP")
        family = _text(observation["source_family"], "FOSSIL_SOURCE_FAMILY")
        regime = (
            _text(observation["deposit"], "FOSSIL_DEPOSIT"),
            _text(observation["laboratory"], "FOSSIL_LABORATORY"),
            _text(observation["instrument"], "FOSSIL_INSTRUMENT"),
            _text(observation["preservation_regime"], "FOSSIL_PRESERVATION_REGIME"),
        )
        if specimen in specimen_partitions:
            require(specimen_partitions[specimen] == partition, "FOSSIL_SPECIMEN_LEAKAGE")
            require(specimen_signatures[specimen] == (process_id, family, site, regime),
                    "FOSSIL_SPECIMEN_PROVENANCE")
        else:
            specimen_partitions[specimen] = partition
            specimen_signatures[specimen] = (process_id, family, site, regime)
        if family in family_partitions:
            require(family_partitions[family] == partition, "FOSSIL_SOURCE_FAMILY_LEAKAGE")
        else:
            family_partitions[family] = partition
        _digest(observation["observation_likelihood_digest"], "FOSSIL_OBSERVATION_LIKELIHOOD")
        _digest(observation["source_digest"], "FOSSIL_OBSERVATION_SOURCE")
        evidence = (observation["source_digest"], observation["observation_likelihood_digest"])
        if evidence in evidence_partitions:
            require(evidence_partitions[evidence] == partition,
                    "FOSSIL_OBSERVATION_EVIDENCE_LEAKAGE")
        else:
            evidence_partitions[evidence] = partition
        require(type(observation["recovered"]) is bool, "FOSSIL_RECOVERY_FIELDS")
        prediction = prediction_by_id[process_id]
        likelihood = None
        class_compatible = None
        compatible = None
        count_interval = None
        observed_classes = None
        if observation["recovered"]:
            require(observation["observed_count_interval"] is not None, "FOSSIL_MISSING_FIELDS")
            count_interval = _count_interval(observation["observed_count_interval"],
                                             "FOSSIL_COUNT_INTERVAL")
            lower, upper = count_interval
            likelihood = sum((prediction["registered_count_pmf"][k]
                              for k in range(lower, min(upper, prediction["latent_individual_count"])+1)),
                             Fraction(0))
            raw_class = observation["observed_class_distribution"]
            if lower == upper == 0:
                require(raw_class is None, "FOSSIL_ZERO_COUNT_CLASSIFICATION")
            else:
                require(raw_class is not None, "FOSSIL_CLASSIFICATION_REQUIRED")
                observed_classes = _probability_map(raw_class, classes, "FOSSIL_CLASSIFIER_DISTRIBUTION")
                error = prediction["classification_error"]
                row = prediction["conditional_class_probabilities"]
                class_compatible = all(max(Fraction(0), row[name]-error) <= observed_classes[name]
                                       <= min(Fraction(1), row[name]+error) for name in classes)
            compatible = likelihood > 0 and class_compatible is not False
            recovered_partitions.add(partition)
        else:
            require(observation["observed_count_interval"] is None
                    and observation["observed_class_distribution"] is None, "FOSSIL_MISSING_FIELDS")
        if has_attachment:
            content_identities = _canonical_acquisition_attachment(
                raw_observation["acquisition_attachment"], attachments,
                "FOSSIL_OBSERVATION_ACQUISITION_ATTACHMENT",
                {"format": "scicert-fossil-observation-measurement/1",
                 **{key: observation[key] for key in (
                     "observation_id", "process_id", "specimen_group", "site_group", "deposit", "laboratory",
                     "instrument", "preservation_regime", "recovered", "observed_count_interval",
                     "observed_class_distribution", "source_family")}},
            )
            for content_digest in content_identities:
                if content_digest in attachment_partitions:
                    previous_partition, previous_id = attachment_partitions[content_digest]
                    require(previous_partition == partition,
                            "FOSSIL_OBSERVATION_ATTACHMENT_LEAKAGE",
                            "identical canonical acquisition attachment across partitions: "
                            f"{previous_id!r} ({previous_partition}) and {observation_id!r} "
                            f"({partition})", f"/observations/{len(observations)}")
                else:
                    attachment_partitions[content_digest] = (partition, observation_id)
        # Omit record/specimen/site/family/source/likelihood labels: changing them does not
        # create new acquisition content. The optional attachment check above is additional;
        # an independently acquired repeat with identical process, regime and payload still
        # cannot be distinguished by this semantic guard.
        class_content = None if observed_classes is None else tuple(sorted(observed_classes.items()))
        acquisition = (process_id, regime, observation["recovered"], count_interval, class_content)
        if acquisition in acquisition_partitions:
            previous_partition, previous_id = acquisition_partitions[acquisition]
            require(previous_partition == partition, "FOSSIL_OBSERVATION_CONTENT_LEAKAGE",
                    "identical process, acquisition regime, recovery and observed payload "
                    f"across partitions: {previous_id!r} ({previous_partition}) and "
                    f"{observation_id!r} ({partition})", f"/observations/{len(observations)}")
        else:
            acquisition_partitions[acquisition] = (partition, observation_id)
        observations.append({
            "observation_id": observation_id, "process_id": process_id,
            "partition": partition, "dependence": observation["dependence"],
            **({"acquisition_content_digests": list(content_identities)} if has_attachment else {}),
            **({"measurement_values_replayed": True}
               if has_attachment and raw_observation["acquisition_attachment"]["representation"] == MEASUREMENT_RECORD else {}),
            "specimen_group": specimen, "site_group": site, "source_family": family,
            "deposit": regime[0], "laboratory": regime[1], "instrument": regime[2],
            "preservation_regime": regime[3], "recovered": observation["recovered"],
            "observed_count_interval": None if count_interval is None else {
                "lower": count_interval[0], "upper": count_interval[1]},
            "observed_class_distribution": observed_classes,
            "observed_interval_probability": likelihood,
            "classification_compatible": class_compatible,
            "compatible": compatible,
            "certain_ecological_absence": False,
            "observation_likelihood_digest": observation["observation_likelihood_digest"],
            "source_digest": observation["source_digest"],
        })
        partitions.add(partition)
        if partition == "calibration":
            calibration_regimes.add(regime)
        else:
            withheld_regimes.add(regime)
    require(partitions == {"calibration", "withheld"}
            and recovered_partitions == {"calibration", "withheld"}, "FOSSIL_HELD_OUT_PARTITIONS")
    require(any(regime not in calibration_regimes for regime in withheld_regimes),
            "FOSSIL_SHIFTED_HOLDOUT_REQUIRED")

    claim = _fields(value["claim"], {
        "predictions", "observation_compatibility", "all_recovered_observations_compatible",
        "ecological_conclusion",
    }, "FOSSIL_CLAIM_FIELDS")
    claimed_predictions = _map(claim["predictions"], process_ids, "FOSSIL_PREDICTION_CLAIMS")
    for prediction in predictions:
        submitted = _fields(claimed_predictions[prediction["process_id"]], {
            "occurrence_probability", "expected_registered_count", "central_count_interval",
        }, "FOSSIL_PREDICTION_CLAIM")
        require(rational(submitted["occurrence_probability"]) == prediction["occurrence_probability"]
                and rational(submitted["expected_registered_count"]) == prediction["expected_registered_count"]
                and _count_interval(submitted["central_count_interval"], "FOSSIL_PREDICTION_INTERVAL")
                == (prediction["central_count_interval"]["lower"], prediction["central_count_interval"]["upper"]),
                "FOSSIL_PREDICTION_CLAIM")
    recovered = [observation for observation in observations if observation["recovered"]]
    claimed_compatibility = _map(claim["observation_compatibility"],
                                 {observation["observation_id"] for observation in recovered},
                                 "FOSSIL_COMPATIBILITY_CLAIMS")
    for observation in recovered:
        require(claimed_compatibility[observation["observation_id"]] is observation["compatible"],
                "FOSSIL_COMPATIBILITY_CLAIM")
    all_compatible = all(observation["compatible"] for observation in recovered)
    require(claim["all_recovered_observations_compatible"] is all_compatible,
            "FOSSIL_COMPATIBILITY_CLAIM")
    require(claim["ecological_conclusion"] == "not-established", "FOSSIL_ECOLOGICAL_AUTHORITY")

    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED" if all_compatible else "OBSERVATION_CONTRADICTION",
        "scheme": "finite-binomial-fossil-observation-with-explicit-unknown/v1",
        "model_identity": model_identity,
        "study_sampling": model["study_sampling"],
        "prediction_coverage": coverage,
        "process_predictions": predictions,
        "observations": observations,
        "withheld_observation_count": sum(observation["partition"] == "withheld" for observation in observations),
        "all_recovered_observations_compatible": all_compatible,
        "withheld_dates_or_observations_independent_of_candidate": True,
        "source_family_holdout_enforced": True,
        "shifted_regime_diagnostics_retained": True,
        "shared_specimen_partition_leakage_rejected": True,
        "missing_observations_converted_to_absence": False,
        "unknown_classes_assigned_to_known_classes": False,
        "image_count_classification_uncertainty_retained": True,
        "synthetic_latent_recovery_authority": "MODEL_CONDITIONAL_ONLY",
        "real_validation_authority": "NOT_ESTABLISHED",
        "ecological_turnover_or_extinction_established": False,
        "actual_study_sampling_established": False,
        "empirical_physical_validation_established": False,
        "native_profile_replay_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {
            "maximum_states": _MAX_STATES, "maximum_processes": _MAX_PROCESSES,
            "maximum_observations": _MAX_OBSERVATIONS, "maximum_classes": _MAX_CLASSES,
            "maximum_individuals_per_state": _MAX_INDIVIDUALS, "rational_input_max_bits": 4096,
        },
    }
