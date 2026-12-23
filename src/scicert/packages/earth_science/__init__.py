"""SciCert source constructors for stratigraphic, paleogeographic and basin inference.

The compiler obtains positional argument order and declaration categories from
this package. Verification consumes the original bytes of the independently
selected scientific request and returns the established per-operator report.
"""
import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from scicert.packages.answer_outputs import AttainableBounds, Category, Enclosure, IntervalSet, reading_conflict_output

NAME = "earth_science"
VERSION = "1.0"

_STRATIGRAPHIC_OUTPUTS = {
    "identification": Category("identification_status", unavailable=("unresolved-model-conditional/v1",)),
    "attainable_targets": IntervalSet("identified_target_intervals", "identified_target_values",
                                      exact_kind_field="result_kind", attainable_bounds_field="conditioned_target"),
    "prior_targets": IntervalSet("prior_target_intervals", "prior_target_values",
                                 exact_kind_field="result_kind", attainable_bounds_field="prior_target"),
}

_DATED_POSTERIOR_OUTPUTS = {}
for _prefix, _phase in (("", ""), ("heldout_", "heldout_validation")):
    _DATED_POSTERIOR_OUTPUTS[_prefix + "event_probability"] = Enclosure(
        "target_event_probability_over_priors", unit="1", phase=_phase, optional_field=True)
    _DATED_POSTERIOR_OUTPUTS[_prefix + "future_reading_probability"] = Enclosure(
        "future_reading_probability_over_priors", unit="1", phase=_phase, optional_field=True,
        result_kind_field="future_reading_result_kind",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "joint_future_reading_probability"] = Enclosure(
        "joint_future_reading_probability_over_priors", unit="1", phase=_phase, optional_field=True,
        result_kind_field="joint_future_reading_result_kind",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "joint_future_reading_prior_family_probability"] = Enclosure(
        "joint_future_reading_probability_over_prior_family", unit="1", phase=_phase, optional_field=True,
        result_kind_field="joint_future_reading_prior_family_result_kind",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "prior_sensitivity_target_probability"] = Enclosure(
        "target_event_probability_over_prior_family", unit="1", phase=_phase, optional_field=True,
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "archive_probability_over_prior_family"] = Enclosure(
        "archive_probabilities_over_prior_family", unit="1", phase=_phase, optional_field=True,
        member_slot="archive", roster_field="archives", result_kind_field="history_mode_prior_family_result_kind",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "world_probability_over_prior_family"] = Enclosure(
        "archive_and_world_probabilities_over_prior_family", unit="1", phase=_phase, optional_field=True,
        member_slot="archive", roster_field="archives", secondary_slot="world",
        secondary_roster=("archives", "world_reports"), result_kind_field="history_mode_prior_family_result_kind",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "calendar_age_window_probability"] = Enclosure(
        "calendar_age_window_probability_over_priors", unit="1", phase=_phase, optional_field=True,
        request_format="scicert-stratigraphic-history-posterior-request/2")
    _DATED_POSTERIOR_OUTPUTS[_prefix + "archive_probability_given_calendar_age_window"] = Enclosure(
        "calendar_age_archive_probabilities_over_priors", unit="1", phase=_phase, optional_field=True,
        member_slot="archive", roster_field="archives",
        request_format="scicert-stratigraphic-history-posterior-request/2")
    for _name, _field in (
            ("joint_target_event_and_calendar_age_window_probability", "joint_target_event_and_calendar_age_window_probability_over_priors"),
            ("target_event_probability_given_calendar_age_window", "target_event_probability_given_calendar_age_window_over_priors")):
        _DATED_POSTERIOR_OUTPUTS[_prefix + _name] = Enclosure(
            _field, unit="1", phase=_phase, optional_field=True,
            request_format="scicert-stratigraphic-history-posterior-request/2")
    for _name, _relation in (("first_before_second", "first-before-second"),
                             ("second_before_first", "second-before-first"), ("simultaneous_events", "equal")):
        _DATED_POSTERIOR_OUTPUTS[_prefix + _name] = Enclosure(
            "temporal_order_probabilities_over_priors", unit="1", phase=_phase, member=_relation, optional_field=True)
_DATED_POSTERIOR_OUTPUTS["heldout_date_band_probability"] = Enclosure(
    "joint_heldout_date_band_probability_over_priors", unit="1", phase="heldout_validation", optional_field=True)
_DATED_POSTERIOR_OUTPUTS["heldout_history_evidence_factor"] = Enclosure(
    "history_evidence_comparison", unit="1", member="first_to_second_factor", phase="heldout_validation",
    optional_field=True, request_format="scicert-stratigraphic-history-posterior-request/2")
_DATED_POSTERIOR_OUTPUTS["heldout_history_evidence_status"] = Category(
    "history_evidence_comparison", phase="heldout_validation", member_field="status",
    unavailable=("baseline-zero-evidence", "baseline-normalizer-unresolved", "unresolved"),
    available=("first-favored", "second-favored", "within-factor", "both-outcomes-zero"),
    request_format="scicert-stratigraphic-history-posterior-request/2")

ANSWER_OUTPUTS = {
    "stratigraphic_identification": {
        **_STRATIGRAPHIC_OUTPUTS,
        "reading_conflict_status": reading_conflict_output("scicert-stratigraphic-identification-request/5"),
        "physical_fit_status": Category(
            "physical_fit_by_world", member_slot="world", roster_field="uncertainty_dependencies",
            member_field="status", require_resolved=True, unavailable=("unresolved",),
            available=("attained", "excluded", "no-dated-prior", "individually-attainable-jointly-incompatible"),
            request_format="scicert-stratigraphic-identification-request/5"),
    },
    "stratigraphic_history_set": {
        **_STRATIGRAPHIC_OUTPUTS,
        "reading_conflict_status": reading_conflict_output("scicert-stratigraphic-history-set-request/5"),
        "heldout_attainable_targets": AttainableBounds("conditioned_target", phase="heldout_validation"),
        "heldout_discrimination_status": Category(
            "heldout_discrimination", phase="heldout_validation", member_field="status", require_resolved=True,
            request_format="scicert-stratigraphic-history-set-request/5",
            available=("first-retained", "second-retained", "both-retained", "both-excluded"),
            unavailable=("unresolved", "baseline-excluded")),
    },
    "stratigraphic_history_posterior": _DATED_POSTERIOR_OUTPUTS,
    "joint_chronology": {"chronology_resolution": Category("resolution")},
    "charge_identification": {"mechanism_resolution": Category("resolution")},
    "fossil_conditioned_charge": {"conditioning_resolution": Category("resolution"),
                                 "charge_probability": Enclosure("conditional_probability", unit="1")},
    "calibrated_fossil_history": {"history_preference": Category("status"),
                                "target_posterior": Enclosure("target_posterior_outer", unit="1")},
    "calibrated_assemblage_history": {"history_resolution": Category("status")},
    "paleogeographic_charge": {"charge_resolution": Category("status")},
    "calibrated_basin_charge": {"forecast_resolution": Category("status"),
                               "charge_probability": Enclosure("posterior_outer", unit="1", member="charge_at_least_threshold")},
    "tectonic_basin_charge": {"forecast_resolution": Category("status"),
                             "charge_probability": Enclosure("posterior_outer", unit="1", member="charge_at_least_threshold")},
}

CONSTRUCTORS = {
    "stratigraphic_identification": (
        "chronology_digest", "model_digest", "archive_history", "target_event", "target_id",
    ),
    "stratigraphic_history_set": (
        "chronology_digest", "models_digest", "target_event", "target_id",
    ),
    "stratigraphic_history_posterior": (
        "chronology_digest", "models_digest", "target_event", "target_id",
    ),
    "joint_chronology": (
        "model_digest", "calibration_digest", "left_event", "right_event",
    ),
    "dated_horizon_support": (
        "chronology_digest", "event", "axis",
    ),
    "fossil_climate_comparison": (
        "chronology_digest", "responses_digest", "process_digest", "left_history", "right_history",
    ),
    "fossil_history_posterior": (
        "proxy_request_digest", "prior_digest", "target_history",
    ),
    "calibrated_fossil_history": (
        "posterior_request_digest", "calibration_plan_digest", "calibration_register_digest",
        "target_history", "regime", "risk",
    ),
    "calibrated_assemblage_history": (
        "chronology_digest", "histories_digest", "assay_digest", "observations_digest",
        "calibration_plan_digest", "calibration_register_digest", "regime", "target_history", "risk",
    ),
    "paleogeographic_separation": (
        "chronology_digest", "frames_digest", "left_site_digest", "right_site_digest", "target",
        "maximum_absolute_error",
    ),
    "basin_thermal_history": (
        "chronology_digest", "model_digest", "formation", "checkpoint", "observable", "observation_method",
        "target", "target_unit",
    ),
    "reservoir_charge": (
        "thermal_request_digest", "charge_law_digest", "formation", "trap", "checkpoint", "target",
        "target_unit",
    ),
    "fossil_conditioned_charge": (
        "fossil_request_digest", "charge_request_digest", "formation", "trap", "checkpoint", "threshold",
        "target_unit",
    ),
    "charge_identification": (
        "left_request_digest", "right_request_digest", "formation", "trap", "checkpoint", "threshold",
        "target_unit",
    ),
    "paleogeographic_charge": (
        "joint_charge_digest", "paleogeography_digest", "migration_law_digest", "formation", "trap",
        "checkpoint", "threshold", "target_unit",
    ),
    "calibrated_basin_charge": (
        "calibrated_history_digest", "thermal_request_digest", "basin_law_digest", "receiver_digest",
        "formation", "trap", "checkpoint", "basin_history", "threshold", "target_unit", "risk",
    ),
    "tectonic_basin_charge": (
        "basin_request_digest", "paleogeography_digest", "transport_law_digest", "tectonic_register_digest",
        "formation", "trap", "checkpoint", "basin_history", "threshold", "target_unit", "risk",
    ),
}
VALIDATION = {"calibrated_fossil_history"}
INFERENCE = set(CONSTRUCTORS) - VALIDATION


def check_arguments(profile, value):
    require(profile in CONSTRUCTORS, "SCIENTIFIC_UNSUPPORTED_CONSTRUCTOR")
    for name in CONSTRUCTORS[profile]:
        item = value[name]
        if name.endswith("_digest"):
            require(type(item) is str and re.fullmatch(r"sha256:[0-9a-f]{64}",item), "SCIENTIFIC_SOURCE_DIGEST")
        elif name == "risk":
            require(0 < rational(item) < 1, "SCIENTIFIC_TARGET_RANGE")
        elif name == "maximum_absolute_error":
            require(rational(item) >= 0, "SCIENTIFIC_TARGET_RANGE")
        elif name == "threshold":
            rational(item)
        else:
            require(type(item) is str and item.strip() == item and item, "SCIENTIFIC_TARGET_NAME")
    if profile == "joint_chronology":
        require(value["left_event"] != value["right_event"], "SCIENTIFIC_CHRONOLOGY_CONTRAST")
    if profile == "fossil_climate_comparison":
        require(value["left_history"] != value["right_history"], "SCIENTIFIC_HISTORY_COMPARISON")


def _file(store, key):
    require(type(key) is str and key in store, "SCIENTIFIC_ORIGINAL_REQUIRED")
    return store[key]


def _chronology_keys(p):
    require(type(p) is dict and type(p.get("controls")) is list and
            all(type(row) is dict for row in p["controls"]), "SCIENTIFIC_CHRONOLOGY_CONTROLS")
    return [p.get("model"), p.get("calibration"), *(row.get("source") for row in p["controls"])]


def _chronology(v, p, request, store):
    from scicert.evidence.joint_chronology import evaluate_joint_chronology

    require(p.get("model") == v["model_digest"] and p.get("calibration") == v["calibration_digest"] and
            type(p.get("contrasts")) is list and any(type(row) is dict and
                (row.get("left"), row.get("right")) == (v["left_event"], v["right_event"]) for row in p["contrasts"]),
            "SCIENTIFIC_CHRONOLOGY_TARGET")
    return evaluate_joint_chronology(request, adopted_digest=raw_digest(request),
                                     attachments={k: _file(store, k) for k in _chronology_keys(p)})


def _fossil_keys(p, store):
    require(type(p) is dict and type(p.get("observations")) is list and all(type(row) is dict for row in p["observations"]),
            "SCIENTIFIC_PROXY_OBSERVATIONS")
    return [p.get("chronology"), p.get("responses"), p.get("process"), *(row.get("acquisition") for row in p["observations"]),
            *_chronology_keys(decode(_file(store, p.get("chronology"))))]


def _fossils(v, p, request, store):
    from scicert.evidence.chronology_proxy import evaluate_chronology_proxy

    require(p.get("comparison") == [v["left_history"], v["right_history"]] and
            all(p.get(key) == v[key + "_digest"] for key in ("chronology", "responses", "process")),
            "SCIENTIFIC_FOSSIL_CLIMATE_TARGET")
    return evaluate_chronology_proxy(request, adopted_digest=raw_digest(request),
                                     attachments={k: _file(store, k) for k in _fossil_keys(p, store)})


def _fossil_posterior(v, p, request, store):
    from scicert.evidence.fossil_history_posterior import evaluate_fossil_history_posterior

    require(p.get("proxy_request") == v["proxy_request_digest"] and p.get("prior") == v["prior_digest"]
            and p.get("target_history") == v["target_history"], "SCIENTIFIC_FOSSIL_POSTERIOR_TARGET")
    keys = [p["proxy_request"], p["prior"], *_fossil_keys(decode(_file(store, p["proxy_request"])), store)]
    return evaluate_fossil_history_posterior(request, adopted_digest=raw_digest(request),
                                            attachments={k: _file(store, k) for k in keys})


def _basin_thermal(v, p, request, store):
    from scicert.evidence.basin_thermal_history import evaluate_basin_thermal_history

    require(all(p.get(k) == v[k + "_digest"] for k in ("chronology", "model")) and
            p.get("formation") == v["formation"] and type(p.get("checkpoints_oldest_first")) is list and
            v["checkpoint"] in p["checkpoints_oldest_first"][1:], "SCIENTIFIC_BASIN_THERMAL_TARGET")
    model = decode(_file(store, p["model"]))
    require(type(model) is dict and model.get("observable") == v["observable"] and
            model.get("observation_method") == v["observation_method"], "SCIENTIFIC_BASIN_THERMAL_TARGET")
    # Each adopted model predicts all six quantities. Selecting a named output
    # is a projection of its report and cannot change its fit or held-out cases.
    units = {"dose": "1", "converted_fraction": "1", "unconverted_fraction": "1",
             "converted_potential_kg_per_tonne": "kg/tonne", "remaining_potential_kg_per_tonne": "kg/tonne",
             "observed_index": "percent" if v["observable"] == "vitrinite-reflectance-percent" else "1"}
    require(units.get(v["target"]) == v["target_unit"], "SCIENTIFIC_BASIN_THERMAL_TARGET")
    require(type(p.get("observations")) is list and all(type(row) is dict for row in p["observations"]),
            "SCIENTIFIC_BASIN_THERMAL_OBSERVATIONS")
    keys = [p["model"], p["chronology"], *(row.get("source") for row in p["observations"])]
    keys.extend(_chronology_keys(decode(_file(store, p["chronology"]))))
    report = evaluate_basin_thermal_history(request, adopted_digest=raw_digest(request),
                                           attachments={k: _file(store, k) for k in keys})
    intervals = {
        chronology: {name: scenario["predictions_after_fit"][v["checkpoint"]].get(v["target"], [])
                     for name, scenario in histories.items()}
        for chronology, histories in report["scenarios"].items()
    }
    return {**report, "selected_response": {
        "formation": v["formation"], "checkpoint": v["checkpoint"], "observable": v["observable"],
        "observation_method": v["observation_method"], "target": v["target"], "unit": v["target_unit"],
        "predictions_after_fit": intervals,
    }}


def verify(profile, value, store, request_bytes):
    request = request_bytes
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    selected = decode(request)
    require(type(selected) is dict, "SCIENTIFIC_VERIFICATION_REQUEST")
    if profile in ("stratigraphic_identification", "stratigraphic_history_set"):
        from . import stratigraphic_identification
        report = stratigraphic_identification.evaluate_source(
            value, store, request, history_set=profile == "stratigraphic_history_set")
        return {"status": report["status"], "request_sha256": raw_digest(request), profile: report}
    if profile == "stratigraphic_history_posterior":
        from .stratigraphic_posterior import evaluate_source
        report = evaluate_source(value, store, request)
        return {"status": report["status"], "request_sha256": raw_digest(request), profile: report}
    if profile == "joint_chronology":
        report = _chronology(value, selected, request, store)
    elif profile == "fossil_climate_comparison":
        report = _fossils(value, selected, request, store)
    elif profile == "fossil_history_posterior":
        report = _fossil_posterior(value, selected, request, store)
    elif profile == "basin_thermal_history":
        report = _basin_thermal(value, selected, request, store)
    elif profile == "dated_horizon_support":
        from scicert.evidence.dated_horizon import evaluate
        require(selected.get("chronology") == value["chronology_digest"] and
                all(selected.get(k) == value[k] for k in ("event","axis")), "SCIENTIFIC_DATED_HORIZON_TARGET")
        report = evaluate(request, adopted_digest=raw_digest(request), attachments=store)
    elif profile == "charge_identification":
        from scicert.evidence.charge_identification import evaluate
        require(all(selected.get(k) == value[k+"_digest"] for k in ("left_request","right_request")) and
                all(selected.get(k) == value[k] for k in ("formation","trap","checkpoint")) and
                selected.get("material_gap_kg") == value["threshold"] and value["target_unit"] == "kg",
                "SCIENTIFIC_CHARGE_IDENTIFICATION_TARGET")
        report = evaluate(request, adopted_digest=raw_digest(request), attachments=store)
    elif profile == "fossil_conditioned_charge":
        from scicert.evidence.fossil_charge import evaluate
        require(all(selected.get(k) == value[k+"_digest"] for k in ("fossil_request","charge_request")) and
                all(selected.get(k) == value[k] for k in ("formation","trap","checkpoint")) and
                selected.get("threshold_kg") == value["threshold"] and value["target_unit"] == "kg", "SCIENTIFIC_FOSSIL_CHARGE_TARGET")
        report = evaluate(request, adopted_digest=raw_digest(request), attachments=store)
    elif profile == "reservoir_charge":
        from scicert.evidence.reservoir_charge import evaluate
        require(selected.get("thermal_request") == value["thermal_request_digest"] and
                selected.get("charge_law") == value["charge_law_digest"] and
                all(selected.get(k) == value[k] for k in ("formation","trap","checkpoint")) and
                selected.get("quantity") == value["target"] and value["target_unit"] == "kg", "SCIENTIFIC_RESERVOIR_CHARGE_TARGET")
        report = evaluate(request, adopted_digest=raw_digest(request), attachments=store)
    elif profile == "calibrated_assemblage_history":
        from scicert.evidence.assemblage_history import evaluate_source
        report = evaluate_source(value, store, request)
    elif profile == "calibrated_fossil_history":
        from scicert.evidence.calibrated_fossil_history import evaluate_source
        report = evaluate_source(value, store, request)
    elif profile == "paleogeographic_separation":
        from scicert.evidence.paleogeography import evaluate_source
        report = evaluate_source(value, store, request)
    elif profile == "paleogeographic_charge":
        from scicert.evidence.paleogeographic_charge import evaluate_source
        report = evaluate_source(value, store, request)
    elif profile == "calibrated_basin_charge":
        from scicert.evidence.calibrated_basin_charge import evaluate_source
        report = evaluate_source(value, store, request)
    elif profile == "tectonic_basin_charge":
        from scicert.evidence.tectonic_basin_charge import evaluate_source
        report = evaluate_source(value, store, request)
    else:
        require(False, "SCIENTIFIC_UNSUPPORTED_CONSTRUCTOR")
    return {"status":"OPEN","request_sha256":raw_digest(request),profile:report}
