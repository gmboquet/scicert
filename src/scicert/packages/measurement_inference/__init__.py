"""Finite-world inference from measurements that share nuisance parameters."""
from collections.abc import Mapping
import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence import finite_world_measurements
from scicert.numerics.rational import format_q
from scicert.packages.outer_interval_answers import ExactIntervalUnion, OuterIntervalUnion
from scicert.packages.answer_outputs import AttainableBounds, Category, Enclosure, IntervalSet, reading_conflict_output
from scicert.packages.evidence import original_bytes


NAME = "measurement_inference"
VERSION = "1.0"
OPERATOR = "joint_identification"
POSTERIOR = "history_posterior"
CALIBRATED = "calibrated_history_set"
PROSPECTIVE = "prospective_proxy"
SENSITIVITY = "calibrated_history_sensitivity"
CALIBRATION_MIXTURE = "calibration_mixture_posterior"
DISSIPATIVE_MEAN = "dissipative_window_mean"
COUPLED_SET = "coupled_history_set"
COUPLED_HORIZON_MEAN = "coupled_horizon_mean"
COUPLED_THRESHOLD_PASSAGE = "coupled_threshold_passage"
COUPLED_GUARDED_RESPONSE = "coupled_guarded_response"
COUPLED_GUARDED_OBSERVATIONS = "coupled_guarded_observations"
COUPLED_GUARDED_EPOCH = "coupled_guarded_epoch"
REFINED_SET = "refined_coupled_history_set"
REFINED_POSTERIOR = "refined_coupled_history_posterior"
COUPLED_POSTERIOR = "coupled_history_posterior"
_MIXTURE_RANGE_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/3"
_MIXTURE_CHRONOLOGY_REQUESTS = ("scicert-coupled-calibration-mixture-posterior-request/4",
                                "scicert-coupled-calibration-mixture-posterior-request/5")
_MIXTURE_CONFLICT_REQUEST = "scicert-joint-calibration-chronology-conflict-request/1"
_MIXTURE_JOINT_FORECAST_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/6"
_MIXTURE_MODE_REQUESTS = (*_MIXTURE_CHRONOLOGY_REQUESTS, _MIXTURE_JOINT_FORECAST_REQUEST)
_MIXTURE_RANGE_REQUESTS = (_MIXTURE_RANGE_REQUEST, *_MIXTURE_CHRONOLOGY_REQUESTS)
_MIXTURE_FAMILY_REQUESTS = ("scicert-coupled-calibration-mixture-posterior-request/2", _MIXTURE_RANGE_REQUEST,
                            *_MIXTURE_MODE_REQUESTS)
_COMPONENT_REQUEST = "scicert-coupled-history-posterior-request/7"
_MODE_FORECAST_REQUEST = "scicert-coupled-history-posterior-request/15"
_MODE_ROSTER_REQUESTS = ("scicert-coupled-history-posterior-request/14", _MODE_FORECAST_REQUEST)
WINDOW_SET = "window_history_set"
WINDOW_POSTERIOR = "window_history_posterior"
IDENTIFIED_TRANSPORT = "identified_target_transport"
CONSTRUCTORS = {name: ("model_digest", "target_id") for name in
                (OPERATOR, POSTERIOR, CALIBRATED, COUPLED_SET, REFINED_SET, REFINED_POSTERIOR, COUPLED_POSTERIOR, DISSIPATIVE_MEAN,
                 COUPLED_HORIZON_MEAN, COUPLED_THRESHOLD_PASSAGE, COUPLED_GUARDED_RESPONSE)}
for name in (COUPLED_GUARDED_OBSERVATIONS, COUPLED_GUARDED_EPOCH):
    CONSTRUCTORS[name] = ("model_digest", "target_id", "observations_digest")
CONSTRUCTORS[PROSPECTIVE] = ("model_digest", "target_id", "acquisition_digest")
CONSTRUCTORS[SENSITIVITY] = CONSTRUCTORS[CALIBRATION_MIXTURE] = ("protocol_digest", "target_id")
for name in (WINDOW_SET, WINDOW_POSTERIOR):
    CONSTRUCTORS[name] = ("model_digest", "target_id", "window_digest")
CONSTRUCTORS[IDENTIFIED_TRANSPORT] = ("source_request_digest", "destination_request_digest", "scale", "offset",
                                      "source_estimate", "source_absolute_error")
INFERENCE = set(CONSTRUCTORS)
VALIDATION = set()
UNRESOLVED_STATUS = "unresolved-model-conditional/v1"
ANSWER_OUTPUTS = {name: {"identification": Category("identification_status", (UNRESOLVED_STATUS,)),
                         "attainable_targets": IntervalSet("identified_target_intervals", "identified_target_values",
                                                           exact_kind_field="result_kind")}
                  for name in (OPERATOR, CALIBRATED, COUPLED_SET)}
ANSWER_OUTPUTS[IDENTIFIED_TRANSPORT] = {
    "transported_targets": IntervalSet("destination_target_intervals", "destination_target_values",
                                       exact_kind_field="result_kind"),
}
ANSWER_OUTPUTS[COUPLED_SET].update(
    reading_conflict_status=reading_conflict_output("scicert-coupled-history-set-request/2"),
    joint_fit_status=Category(
        "joint_fit_diagnostics", unavailable=("inconclusive-individual-attainability",), require_resolved=True,
        member_slot="world", roster_field="worlds", member_field="status",
        available=("individually-attainable-jointly-incompatible", "single-reading-incompatibility"),
        request_format="scicert-coupled-history-set-request/1"),
    physical_fit_status=Category(
        "attainment_by_world", unavailable=("unresolved",), require_resolved=True,
        member_slot="world", roster_field="worlds", member_field="physical_fit_status",
        available=("attained", "excluded", "individually-attainable-jointly-incompatible"),
        request_format="scicert-coupled-history-set-request/2"),
    attainable_targets=IntervalSet("identified_target_intervals", "identified_target_values",
                                   exact_kind_field="result_kind", attainable_bounds_field="conditioned_target"),
    prior_targets=IntervalSet("prior_target_intervals", "prior_target_values",
                              exact_kind_field="result_kind", attainable_bounds_field="prior_target"),
)
ANSWER_OUTPUTS[SENSITIVITY] = {
    "sensitivity": Category("sensitivity_status", ("inconclusive",), require_resolved=True),
    "any_alternative_targets": AttainableBounds("any_alternative"),
    "every_alternative_targets": AttainableBounds("every_alternative"),
}
_DISSIPATIVE_RATE_REQUESTS = ("scicert-dissipative-window-mean-request/3", "scicert-dissipative-window-mean-request/4")
_DISSIPATIVE_INTERVENTION_REQUESTS = ("scicert-dissipative-window-mean-request/5", "scicert-dissipative-window-mean-request/6")
ANSWER_OUTPUTS[DISSIPATIVE_MEAN] = {
    "criterion_status": Category("criterion_status", unavailable=("unresolved",), require_resolved=True,
                                 available=("established", "witnessed-violation", "excluded"),
                                 request_format=("scicert-dissipative-window-mean-request/2", _DISSIPATIVE_RATE_REQUESTS[1],
                                                 _DISSIPATIVE_INTERVENTION_REQUESTS[1])),
    "fit_status": Category("conditioned_fit_status", unavailable=("unresolved",), require_resolved=True,
                           available=("inhabited", "excluded")),
    "prior_mean": Enclosure("prior_mean_hull", unit_field="unit", unresolved_unit_from_slot=True),
    "conditioned_mean": Enclosure("assessable_conditioned_mean_hull", unit_field="unit", unresolved_unit_from_slot=True),
    "prior_net_rate": Enclosure("prior_net_rate_hull", unit_field="net_rate_unit",
                                request_format=_DISSIPATIVE_RATE_REQUESTS, unresolved_unit_from_slot=True),
    "conditioned_net_rate": Enclosure("assessable_conditioned_net_rate_hull", unit_field="net_rate_unit",
                                      request_format=_DISSIPATIVE_RATE_REQUESTS, unresolved_unit_from_slot=True),
    "prior_intervention_effect": Enclosure("prior_intervention_effect_hull", unit_field="unit",
                                           request_format=_DISSIPATIVE_INTERVENTION_REQUESTS, unresolved_unit_from_slot=True),
    "conditioned_intervention_effect": Enclosure("assessable_conditioned_intervention_effect_hull", unit_field="unit",
                                                 request_format=_DISSIPATIVE_INTERVENTION_REQUESTS, unresolved_unit_from_slot=True),
}
ANSWER_OUTPUTS[REFINED_SET] = {
    "prior_targets": AttainableBounds("prior_target"),
    "attainable_targets": AttainableBounds("conditioned_target"),
    "fit_status": Category("fit_status", unavailable=("unresolved",), require_resolved=True, available=("inhabited", "excluded")),
    "world_fit_status": Category("worlds", member_slot="world", member_field="fit_status", roster_field="registered_worlds",
                                 unavailable=("unresolved",), require_resolved=True, available=("inhabited", "excluded")),
}
ANSWER_OUTPUTS[COUPLED_HORIZON_MEAN] = {
    "prior_mean": ANSWER_OUTPUTS[DISSIPATIVE_MEAN]["prior_mean"],
    "conditioned_mean": ANSWER_OUTPUTS[DISSIPATIVE_MEAN]["conditioned_mean"],
    "prior_mean_values": AttainableBounds("prior_mean"),
    "attainable_means": AttainableBounds("conditioned_mean"),
    "fit_status": ANSWER_OUTPUTS[REFINED_SET]["fit_status"],
    "world_fit_status": ANSWER_OUTPUTS[REFINED_SET]["world_fit_status"],
}
_PASSAGE_REQUEST = "scicert-coupled-threshold-passage-request/1"
_PASSAGE_STATUSES = ("attainment-enclosed", "no-attainment", "mixed-attainment", "excluded")
_PASSAGE_CATEGORIES = {
    "fit_status": Category("fit_status", unavailable=("unresolved",), available=("inhabited", "excluded")),
    "world_fit_status": Category("worlds", member_slot="world", roster_field="registered_worlds",
                                 member_field="fit_status", unavailable=("unresolved",), available=("inhabited", "excluded")),
    "passage_status": Category("passage_status", unavailable=("unresolved",), available=_PASSAGE_STATUSES),
    "world_passage_status": Category("worlds", member_slot="world", roster_field="registered_worlds",
                                     member_field="passage_status", unavailable=("unresolved",),
                                     available=("attainment-enclosed", "no-attainment", "excluded")),
}
ANSWER_OUTPUTS[COUPLED_THRESHOLD_PASSAGE] = {
    **_PASSAGE_CATEGORIES,
    "first_attainment_time": Enclosure("first_attainment_time_bounds", unit="s", time_datum_field="time_datum",
                                      request_format=_PASSAGE_REQUEST),
    "world_first_attainment_time": Enclosure("worlds", unit="s", time_datum_field="time_datum", member_slot="world",
                                             roster_field="registered_worlds", member_field="first_attainment_time_bounds",
                                             request_format=_PASSAGE_REQUEST),
}
def _terminal_outputs(request_format):
    registered = {"unit_field": "unit", "request_format": request_format, "request_unit_object": "response"}
    world = {"member_slot": "world", "roster_field": "registered_worlds"}
    return {
        "terminal_state_regions": OuterIntervalUnion("terminal_regions", **registered),
        "world_terminal_state_regions": OuterIntervalUnion("worlds", member_field="terminal_regions", **world, **registered),
        "terminal_state": Enclosure("terminal_bounds", unresolved_unit_from_slot=True, **registered),
        "world_terminal_state": Enclosure("worlds", member_field="terminal_bounds", unresolved_unit_from_slot=True,
                                          **world, **registered),
    }


ANSWER_OUTPUTS[COUPLED_GUARDED_RESPONSE] = {
    **_PASSAGE_CATEGORIES, **_terminal_outputs("scicert-coupled-guarded-response-request/1"),
}
_OBSERVATION_FIT = {
    "fit_status": _PASSAGE_CATEGORIES["fit_status"],
    "world_fit_status": _PASSAGE_CATEGORIES["world_fit_status"],
    "prefit_status": Category("prefit_status", unavailable=("unresolved",), available=("inhabited", "excluded")),
    "world_prefit_status": Category("worlds", member_slot="world", roster_field="registered_worlds",
                                    member_field="prefit_status", unavailable=("unresolved",),
                                    available=("inhabited", "excluded")),
}
ANSWER_OUTPUTS[COUPLED_GUARDED_OBSERVATIONS] = {
    **_OBSERVATION_FIT,
    "reading_conflict_status": Category("reading_conflict_status", unavailable=("unresolved",),
                                        available=("compatible", "prefit-excluded", "single-reading-incompatibility",
                                                   "individually-attainable-jointly-incompatible")),
    "individual_reading_fit": Category("individual_readings", member_slot="reading", roster_field="observations",
                                       member_field="fit_status", unavailable=("unresolved",),
                                       available=("inhabited", "excluded")),
    **_terminal_outputs("scicert-coupled-guarded-observations-request/1"),
}
_EPOCH_REQUEST = "scicert-coupled-guarded-epoch-request/1"
_DATED_EPOCH_REQUEST = "scicert-coupled-guarded-epoch-request/2"
_READOUT_EPOCH_REQUEST = "scicert-coupled-guarded-epoch-request/3"
_EPOCH_REQUESTS = (_EPOCH_REQUEST, _DATED_EPOCH_REQUEST, _READOUT_EPOCH_REQUEST)
_EPOCH_CLOCK = {"time_datum_field": "time_datum", "request_format": _EPOCH_REQUESTS}
_EPOCH_WORLD = {"member_slot": "world", "roster_field": "registered_worlds"}
_READOUT_COORDINATE = {"unit_field": "unit", "request_unit_object": "response", "request_format": _READOUT_EPOCH_REQUEST}
ANSWER_OUTPUTS[COUPLED_GUARDED_EPOCH] = {
    **_OBSERVATION_FIT, **_terminal_outputs(_EPOCH_REQUESTS),
    "registered_acquisition_age": Enclosure("epoch_age_bounds", unit="s", **_EPOCH_CLOCK),
    "admissible_acquisition_age": Enclosure("admissible_epoch_age_bounds", unit="s", time_datum_field="time_datum",
                                            request_format=(_DATED_EPOCH_REQUEST, _READOUT_EPOCH_REQUEST)),
    "acquisition_age": Enclosure("acquisition_age_bounds", unit="s", **_EPOCH_CLOCK),
    "world_acquisition_age": Enclosure("worlds", member_field="acquisition_age_bounds", unit="s", **_EPOCH_CLOCK, **_EPOCH_WORLD),
    "acquisition_age_regions": OuterIntervalUnion("acquisition_age_regions", unit_field="time_unit",
                                                  request_unit_object="window", **_EPOCH_CLOCK),
    "world_acquisition_age_regions": OuterIntervalUnion("worlds", member_field="acquisition_age_regions", unit_field="time_unit",
                                                        request_unit_object="window", **_EPOCH_CLOCK, **_EPOCH_WORLD),
    "acquisition_state": Enclosure("acquisition_state_bounds", unresolved_unit_from_slot=True, **_READOUT_COORDINATE),
    "world_acquisition_state": Enclosure("worlds", member_field="acquisition_state_bounds", unresolved_unit_from_slot=True,
                                         **_READOUT_COORDINATE, **_EPOCH_WORLD),
    "acquisition_state_regions": OuterIntervalUnion("acquisition_state_regions", **_READOUT_COORDINATE),
    "world_acquisition_state_regions": OuterIntervalUnion("worlds", member_field="acquisition_state_regions",
                                                          **_READOUT_COORDINATE, **_EPOCH_WORLD),
    "attainable_acquisition_ages": ExactIntervalUnion("exact_acquisition_age_regions", unit_field="time_unit",
                                                      request_unit_object="window", time_datum_field="time_datum",
                                                      request_format=_READOUT_EPOCH_REQUEST),
    "attainable_acquisition_states": ExactIntervalUnion("exact_acquisition_state_regions", **_READOUT_COORDINATE),
    "attainable_terminal_states": ExactIntervalUnion("exact_terminal_regions", **_READOUT_COORDINATE),
    "reading_conflict_status": Category("reading_conflict_status", unavailable=("unresolved",),
                                        available=("compatible", "individually-attainable-jointly-incompatible"),
                                        request_format=_READOUT_EPOCH_REQUEST),
}
ANSWER_OUTPUTS[WINDOW_SET] = {
    "attainable_targets": IntervalSet("identified_target_intervals", "identified_target_values", exact_kind_field="result_kind"),
    "threshold_event": Category("event_status", ("inconclusive",), require_resolved=True),
}
ANSWER_OUTPUTS[WINDOW_POSTERIOR] = {
    "event_probability": Enclosure("target_event_probability_over_priors", unit="1"),
}
ANSWER_OUTPUTS[CALIBRATION_MIXTURE] = {
    **ANSWER_OUTPUTS[WINDOW_POSTERIOR],
    "reading_conflict_status": reading_conflict_output(_MIXTURE_CONFLICT_REQUEST),
    "calibration_probability": Enclosure("calibration_probabilities_over_priors", unit="1",
                                         member_slot="calibration", roster_field="calibrations"),
    "joint_probability": Enclosure("joint_probabilities_over_priors", unit="1", member_slot="calibration",
                                  roster_field="calibrations", secondary_slot="world", secondary_roster="worlds"),
    "world_probability": Enclosure("world_probabilities_over_priors", unit="1", member_slot="world",
                                   roster_field="worlds", request_format=_MIXTURE_MODE_REQUESTS),
    "chronology_mode_probability": Enclosure("chronology_mode_probabilities_over_priors", unit="1",
                                              member_slot="component", roster_field="chronology_modes",
                                              request_format=_MIXTURE_MODE_REQUESTS),
    "future_reading_probability": Enclosure("future_reading_probability_over_priors", unit="1", optional_field=True,
                                             request_format=_MIXTURE_CHRONOLOGY_REQUESTS),
    "joint_future_reading_probability": Enclosure("joint_future_reading_probability_over_priors", unit="1",
                                                   request_format=_MIXTURE_JOINT_FORECAST_REQUEST),
    **{label: Enclosure("temporal_order_probabilities_over_priors", unit="1", member=label, optional_field=True,
                        request_format=_MIXTURE_MODE_REQUESTS)
       for label in ("first_before_second", "second_before_first", "simultaneous_readings")},
    "family_status": Category("family_status", unavailable=("positivity-unresolved",),
                              available=("all-positive", "partly-defined", "zero-evidence"),
                              request_format=_MIXTURE_FAMILY_REQUESTS),
    "family_event_probability": Enclosure("family_target_event_probability", unit="1",
                                          request_format=_MIXTURE_FAMILY_REQUESTS, result_kind_field="family_result_kind"),
    "family_calibration_probability": Enclosure(
        "family_calibration_probabilities", unit="1", member_slot="calibration", roster_field="calibrations",
        request_format=_MIXTURE_FAMILY_REQUESTS, result_kind_field="family_result_kind"),
    "family_world_probability": Enclosure(
        "family_world_probabilities", unit="1", member_slot="world", roster_field="worlds",
        request_format=_MIXTURE_FAMILY_REQUESTS, result_kind_field="family_result_kind"),
    "family_joint_probability": Enclosure(
        "family_joint_probabilities", unit="1", member_slot="calibration", roster_field="calibrations",
        secondary_slot="world", secondary_roster="worlds", request_format=_MIXTURE_FAMILY_REQUESTS, result_kind_field="family_result_kind"),
    "family_chronology_mode_probability": Enclosure(
        "family_chronology_mode_probabilities", unit="1", member_slot="component", roster_field="chronology_modes",
        request_format=_MIXTURE_MODE_REQUESTS, result_kind_field="family_result_kind"),
    "family_joint_future_reading_probability": Enclosure(
        "family_joint_future_reading_probability", unit="1", request_format=_MIXTURE_JOINT_FORECAST_REQUEST,
        result_kind_field="family_result_kind"),
    "family_future_reading_probability": Enclosure(
        "family_future_reading_probability", unit="1",
        request_format=_MIXTURE_CHRONOLOGY_REQUESTS, result_kind_field="family_result_kind"),
    **{"family_" + label: Enclosure(
        "family_temporal_order_probabilities", unit="1", member=label, request_format=_MIXTURE_MODE_REQUESTS,
        result_kind_field="family_result_kind") for label in ("first_before_second", "second_before_first", "simultaneous_readings")},
    "attainable_probabilities": AttainableBounds("probability_range", request_format=_MIXTURE_RANGE_REQUESTS,
                                                result_kind_field="probability_range_status"),
    "probability_range_status": Category("probability_range_status",
                                         unavailable=("positivity-unresolved", "resource-unresolved"),
                                         available=("exact", "bounded", "zero-evidence"),
                                         request_format=_MIXTURE_RANGE_REQUESTS),
}
_CENSORED_REQUEST = "scicert-coupled-history-posterior-request/10"
_COMPARISON_REQUEST = "scicert-coupled-history-posterior-request/11"
_PLANNED_COMPARISON_REQUEST = "scicert-coupled-history-posterior-request/13"
_PLANNED_REQUESTS = ("scicert-coupled-history-posterior-request/12", _PLANNED_COMPARISON_REQUEST)
ANSWER_OUTPUTS[COUPLED_POSTERIOR] = {
    **ANSWER_OUTPUTS[WINDOW_POSTERIOR],
    "world_probability": Enclosure("world_probabilities_over_priors", unit="1", member_slot="world",
                                   roster_field="histories", optional_field=True),
    "lag_window_probability": Enclosure("lag_window_probability_over_priors", unit="1", optional_field=True),
    "joint_target_event_and_lag_window_probability": Enclosure(
        "joint_target_event_and_lag_window_probability_over_priors", unit="1", optional_field=True),
    "event_probability_given_lag_window": Enclosure(
        "target_event_probability_given_lag_window_over_priors", unit="1", optional_field=True),
    "outside_lag_window_probability": Enclosure("outside_lag_window_probability_over_priors", unit="1", optional_field=True),
    "joint_target_event_and_outside_lag_window_probability": Enclosure(
        "joint_target_event_and_outside_lag_window_probability_over_priors", unit="1", optional_field=True),
    "event_probability_outside_lag_window": Enclosure(
        "target_event_probability_outside_lag_window_over_priors", unit="1", optional_field=True),
    "lag_window_target_probability_contrast": Enclosure(
        "lag_window_target_probability_contrast_over_priors", unit="1", optional_field=True),
    "chronology_component_probability": Enclosure(
        "chronology_component_probability_over_priors", unit="1", request_format=_COMPONENT_REQUEST,
        result_kind_field="component_result_kind"),
    "joint_target_event_and_component_probability": Enclosure(
        "joint_target_event_and_component_probability_over_priors", unit="1", request_format=_COMPONENT_REQUEST,
        result_kind_field="component_result_kind"),
    "event_probability_given_chronology_component": Enclosure(
        "target_event_probability_given_chronology_component_over_priors", unit="1", request_format=_COMPONENT_REQUEST,
        result_kind_field="component_result_kind"),
    "chronology_mode_probability": Enclosure(
        "chronology_modes", unit="1", member_slot="component", roster_field="chronology_modes", member_field="probability",
        request_format=_MODE_ROSTER_REQUESTS, result_kind_field="chronology_modes_result_kind"),
    "joint_target_event_and_chronology_mode_probability": Enclosure(
        "chronology_modes", unit="1", member_slot="component", roster_field="chronology_modes",
        member_field="joint_target_event_probability", request_format=_MODE_ROSTER_REQUESTS,
        result_kind_field="chronology_modes_result_kind"),
    "event_probability_given_chronology_mode": Enclosure(
        "chronology_modes", unit="1", member_slot="component", roster_field="chronology_modes",
        member_field="conditional_target_event_probability", request_format=_MODE_ROSTER_REQUESTS,
        result_kind_field="chronology_modes_result_kind"),
    **{name + "_given_chronology_mode": Enclosure(
        "chronology_mode_orders", unit="1", member_slot="component", roster_field="chronology_mode_orders",
        member_field=name, request_format=_MODE_ROSTER_REQUESTS, result_kind_field="chronology_mode_order_result_kind")
       for name in ("first_before_second", "second_before_first", "simultaneous_readings")},
    "future_reading_probability_given_chronology_mode": Enclosure(
        "chronology_mode_forecasts", unit="1", member_slot="component", roster_field="chronology_modes",
        request_format=_MODE_FORECAST_REQUEST, result_kind_field="chronology_mode_forecast_result_kind"),
    "target_probability_within_world": Enclosure(
        "world_target_posteriors", unit="1", member_slot="world", roster_field="histories",
        member_field="target_event_probability", request_format=_MODE_FORECAST_REQUEST,
        result_kind_field="world_target_result_kind"),
    "target_probability_over_world_mixtures": Enclosure(
        "target_event_probability_over_world_mixtures", unit="1", request_format=_MODE_FORECAST_REQUEST,
        result_kind_field="world_mixture_target_result_kind"),
    "attainable_world_mixture_probabilities": AttainableBounds(
        "world_mixture_probability_range", request_format=_MODE_FORECAST_REQUEST,
        result_kind_field="world_mixture_range_status"),
    "coarsened_target_probability": Enclosure(
        "coarsened_target_probability_over_priors", unit="1", request_format=(_CENSORED_REQUEST, _COMPARISON_REQUEST),
        result_kind_field="coarsened_result_kind"),
    "coarsened_world_probability": Enclosure(
        "coarsened_world_probabilities_over_priors", unit="1", member_slot="world", roster_field="histories",
        request_format=_COMPARISON_REQUEST, result_kind_field="coarsened_world_result_kind"),
    **{role + "_interval_probability": Enclosure(
        role + "_interval_probability", unit="1", phase="world_comparison", request_format=_COMPARISON_REQUEST,
        result_kind_field=role + "_result_kind") for role in ("first", "second")},
    "planned_brier_improvement": Enclosure(
        "planned_brier_improvement_over_priors", unit="1", request_format=_PLANNED_REQUESTS,
        result_kind_field="planned_brier_result_kind"),
    "planned_reading_probability": Enclosure(
        "planned_reading_probability_over_priors", unit="1", request_format=_PLANNED_REQUESTS,
        result_kind_field="planned_reading_result_kind"),
    **{f"planned_target_probability_if_{side}": Enclosure(
        f"planned_target_probability_if_{side}_over_priors", unit="1", request_format=_PLANNED_REQUESTS,
        result_kind_field=f"planned_{side}_result_kind") for side in ("inside", "outside")},
    **{f"planned_{role}_world_inside_probability": Enclosure(
        role + "_interval_probability", unit="1", phase="planned_world_comparison",
        request_format=_PLANNED_COMPARISON_REQUEST, result_kind_field=role + "_result_kind") for role in ("first", "second")},
    **{output: Enclosure(field, unit="1", phase="planned_world_comparison", request_format=_PLANNED_COMPARISON_REQUEST)
       for output, field in (("planned_world_separation", "separation"), ("planned_balanced_accuracy", "balanced_accuracy"))},
    "planned_discrimination_status": Category(
        "planned_world_comparison", member_field="status", unavailable=("unresolved-fit",),
        available=("first-higher-inside-probability", "second-higher-inside-probability", "equal-inside-probability",
                   "inconclusive", "zero-fit-evidence"), request_format=_PLANNED_COMPARISON_REQUEST),
    "world_comparison_status": Category(
        "world_comparison", member_field="status", unavailable=("unresolved-fit",),
        available=("first-favored", "second-favored", "equal-predictive-probability", "both-zero-predictive-probability",
                   "inconclusive", "zero-fit-evidence"), request_format=_COMPARISON_REQUEST),
    "joint_future_reading_probability": Enclosure(
        "joint_future_reading_probability_over_priors", unit="1",
        request_format="scicert-coupled-history-posterior-request/9", result_kind_field="joint_future_reading_result_kind"),
    "future_reading_probability": Enclosure("future_reading_probability_over_priors", unit="1", optional_field=True),
    **{name: Enclosure("temporal_order_probabilities_over_priors", unit="1", member=label, optional_field=True)
       for name, label in (("first_before_second", "first-before-second"), ("second_before_first", "second-before-first"),
                           ("simultaneous_readings", "equal"))},
}
ANSWER_OUTPUTS[REFINED_POSTERIOR] = {
    "event_probability": Enclosure("target_event_probability_over_priors", unit="1", optional_field=True),
    "world_probability": Enclosure("world_probabilities_over_priors", unit="1", member_slot="world",
                                   roster_field="histories", optional_field=True),
}
REQUEST = "scicert-joint-identification-request/1"
RESULT = "scicert-joint-identification-result/1"


def check_arguments(profile, value):
    require(type(profile) is str and profile in CONSTRUCTORS, "JOINT_IDENTIFICATION_ARGUMENTS")
    descriptor = f"scicert-language-{profile.replace('_', '-')}/1"
    require(isinstance(value, Mapping)
            and value.keys() - {"format"} == set(CONSTRUCTORS[profile])
            and value.get("format", descriptor) == descriptor,
            "JOINT_IDENTIFICATION_ARGUMENTS")
    if profile == IDENTIFIED_TRANSPORT:
        from scicert.evidence.identified_target_transport import check_arguments as check_transport
        check_transport(value)
        return
    pin = value["protocol_digest" if profile in (SENSITIVITY, CALIBRATION_MIXTURE) else "model_digest"]
    target = value["target_id"]
    require(type(pin) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", pin)
            and type(target) is str and 0 < len(target) <= 160 and target == target.strip(),
            "JOINT_IDENTIFICATION_TARGET")
    if profile in (WINDOW_SET, WINDOW_POSTERIOR):
        window = value["window_digest"]
        require(type(window) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", window), "HISTORY_WINDOW_DIGEST")
    if profile in (COUPLED_GUARDED_OBSERVATIONS, COUPLED_GUARDED_EPOCH):
        observations = value["observations_digest"]
        require(type(observations) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", observations),
                "GUARDED_OBSERVATIONS_DIGEST")
    if profile == PROSPECTIVE:
        acquisition = value["acquisition_digest"]
        require(type(acquisition) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", acquisition),
                "PROSPECTIVE_PROXY_ACQUISITION")


def reconstruct(value, store, request, *, report_unresolved=False):
    """Rebuild the public finding and world constraints from the source-selected originals."""
    check_arguments(OPERATOR, value)
    target = {key: value[key] for key in CONSTRUCTORS[OPERATOR]}
    require(type(request) is bytes and decode(request) == {"format": REQUEST, **target},
            "JOINT_IDENTIFICATION_REQUEST")

    def attachment(pin):
        return decode(original_bytes(store, pin, error_code="JOINT_IDENTIFICATION_ORIGINAL"))

    ref = attachment(target["model_digest"])
    require(type(ref) is dict and ref.get("target_id") == target["target_id"]
            and type(ref.get("target_coordinate")) is dict, "JOINT_IDENTIFICATION_TARGET")
    task = {"target_id": target["target_id"], "target_coordinate": ref["target_coordinate"]}
    result = {
        "format": RESULT, **target, "model_format": ref.get("format"),
        "target_coordinate": task["target_coordinate"],
        "independent_acquisition_established": False, "completeness_of_real_world_class_established": False,
        "empirical_qualification_established": False, "kernel_checked": False,
    }
    try:
        fact, worlds, observations = finite_world_measurements.verify(ref, task, attachment)
    except VerificationError as error:
        if (report_unresolved and ref.get("format") in finite_world_measurements.DATED_FORMATS
                and (error.status == "RESOURCE_LIMIT" or error.code == "UNRESOLVED_OBLIGATION")):
            return {**result, "result_kind": "unresolved",
                    "identification_status": UNRESOLVED_STATUS,
                    "diagnostic": error.diagnostic()}, {"verification_status": error.status}, None
        raise
    planned = set(fact.get("planned_instrument_digests", ()))
    readings = sorted(set(observations) - planned)
    if fact.get("result_kind") == "unresolved":
        return {**result, "result_kind": "unresolved", "identification_status": UNRESOLVED_STATUS,
                "diagnostic": fact["diagnostic"], "measurement_digests": readings,
                **({"planned_instrument_digests": sorted(planned)} if planned else {}),
                "simulation_digests": fact["simulation_digests"]}, fact, worlds
    result.update({
        "model_identity": fact["model_identity"], "identification_status": fact["status"], "retained_worlds": fact["retained_worlds"],
        "measurement_digests": readings, "measurement_witnesses": fact["measurement_witnesses"],
        "study_sampling": fact["study_sampling"],
        **({"prior_feasible_point": fact["prior_feasible_point"]} if "prior_feasible_point" in fact else {}),
        "scope": "target projection conditional on the declared worlds, observation model and supplied measurement bounds",
    })
    if "identified_intervals" in fact or "enclosed_intervals" in fact:
        from scicert.evidence.forward_worlds import finding
        result.update(finding(fact))
    else:
        result["identified_target_values"] = [format_q(v) for v in fact["identified_target_values"]]
    if ref["format"] in finite_world_measurements.DATED_FORMATS:
        if result["result_kind"] == "outer-enclosure":
            result["possibly_retained_worlds"] = result.pop("retained_worlds")
            result["relaxation_witnesses"] = result.pop("measurement_witnesses")
            result["scope"] = ("outer enclosure under the registered continuous reference histories, shared ages, "
                               "proxy calibration and bounded discrepancy")
        else:
            require(result["result_kind"] == "exact-attainable-set", "JOINT_IDENTIFICATION_RESULT_KIND")
            result["scope"] = ("attainable target values under the registered continuous affine histories, "
                               "shared ages, proxy calibration and supplied measurement bounds")
    elif ref["format"] == finite_world_measurements.FORWARD_FORMAT:
        result["scope"] = "attainable target values under the registered discrete dynamics, shared nuisance domain and timed observations"
    return result, fact, worlds


def verify(profile, value, store, request):
    if profile in (COUPLED_SET, COUPLED_POSTERIOR):
        from scicert.evidence.coupled_history import evaluate_source
        result = evaluate_source(value, store, request, posterior=profile == COUPLED_POSTERIOR)
        return {"status": result["status"], "request_sha256": raw_digest(request), profile: result}
    if profile == WINDOW_SET:
        from scicert.evidence.window_history import evaluate_source
    elif profile == IDENTIFIED_TRANSPORT:
        from scicert.evidence.identified_target_transport import evaluate_source
    elif profile == WINDOW_POSTERIOR:
        from scicert.evidence.window_history_posterior import evaluate_source
    elif profile == DISSIPATIVE_MEAN:
        from scicert.evidence.dissipative_window_mean import evaluate_source
    elif profile == COUPLED_GUARDED_OBSERVATIONS:
        from scicert.evidence.coupled_guarded_observations import evaluate_source
    elif profile == COUPLED_GUARDED_EPOCH:
        from scicert.evidence.coupled_guarded_epoch import evaluate_source
    elif profile == COUPLED_GUARDED_RESPONSE:
        from scicert.evidence.coupled_guarded_response import evaluate_source
    elif profile == COUPLED_THRESHOLD_PASSAGE:
        from scicert.evidence.coupled_threshold_passage import evaluate_source
    elif profile == COUPLED_HORIZON_MEAN:
        from scicert.evidence.coupled_horizon_mean import evaluate_source
    elif profile == REFINED_SET:
        from scicert.evidence.coupled_mesh_refinement import evaluate_source
    elif profile == REFINED_POSTERIOR:
        from scicert.evidence.coupled_posterior_refinement import evaluate_source
    elif profile == CALIBRATION_MIXTURE:
        from scicert.evidence.calibration_mixture_posterior import evaluate_source
    elif profile == SENSITIVITY:
        from scicert.evidence.calibrated_history_sensitivity import evaluate_source
    elif profile == PROSPECTIVE:
        from scicert.evidence.prospective_proxy import evaluate_source
    elif profile == CALIBRATED:
        from scicert.evidence.calibrated_proxy_history import evaluate_source
    elif profile == POSTERIOR:
        from scicert.evidence.physical_history_posterior import evaluate_source
    else:
        require(profile == OPERATOR, "JOINT_IDENTIFICATION_ARGUMENTS")
        result, fact, _ = reconstruct(value, store, request, report_unresolved=True)
        return {"status": fact.get("verification_status", "OPEN"), "request_sha256": raw_digest(request), profile: result}
    result = evaluate_source(value, store, request)
    return {"status": result["status"], "request_sha256": raw_digest(request), profile: result}
