"""Native receipt claims supporting typed answers from coupled and dated physical histories."""
from typing import NamedTuple

from scicert.core.errors import require
from scicert.evidence import calibration_chronology_attainment as joint_range
from scicert.evidence import calibration_chronology_conflict as joint_conflict, calibration_chronology_posterior as joint_calibration
from scicert.evidence import calibration_chronology_refinement as joint_refinement
from scicert.evidence import calibration_mixture_posterior as mixture
from scicert.evidence import calibrated_history_sensitivity, coupled_history as coupled, joint_chronology, reading_conflict
from scicert.evidence import coupled_guarded_epoch, coupled_guarded_observations, coupled_guarded_response, coupled_threshold_passage
from scicert.evidence import coupled_horizon_mean, coupled_mesh_refinement, coupled_posterior_refinement
from scicert.evidence import dissipative_mean_criterion, dissipative_window_mean
from scicert.packages import earth_science, measurement_inference as measurement
from scicert.packages.earth_science import stratigraphic_identification as dated_set, stratigraphic_posterior as dated
from scicert.packages.earth_science import stratigraphic_calendar, stratigraphic_discrimination, stratigraphic_prior_sensitivity
from scicert.packages.earth_science import stratigraphic_evidence_comparison
from scicert.packages.earth_science import stratigraphic_reading_conflict
from .calibrated_sensitivity_native import COUPLED_FORMAT as SENSITIVITY_RECEIPT
from .coupled_chronology_forecast_native import MODE_CLAIM as _MODE_FORECAST_CLAIM
from . import coupled_chronology_native as _chronology
from .coupled_component_native import ROSTER_CLAIMS as _MODE_ROSTER
from .coupled_posterior_refinement_native import CLAIMS as _REFINED_POSTERIOR_CLAIMS, FORMAT as REFINED_POSTERIOR_RECEIPT
from .calibration_chronology_conflict_native import CLAIM as _MIXTURE_CONFLICT_CLAIM, FORMAT as MIXTURE_CONFLICT_RECEIPT
from .calibration_chronology_refinement_native import CLAIMS as _JOINT_REFINEMENT_CLAIMS, FORMAT as MIXTURE_REFINED_RECEIPT
from .coupled_stratigraphic_native import BOUNDS_FORMAT as DATED_SET_RECEIPT
from .stratigraphic_posterior_native import COUPLED_FORMAT as DATED_RECEIPT


_SET = f"{measurement.NAME}.{measurement.COUPLED_SET}"
HORIZON_MEAN = f"{measurement.NAME}.{measurement.COUPLED_HORIZON_MEAN}"
HORIZON_MEAN_RECEIPT = "scicert-native-coupled-horizon-mean/1"
SUBWINDOW_MEAN_RECEIPT = "scicert-native-coupled-horizon-mean/2"
THRESHOLD_PASSAGE = f"{measurement.NAME}.{measurement.COUPLED_THRESHOLD_PASSAGE}"
PASSAGE_RECEIPT = "scicert-native-coupled-threshold-passage/1"
GUARDED_RESPONSE = f"{measurement.NAME}.{measurement.COUPLED_GUARDED_RESPONSE}"
GUARDED_RECEIPT = "scicert-native-coupled-guarded-response/1"
GUARDED_OBSERVATIONS = f"{measurement.NAME}.{measurement.COUPLED_GUARDED_OBSERVATIONS}"
GUARDED_OBSERVATIONS_RECEIPT = "scicert-native-coupled-guarded-observations/1"
GUARDED_EPOCH = f"{measurement.NAME}.{measurement.COUPLED_GUARDED_EPOCH}"
GUARDED_EPOCH_RECEIPT = "scicert-native-coupled-guarded-epoch/1"
OBSERVED_OPERATORS = frozenset({GUARDED_OBSERVATIONS, GUARDED_EPOCH})
OBSERVED_RECEIPTS = frozenset({GUARDED_OBSERVATIONS_RECEIPT, GUARDED_EPOCH_RECEIPT})
REFINED_SET = f"{measurement.NAME}.{measurement.REFINED_SET}"
REFINED_RECEIPT = "scicert-native-refined-coupled-history-set/1"
REFINED_POSTERIOR = f"{measurement.NAME}.{measurement.REFINED_POSTERIOR}"
_POSTERIOR = f"{measurement.NAME}.{measurement.COUPLED_POSTERIOR}"
SENSITIVITY = f"{measurement.NAME}.{measurement.SENSITIVITY}"
DISSIPATIVE_MEAN = f"{measurement.NAME}.{measurement.DISSIPATIVE_MEAN}"
DISSIPATIVE_MEAN_RECEIPT = "scicert-native-dissipative-window-mean/1"
DISSIPATIVE_CRITERION_RECEIPT = "scicert-native-dissipative-window-mean/2"
MIXTURE = f"{measurement.NAME}.{measurement.CALIBRATION_MIXTURE}"
MIXTURE_CHRONOLOGY_JOINT_RECEIPT = "scicert-native-coupled-calibration-mixture-posterior/6"
MIXTURE_CHRONOLOGY_RECEIPT = "scicert-native-coupled-calibration-mixture-posterior/4"
MIXTURE_RANGE_RECEIPT = "scicert-native-coupled-calibration-mixture-posterior/3"
MIXTURE_FAMILY_RECEIPT = "scicert-native-coupled-calibration-mixture-posterior/2"
MIXTURE_RECEIPT = "scicert-native-coupled-calibration-mixture-posterior/1"
_DATED = f"{earth_science.NAME}.stratigraphic_history_posterior"
_DATED_SINGLE = f"{earth_science.NAME}.stratigraphic_identification"
_DATED_ROSTER = f"{earth_science.NAME}.stratigraphic_history_set"
_ERROR = "UNSUPPORTED_NATIVE_ANSWER_REFERENCE"


class _Profile(NamedTuple):
    operator: str
    result: str
    receipt: str
    common: tuple[str, ...]
    outputs: dict[str, tuple[str, ...]]


_MIXTURE_CLAIMS = (
    "original_joint_calibration_prior_kernel_checked", "original_calibration_world_masses_kernel_checked",
    "original_mixture_normalizers_kernel_checked", "original_calibration_world_error_bounds_kernel_checked",
    "normalized_joint_calibration_world_law_kernel_checked",
)
_MIXTURE_OUTPUTS = {
    "event_probability": ("original_mixture_target_probabilities_kernel_checked",),
    "calibration_probability": ("original_calibration_probabilities_kernel_checked",),
    "joint_probability": ("original_calibration_world_probabilities_kernel_checked",),
}
_MIXTURE_FAMILY_PROBABILITIES = {
    "family_event_probability": ("family_target_event_probability_kernel_checked",),
    "family_calibration_probability": ("family_calibration_probabilities_kernel_checked",),
    "family_world_probability": ("family_world_probabilities_kernel_checked",),
    "family_joint_probability": ("family_joint_probabilities_kernel_checked",),
}
_JOINT_FAMILY_CLAIM = "original_joint_chronology_prior_family_kernel_checked"
_JOINT_RANGE_CLAIMS = (_JOINT_FAMILY_CLAIM, "original_joint_chronology_probability_range_kernel_checked")
_JOINT_FAMILY_PROBABILITIES = (
    *_MIXTURE_FAMILY_PROBABILITIES, "family_chronology_mode_probability", "family_future_reading_probability",
    *("family_" + label for label in joint_calibration.ORDER_OUTPUTS.values()),
)
_MIXTURE_FAMILY_CLAIMS = (
    *_MIXTURE_CLAIMS, "original_convex_joint_prior_family_kernel_checked", "family_evidence_kernel_checked",
)
_MIXTURE_FAMILY_OUTPUTS = {**_MIXTURE_OUTPUTS, **_MIXTURE_FAMILY_PROBABILITIES, "family_status": ()}
_SET_CLAIMS = ("original_ode_mesh_and_probe_errors_kernel_checked", "original_target_projection_kernel_checked",
               "prior_calibration_domain_coverage_kernel_checked")
_MEAN_CLAIMS = ("original_mean_reference_and_transient_kernel_checked", "original_window_mean_projection_kernel_checked",
                "registered_mean_display_chart_kernel_checked", "original_dated_reading_error_bounds_kernel_checked")
_MEAN_OUTPUTS = {"fit_status": ("original_mean_fit_status_kernel_checked",),
                 "prior_mean": ("original_prior_mean_inhabited_kernel_checked",),
                 "conditioned_mean": ("original_joint_reading_mean_enclosure_kernel_checked",)}
_RATE_OUTPUTS = {
    **_MEAN_OUTPUTS, "prior_net_rate": ("original_prior_mean_inhabited_kernel_checked",),
    "conditioned_net_rate": ("original_joint_reading_mean_enclosure_kernel_checked",),
}
_INTERVENTION_OUTPUTS = {
    **_MEAN_OUTPUTS, "prior_intervention_effect": ("original_prior_mean_inhabited_kernel_checked",),
    "conditioned_intervention_effect": ("original_joint_reading_mean_enclosure_kernel_checked",),
}
_FIT = ("original_sensor_fit_kernel_checked",)
_SENSITIVITY_CLAIMS = ("complete_alternative_roster_kernel_checked", "common_target_and_measurements_kernel_checked",
                       "original_common_physical_model_kernel_checked", "within_wrapper_mesh_equivalence_kernel_checked",
                       "coupled_physical_attainment_bounds_kernel_checked", "some_and_every_alternative_bounds_kernel_checked",
                       "sensitivity_conclusion_kernel_checked")
_SENSITIVITY_EXACT = {"any_alternative_targets": ("any_alternative_exact_kernel_checked",),
                      "every_alternative_targets": ("every_alternative_exact_kernel_checked",)}
_POSTERIOR_CLAIMS = ("original_ode_mesh_and_probe_errors_kernel_checked",
                     "original_normalizer_bounds_and_zero_evidence_kernel_checked")
_UNIFORM = ("calibrated_polygon_masses_kernel_replayed", "original_uniform_prior_evidence_and_target_masses_kernel_checked")
_HIERARCHICAL = ("original_chronology_prior_registration_kernel_checked",
                 "original_chronology_instrument_pins_kernel_checked",
                 "original_window_prior_probabilities_kernel_checked",
                 "original_world_conditional_chronology_priors_kernel_checked",
                 "canonical_shared_physical_model_exists_kernel_checked",
                 "positive_evidence_normalized_joint_posterior_measure_kernel_checked")
_ORDER = ("registered_chronology_order_kernel_checked", "original_physical_order_probability_enclosures_kernel_checked")
_FUTURE = ("original_future_reading_registration_kernel_checked", "original_future_reading_world_masses_kernel_checked",
           "original_physical_future_reading_probabilities_kernel_checked")
_CHRONOLOGY_FORECAST = _FUTURE + ("integrated_future_reading_envelopes_kernel_checked",
                                  "original_component_forecast_masses_kernel_checked",
                                  "shared_chronology_forecast_model_exists_kernel_checked")
_JOINT_FUTURE = (
    "original_joint_future_reading_registration_kernel_checked", "original_joint_future_reading_world_masses_kernel_checked",
    "original_joint_future_reading_coupling_exists_kernel_checked", "original_frechet_joint_future_probability_kernel_checked",
    "original_joint_forecast_event_measure_kernel_checked",
)
_CHRONOLOGY_JOINT_FUTURE = (
    "original_joint_future_reading_registration_kernel_checked", "original_joint_future_reading_world_masses_kernel_checked",
    "original_joint_future_reading_coupling_exists_kernel_checked", "original_frechet_joint_future_probability_kernel_checked",
    "original_chronology_component_joint_forecast_masses_kernel_checked",
)
_CENSORED = (
    "original_censored_reading_registration_kernel_checked", "original_censored_reading_membership_kernel_checked",
    "original_coarsened_target_masses_kernel_checked", "original_coarsened_normalizers_kernel_checked",
    "coarsened_target_posterior_kernel_checked", "original_censored_event_measure_kernel_checked",
    "normalized_coarsened_posterior_measure_kernel_checked",
)
_CENSORED_WORLDS = _CENSORED + ("coarsened_world_probability_enclosures_kernel_checked",)
_WORLD_COMPARISON = _CENSORED_WORLDS + ("original_world_comparison_registration_kernel_checked",
                                       "observed_interval_world_comparison_kernel_checked")
_PLANNED = ("original_planned_instrument_registration_kernel_checked", "planned_outcome_masses_kernel_checked",
            "original_planned_outcome_partition_kernel_checked", "planned_conditional_target_laws_kernel_checked",
            "original_planned_reports_kernel_checked")
_PLANNED_OUTPUTS = {"planned_reading_probability": _PLANNED, "planned_target_probability_if_inside": _PLANNED,
                    "planned_target_probability_if_outside": _PLANNED,
                    "planned_brier_improvement": _PLANNED + ("planned_brier_risk_reduction_kernel_checked",)}
_PLANNED_WORLD_CLAIMS = _PLANNED + ("planned_world_pair_kernel_checked", "planned_world_discrimination_kernel_checked",
                                   "optimal_binary_experiment_accuracy_kernel_checked")
_LAG = ("original_lag_window_masses_kernel_checked", "original_lag_conditional_probabilities_kernel_checked")
_WORLD = ("original_physical_world_probability_enclosures_kernel_checked",)
_MODE_OUTPUTS = {
    "world_probability": _WORLD,
    "chronology_mode_probability": _MODE_ROSTER,
    "joint_target_event_and_chronology_mode_probability": _MODE_ROSTER,
    "event_probability_given_chronology_mode": _MODE_ROSTER,
    **dict.fromkeys(("first_before_second", "second_before_first", "simultaneous_readings"),
                    (*_ORDER, "chronology_mixture_order_uses_registered_component_weights_kernel_checked")),
    **dict.fromkeys((f"{name}_given_chronology_mode" for name in ("first_before_second", "second_before_first", "simultaneous_readings")),
                    (*_MODE_ROSTER, "original_chronology_mode_conditional_order_kernel_checked")),
}
_COMPONENT = ("original_chronology_component_selection_kernel_checked",
              "original_labelled_chronology_component_posterior_kernel_checked",
              "forgetting_component_recovers_fitted_posterior_kernel_checked")
_DATED_CLAIMS = ("original_inputs_kernel_checked", "original_coupled_mesh_and_dated_probes_kernel_checked",
                 "original_coupled_trajectory_and_dated_signals_bound_jointly", "original_physical_priors_and_dated_supports_bound",
                 "rational_polygon_integration_kernel_replayed", "reported_posterior_arithmetic_kernel_checked",
                 "phase_event_and_order_masses_kernel_checked", "all_prior_probabilities_conditional_on_mass_bounds_kernel_checked",
                 "stratigraphic_report_jointly_enclosed_on_shared_physical_signals",
                 "original_measurable_signal_family_binds_all_stratigraphic_posterior_laws",
                 "stratigraphic_phase_report_probability_measure_correspondence_established")
_DATED_TARGET = ("physical_target_probabilities_enclosed_for_admissible_responses",)
_DATED_ORDER = ("physical_clock_order_probabilities_enclosed_for_admissible_responses",)
_DATED_UPDATE = ("updated_probability_measure_is_conditioned_fitted_measure",)
_CALENDAR_TARGET_OUTPUTS = ("joint_target_event_and_calendar_age_window_probability",
                            "target_event_probability_given_calendar_age_window")

_DATED_SET_CLAIMS = ("original_chronology_rows_kernel_checked", "calibration_original_bytes_kernel_checked",
                     "original_ode_mesh_and_probe_errors_kernel_checked", "calibration_domain_coverage_kernel_checked",
                     "branch_projections_kernel_checked", "original_target_projection_kernel_checked")
_DATED_SET_OUTPUTS = {"prior_targets": ("dated_prior_target_bracket_kernel_checked",),
                      "attainable_targets": _FIT + ("dated_conditioned_target_bracket_kernel_checked",),
                      "reading_conflict_status": ("original_dated_reading_conflict_kernel_checked",)}
_DATED_SET_EXACT = {"prior_targets": ("dated_prior_target_exact_kernel_checked",),
                    "attainable_targets": ("conditioned_target_exact_kernel_checked",),
                    "heldout_attainable_targets": ("dated_heldout_target_exact_kernel_checked",)}
_ORDER_OUTPUTS = ("first_before_second", "second_before_first", "simultaneous_events")


def _posterior(result, extra):
    version = coupled.POSTERIOR_VERSIONS[result]
    claims = _HIERARCHICAL if result in coupled.CHRONOLOGY_FORMATS.values() else _UNIFORM
    if result == coupled.MODE_FORECAST_RESULT:
        claims += (_MODE_FORECAST_CLAIM, _chronology.WORLD_TARGET_CLAIM, _chronology.WORLD_RANGE_CLAIM)
    outputs = {"event_probability": ("original_physical_target_probability_enclosure_kernel_checked",), **extra}
    return _Profile(_POSTERIOR, result, f"scicert-native-coupled-history-posterior/{version}",
                    _POSTERIOR_CLAIMS + claims, outputs)


def _horizon_mean(result, receipt, mean_claim):
    return _Profile(
        HORIZON_MEAN, result, receipt,
        (mean_claim, "shared_reading_mean_bounds_kernel_checked", "original_mean_fit_status_kernel_checked",
         "original_dated_reading_error_bounds_kernel_checked", "registered_mean_display_chart_kernel_checked"),
        dict.fromkeys(("fit_status", "world_fit_status", "prior_mean", "conditioned_mean", "prior_mean_values",
                       "attainable_means"), ()))


def fitted_driver(receipt):
    if receipt == GUARDED_EPOCH_RECEIPT:
        from . import coupled_guarded_epoch_native as driver
    elif receipt == GUARDED_OBSERVATIONS_RECEIPT:
        from . import coupled_guarded_observations_native as driver
    elif receipt == GUARDED_RECEIPT:
        from . import coupled_guarded_response_native as driver
    elif receipt == PASSAGE_RECEIPT:
        from . import coupled_threshold_native as driver
    elif receipt == REFINED_RECEIPT:
        from . import coupled_mesh_refinement_native as driver
    elif receipt == REFINED_POSTERIOR_RECEIPT:
        from . import coupled_posterior_refinement_native as driver
    else:
        require(receipt in (HORIZON_MEAN_RECEIPT, SUBWINDOW_MEAN_RECEIPT), "ANSWER_NATIVE_OUTPUT_PROFILE")
        from . import coupled_horizon_mean_native as driver
    theorem = driver.SUBWINDOW_THEOREM if receipt == SUBWINDOW_MEAN_RECEIPT else driver.ORIGINAL_THEOREM
    return driver, theorem


_PASSAGE_CLAIMS = ("original_threshold_guard_kernel_checked", "original_fitted_threshold_envelopes_kernel_checked",
                   "original_first_attainment_kernel_checked", "original_passage_classification_kernel_checked",
                   "original_dated_reading_error_bounds_kernel_checked")


_GUARDED_CLAIMS = (*_PASSAGE_CLAIMS, "original_guarded_response_kernel_checked", "original_pretrigger_readings_kernel_checked",
                   "original_terminal_response_enclosure_kernel_checked")
_OBSERVED_OUTPUTS = ("fit_status", "world_fit_status", "prefit_status", "world_prefit_status", "terminal_state",
                     "world_terminal_state", "terminal_state_regions", "world_terminal_state_regions")
_EPOCH_CLAIMS = (*_GUARDED_CLAIMS, "original_terminal_branch_cover_kernel_checked", "original_epoch_observations_kernel_checked",
                 "original_shared_acquisition_age_kernel_checked", "original_joint_epoch_fit_kernel_checked",
                 "original_joint_acquisition_support_kernel_checked", "original_conditioned_terminal_regions_kernel_checked")
_EPOCH_OUTPUTS = dict.fromkeys((*_OBSERVED_OUTPUTS, "registered_acquisition_age"), ()) | dict.fromkeys(
    ("acquisition_age", "world_acquisition_age", "acquisition_age_regions", "world_acquisition_age_regions"),
    ("original_conditioned_acquisition_age_kernel_checked",),
)
_EPOCH_ASSESSABLE = {
    "attainable_acquisition_ages": ("original_exact_acquisition_age_set_kernel_checked",),
    "attainable_acquisition_states": ("original_exact_acquisition_state_set_kernel_checked",),
    "attainable_terminal_states": ("original_exact_terminal_state_set_kernel_checked",),
    "reading_conflict_status": ("original_epoch_reading_conflict_kernel_checked",),
}


_PROFILES = {
    coupled_guarded_epoch.REQUEST: _Profile(
        GUARDED_EPOCH, coupled_guarded_epoch.RESULT, GUARDED_EPOCH_RECEIPT,
        (*_EPOCH_CLAIMS, "original_guaranteed_pre_epoch_hit_kernel_checked"), _EPOCH_OUTPUTS),
    coupled_guarded_epoch.DATED_REQUEST: _Profile(
        GUARDED_EPOCH, coupled_guarded_epoch.DATED_RESULT, GUARDED_EPOCH_RECEIPT,
        (*_EPOCH_CLAIMS, "original_reading_date_intersection_kernel_checked"),
        {**_EPOCH_OUTPUTS, "admissible_acquisition_age": ()}),
    coupled_guarded_epoch.READOUT_REQUEST: _Profile(
        GUARDED_EPOCH, coupled_guarded_epoch.READOUT_RESULT, GUARDED_EPOCH_RECEIPT,
        (*_EPOCH_CLAIMS, "original_reading_date_intersection_kernel_checked", "original_post_reset_branches_kernel_checked",
         "original_earliest_guard_acquisition_windows_kernel_checked"),
        {**_EPOCH_OUTPUTS, "admissible_acquisition_age": (), **dict.fromkeys(_EPOCH_ASSESSABLE, ()),
         **dict.fromkeys(
            ("acquisition_state", "world_acquisition_state", "acquisition_state_regions", "world_acquisition_state_regions"),
            ("original_conditioned_acquisition_state_kernel_checked",))}),
    coupled_guarded_observations.REQUEST: _Profile(
        GUARDED_OBSERVATIONS, coupled_guarded_observations.RESULT, GUARDED_OBSERVATIONS_RECEIPT,
        (*_GUARDED_CLAIMS, "original_terminal_branch_cover_kernel_checked", "original_terminal_observations_kernel_checked",
         "original_joint_terminal_fit_kernel_checked", "original_conditioned_terminal_regions_kernel_checked"),
        dict.fromkeys(_OBSERVED_OUTPUTS, ()) | dict.fromkeys(
            ("reading_conflict_status", "individual_reading_fit"), ("original_terminal_individual_readings_kernel_checked",
                                                                   "original_terminal_reading_conflict_kernel_checked"))),
    coupled_guarded_response.REQUEST: _Profile(
        GUARDED_RESPONSE, coupled_guarded_response.RESULT, GUARDED_RECEIPT,
        _GUARDED_CLAIMS,
        dict.fromkeys(("fit_status", "world_fit_status", "passage_status", "world_passage_status",
                       "terminal_state", "world_terminal_state"), ()) | dict.fromkeys(
            ("terminal_state_regions", "world_terminal_state_regions"), ("original_terminal_branch_cover_kernel_checked",))),
    coupled_threshold_passage.REQUEST: _Profile(
        THRESHOLD_PASSAGE, coupled_threshold_passage.RESULT, PASSAGE_RECEIPT,
        _PASSAGE_CLAIMS,
        dict.fromkeys(("fit_status", "world_fit_status", "passage_status", "world_passage_status",
                       "first_attainment_time", "world_first_attainment_time"), ())),
    coupled_horizon_mean.REQUEST: _horizon_mean(
        coupled_horizon_mean.RESULT, HORIZON_MEAN_RECEIPT, "original_horizon_mean_kernel_checked"),
    coupled_horizon_mean.SUBWINDOW_REQUEST: _horizon_mean(
        coupled_horizon_mean.SUBWINDOW_RESULT, SUBWINDOW_MEAN_RECEIPT, "original_subwindow_mean_kernel_checked"),
    coupled_mesh_refinement.REQUEST: _Profile(
        REFINED_SET, coupled_mesh_refinement.RESULT, REFINED_RECEIPT,
        ("original_mesh_pair_kernel_checked", "same_physical_worlds_kernel_checked",
         "per_world_refined_bounds_kernel_checked", "mesh_error_components_kernel_checked", "mesh_refinement_effects_kernel_checked"),
        {"prior_targets": (), "attainable_targets": (), "fit_status": ("refined_fit_status_kernel_checked",),
         "world_fit_status": ("refined_fit_status_kernel_checked",)}),
    coupled_posterior_refinement.REQUEST: _Profile(
        REFINED_POSTERIOR, coupled_posterior_refinement.RESULT, REFINED_POSTERIOR_RECEIPT,
        _REFINED_POSTERIOR_CLAIMS, {"event_probability": (), "world_probability": ()}),
    dissipative_window_mean.REQUEST: _Profile(DISSIPATIVE_MEAN, dissipative_window_mean.RESULT,
                                             DISSIPATIVE_MEAN_RECEIPT, _MEAN_CLAIMS, _MEAN_OUTPUTS),
    dissipative_window_mean.RATE_REQUEST: _Profile(
        DISSIPATIVE_MEAN, dissipative_window_mean.RATE_RESULT, DISSIPATIVE_MEAN_RECEIPT,
        (*_MEAN_CLAIMS, "original_window_net_rate_kernel_checked"), _RATE_OUTPUTS),
    dissipative_window_mean.INTERVENTION_REQUEST: _Profile(
        DISSIPATIVE_MEAN, dissipative_window_mean.INTERVENTION_RESULT, DISSIPATIVE_MEAN_RECEIPT,
        (*_MEAN_CLAIMS, "original_forcing_intervention_kernel_checked"), _INTERVENTION_OUTPUTS),
    dissipative_mean_criterion.REQUEST: _Profile(
        DISSIPATIVE_MEAN, dissipative_mean_criterion.RESULT, DISSIPATIVE_CRITERION_RECEIPT,
        (*_MEAN_CLAIMS, "original_mean_criterion_kernel_checked"), {**_MEAN_OUTPUTS, "criterion_status": ()}),
    dissipative_mean_criterion.RATE_REQUEST: _Profile(
        DISSIPATIVE_MEAN, dissipative_mean_criterion.RATE_RESULT, DISSIPATIVE_CRITERION_RECEIPT,
        (*_MEAN_CLAIMS, "original_window_net_rate_kernel_checked", "original_net_rate_criterion_kernel_checked"),
        {**_RATE_OUTPUTS, "criterion_status": ()}),
    dissipative_mean_criterion.INTERVENTION_REQUEST: _Profile(
        DISSIPATIVE_MEAN, dissipative_mean_criterion.INTERVENTION_RESULT, DISSIPATIVE_CRITERION_RECEIPT,
        (*_MEAN_CLAIMS, "original_forcing_intervention_kernel_checked",
         "original_forcing_intervention_criterion_kernel_checked"),
        {**_INTERVENTION_OUTPUTS, "criterion_status": ()}),
    mixture.REQUEST: _Profile(MIXTURE, mixture.RESULT, MIXTURE_RECEIPT, _MIXTURE_CLAIMS, _MIXTURE_OUTPUTS),
    joint_conflict.REQUEST: _Profile(MIXTURE, joint_conflict.RESULT, MIXTURE_CONFLICT_RECEIPT, (_MIXTURE_CONFLICT_CLAIM,),
                                     {"reading_conflict_status": ()}),
    mixture.CHRONOLOGY_REQUEST: _Profile(
        MIXTURE, mixture.CHRONOLOGY_RESULT, MIXTURE_CHRONOLOGY_RECEIPT,
        ("original_joint_calibration_chronology_prior_kernel_checked",
         "original_calibration_world_window_masses_kernel_checked",
         "original_joint_calibration_chronology_probabilities_kernel_checked"),
        {"event_probability": (), "calibration_probability": (), "joint_probability": (),
         "world_probability": (), "chronology_mode_probability": (),
         "future_reading_probability": ("original_joint_chronology_forecast_kernel_checked",),
         **{label: ("original_joint_chronology_order_kernel_checked",)
            for label in joint_calibration.ORDER_OUTPUTS.values()},
         "family_status": (_JOINT_FAMILY_CLAIM,),
         "attainable_probabilities": _JOINT_RANGE_CLAIMS, "probability_range_status": _JOINT_RANGE_CLAIMS,
         **{label: (_JOINT_FAMILY_CLAIM,) for label in _JOINT_FAMILY_PROBABILITIES},
         "family_future_reading_probability": (_JOINT_FAMILY_CLAIM, "original_joint_chronology_forecast_kernel_checked"),
         **{"family_" + label: (_JOINT_FAMILY_CLAIM, "original_joint_chronology_order_kernel_checked")
            for label in joint_calibration.ORDER_OUTPUTS.values()}}),
    mixture.FAMILY_REQUEST: _Profile(MIXTURE, mixture.FAMILY_RESULT, MIXTURE_FAMILY_RECEIPT,
                                     _MIXTURE_FAMILY_CLAIMS, _MIXTURE_FAMILY_OUTPUTS),
    mixture.RANGE_REQUEST: _Profile(
        MIXTURE, mixture.RANGE_RESULT, MIXTURE_RANGE_RECEIPT,
        (*_MIXTURE_FAMILY_CLAIMS, "original_probability_range_kernel_checked", "probability_range_attainment_kernel_checked"),
        {**_MIXTURE_FAMILY_OUTPUTS, "attainable_probabilities": (), "probability_range_status": ()}),
    calibrated_history_sensitivity.COUPLED_REQUEST: _Profile(
        SENSITIVITY, calibrated_history_sensitivity.COUPLED_RESULT, SENSITIVITY_RECEIPT, _SENSITIVITY_CLAIMS,
        {"sensitivity": (), "any_alternative_targets": (), "every_alternative_targets": ()}),
    coupled.SET_REQUEST: _Profile(_SET, coupled.SET_RESULT, "scicert-native-coupled-history-set/1", _SET_CLAIMS,
                                  {"prior_targets": (), "attainable_targets": _FIT,
                                   "joint_fit_status": _FIT + ("individual_and_joint_fit_diagnostics_kernel_checked",)}),
    coupled.SET_BOUNDS_REQUEST: _Profile(
        _SET, coupled.SET_BOUNDS_RESULT, "scicert-native-coupled-history-set/2", _SET_CLAIMS,
        {"prior_targets": ("prior_target_bounds_kernel_checked",),
         "physical_fit_status": _FIT + ("physical_fit_witnesses_kernel_checked",),
         "reading_conflict_status": _FIT + ("original_reading_subset_conflict_kernel_checked",),
         "attainable_targets": _FIT + ("conditioned_target_bounds_kernel_checked", "physical_fit_witnesses_kernel_checked")}),
    coupled.POSTERIOR_REQUEST: _posterior(coupled.POSTERIOR_RESULT, {}),
    coupled.ORDER_REQUEST: _posterior(coupled.ORDER_RESULT, {
        "first_before_second": _ORDER, "second_before_first": _ORDER, "simultaneous_readings": _ORDER}),
    coupled.PREDICTIVE_REQUEST: _posterior(coupled.PREDICTIVE_RESULT, {"future_reading_probability": _FUTURE}),
    coupled.INTEGRATED_REQUEST: _posterior(coupled.INTEGRATED_RESULT, {
        "future_reading_probability": _FUTURE + ("integrated_future_reading_envelopes_kernel_checked",)}),
    coupled.JOINT_FORECAST_REQUEST: _posterior(coupled.JOINT_FORECAST_RESULT, {
        "joint_future_reading_probability": _JOINT_FUTURE}),
    coupled.CHRONOLOGY_JOINT_REQUEST: _posterior(coupled.CHRONOLOGY_JOINT_RESULT, {
        "joint_future_reading_probability": _CHRONOLOGY_JOINT_FUTURE,
        **dict.fromkeys(("first_before_second", "second_before_first", "simultaneous_readings"), _ORDER),
    }),
    coupled.CENSORED_REQUEST: _posterior(coupled.CENSORED_RESULT, {"coarsened_target_probability": _CENSORED}),
    coupled.COMPARISON_REQUEST: _posterior(coupled.COMPARISON_RESULT, {
        "coarsened_target_probability": _CENSORED, "coarsened_world_probability": _CENSORED_WORLDS,
        "first_interval_probability": _WORLD_COMPARISON, "second_interval_probability": _WORLD_COMPARISON,
        "world_comparison_status": _WORLD_COMPARISON}),
    coupled.PLANNED_REQUEST: _posterior(coupled.PLANNED_RESULT, _PLANNED_OUTPUTS),
    coupled.PLANNED_COMPARISON_REQUEST: _posterior(coupled.PLANNED_COMPARISON_RESULT, {
        **_PLANNED_OUTPUTS, **dict.fromkeys(("planned_first_world_inside_probability", "planned_second_world_inside_probability",
            "planned_world_separation", "planned_balanced_accuracy", "planned_discrimination_status"), _PLANNED_WORLD_CLAIMS)}),
    coupled.LAG_WINDOW_REQUEST: _posterior(coupled.LAG_WINDOW_RESULT, {
        "lag_window_probability": _LAG, "joint_target_event_and_lag_window_probability": _LAG,
        "event_probability_given_lag_window": _LAG, "outside_lag_window_probability": _LAG,
        "joint_target_event_and_outside_lag_window_probability": _LAG, "event_probability_outside_lag_window": _LAG,
        "lag_window_target_probability_contrast": _LAG}),
    coupled.CHRONOLOGY_REQUEST: _posterior(coupled.CHRONOLOGY_RESULT, {"world_probability": _WORLD}),
    coupled.COMPONENT_REQUEST: _posterior(coupled.COMPONENT_RESULT, {
        "world_probability": _WORLD, "chronology_component_probability": _COMPONENT,
        "joint_target_event_and_component_probability": _COMPONENT,
        "event_probability_given_chronology_component": _COMPONENT}),
    coupled.MODE_ROSTER_REQUEST: _posterior(coupled.MODE_ROSTER_RESULT, _MODE_OUTPUTS),
    coupled.CHRONOLOGY_FORECAST_REQUEST: _posterior(coupled.CHRONOLOGY_FORECAST_RESULT, {
        "world_probability": _WORLD,
        "future_reading_probability": _CHRONOLOGY_FORECAST}),
    coupled.MODE_FORECAST_REQUEST: _posterior(coupled.MODE_FORECAST_RESULT, {
        **_MODE_OUTPUTS, "future_reading_probability": _CHRONOLOGY_FORECAST,
        "future_reading_probability_given_chronology_mode": _CHRONOLOGY_FORECAST + _MODE_ROSTER,
        "target_probability_within_world": (), "target_probability_over_world_mixtures": (),
        "attainable_world_mixture_probabilities": ()}),
    dated_set.COUPLED_BOUNDS_REQUEST: _Profile(
        _DATED_SINGLE, dated_set.COUPLED_BOUNDS_RESULT, DATED_SET_RECEIPT, _DATED_SET_CLAIMS,
        {**_DATED_SET_OUTPUTS, "physical_fit_status": _FIT + ("original_dated_world_fit_witnesses_kernel_checked",)}),
    dated_set.COUPLED_HISTORY_SET_BOUNDS_REQUEST: _Profile(
        _DATED_ROSTER, dated_set.COUPLED_HISTORY_SET_BOUNDS_RESULT, DATED_SET_RECEIPT, _DATED_SET_CLAIMS,
        {**_DATED_SET_OUTPUTS, "heldout_attainable_targets": _FIT + ("heldout_target_projection_kernel_checked",
             "heldout_physical_narrowing_kernel_checked", "dated_heldout_target_bracket_kernel_checked"),
         "heldout_discrimination_status": ("original_dated_pair_baseline_kernel_checked",
                                          "original_dated_pair_discrimination_kernel_checked")}),
    dated.COUPLED_REQUEST: _Profile(_DATED, dated.COUPLED_RESULT, DATED_RECEIPT, _DATED_CLAIMS, {
        "event_probability": _DATED_TARGET,
        "heldout_event_probability": _DATED_UPDATE + _DATED_TARGET,
        "future_reading_probability": ("original_fitted_future_reading_probabilities_kernel_checked",),
        "heldout_future_reading_probability": _DATED_UPDATE + (
            "original_heldout_future_reading_probabilities_kernel_checked",),
        "joint_future_reading_probability": ("original_fitted_joint_future_reading_probabilities_kernel_checked",),
        "heldout_joint_future_reading_probability": _DATED_UPDATE + (
            "original_heldout_joint_future_reading_probabilities_kernel_checked",),
        "joint_future_reading_prior_family_probability": (
            "original_fitted_joint_future_reading_prior_family_kernel_checked",),
        "heldout_joint_future_reading_prior_family_probability": _DATED_UPDATE + (
            "original_heldout_joint_future_reading_prior_family_kernel_checked",),
        "prior_sensitivity_target_probability": ("original_fitted_prior_family_probabilities_kernel_checked",),
        "heldout_prior_sensitivity_target_probability": _DATED_UPDATE + (
            "original_heldout_prior_family_probabilities_kernel_checked",),
        **{name: ("original_fitted_prior_family_mode_probabilities_kernel_checked",)
           for name in ("archive_probability_over_prior_family", "world_probability_over_prior_family")},
        **{"heldout_" + name: _DATED_UPDATE + ("original_heldout_prior_family_mode_probabilities_kernel_checked",)
           for name in ("archive_probability_over_prior_family", "world_probability_over_prior_family")},
        "calendar_age_window_probability": ("original_fitted_calendar_age_probabilities_kernel_checked",),
        "heldout_calendar_age_window_probability": _DATED_UPDATE + (
            "original_heldout_calendar_age_probabilities_kernel_checked",),
        "archive_probability_given_calendar_age_window": ("original_fitted_calendar_mode_probabilities_kernel_checked",),
        "heldout_archive_probability_given_calendar_age_window": _DATED_UPDATE + (
            "original_heldout_calendar_mode_probabilities_kernel_checked",),
        **{name: ("original_fitted_calendar_target_probabilities_kernel_checked",) for name in _CALENDAR_TARGET_OUTPUTS},
        **{"heldout_" + name: _DATED_UPDATE + ("original_heldout_calendar_target_probabilities_kernel_checked",)
           for name in _CALENDAR_TARGET_OUTPUTS},
        **{name: _DATED_ORDER for name in _ORDER_OUTPUTS},
        **{"heldout_" + name: _DATED_UPDATE + _DATED_ORDER for name in _ORDER_OUTPUTS},
        "heldout_date_band_probability": ("heldout_date_probabilities_enclosed_for_admissible_fitted_responses",
                                          "heldout_dates_interpreted_under_fitted_probability_measure"),
        **{name: _DATED_UPDATE + ("original_history_evidence_pair_kernel_checked",
                                 "original_heldout_history_evidence_comparison_kernel_checked")
           for name in ("heldout_history_evidence_factor", "heldout_history_evidence_status")},
    }),
}


_JOINT_REQUESTS = (mixture.CHRONOLOGY_REQUEST, mixture.CHRONOLOGY_JOINT_REQUEST, joint_refinement.REQUEST)
_rectangle_claim = "original_joint_chronology_rectangle_kernel_checked"
_rectangle_family = "family_joint_future_reading_probability"
_joint_base = _PROFILES[mixture.CHRONOLOGY_REQUEST]
_PROFILES[mixture.CHRONOLOGY_JOINT_REQUEST] = _Profile(
    MIXTURE, mixture.CHRONOLOGY_JOINT_RESULT, MIXTURE_CHRONOLOGY_JOINT_RECEIPT,
    (*_joint_base.common, _rectangle_claim),
    {**{key: flags for key, flags in _joint_base.outputs.items()
        if key not in ("future_reading_probability", "family_future_reading_probability",
                       "attainable_probabilities", "probability_range_status")},
     "joint_future_reading_probability": (), _rectangle_family: (_JOINT_FAMILY_CLAIM,)})
_PROFILES[joint_refinement.REQUEST] = _Profile(MIXTURE, joint_refinement.RESULT, MIXTURE_REFINED_RECEIPT, _JOINT_REFINEMENT_CLAIMS,
                                               _PROFILES[mixture.CHRONOLOGY_REQUEST].outputs)


def _profile(operator, request_format):
    require(type(operator) is str and type(request_format) is str, _ERROR)
    profile = _PROFILES.get(request_format)
    require(profile is not None and profile.operator == operator, _ERROR)
    return profile


def result_format(operator, request_format):
    """Exact finding format embedded in the regenerated receipt."""
    return _profile(operator, request_format).result


def receipt_format(operator, request_format):
    """Exact native receipt for the adopted operator and scientific request."""
    return _profile(operator, request_format).receipt


def recipe(operator, output, request_format):
    """Require these native claims even when the typed reference has no usable value."""
    profile = _profile(operator, request_format)
    require(type(output) is str and output in profile.outputs, _ERROR)
    return profile.receipt, profile.common + profile.outputs[output]


def check_requested(operator, output, request):
    """Reject a slot for an optional quantity absent from the adopted request."""
    require(type(request) is dict, _ERROR)
    selected = recipe(operator, output, request.get("format"))
    if request["format"] in _JOINT_REQUESTS:
        if output in ("attainable_probabilities", "probability_range_status"):
            joint_range.read_query(request)
        if output in ("family_status", _rectangle_family, *_JOINT_FAMILY_PROBABILITIES):
            require(request.get("prior_family") == mixture.PRIOR_FAMILY, _ERROR,
                    "A prior-family answer requires a registered convex family")
        quantity = output.removeprefix("family_")
        if quantity == "future_reading_probability":
            require(type(request.get("future_reading")) is dict, _ERROR, "A forecast answer requires a registered reading")
        if quantity in joint_calibration.ORDER_OUTPUTS.values():
            require(request.get(joint_calibration.ORDER_QUERY) is True, _ERROR,
                    "An order answer requires a registered clock-order query")
    if request["format"] == mixture.RANGE_REQUEST:
        from scicert.evidence.calibration_mixture_attainment import read_query
        read_query(request)
    if request["format"] in coupled.PLANNED_FORMATS:
        coupled.read_planned(request)
        if request["format"] == coupled.PLANNED_COMPARISON_REQUEST:
            coupled.read_world_comparison(request)
    if request["format"] in (coupled.JOINT_FORECAST_REQUEST, coupled.CHRONOLOGY_JOINT_REQUEST):
        coupled.read_joint_future(request)
        if request["format"] == coupled.CHRONOLOGY_JOINT_REQUEST and output in (
                "first_before_second", "second_before_first", "simultaneous_readings"):
            require(request.get("report_temporal_order") is True, _ERROR,
                    "An order answer requires a registered clock-order query")
    if request["format"] in coupled.CENSORED_FORMATS:
        coupled.read_censored(request)
        if request["format"] == coupled.COMPARISON_REQUEST:
            coupled.read_world_comparison(request)
    if request["format"] == coupled.COMPONENT_REQUEST:
        label = request.get("chronology_component")
        prior = request.get("chronology_prior")
        require(type(label) is str and type(prior) is dict and type(prior.get("windows")) is dict
                and label in prior["windows"], _ERROR, "A component answer requires a registered chronology component")
    if output == "reading_conflict_status" and operator in (_SET, _DATED_SINGLE, _DATED_ROSTER):
        query = (reading_conflict.read_query(request) if operator == _SET else
                 stratigraphic_reading_conflict.read_query(request, history_set=operator == _DATED_ROSTER))
        require(query is not None, _ERROR, "A reading conflict answer requires an adopted reading subset")
    if output == "heldout_discrimination_status":
        require(stratigraphic_discrimination.read_pair(request) is not None, _ERROR,
                "A discrimination answer requires two adopted archive/world alternatives")
    if operator == _DATED_ROSTER and output in ("heldout_attainable_targets", "heldout_discrimination_status"):
        controls = request.get("heldout_controls")
        require(type(controls) is list and controls, _ERROR, "A held-out answer requires selected date controls")
        require(len({joint_chronology._id(k) for k in controls}) == len(controls), _ERROR,
                "A held-out control can be selected only once")
    if operator == _DATED:
        base_output = output.removeprefix("heldout_")
        if base_output in ("history_evidence_factor", "history_evidence_status"):
            require(stratigraphic_evidence_comparison.read(request) is not None, _ERROR,
                    "A predictive comparison requires an adopted history pair and minimum factor")
        if base_output in ("joint_future_reading_probability", "joint_future_reading_prior_family_probability"):
            from scicert.packages.earth_science import stratigraphic_joint_forecast
            joint = stratigraphic_joint_forecast.read(request)
            require(joint is not None, _ERROR,
                    "A joint predictive answer requires adopted withheld reading intervals")
            if base_output == "joint_future_reading_prior_family_probability":
                require(joint.get(stratigraphic_joint_forecast.INCLUDE_FAMILY, False), _ERROR,
                        "A joint prior-sensitivity answer requires an adopted forecast prior family")
        if output.removeprefix("heldout_") == "future_reading_probability":
            future = request.get("future_reading")
            withheld = request.get("withheld_channels")
            require(type(future) is dict and type(withheld) is list and future.get("channel") in withheld,
                    _ERROR, "A predictive answer requires an adopted future reading on a withheld channel")
        if output.removeprefix("heldout_") == "prior_sensitivity_target_probability":
            require(stratigraphic_prior_sensitivity.read_query(request) is not None, _ERROR,
                    "A prior-sensitivity answer requires an adopted prior family")
        if base_output in ("archive_probability_over_prior_family", "world_probability_over_prior_family"):
            sensitivity = stratigraphic_prior_sensitivity
            require(sensitivity.read_query(request) is not None and request[sensitivity.FIELD].get(sensitivity.RETAIN_MODES),
                    _ERROR, "A mode prior-sensitivity answer requires an adopted prior family with retain_modes")
        if output.removeprefix("heldout_") == "calendar_age_window_probability":
            require(stratigraphic_calendar.read_window(request) is not None, _ERROR,
                    "A calendar-age answer requires an adopted event and years BP interval")
        if output.removeprefix("heldout_") == "archive_probability_given_calendar_age_window":
            require(stratigraphic_calendar.read_window(request) is not None
                    and request[stratigraphic_calendar.FIELD].get("retain_modes", False), _ERROR,
                    "An archive probability requires an adopted calendar window with retain_modes")
        if output.removeprefix("heldout_") in _CALENDAR_TARGET_OUTPUTS:
            require(stratigraphic_calendar.read_window(request) is not None
                    and request[stratigraphic_calendar.FIELD].get("include_target", False), _ERROR,
                    "A joint calendar and target answer requires an adopted calendar window with include_target")
        if output.startswith("heldout_"):
            controls = request.get("heldout_controls")
            require(type(controls) is list and controls and all(type(k) is str and k for k in controls),
                    _ERROR, "A held-out answer requires selected date controls")
        if output.removeprefix("heldout_") in _ORDER_OUTPUTS:
            order = request.get("temporal_order")
            require(type(order) is dict and order.keys() == {"first", "second"}
                    and all(type(k) is str and k for k in order.values()) and order["first"] != order["second"],
                    _ERROR, "An order answer requires two selected events")
    return selected


def assessable_flags(operator, output, request_format):
    """Additional claims required when a scientific reference supplies an assessable answer."""
    recipe(operator, output, request_format)
    if request_format == coupled_guarded_epoch.READOUT_REQUEST:
        return _EPOCH_ASSESSABLE.get(output, ())
    if request_format in _JOINT_REQUESTS and output == "attainable_probabilities":
        return ("exact_joint_chronology_probability_range_kernel_checked",)
    if request_format == mixture.RANGE_REQUEST and output == "attainable_probabilities":
        return ("exact_probability_range_kernel_checked",)
    if request_format == coupled.MODE_FORECAST_REQUEST and output == "attainable_world_mixture_probabilities":
        return (_chronology.WORLD_RANGE_EXACT_CLAIM,)
    if request_format in _JOINT_REQUESTS and output in (_rectangle_family, *_JOINT_FAMILY_PROBABILITIES):
        return ("joint_chronology_prior_family_positive_support_kernel_checked",)
    if request_format in (mixture.FAMILY_REQUEST, mixture.RANGE_REQUEST) and output in _MIXTURE_FAMILY_PROBABILITIES:
        return ("family_positive_support_kernel_checked",)
    if operator == HORIZON_MEAN:
        return {"prior_mean_values": ("prior_mean_exact_kernel_checked",),
                "attainable_means": ("conditioned_mean_exact_kernel_checked",),
                "conditioned_mean": ("original_conditioned_mean_inhabited_kernel_checked",)}.get(output, ())
    if operator == REFINED_SET:
        return {"prior_targets": ("refined_prior_target_exact_kernel_checked",),
                "attainable_targets": ("refined_conditioned_target_exact_kernel_checked",)}.get(output, ())
    if operator == DISSIPATIVE_MEAN and output == "conditioned_mean":
        return ("original_conditioned_mean_inhabited_kernel_checked",)
    if operator == SENSITIVITY:
        return _SENSITIVITY_EXACT.get(output, ())
    if request_format in dated_set.COUPLED_BOUNDS_REQUESTS:
        return _DATED_SET_EXACT.get(output, ())
    if request_format == coupled.SET_REQUEST and output in ("prior_targets", "attainable_targets"):
        flag = "prior_target_set_kernel_checked" if output == "prior_targets" else "identified_target_set_kernel_checked"
        return (flag,)
    if request_format == coupled.SET_BOUNDS_REQUEST and output == "attainable_targets":
        return ("conditioned_target_exact_kernel_checked",)
    # The /2 prior bounds theorem includes the exact range when the reported
    # bounds coincide. Completeness of every other world's ranges is independent.
    return ()
