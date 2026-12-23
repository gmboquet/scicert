language "1.0";
module hydrology.drainage version "1";

# Active storage is measured above the outlet's drainage datum.
component discharge(water: Quantity<"m^3">, rate: Quantity<"1/s">) -> Quantity<"m^3/s"> {
    operation = law(value=water * rate);
    applies = water >= 0[m^3] and rate > 0[1/s];
    frame = "district";
    support = "catchment";
    missing = "refuse";
    uncertainty = "calibration";
    authority = "prediction";
    requires = ["storage_balance"];
}

# Each sample is a withheld discharge estimate in SI units, after the
# named calibration. The raw stage or velocity is a separate original.
component canal_meter(sample: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = sensor(readings=sample, calibration="canal_gate_rating", errors="canal_rating_errors", support="hourly_outlet");
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "rating_curve";
    authority = "assessment";
    requires = ["gate_position", "free_outfall", "rating_range"];
}

component marsh_meter(sample: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = sensor(readings=sample, calibration="marsh_velocity_area", errors="marsh_transect_errors", support="hourly_outlet");
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "section_velocity";
    authority = "assessment";
    requires = ["surveyed_section", "velocity_profile", "flow_direction"];
}

component outlet_match(prediction: Quantity<"m^3/s">, instrument: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = observe(prediction=prediction, sensor=instrument, operator="outlet_mean");
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "window_alignment";
    authority = "assessment";
    requires = ["same_outlet", "same_hour", "sample_coverage"];
}

# These are proposed tolerances for the predicted hourly mean. A separate
# error analysis must establish that the forecast fits the proposed band.
component canal_band(estimate: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = allowance(binding=estimate, center=2.20[m^3/s], tolerance=0.10[m^3/s]);
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "prediction_error";
    authority = "prediction";
    requires = ["canal_error_enclosure"];
}

component marsh_band(estimate: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = allowance(binding=estimate, center=0.58[m^3/s], tolerance=0.05[m^3/s]);
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "prediction_error";
    authority = "prediction";
    requires = ["marsh_error_enclosure"];
}

component discharge_goal(verdict: Bool, estimate: Quantity<"m^3/s">) -> Bool {
    operation = requirement(decision=verdict, answers=[estimate]);
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "refuse";
    uncertainty = "threshold_separation";
    authority = "prediction";
    requires = ["adopted_outlet_limit"];
}
