language "1.0";
module hydrology.gates version "1";

# Both basins have gates of the same design. The local effective rate
# includes the planned opening fraction. Verify the linear regime at each site.
component outflow(storage: Quantity<"m^3">, rate: Quantity<"1/s">) -> Quantity<"m^3/s"> {
    operation = law(value=storage * rate);
    applies = storage >= 0[m^3] and rate > 0[1/s];
    frame = "district";
    support = "catchment";
    missing = "refuse";
    uncertainty = "gate_curve";
    authority = "prediction";
    requires = ["free_outfall", "linear_storage_range"];
}

# The two gauges have independent calibrations and native sampling intervals.
component north_meter(sample: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = sensor(readings=sample, calibration="north_stage_rating", errors="north_rating_errors", support="hourly_outlet");
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "rating_curve";
    authority = "assessment";
    requires = ["north_stage_datum", "north_rating_range"];
}

component south_meter(sample: Quantity<"m^3/s">) -> Quantity<"m^3/s"> {
    operation = sensor(readings=sample, calibration="south_velocity_area", errors="south_transect_errors", support="half_hour_outlet");
    applies = true;
    frame = "district";
    support = "catchment";
    missing = "open";
    uncertainty = "velocity_profile";
    authority = "assessment";
    requires = ["south_section_area", "south_velocity_profile"];
}
