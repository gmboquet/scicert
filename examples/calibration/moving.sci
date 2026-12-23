language "1.0";
module transport.moving_reach version "1";

# Passive tracer in a constant-area reach. Positions and speeds increase downstream.
model reach {
    state concentration: Quantity<"kg/m^3">;
    input velocity: Quantity<"m/s">;
    equation transport = dt(concentration) == -dx(velocity * concentration);
    domain = {start: 0 [s], end: 2 [s], left: 0 [m], right: 4 [m], area: 1 [m^2]};
    motion = {left: 0.25 [m/s], right: 0.5 [m/s]};
    # Equal initial segments. Equal durations for the two inlet concentrations.
    initial = [0 [kg/m^3], 0.5 [kg/m^3]];
    boundary = {left: [1 [kg/m^3], 2 [kg/m^3]], right: "outflow"};
    sampler = {low: 0, high: 0.5};
}
model meter {
    calibration = {
        zero: 0 [kg/m^3], span: 3 [kg/m^3], reference_zero: 0 [kg/m^3], reference_span: 3 [kg/m^3],
        minimum: 0 [kg/m^3], maximum: 3 [kg/m^3], resolution: 0.002 [kg/m^3],
        accuracy: 0.004 [kg/m^3], drift_rate: 0 [kg/m^3/s],
        calibrated_at: 0 [s], valid_until: 60 [s]
    };
}
observation early {
    role = "fit";
    sample = "first-mean";
    target = reach.mean;
    raw = 0.353 [kg/m^3];
    at = 1 [s];
    sensor = meter;
}
observation later {
    role = "confirmation";
    sample = "second-mean";
    target = reach.mean;
    raw = 1 [kg/m^3];
    at = 2 [s];
    sensor = meter;
}
claim agreement {
    observation = later;
    tolerance = 0.08 [kg/m^3];
    allocation = {discrepancy: 4, enclosure: 4, meter: {resolution: 1, accuracy: 2, drift: 1}};
}
study tracer {
    assurance = "moving-transport/v1";
    model = reach;
    unknowns = {velocity: [0.75 [m/s], 1 [m/s], 1.25 [m/s]]};
    resources = {cells: 8, steps: 8, refinements: 2, max_mean_error: 0.3 [kg/m^3]};
    claims = [agreement];
    use = "Fit flow speed to the first mean and predict the second over the upstream half of a moving reach";
}
