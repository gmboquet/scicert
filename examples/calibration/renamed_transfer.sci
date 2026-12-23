language "1.0";
module hydraulics.renamed_transfer version "1";

# Closed quadratic drainage. One million cubic centimetres is one cubic metre.
# Each trial selects one exact positive recession rate for the whole trajectory.
model tanks {
    domain = {start: 0 [s], end: 2 [s]};
    input recession: Quantity<"1/s">;
    parameter rate: Quantity<"1/s"> = recession;
    state water: Quantity<"m^3">;
    state collected: Quantity<"m^3">;
    initial = {water: 1000000 [cm^3], collected: 0 [m^3]};
    output flux: Quantity<"m^3/s"> = water * water * rate / 1 [m^3];
    output remaining: Quantity<"m^3"> = water;
    output delivery: Quantity<"m^3"> = collected;
    equation withdrawal = dt(water) == -flux;
    equation accumulation = dt(collected) == flux;
    equation inventory = water + collected == 1 [m^3];
}
model gauge {
    calibration = {
        zero: 0 [m^3], span: 2 [m^3], reference_zero: 0 [m^3], reference_span: 2 [m^3],
        minimum: 0 [m^3], maximum: 2 [m^3], resolution: 0 [m^3],
        accuracy: 0.01 [m^3], drift_rate: 0 [m^3/s],
        calibrated_at: 0 [s], valid_until: 60 [s]
    };
}
observation one {
    role = "fit";
    sample = "up-1";
    target = tanks.remaining;
    raw = 0.5 [m^3];
    at = 1 [s];
    sensor = gauge;
}
observation two {
    role = "confirmation";
    sample = "down-2";
    target = tanks.delivery;
    raw = 0.66666667 [m^3];
    at = 2 [s];
    sensor = gauge;
}
claim received {
    observation = two;
    minimum = 0.5 [m^3];
    allocation = {discrepancy: 4, enclosure: 4, gauge: {resolution: 1, accuracy: 2, drift: 1}};
}
study transfer {
    assurance = "enclosed-study/v1";
    model = tanks;
    unknowns = {recession: [0.8 [1/s], 1 [1/s], 1.2 [1/s]]};
    resources = {steps: 16, refinements: 2, splits: 0};
    claims = [received];
    use = "Fit the upper volume and check the transferred volume against the second gauge reading";
}
