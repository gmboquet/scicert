language "1.0";
module hydraulics.twodrains version "1";

# Synthetic quadratic drainage with no external inflow or leakage.
# At k = 1/s, the upper volume in cubic metres is 1/(1+t) for t in seconds.
model tanks {
    domain = {start: 0 [s], end: 2 [s]};
    input k: Quantity<"1/s">;
    state a: Quantity<"m^3">;
    state b: Quantity<"m^3">;
    initial = {a: 1 [m^3], b: 0 [m^3]};
    output discharge: Quantity<"m^3/s"> = k * a^2 / 1 [m^3];
    output upper: Quantity<"m^3"> = a;
    output lower: Quantity<"m^3"> = b;
    equation drain = dt(a) == -discharge;
    equation receive = dt(b) == discharge;
    equation continuity = a + b == 1 [m^3];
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
    target = tanks.upper;
    raw = 0.5 [m^3];
    at = 1 [s];
    sensor = gauge;
}
observation two {
    role = "confirmation";
    sample = "down-2";
    target = tanks.lower;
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
    unknowns = {k: [0.8 [1/s], 1 [1/s], 1.2 [1/s]]};
    resources = {steps: 16, refinements: 2, splits: 0};
    claims = [received];
    use = "Check transfer from an upper to lower reservoir against a second gauge";
}
