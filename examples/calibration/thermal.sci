language "1.0";
module thermodynamics.exchange version "1";

# Two insulated bodies, each with constant heat capacity 1 J/K.
# Their only heat flux is through a contact of unknown conductance.
# Synthetic reference for G = 0.1 W/K and t in seconds:
# T_hot - T_cold = 100 K / (2 exp(0.2 t) - 1), mean = 350 K.
model contact {
    domain = {start: 0 [s], end: 2 [s]};
    input conductance: Quantity<"W/K">;
    parameter capacity: Quantity<"J/K"> = 1 [J/K];
    state hot: Quantity<"J">;
    state cold: Quantity<"J">;
    initial = {hot: 400 [J], cold: 300 [J]};
    output first: Quantity<"K"> = hot / capacity;
    output second: Quantity<"K"> = cold / capacity;
    output delta: Quantity<"K"> = first - second;
    output heat: Quantity<"W"> = conductance * delta * (1 + delta / 100 [K]);
    equation lose = dt(hot) == -heat;
    equation gain = dt(cold) == heat;
    equation insulated = hot + cold == 700 [J];
}
model probe {
    calibration = {
        zero: 0 [K], span: 500 [K], reference_zero: 0 [K], reference_span: 500 [K],
        minimum: 250 [K], maximum: 450 [K], resolution: 0.02 [K],
        accuracy: 0.19 [K], drift_rate: 0 [K/s],
        calibrated_at: 0 [s], valid_until: 60 [s]
    };
}
observation hot_probe {
    role = "fit";
    sample = "hot-t1";
    target = contact.first;
    raw = 384.65 [K];
    at = 1 [s];
    sensor = probe;
}
observation cold_probe {
    role = "confirmation";
    sample = "cold-t2";
    target = contact.second;
    raw = 324.79 [K];
    at = 2 [s];
    sensor = probe;
}
claim warmth {
    observation = cold_probe;
    minimum = 321 [K];
    allocation = {discrepancy: 4, enclosure: 4, probe: {resolution: 1, accuracy: 2, drift: 1}};
}
claim agreement {
    observation = cold_probe;
    tolerance = 1.5 [K];
    allocation = {discrepancy: 4, enclosure: 4, probe: {resolution: 1, accuracy: 2, drift: 1}};
}
study heat_transfer {
    assurance = "enclosed-study/v1";
    model = contact;
    unknowns = {conductance: {lower: 0.08 [W/K], upper: 0.12 [W/K]}};
    resources = {steps: 8, refinements: 1, splits: 6};
    claims = [warmth, agreement];
    use = "Estimate conductance from the warm body and test the cold body at two seconds";
}
