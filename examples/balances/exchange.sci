language "1.0";
module field.exchange version "1.0";

model stores {
    domain = {start: 0 [s], end: 4 [s]};
    state surface: Quantity<"m^3">;
    state aquifer: Quantity<"m^3">;
    state imported: Quantity<"m^3">;
    input inflow: Quantity<"m^3/s">;
    parameter rate: Quantity<"1/s"> = 0.25 [1/s];
    initial = {surface: 8 [m^3], aquifer: 2 [m^3], imported: 0 [m^3]};
    equation recharge = dt(surface) == inflow - rate * surface;
    equation uptake = dt(aquifer) == rate * surface;
    equation external_flow = dt(imported) == inflow;
    equation water_balance = surface + aquifer - imported == 10 [m^3];
}

experiment forecast {
    model = stores;
    initial = stores.initial;
    interval = stores.domain;
    inputs = {inflow: 1 [m^3/s]};
    solver = "midpoint";
    resources = {steps: 4, refinements: 4};
    target = stores.aquifer;
}
dataset gauge {
    source = "station";
    schema = {time: "s", value: "m^3"};
    role = "confirmation";
}
observation measured {
    source = gauge;
    operator = stores.aquifer;
    errors = "absolute";
    role = "confirmation";
}
validation comparison {
    prediction = forecast;
    observation = measured;
    reference = gauge;
    protocol = {times: [1 [s], 2 [s], 3 [s], 4 [s]], tolerance: 0.1 [m^3]};
}
claim resolved {
    kind = "numerical";
    subject = forecast;
    target = stores.aquifer;
    bound = 0.01 [m^3];
    evidence = forecast.error_certificate;
}
claim agreement {
    kind = "empirical";
    subject = comparison;
    protocol = comparison.protocol;
}
study exchange {
    assurance = "affine-balance/v1";
    execute = [forecast, comparison];
    claims = [resolved, agreement];
    use = "Compare stored volume at this station and these times";
    report = "Recharge under constant inflow";
}
