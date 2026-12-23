language "1.0";
module hydrology.routing version "1.0";

# Two connected linear reservoirs during an eight-minute constant inflow.
model reaches {
    domain = {start: 0 [min], end: 8 [min]};
    state upstream: Quantity<"m^3">;
    state downstream: Quantity<"m^3">;
    state entered: Quantity<"m^3">;
    state exited: Quantity<"m^3">;
    input inflow: Quantity<"m^3/min">;
    parameter rate: Quantity<"1/min"> = 0.25 [1/min];
    initial = {upstream: 0 [m^3], downstream: 0 [m^3], entered: 0 [m^3], exited: 0 [m^3]};
    equation headwater = dt(upstream) == inflow - rate * upstream;
    equation channel = dt(downstream) == rate * upstream - rate * downstream;
    equation source_volume = dt(entered) == inflow;
    equation outlet_volume = dt(exited) == rate * downstream;
    equation continuity = upstream + downstream + exited == entered;
}
experiment route {
    model = reaches;
    initial = reaches.initial;
    interval = reaches.domain;
    inputs = {inflow: 2 [m^3/min]};
    solver = "midpoint";
    resources = {steps: 4, refinements: 6};
    target = reaches.downstream;
}
dataset timer {
    source = "arrival";
    schema = {time: "min"};
    role = "confirmation";
}
observation crossing {
    source = timer;
    operator = reaches.downstream;
    errors = "absolute";
    role = "confirmation";
}
validation timing {
    prediction = route;
    observation = crossing;
    reference = timer;
    protocol = {first_at_or_above: 2 [m^3], max_width: 8 [s], tolerance: 10 [s]};
}
claim accuracy {
    kind = "numerical";
    subject = route;
    target = reaches.downstream;
    bound = 0.01 [m^3];
    evidence = route.error_certificate;
}
claim arrival_time {
    kind = "empirical";
    subject = timing;
    protocol = timing.protocol;
}
study routing {
    assurance = "affine-balance/v1";
    execute = [route, timing];
    claims = [accuracy, arrival_time];
    use = "Estimate first passage at the downstream storage threshold for this imposed inflow";
    report = "Synthetic two-reservoir routing";
}
