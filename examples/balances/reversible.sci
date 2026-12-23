language "1.0";
module chemistry.reversible version "1.0";

# Closed, well-mixed batch. Forward and reverse rates have ratio 2 to 1.
model batch {
    domain = {start: 0 [s], end: 4 [s]};
    state reactant: Quantity<"mol">;
    state product: Quantity<"mol">;
    input turnover: Quantity<"1/s">;
    initial = {reactant: 1 [mol], product: 0 [mol]};
    equation consume = dt(reactant) == turnover * product - 2 * turnover * reactant;
    equation produce = dt(product) == 2 * turnover * reactant - turnover * product;
    equation total = reactant + product == 1 [mol];
}

experiment kinetics {
    model = batch;
    initial = batch.initial;
    interval = batch.domain;
    inputs = {turnover: 0.125 [1/s]};
    solver = "midpoint";
    resources = {steps: 4, refinements: 5};
    target = batch.product;
}
dataset samples {
    source = "assay";
    schema = {time: "s", value: "mol"};
    role = "confirmation";
}
observation sample_product {
    source = samples;
    operator = batch.product;
    errors = "absolute";
    role = "confirmation";
}
validation assay_check {
    prediction = kinetics;
    observation = sample_product;
    reference = samples;
    protocol = {times: [1 [s], 2 [s], 3 [s], 4 [s]], tolerance: 0.002 [mol]};
}
claim solution_accuracy {
    kind = "numerical";
    subject = kinetics;
    target = batch.product;
    bound = 0.001 [mol];
    evidence = kinetics.error_certificate;
}
claim assay_agreement {
    kind = "empirical";
    subject = assay_check;
    protocol = assay_check.protocol;
}
study reversible {
    assurance = "affine-balance/v1";
    execute = [kinetics, assay_check];
    claims = [solution_accuracy, assay_agreement];
    use = "Compare product amounts with a synthetic four-time assay";
    report = "Reversible first-order conversion in a closed batch";
}
