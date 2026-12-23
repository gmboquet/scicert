language "1.0";
module templates.composed_mean version "1.0";

# A dimensionless linear response a*x=b and synthetic observations.
# These fixtures are not evidence of physical adequacy or random acquisition.
let coefficient: Rational = 2;
let forcing: Rational = 1;
let candidate: Rational = forcing / coefficient;
let numerical_radius: Rational = 0;
let observations = [
    1/4, 1/2, 3/4, 1/2,
    1/4, 1/2, 3/4, 1/2,
    1/4, 1/2, 3/4, 1/2,
    1/4, 1/2, 3/4, 1/2
];

fn average(values: Array<Rational>) -> Rational {
    var total: Rational = 0;
    for value in values {
        total := total + value;
    }
    return total / 16;
}
let observed_center: Rational = average(observations);

claim numerical_accuracy {
    kind = "numerical";
    subject = candidate;
    target = linear_system(coefficient, forcing);
    bound = numerical_radius;
    evidence = inverse_witness(1 / coefficient, 0, 0);
}

claim mean_accuracy {
    kind = "statistical";
    subject = numerical_accuracy;
    procedure = bounded_iid_mean(observations, 0, 1, observed_center);
    law = iid_bounded();
    statement = mean_radius(2/5, 2/5);
    risk = 1/20;
    evidence = bounded_iid_witness(4);
}
