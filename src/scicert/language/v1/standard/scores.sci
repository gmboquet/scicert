language "1.0";
module scicert.standard.scores version "1";

# Minimize each loss. Admit probabilities, frequencies and weights in [0,1].
# The caller owns support, missingness, dependence and observation error.
fn binary_brier(q: Rational, observed: Bool) -> Rational {
    let residual = if observed then 1-q else q;
    return residual*residual;
}
fn expected_brier(q: Rational, frequency: Rational) -> Rational {
    return frequency*(1-q)*(1-q)+(1-frequency)*q*q;
}

# E|X-y| - E|X-X'|/2 for independent draws. Express a, b and y in
# the same scale. The weight belongs to a, even when b is smaller.
fn two_point_crps(a: Rational, b: Rational, w: Rational, y: Rational) -> Rational {
    return w*abs(a-y)+(1-w)*abs(b-y)-w*(1-w)*abs(a-b);
}
fn equal_mass_crps(a: Rational, b: Rational, y: Rational) -> Rational {
    return two_point_crps(a,b,1/2,y);
}
