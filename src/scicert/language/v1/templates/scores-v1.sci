language "1.0";
module science.scores version "1";

# Exact scalar algebra. Convert both operands to the same declared scale
# in the study. A Quantity is deliberately not an argument of these laws.
fn square(x: Rational) -> Rational { return x*x; }
fn greater(a: Rational, b: Rational) -> Rational { return if a > b then a else b; }
fn lesser(a: Rational, b: Rational) -> Rational { return if a < b then a else b; }
fn magnitude(x: Rational) -> Rational { return if x < 0 then -x else x; }
fn distance(a: Rational, b: Rational) -> Rational { return magnitude(a-b); }
fn indicator(event: Bool) -> Rational { return if event then 1 else 0; }
fn count_event(event: Bool) -> Integer { return if event then 1 else 0; }
fn closed(x: Rational, lower: Rational, upper: Rational) -> Bool {
    return lower <= x and x <= upper;
}
fn fraction(x: Rational) -> Bool { return closed(x,0,1); }
fn interior(x: Rational) -> Bool { return 0 < x and x < 1; }
fn signed_fraction(x: Rational) -> Bool { return closed(x,-1,1); }
fn zero_to(x: Rational, upper: Rational) -> Bool { return closed(x,0,upper); }
# Projection is only for explicit saturation, never for admitting bad inputs.
fn clamp_fraction(x: Rational) -> Rational { return lesser(1,greater(0,x)); }
# A threshold event is x >= cutoff. The radius must be nonnegative.
fn threshold_resolved(x: Rational, radius: Rational, cutoff: Rational) -> Bool {
    return x-radius >= cutoff or x+radius < cutoff;
}
fn spans_interval(a: Rational, b: Rational, center: Rational, radius: Rational) -> Bool {
    return lesser(a,b) <= center-radius and center+radius <= greater(a,b);
}
fn interpolate(a: Rational, b: Rational, weight_b: Rational) -> Rational {
    return a+weight_b*(b-a);
}

# Empty lists pass. Uniqueness alone permits a single blank. Require
# named_distinct for identifiers that must also be nonempty.
fn distinct(ids: Array<String>) -> Bool {
    for i in range(len(ids)) {
        for j in range(i) { if ids[i] == ids[j] { return false; } }
    }
    return true;
}
fn named_distinct(ids: Array<String>) -> Bool {
    for x in ids { if x == "" { return false; } }
    return distinct(ids);
}
fn disjoint(left: Array<String>, right: Array<String>) -> Bool {
    for x in left { for y in right { if x == y { return false; } } }
    return true;
}

# Minimize these losses. Admit only probabilities in [0,1] and
# observations on common support before scoring. Preserve unresolved
# binary outcomes at the caller. A frequency is a Bernoulli mixture.
fn brier(q: Rational, event: Bool) -> Rational { return square(q-indicator(event)); }
fn expected_brier(q: Rational, frequency: Rational) -> Rational {
    return frequency*square(1-q)+(1-frequency)*square(q);
}

# E|X-y| - E|X-X'|/2 for independent copies with two atoms. Mass w
# belongs to a. Both atoms and y must have the same units and support.
fn two_point_crps(a: Rational, b: Rational, w: Rational, y: Rational) -> Rational {
    return w*distance(a,y)+(1-w)*distance(b,y)-w*(1-w)*distance(a,b);
}
fn crps_weight_last(a: Rational, b: Rational, y: Rational, w: Rational) -> Rational {
    return two_point_crps(a,b,w,y);
}
fn crps_weight_second_atom(a: Rational, b: Rational, weight_b: Rational, y: Rational) -> Rational {
    return two_point_crps(b,a,weight_b,y);
}
fn equal_mass_crps(a: Rational, b: Rational, y: Rational) -> Rational {
    return two_point_crps(a,b,1/2,y);
}

enum LogLoss { Missing; Infinite; Enclosed(Rational,Rational); }
# q is the probability of the realized event. When observed, require
# fraction(q). Missing takes precedence over any placeholder value.
fn log_loss_requires(q: Rational, observed: Bool) -> Bool {
    return not observed or fraction(q);
}
fn log_loss(q: Rational, observed: Bool) -> LogLoss {
    if not observed { return LogLoss.Missing; }
    if q == 0 { return LogLoss.Infinite; }
    # For 0 < q <= 1 the omitted positive terms of -log(q) are
    # bounded by the geometric tail starting with 2*z^25/25.
    let z = (1-q)/(1+q);
    var term: Rational = z;
    var partial: Rational = 0;
    for j in range(12) {
        partial := partial+2*term/(2*j+1);
        term := term*z*z;
    }
    return LogLoss.Enclosed(partial,partial+2*term/(25*(1-z*z)));
}

# Check the observation convention and interval ordering. Containment
# of -log(q) still requires a separate justification of the series tail.
fn log_loss_ensures(q: Rational, observed: Bool, loss: LogLoss) -> Bool {
    return match loss {
        LogLoss.Missing => not observed;
        LogLoss.Infinite => observed and q == 0;
        LogLoss.Enclosed(lo,hi) => observed and q > 0 and q <= 1 and 0 <= lo and lo <= hi
            and (if q == 1 then hi == 0 else lo > 0);
    };
}
let log_loss_example = log_loss_requires(1,true) and log_loss_ensures(1,true,log_loss(1,true));
