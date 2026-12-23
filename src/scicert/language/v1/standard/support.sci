language "1.0";
module scicert.standard.support version "1";

# Exact dimensionless tests. A range check does not imply calibration.
fn fraction(x: Rational) -> Bool { return x >= 0 and x <= 1; }
fn positive_fraction(x: Rational) -> Bool { return x > 0 and x <= 1; }
fn interior(x: Rational) -> Bool { return x > 0 and x < 1; }

# The study owns the event definition, units, denominators and exposure.
fn mark(x: Bool) -> Integer { return if x then 1 else 0; }
fn indicator(x: Bool) -> Rational { return if x then 1 else 0; }
fn square(x: Rational) -> Rational { return x*x; }
fn capped_absolute(x: Rational) -> Rational { return min([1,abs(x)]); }

# String matching only. None of these predicates establishes independence.
fn separate(a: Array<String>, b: Array<String>) -> Bool {
    for x in a { for y in b { if x == y { return false; } } }
    return true;
}
fn unique(a: Array<String>) -> Bool {
    for i in range(len(a)) {
        for j in range(i) { if a[i] == a[j] { return false; } }
    }
    return true;
}
fn distinct(a: Array<String>) -> Bool {
    for i in range(len(a)) {
        if a[i] == "" { return false; }
        for j in range(i) { if a[i] == a[j] { return false; } }
    }
    return true;
}
