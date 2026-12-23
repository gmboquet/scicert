language "1.0";
module scicert.standard.comparison version "1";

# Both arguments are normalized by the same strictly positive tolerance.
# The caller requires a nonnegative measurement radius. A negative lower
# bound can rule out exclusion but cannot be interpreted as a distance.
fn bound(upper: Bool, discrepancy: Rational, radius: Rational) -> Rational {
    return if upper then abs(discrepancy)+radius else abs(discrepancy)-radius;
}

# To support a change, cover every candidate channel even in the worst
# case and exclude at least one parent channel even in its best case.
# Definite exclusion of the candidate refutes its fit, even if both fail.
fn separates(budgets: Bool, covered: Bool, possible: Bool, prior_possible: Bool) -> Bool {
    return budgets and (not possible or (covered and not prior_possible));
}
