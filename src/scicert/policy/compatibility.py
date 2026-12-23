"""Nonvacuity checks for the admitted uniform Bernoulli mean-discrepancy class.

This is a small admitted class, not a general physical consistency oracle.
For each shared target T, constraints are |T(theta)-theta*q_i| <= d_i on [0,1].
An intersection at theta=1 gives a constructive witness T(theta)=theta*c.
"""
from ..core.errors import VerificationError, require
from ..numerics.rational import rational, format_q
from ..numerics.spd import exact_solve
from .gates import gate


def uniform_linear_world(constraints, *, witness_slope=None, budget=None):
    """Construct or recheck a data-only witness in every selected slope band."""
    require(type(constraints) is list and bool(constraints), "EMPTY_WORLD")

    def bounded(value):
        return value if budget is None else budget.fraction(value)

    limit = 4096 if budget is None else budget.limits.input_integer_bits
    bands = []
    for constraint in constraints:
        require(type(constraint) is dict and set(constraint) == {"mean", "discrepancy"},
                "COMPATIBILITY_FIELDS")
        mean = bounded(rational(constraint["mean"], limit))
        discrepancy = bounded(rational(constraint["discrepancy"], limit))
        require(discrepancy >= 0, "DISCREPANCY_RANGE")
        bands.append((mean, discrepancy, bounded(mean - discrepancy), bounded(mean + discrepancy)))
    return _linear_world(bands, witness_slope=witness_slope, budget=budget)


def _linear_world(bands, *, witness_slope=None, budget=None):
    def bounded(value):
        return value if budget is None else budget.fraction(value)

    limit = 4096 if budget is None else budget.limits.input_integer_bits
    lower = max(band[2] for band in bands)
    upper = min(band[3] for band in bands)
    require(lower <= upper, "INCOMPATIBLE_WORLD",
            "The selected discrepancy bands have no common linear target")
    slope = bounded((lower + upper) / 2 if witness_slope is None else rational(witness_slope, limit))
    # Do not trust the interval derivation alone: check every displayed band.
    for mean, discrepancy, _, _ in bands:
        require(bounded(abs(slope - mean)) <= discrepancy, "COMPATIBILITY_WITNESS")
    return {
        "format": "scicert-joint-linear-world/0.1",
        "parameter_class": "bernoulli-unit-interval/v1",
        "parameter_witness": "1/1",
        "target_family": "linear/v1",
        "slope": format_q(slope),
        "bands": [
            {"mean": format_q(mean), "discrepancy": format_q(discrepancy),
             "lower": format_q(low), "upper": format_q(high)}
            for mean, discrepancy, low, high in bands
        ],
    }


def physical_compatibility(verifier, assumptions):
    groups = {}
    v = verifier
    for key in sorted(assumptions):
        a = v.graph.objects[key]["payload"]
        if a["category"] != "physical":
            continue
        statement = v.payload(a["statement"])
        prop = statement["proposition"]
        require(statement["context"] == [] and prop["tag"] == "predicate" and
                prop["symbol"] == "mean_discrepancy/v1", "UNSUPPORTED_ASSUMPTION_CONTEXT")
        args = prop["args"]
        target = args[1]["value"]["digest"]
        model = args[0]["value"]
        dterm = args[2]["value"]
        require(dterm["tag"] == "literal", "OPEN_GUARD")
        d = rational(dterm["value"])
        require(d >= 0, "DISCREPANCY_RANGE")
        groups.setdefault(target, []).append((key, model, d))
    checks = []
    for target, constraints in sorted(groups.items()):
        records = []
        exact_bands = []
        try:
            for key, ref, d in constraints:
                model = v.payload(ref)
                matrix = v.matrix(model["operator"])
                rhs = v.vector(model["rhs_coefficient"])
                solution = exact_solve(matrix, rhs)
                require(matrix.apply(solution) == rhs, "COMPATIBILITY_SOLUTION_WITNESS")
                mean = solution[model["coordinate"]]
                exact_bands.append((mean, d, v.budget.fraction(mean - d), v.budget.fraction(mean + d)))
                records.append({
                    "assumption": key,
                    "model": ref,
                    "solution": [format_q(value) for value in solution],
                    "mean": format_q(mean),
                    "discrepancy": format_q(d),
                })
            witness = _linear_world(exact_bands, budget=v.budget)
            for record, band in zip(records, witness["bands"], strict=True):
                record["band"] = band
            witness.update(target=target, constraints=records)
            checks.append(gate(
                "compatibility." + target[7:19], "SATISFIED",
                "An explicit data-only linear world satisfies every selected discrepancy band",
                target=target, witness_slope=witness["slope"], world_witness=witness,
            ))
        except VerificationError as error:
            if error.code == "INCOMPATIBLE_WORLD":
                checks.append(gate(
                    "compatibility." + target[7:19], "VIOLATED",
                    "Uniform discrepancy assumptions for the shared target have no possible world",
                    target=target, theta_counterexample="1/1",
                    bands=[[format_q(low), format_q(high)] for _, _, low, high in exact_bands],
                ))
            else:
                checks.append(gate(
                    "compatibility." + target[7:19], "MISSING",
                    "An independent joint-assumption compatibility witness is required",
                    target=target, obligation=error.code,
                ))
    return checks
