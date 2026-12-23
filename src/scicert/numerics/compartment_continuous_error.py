"""Conservative continuous-law error on an admitted sample-held ledger.

For one slab let x' = Gx+b(t), with a constant nonnegative-transfer
generator and nonnegative forcing. The generator has nonpositive column
sums. Its positive propagator contracts l1. Compare the discrete update
using the same starting state and input amount to this exact flow.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from .conservative_compartment_relaxation import COMPLETE, FORMAT as ROLLOUT
from .rational import format_q, rational

FORMAT = "scicert-compartment-continuous-error/1"


@dataclass(frozen=True)
class InputAmount:
    sources: str
    # Inclusive upper bounds on the portions with uniform and unspecified timing.
    uniform: Q
    amount_only: Q


def _pin(value):
    return (type(value) is str and len(value) == 71 and value.startswith("sha256:")
            and all(c in "0123456789abcdef" for c in value[7:]))


def _end(projection, key, budget):
    value = projection["endpoints"][key]["value"]
    return budget.fraction(rational(value, max_bits=budget.limits.arithmetic_bits))


def _rate_bound(step, state, budget):
    matches = [row for row in step["outgoing_fraction"] if row["state"] == state]
    left, right = step["support"]
    require(len(matches) == 1 and left < right, "COMPARTMENT_ERROR_RATE_CERTIFICATE")
    upper = _end(matches[0], "upper", budget)
    require(0 <= upper <= 1, "COMPARTMENT_ERROR_RATE_CERTIFICATE")
    return budget.fraction(upper / (right - left))


def _wire(values):
    return [format_q(q) for q in values]


def _receipt(body):
    return {**body, "identity": digest(body)}


def _error_at(slab, offset, budget):
    # The true trajectory's variation from its slab opening is controlled by
    # the generator acting on the nonnegative true trajectory plus its input.
    if offset == 0:
        return slab["error_at_opening"]
    dt = slab["support"][1] - slab["support"][0]
    movement = offset * (slab["generator_l1"] * slab["mass_upper"] + slab["uniform_amount"] / dt)
    return budget.fraction(slab["error_at_opening"] + movement + slab["amount_only"])


def continuous_enclosure(rollout, amounts, *, readouts, outlet, outlet_stock, warrant, budget=None):
    """Build the conditional difference from a constant-on-each-slab physical generator.

    `readouts` gives (rollout readout id, left, right) in UTC seconds.
    Point readouts use the same half-open slab assignment as the held ledger.
    The independently selected warrant names the physical correspondence.
    This function checks the quantitative part using completed exact LP rows.
    """
    require(type(rollout) is dict and rollout.get("format") == ROLLOUT and _pin(rollout.get("identity"))
            and type(outlet) is str and bool(outlet) and type(outlet_stock) is str and bool(outlet_stock)
            and (warrant is None or _pin(warrant)),
            "COMPARTMENT_ERROR_SCOPE")
    require(rollout["identity"] == digest({k: v for k, v in rollout.items() if k != "identity"}),
            "COMPARTMENT_ERROR_ROLLOUT_IDENTITY")
    result = {"format": FORMAT, "rollout": rollout["identity"], "warrant": warrant,
              "outlet": outlet, "outlet_stock": outlet_stock,
              "status": "OPEN_CONTINUOUS_CORRESPONDENCE", "slabs": [], "readouts": {},
              "exact_discrete_arithmetic": True, "empirical_qualification_established": False}
    if warrant is None:
        return _receipt(result)
    if rollout["status"] != COMPLETE:
        return _receipt({**result, "status": "OPEN_CONTINUOUS_DISCRETE_COVERAGE"})
    require(type(amounts) in (list, tuple) and len(amounts) == len(rollout["slabs"])
            and all(type(input_) is InputAmount and _pin(input_.sources)
                    and all(type(q) is Q and q >= 0 for q in (input_.uniform, input_.amount_only)) for input_ in amounts),
            "COMPARTMENT_ERROR_INPUT_TOTALS")
    require(type(readouts) in (list, tuple) and 1 <= len(readouts) <= 64 and all(
        type(r) is tuple and len(r) == 3 and type(r[0]) is str and type(r[1]) is type(r[2]) is int
        and r[0] in rollout["readouts"] and rollout["support"][0] <= r[1] <= r[2] <= rollout["support"][1]
        for r in readouts) and len({r[0] for r in readouts}) == len(readouts), "COMPARTMENT_ERROR_READOUTS")
    budget = Budget() if budget is None else budget
    error = Q(0)
    flow = []
    try:
        states = [row["state"] for row in rollout["opening"]]
        require(outlet_stock in states and len(set(states)) == len(states), "COMPARTMENT_ERROR_STOCK")
        mass = budget.fraction(sum((_end(r, "upper", budget) for r in rollout["opening"]), Q(0)))
        require(mass >= 0, "COMPARTMENT_ERROR_MASS")
        for step, input_ in zip(rollout["slabs"], amounts, strict=True):
            left, right = step["support"]
            dt = right - left
            rates = {name: _rate_bound(step, name, budget) for name in states}
            # Each interior edge has equal donor loss and receiver gain. Exterior losses are counted at most twice.
            norm = budget.fraction(2 * max(rates.values()))
            upper = budget.fraction(mass + input_.uniform + input_.amount_only)
            homogeneous = budget.fraction(Q(dt * dt, 2) * norm**2 * mass)
            forced = budget.fraction(dt * norm * (input_.uniform / 2 + input_.amount_only))
            local = budget.fraction(homogeneous + forced)
            accumulated = budget.fraction(error + local)
            flux_column = step["flux_coordinates"].get(outlet)
            require(type(flux_column) is int, "COMPARTMENT_ERROR_OUTLET")
            data = {"support": [left, right], "sources": input_.sources, "opening_mass_upper": mass,
                    "flux_column": flux_column,
                    "mass_upper": upper, "error_at_opening": error, "generator_l1": norm,
                    "outlet_rate_upper": rates[outlet_stock], "uniform_amount": input_.uniform,
                    "amount_only": input_.amount_only, "homogeneous_defect": homogeneous, "forced_defect": forced,
                    "local_defect": local, "error_at_closing": accumulated}
            flow.append(data)
            error, mass = accumulated, upper

        for ident, left, right in readouts:
            projection = rollout["readouts"][ident]
            radius = Q(0)
            coverage, expected_terms = 0, {}
            for slab in flow:
                start, end = slab["support"]
                if left == right:
                    if start <= left < end:
                        radius = budget.fraction(slab["outlet_rate_upper"] * _error_at(slab, left - start, budget))
                        coverage = 1
                        expected_terms[slab["flux_column"]] = Q(1)
                    continue
                a, b = max(left, start), min(right, end)
                if a < b:
                    average_offset = Q(a + b, 2) - start
                    weight = Q(b - a, right - left)
                    expected_terms[slab["flux_column"]] = weight
                    increase = weight * slab["outlet_rate_upper"] * _error_at(slab, average_offset, budget)
                    radius = budget.fraction(radius + increase)
                    coverage += b - a
            expected = [[idx, format_q(q)] for idx, q in sorted(expected_terms.items())]
            require(coverage == max(right - left, 1) and projection["objective"] == expected
                    and rational(projection["offset"]) == 0, "COMPARTMENT_ERROR_READOUT_COVERAGE")
            lo, hi = (_end(projection, side, budget) for side in ("lower", "upper"))
            require(0 <= lo <= hi, "COMPARTMENT_ERROR_OUTLET_BAND")
            result["readouts"][ident] = {"support": [left, right], "sample_held": _wire((lo, hi)),
                "numerical_radius": format_q(radius), "continuous_outer": _wire((max(Q(0), lo-radius), hi+radius))}
        result["status"] = "CONDITIONAL_CONTINUOUS_LAW_COMPARISON"
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        result.update(status="OPEN_CONTINUOUS_BUDGET", reason=error.code, readouts={})
    result["slabs"] = [{k: format_q(v) if type(v) is Q else v for k, v in row.items()} for row in flow]
    return _receipt(result)
