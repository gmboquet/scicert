"""Exact forward Euler enclosures for column-vector compartment transport.

On a step of length h, the physical equation is x' = Gx + b(t). G is constant,
has nonnegative off-diagonals and nonpositive column sums. Its positive flow
contracts the l1 norm. A componentwise forcing box encloses any integrable
forcing in the box by the two flows with constant lower and upper forcing.

Compare a step with the Euler endpoint (I+hG)x + ∫b(t)dt for the SAME
measurable forcing. The homogeneous Taylor remainder is bounded in l1 by
h²||G²||₁||x||₁/2. In the Duhamel integral the forcing error integrand is
(exp((h-t)G)-I)b(t), with l1 norm at most (h-t)||Gb(t)||₁ by contraction.
Componentwise interval dot products give an upper bound B for every ||Gb||₁
in the declared instantaneous forcing box. Thus the step error is at most
h²(||G²||₁||x||₁+B)/2 without taking any time derivative of b.

The same bound applies on a partial step of length s when Euler uses that
substep's actual forcing average. Interpolating the two *full-step* endpoints
instead may incur an additional s(h-s)/h times ||b_upper-b_lower||₁,
at most h/4 times that range. The positive contraction I+sG propagates the
starting enclosure and previous l1 error. Consequently local error bounds sum
across successive steps, also across changes of G. Use an upper bound on the
true starting l1 mass at each step, including accumulated uncertainty.
"""
from fractions import Fraction

from scicert.core.errors import require


def _exact(value, budget):
    require(type(value) in (int, Fraction), "COMPARTMENT_RATIONAL")
    return budget.fraction(Fraction(value))


def _dot(row, column, budget):
    budget.tick(len(row))
    total = Fraction(0)
    for a, b in zip(row, column, strict=True):
        if a and b:
            total = budget.fraction(total + budget.fraction(a * b))
    return total


def _generator(generator, budget):
    require(type(generator) in (list, tuple) and generator, "COMPARTMENT_GENERATOR")
    size = len(generator)
    budget.tick(size)
    require(all(type(row) in (list, tuple) and len(row) == size for row in generator),
            "COMPARTMENT_GENERATOR")
    matrix = tuple(tuple(_exact(v, budget) for v in row) for row in generator)
    columns = tuple(zip(*matrix, strict=True))
    norm_squared = Fraction(0)
    for index, column in enumerate(columns):
        total = Fraction(0)
        for row, entry in enumerate(column):
            require(row == index or entry >= 0, "COMPARTMENT_TRANSFER_SIGN")
            total = budget.fraction(total + entry)
        require(total <= 0, "COMPARTMENT_MASS_CREATION")
    for column in columns:
        col_norm = Fraction(0)
        for row in matrix:
            col_norm = budget.fraction(col_norm + abs(_dot(row, column, budget)))
        norm_squared = max(norm_squared, col_norm)
    return matrix, norm_squared


def _step(matrix, step, budget):
    h = _exact(step, budget)
    require(h > 0, "COMPARTMENT_STEP")
    require(all(budget.fraction(h * row[i]) >= -1 for i, row in enumerate(matrix)), "COMPARTMENT_CFL")
    return h


def euler_kernel(generator, step, *, budget):
    """Return the nonnegative column-substochastic I+hG and the exact ||G²||₁."""
    matrix, norm_squared = _generator(generator, budget)
    h = _step(matrix, step, budget)
    kernel = tuple(tuple(budget.fraction(int(i == j) + budget.fraction(h * rate))
                         for j, rate in enumerate(row)) for i, row in enumerate(matrix))
    return kernel, norm_squared


def local_defect(generator, norm_g_squared, mass_upper_at_start, forcing_lower, forcing_upper, step, *, budget):
    """Return the l1 local error upper bound for Euler with actual mean input.

    This mass profile takes nonnegative inventories and external inputs. The
    forcing box must bound the instantaneous rate, including intermediate times.
    """
    matrix, actual_norm = _generator(generator, budget)
    require(_exact(norm_g_squared, budget) == actual_norm, "COMPARTMENT_GENERATOR_NORM")
    h = _step(matrix, step, budget)
    mass = _exact(mass_upper_at_start, budget)
    require(mass >= 0, "COMPARTMENT_MASS_BOUND")
    require(all(type(v) in (list, tuple) and len(v) == len(matrix) for v in (forcing_lower, forcing_upper)),
            "COMPARTMENT_FORCING")
    lower, upper = (tuple(_exact(v, budget) for v in vector) for vector in (forcing_lower, forcing_upper))
    require(all(0 <= lo <= hi for lo, hi in zip(lower, upper, strict=True)), "COMPARTMENT_FORCING")
    source_curvature = Fraction(0)
    for row in matrix:
        # Each signed row reaches its two extrema at potentially different
        # corners. Summing rowwise absolute maxima safely bounds the joint l1.
        minimum = maximum = Fraction(0)
        for rate, lo, hi in zip(row, lower, upper, strict=True):
            left = budget.fraction(rate * lo)
            right = budget.fraction(rate * hi)
            minimum = budget.fraction(minimum + min(left, right))
            maximum = budget.fraction(maximum + max(left, right))
        source_curvature = budget.fraction(source_curvature + max(abs(minimum), abs(maximum)))
    curvature = budget.fraction(budget.fraction(actual_norm * mass) + source_curvature)
    return budget.fraction(budget.fraction(h * h / 2) * curvature)
