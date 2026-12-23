"""Exact finite RT0 moment proposals in the owned Lean reference convention.

These calculations propose numerical data. They do not establish H(div)
equilibrium, trial membership, source correspondence or certificate admission.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from collections.abc import Sequence
from itertools import permutations

from ..core.budget import Budget
from ..core.errors import require


@dataclass(frozen=True)
class RT0Moments:
    jacobian: Fraction
    component_coefficients: tuple[tuple[Fraction, ...], ...]
    residual_coefficients: tuple[tuple[Fraction, ...], ...]
    norm_squared: Fraction
    residual_squared: Fraction
    energy_majorant_squared: Fraction


def _input(value, budget):
    require(type(value) is Fraction, "RT0_RATIONAL_TYPE")
    require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <=
            budget.limits.input_integer_bits, "RT0_INPUT_LIMIT")
    return budget.fraction(value)


def _sequence(value):
    return isinstance(value, Sequence) and not isinstance(value, (str, bytes, bytearray))


def _affine_square(coefficients, dimension, budget):
    # Basis: 1,x_0,...,x_(D-1). Every ordered cross term is retained.
    total = Fraction(0)
    for i, left in enumerate(coefficients):
        for j, right in enumerate(coefficients):
            if i == 0 and j == 0:
                moment = Fraction(1, factorial(dimension))
            elif i == 0 or j == 0:
                moment = Fraction(1, factorial(dimension + 1))
            else:
                moment = Fraction(2 if i == j else 1, factorial(dimension + 2))
            moment = budget.fraction(moment)
            product = budget.fraction(left * right)
            term = budget.fraction(product * moment)
            total = budget.fraction(total + term)
    return total


def _bounded_determinant(matrix, budget):
    # Observe products even when later cancellation makes the determinant small.
    total = Fraction(0)
    for permutation in permutations(range(len(matrix))):
        product = Fraction(1)
        for row, column in enumerate(permutation):
            product = budget.fraction(product * matrix[row][column])
        inversions = sum(permutation[i] > permutation[j] for i in range(len(matrix))
                         for j in range(i+1, len(matrix)))
        total = budget.fraction(total + (-product if inversions % 2 else product))
    return total


def rt0_cell_moments(vertices, constant, drift, diffusion, trial_gradient=None, *, budget=None):
    """Integrate a physical Piola RT0 flux and its trial-gradient residual.

    Inputs are exact Fractions. ``constant + drift*x`` is the reference flux;
    ``trial_gradient`` is in physical coordinates. Dimensions 2 and 3 are
    supported here; the companion Lean moment theorems are dimension general.
    The energy proposal is integral(|q-k*g|^2)/k for positive constant k.
    """
    budget = budget or Budget()
    require(_sequence(vertices) and len(vertices) in (3, 4), "RT0_GEOMETRY_SHAPE")
    dimension = len(vertices) - 1
    require(all(_sequence(v) and len(v) == dimension for v in vertices), "RT0_GEOMETRY_SHAPE")
    require(_sequence(constant) and len(constant) == dimension, "RT0_FLUX_SHAPE")
    if trial_gradient is None:
        trial_gradient = [Fraction(0)] * dimension
    require(_sequence(trial_gradient) and len(trial_gradient) == dimension, "RT0_GRADIENT_SHAPE")
    points = [[_input(x, budget) for x in v] for v in vertices]
    constant = [_input(x, budget) for x in constant]
    trial_gradient = [_input(x, budget) for x in trial_gradient]
    drift, diffusion = _input(drift, budget), _input(diffusion, budget)
    require(diffusion > 0, "RT0_MATERIAL_POSITIVE")
    edges = [[budget.fraction(points[k + 1][j] - points[0][j])
              for k in range(dimension)] for j in range(dimension)]
    jacobian = abs(_bounded_determinant(edges, budget))
    require(jacobian > 0, "RT0_DEGENERATE_CELL")
    coefficients, residuals = [], []
    norm, residual = Fraction(0), Fraction(0)
    for j, row in enumerate(edges):
        numerator = Fraction(0)
        for edge, entry in zip(row, constant):
            numerator = budget.fraction(numerator + budget.fraction(edge * entry))
        first = budget.fraction(numerator / jacobian)
        linear = tuple(budget.fraction(budget.fraction(edge * drift) / jacobian) for edge in row)
        coefficients.append((first, *linear))
        shifted = budget.fraction(first - budget.fraction(diffusion * trial_gradient[j]))
        residuals.append((shifted, *linear))
        norm = budget.fraction(norm + budget.fraction(jacobian * _affine_square(coefficients[-1], dimension, budget)))
        residual = budget.fraction(residual + budget.fraction(jacobian * _affine_square(residuals[-1], dimension, budget)))
    return RT0Moments(jacobian, tuple(coefficients), tuple(residuals), norm, residual,
                      budget.fraction(residual / diffusion))
