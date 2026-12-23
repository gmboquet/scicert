"""Exact sparse approximate-inverse witnesses for the original linear system."""
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .csr import CSR
from .rational import format_q


@dataclass(frozen=True)
class ApproximateInverseBound:
    contraction_upper: Fraction
    defect_row_sums: tuple[Fraction, ...]
    transformed_residual: tuple[Fraction, ...]
    transformed_residual_upper: Fraction
    radius: Fraction

    def as_dict(self):
        return {
            'method': 'verified-approximate-inverse/v1',
            'operator': 'original', 'defect': 'I-R*A', 'norm': 'infinity/v1',
            'contraction_upper': format_q(self.contraction_upper),
            'defect_row_sums': [format_q(x) for x in self.defect_row_sums],
            'transformed_residual': [format_q(x) for x in self.transformed_residual],
            'transformed_residual_upper': format_q(self.transformed_residual_upper),
            'coordinate_radius': format_q(self.radius),
            'kernel_checked': False,
        }


def verify_approximate_inverse(operator: CSR, inverse: CSR, rhs: list[Fraction],
                               candidate: list[Fraction], contraction: Fraction,
                               *, budget: Budget | None = None) -> ApproximateInverseBound:
    """Check ||I-R*A||∞ <= q < 1 and compute ||R*(b-A*v)||∞/(1-q).

    R need not be an exact inverse, symmetric, positive definite or diagonal.
    Sparse products include every entry; cancellation is exact. No convergence
    flag or producer-reported inverse norm substitutes for these checks.
    """
    budget = budget or operator.budget
    require(operator.n == inverse.n, 'INVERSE_OPERATOR_DIMENSION')
    require(len(rhs) == operator.n and len(candidate) == operator.n, 'INVERSE_VECTOR_DIMENSION')
    require(0 <= contraction < 1, 'INVERSE_CONTRACTION_RANGE')
    row_sums = []
    for i in range(operator.n):
        budget.tick()
        defect = {i: Fraction(1)}
        for k in range(inverse.rows[i], inverse.rows[i+1]):
            middle = inverse.columns[k]
            for j in range(operator.rows[middle], operator.rows[middle+1]):
                column = operator.columns[j]
                defect[column] = budget.fraction(defect.get(column, Fraction(0)) -
                                                  inverse.values[k] * operator.values[j])
        row_sum = Fraction(0)
        for value in defect.values():
            row_sum = budget.fraction(row_sum + abs(value))
        require(row_sum <= contraction, 'INVERSE_DEFECT_WITNESS')
        row_sums.append(row_sum)
    applied = operator.apply(candidate, budget=budget)
    residual = [budget.fraction(b-a) for b, a in zip(rhs, applied)]
    transformed = inverse.apply(residual, budget=budget)
    upper = max(map(abs, transformed))
    radius = budget.fraction(upper/(1-contraction))
    return ApproximateInverseBound(contraction, tuple(row_sums), tuple(transformed), upper, radius)
