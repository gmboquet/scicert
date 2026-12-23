"""Exact and outward two-component balance with nonnegative projectors."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from ..core.budget import Budget
from ..core.errors import require
from .conservative_cut import _band

Interval = tuple[Fraction, Fraction]
Vector = tuple[Interval, Interval]
ZERO = (Fraction(0), Fraction(0))


@dataclass(frozen=True)
class RankOneProjection:
    """Identified component along an exact unit direction.

    The first nonzero coordinate of the direction is positive. For each
    admissible input, the corresponding scalar projection is enclosed here.
    The solution may have any component perpendicular to the direction.
    """

    direction: tuple[Fraction, Fraction]
    projection: Interval


@dataclass(frozen=True)
class ProjectedBalance:
    """Balance enclosure and, in rank one, its identified projection.

    With rank_one present, velocity encloses the canonical witnesses with
    zero null component. Use the identified projection for observables
    invariant under additions in the null direction.
    """
    matrix: tuple[Vector, Vector]
    determinant: Interval
    velocity: Vector
    rank_one: RankOneProjection | None = None


def _add(a, b, work):
    return work.fraction(a[0] + b[0]), work.fraction(a[1] + b[1])


def _scale(a, value, work):
    return tuple(sorted(work.fraction(endpoint * value) for endpoint in a))


def _multiply(a, b, work):
    products = tuple(work.fraction(x * y) for x in a for y in b)
    return min(products), max(products)


def _rank_one_projection(base, determinant, weight, terms, rhs, work):
    # With nonnegative terms, an identically zero determinant certifies
    # that every pair of possibly active projectors is collinear.
    require(base == ZERO and determinant == ZERO and weight[0] > 0, "PROJECTED_BALANCE_RANK")
    _, (x, y) = terms[0]
    if x < 0 or (x == 0 and y < 0):
        x, y = -x, -y
    bx, by = rhs
    null_component = _add(_scale(bx, -y, work), _scale(by, x, work), work)
    require(null_component == ZERO, "PROJECTED_BALANCE_NULL_RHS")
    along = _add(_scale(bx, x, work), _scale(by, y, work), work)
    inverse = tuple(work.fraction(1 / endpoint) for endpoint in reversed(weight))
    projection = _multiply(along, inverse, work)
    return RankOneProjection((x, y), projection)


def solve_projected_balance(isotropic, projectors, rhs, *, allow_rank_one=False, budget=None):
    """Enclose a balance A v = b for A = isotropic I + sum(weight n nᵀ).

    Each weight is a nonnegative rational interval, each direction is an
    exact rational unit vector, and the two RHS intervals form a Cartesian
    box. The weighted pair determinant identity avoids subtracting correlated
    matrix-entry intervals.

    The optional rank-one path requires an identically zero isotropic term,
    a strictly positive total weight, collinear possibly active projectors,
    and an identically zero RHS component perpendicular to their direction.
    Its projection encloses all identified components and its velocity
    encloses canonical zero-null witnesses. A rank-changing box and an
    incompatible RHS stay unresolved.
    """
    work = budget or Budget()
    base = _band(isotropic, work)
    require(base[0] >= 0 and type(projectors) in (list, tuple) and len(projectors) <= work.limits.objects
            and type(rhs) in (list, tuple) and len(rhs) == 2, "PROJECTED_BALANCE_DOMAIN")
    bx, by = (_band(part, work) for part in rhs)
    xx, xy, yy = base, ZERO, base
    all_weight = base
    terms = []
    for row in projectors:
        require(type(row) in (list, tuple) and len(row) == 2, "PROJECTED_BALANCE_PROJECTOR")
        weights, normal = row
        weight = _band(weights, work)
        require(weight[0] >= 0 and type(normal) in (list, tuple) and len(normal) == 2
                and all(type(component) in (int, Fraction) for component in normal), "PROJECTED_BALANCE_PROJECTOR")
        x, y = (work.fraction(Fraction(component)) for component in normal)
        require(work.fraction(x * x + y * y) == 1, "PROJECTED_BALANCE_UNIT_DIRECTION")
        xx = _add(xx, _scale(weight, work.fraction(x * x), work), work)
        xy = _add(xy, _scale(weight, work.fraction(x * y), work), work)
        yy = _add(yy, _scale(weight, work.fraction(y * y), work), work)
        all_weight = _add(all_weight, weight, work)
        if weight[1] > 0:
            terms.append((weight, (x, y)))
    determinant = _multiply(base, all_weight, work)
    for (weight, (x, y)), (other, (x1, y1)) in combinations(terms, 2):
        cross = work.fraction(x * y1 - y * x1)
        determinant = _add(determinant, _scale(_multiply(weight, other, work), work.fraction(cross ** 2), work), work)
    if determinant[0] == 0 and allow_rank_one:
        rank_one = _rank_one_projection(base, determinant, all_weight, terms, (bx, by), work)
        x, y = rank_one.direction
        velocity = (_scale(rank_one.projection, x, work), _scale(rank_one.projection, y, work))
        return ProjectedBalance(((xx, xy), (xy, yy)), determinant, velocity, rank_one)
    require(determinant[0] > 0, "PROJECTED_BALANCE_RANK")
    inverse = tuple(work.fraction(1 / value) for value in reversed(determinant))
    nx = _add(_multiply(yy, bx, work), _scale(_multiply(xy, by, work), -1, work), work)
    ny = _add(_multiply(xx, by, work), _scale(_multiply(xy, bx, work), -1, work), work)
    return ProjectedBalance(((xx, xy), (xy, yy)), determinant,
                            (_multiply(nx, inverse, work), _multiply(ny, inverse, work)))
