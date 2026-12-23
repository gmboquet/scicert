"""Select the strongest certified positive residual among contiguous path cuts."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .conservative_cut import _band


@dataclass(frozen=True)
class PathCut:
    first: int
    stop: int
    bounds: tuple[Fraction, Fraction]


@dataclass(frozen=True)
class _LeftFace:
    index: int
    score: Fraction
    upper_offset: Fraction


def _path_roster(local, faces, budget):
    require(type(local) in (tuple, list) and type(faces) in (tuple, list)
            and bool(local) and len(faces) == len(local) + 1, "CONSERVATIVE_PATH_ROSTER")
    require(len(local) + len(faces) <= budget.limits.objects, "RESOURCE_LIMIT", "Conservative path has too many operands")


def strongest_lower_path_cut(local, faces, *, budget=None):
    """Maximize the residual lower bound on supported nonempty contiguous cuts.

    Local increments and the positively oriented face transports are interval
    pairs in common units on one time support. The residual is the sum of
    local increments plus the right transport minus the left transport.
    Internal transports cancel before interval arithmetic. A missing local
    increment breaks admissible coverage. A missing face cannot be used as
    a cut boundary. Return None when no cut has both boundaries and all its
    local increments. Ties prefer the smallest stop and then the smallest first.
    """
    budget = budget or Budget()
    _path_roster(local, faces, budget)
    lo, hi = Fraction(0), Fraction(0)
    left, best = None, None
    for index, raw_face in enumerate(faces):
        face = None if raw_face is None else _band(raw_face, budget)
        if index > 0:
            raw_local = local[index - 1]
            budget.tick()
            if raw_local is None:
                lo, hi = Fraction(0), Fraction(0)
                left = None
            else:
                cell_lo, cell_hi = _band(raw_local, budget)
                lo, hi = budget.fraction(lo + cell_lo), budget.fraction(hi + cell_hi)
        if face is None:
            continue
        face_lo, face_hi = face
        if left is not None:
            lower = budget.fraction(lo + face_lo - left.score)
            if best is None or lower > best.bounds[0]:
                upper = budget.fraction(hi + face_hi - left.upper_offset)
                best = PathCut(left.index, index, (lower, upper))
        score = budget.fraction(lo + face_hi)
        if left is None or score < left.score:
            left = _LeftFace(index, score, budget.fraction(hi + face_lo))
    return best


FiniteBand = tuple[Fraction, Fraction]
ExtendedBand = tuple[Fraction | None, Fraction | None]


@dataclass(frozen=True)
class PathInequalityConflict:
    face: int
    lower: Fraction
    upper: Fraction
    lower_from: int
    upper_from: int


@dataclass(frozen=True)
class PathInequalityClosure:
    face_marginals: tuple[ExtendedBand, ...] | None
    local_marginals: tuple[FiniteBand | None, ...] | None
    conflict: PathInequalityConflict | None


def _extended_band(value, budget):
    if value is None:
        return None, None
    require(type(value) in (tuple, list) and len(value) == 2
            and all(endpoint is None or type(endpoint) in (int, Fraction) for endpoint in value),
            "CONSERVATIVE_PATH_FACE_BAND")
    lower, upper = (None if endpoint is None else budget.fraction(Fraction(endpoint)) for endpoint in value)
    require(lower is None or upper is None or lower <= upper, "CONSERVATIVE_PATH_FACE_BAND")
    return lower, upper


def one_sided_path_closure(local, faces, *, budget=None):
    """Project paths that satisfy local[i] + face[i+1] - face[i] <= 0.

    The exact marginal ranges describe independent interval premises with one
    shared signed variable per face. None in the local roster omits that
    inequality. An unknown face starts unbounded and may be constrained by
    its neighbors. This is feasibility under the declared inequalities.
    """
    budget = budget or Budget()
    _path_roster(local, faces, budget)
    increments = tuple(None if row is None else _band(row, budget) for row in local)
    face_bounds = tuple(_extended_band(row, budget) for row in faces)
    lower = [floor for floor, _ in face_bounds]
    upper = [ceiling for _, ceiling in face_bounds]
    lower_from = list(range(len(faces)))
    upper_from = list(range(len(faces)))

    # An earlier upper bound limits the largest reachable downstream flux.
    for i, increment in enumerate(increments):
        budget.tick()
        if increment is not None and upper[i] is not None:
            candidate = budget.fraction(upper[i] - increment[0])
            if upper[i + 1] is None or candidate < upper[i + 1]:
                upper[i + 1] = candidate
                upper_from[i + 1] = upper_from[i]

    # A later lower bound limits the smallest possible upstream flux.
    for i in reversed(range(len(increments))):
        budget.tick()
        if increments[i] is not None and lower[i + 1] is not None:
            candidate = budget.fraction(lower[i + 1] + increments[i][0])
            if lower[i] is None or lower[i] < candidate:
                lower[i] = candidate
                lower_from[i] = lower_from[i + 1]

    marginals = tuple(zip(lower, upper, strict=True))
    for i, (floor, ceiling) in enumerate(marginals):
        budget.tick()
        if floor is not None and ceiling is not None and ceiling < floor:
            return PathInequalityClosure(
                None, None, PathInequalityConflict(i, floor, ceiling, lower_from[i], upper_from[i]),
            )

    local_marginals = []
    for i, increment in enumerate(increments):
        budget.tick()
        if increment is not None and upper[i] is not None and lower[i + 1] is not None:
            attainable = budget.fraction(upper[i] - lower[i + 1])
            increment = (increment[0], min(increment[1], attainable))
        local_marginals.append(increment)
    return PathInequalityClosure(marginals, tuple(local_marginals), None)
