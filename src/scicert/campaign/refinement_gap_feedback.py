"""Classify authorized finite numerical gaps on a matched refinement support."""

from dataclasses import asdict, dataclass, replace
from fractions import Fraction
import re

from ..core.budget import Budget
from ..core.codec import canonical, raw_digest
from ..core.errors import require

FORMAT = "scicert-refinement-gap-feedback/1"
AUDITED = "AUDITED_FINITE_REFINEMENT_GAPS"
UNRESOLVED = "OPEN_REFINEMENT_GAP_FEEDBACK"
OPEN = "OPEN"
MATERIAL = "MATERIAL"
AT_OR_BELOW_CUT = "AT_OR_BELOW_CUT"
STRICT_CONTRACTION = "STRICT_CONTRACTION"
STRICT_GROWTH = "STRICT_GROWTH"
EXACT_UNCHANGED = "EXACT_UNCHANGED"
OVERLAPPING_GAPS = "OVERLAPPING_GAPS"
Exact = int | Fraction
Band = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class GapScope:
    support_sha256: str
    axis: str
    quantity: str
    unit: str


@dataclass(frozen=True)
class AdjacentGap:
    coarse_sha256: str
    fine_sha256: str
    audit_sha256: str
    scope: GapScope
    bounds: tuple[Exact, Exact] | None


@dataclass(frozen=True)
class RefinementGapFeedback:
    parent_sha256: str
    scope: GapScope
    cut: Fraction
    audits: tuple[str | None, str | None]
    status: str = UNRESOLVED
    reason: str | None = None
    levels: tuple[str, str, str] | None = None
    gaps: tuple[Band | None, Band | None] = (None, None)
    first_materiality: str = OPEN
    second_materiality: str = OPEN
    trend: str = OPEN
    contraction_margin: Band | None = None

    def wire(self):
        """Return the exact evaluator record for retention and separate release."""
        return {
            "format": FORMAT, "status": self.status, "reason": self.reason,
            "parent_sha256": self.parent_sha256, "scope": asdict(self.scope), "cut": str(self.cut),
            "levels": None if self.levels is None else list(self.levels),
            "audits": list(self.audits), "gaps": [_wire_band(gap) for gap in self.gaps],
            "first_materiality": self.first_materiality, "second_materiality": self.second_materiality,
            "trend": self.trend, "contraction_margin": _wire_band(self.contraction_margin),
        }

    @property
    def identity(self):
        return raw_digest(canonical(self.wire()))


def _wire_band(band):
    return None if band is None else list(map(str, band))


def _pin(value):
    return type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def _scope(scope):
    require(type(scope) is GapScope and _pin(scope.support_sha256)
            and all(type(part) is str and re.fullmatch(r"[A-Za-z0-9._/-]{1,128}", part) is not None
                    for part in (scope.axis, scope.quantity))
            and type(scope.unit) is str and 0 < len(scope.unit) <= 128 and scope.unit.isprintable()
            and scope.unit == scope.unit.strip(), "REFINEMENT_GAP_SCOPE")


def _exact(value, work):
    require(type(value) in (int, Fraction), "REFINEMENT_GAP_EXACT")
    return work.fraction(Fraction(value))


def _adjacent(row, work):
    if row is None:
        return None
    require(type(row) is AdjacentGap
            and all(map(_pin, (row.coarse_sha256, row.fine_sha256, row.audit_sha256))), "REFINEMENT_GAP_ADJACENT")
    _scope(row.scope)
    if row.bounds is None:
        return None
    require(type(row.bounds) is tuple and len(row.bounds) == 2, "REFINEMENT_GAP_BAND")
    lo, hi = (_exact(value, work) for value in row.bounds)
    require(0 <= lo <= hi, "REFINEMENT_GAP_BAND")
    return lo, hi


def _materiality(band, cut):
    if band[0] > cut:
        return MATERIAL
    if band[1] <= cut:
        return AT_OR_BELOW_CUT
    return OPEN


def _trend(margin):
    lo, hi = margin
    if lo > 0:
        return STRICT_CONTRACTION
    if hi < 0:
        return STRICT_GROWTH
    if lo == hi == 0:
        return EXACT_UNCHANGED
    return OVERLAPPING_GAPS


def classify_refinement_gaps(
    first: AdjacentGap | None, second: AdjacentGap | None, *,
    parent_sha256: str, scope: GapScope, cut: Exact, budget: Budget | None = None,
) -> RefinementGapFeedback:
    """Classify two nonnegative gap bands on one adopted current-parent scope.

    The evaluator authenticates the compared originals and their scope
    before creating AdjacentGap rows. A gap with missing bounds may carry
    retained refusal pins. Availability of either pair alone leaves
    feedback open. Exact thresholds use a strict greater-than test.

    This record describes sensitivity between finite runs. It carries no
    reference error, continuum order, candidate outcome or authorization
    to use the feedback. The host owns proposal eligibility and exposure.
    """
    work = budget if budget is not None else Budget()
    require(_pin(parent_sha256), "REFINEMENT_GAP_PARENT")
    _scope(scope)
    cut = _exact(cut, work)
    require(cut > 0, "REFINEMENT_GAP_CUT")
    a, b = _adjacent(first, work), _adjacent(second, work)
    audits = tuple(None if row is None else row.audit_sha256 for row in (first, second))
    base = RefinementGapFeedback(parent_sha256, scope, cut, audits)
    if first is None or second is None:
        return replace(base, reason="MISSING_COMPARISON")
    if first.scope != scope or second.scope != scope:
        return replace(base, reason="CHANGED_SCOPE")
    if first.coarse_sha256 != parent_sha256:
        return replace(base, reason="CHANGED_PARENT")
    if first.fine_sha256 != second.coarse_sha256:
        return replace(base, reason="CHANGED_MIDDLE")
    levels = first.coarse_sha256, first.fine_sha256, second.fine_sha256
    if len(set(levels)) != 3:
        return replace(base, reason="REPEATED_LEVEL")

    base = replace(base, levels=levels, gaps=(a, b))
    if a is None or b is None:
        return replace(base, reason="MISSING_GAP_BOUNDS")
    margin = work.fraction(a[0] - b[1]), work.fraction(a[1] - b[0])
    return replace(base, status=AUDITED, first_materiality=_materiality(a, cut),
                   second_materiality=_materiality(b, cut), trend=_trend(margin), contraction_margin=margin)
