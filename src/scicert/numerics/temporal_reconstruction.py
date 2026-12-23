"""Exact temporal reconstruction bounds on authenticated finite-volume cells."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = Fraction | int
ZERO = Fraction(0)


@dataclass(frozen=True)
class TemporalCell:
    """Opening and closing conservative states of one fixed cell on one slab."""

    measure: Exact
    span: Exact
    opening_depth: Exact
    opening_momentum: tuple[Exact, ...]
    closing_depth: Exact
    closing_momentum: tuple[Exact, ...]
    damping: Exact = 1


@dataclass(frozen=True)
class TemporalReconstructionBound:
    """Additive exact discrepancies and the measured moments that bound them."""

    cell_count: int
    max_span: Fraction
    space_time_measure: Fraction
    closing_carrier: Fraction
    max_drag_rate: Fraction
    bregman_defect: Fraction
    depth_l1: Fraction
    momentum_l1: tuple[Fraction, ...]
    depth_moment: Fraction
    velocity_moment: Fraction
    deeper_kinetic_moments: tuple[Fraction, ...]
    closing_kinetic_moments: tuple[Fraction, ...]
    drag_l1: tuple[Fraction, ...]

    @property
    def depth_radicand(self):
        """Squared upper bound for the L1 depth reconstruction discrepancy."""
        return self.bregman_defect * self.depth_moment

    @property
    def velocity_radicand(self):
        """Squared upper bound for the velocity term of every momentum component."""
        return self.bregman_defect * self.velocity_moment

    @property
    def momentum_depth_radicands(self):
        """Squared upper bounds for momentum change caused by changing carrier depth."""
        return tuple(self.depth_l1 * value for value in self.deeper_kinetic_moments)


def _exact(value, work):
    require(type(value) in (int, Fraction), "TEMPORAL_RECONSTRUCTION_EXACT")
    return work.fraction(Fraction(value))


def _vector(values, size, work):
    require(type(values) in (tuple, list) and len(values) == size, "TEMPORAL_RECONSTRUCTION_COMPONENTS")
    return tuple(_exact(value, work) for value in values)


def _velocity(depth, momentum, work):
    require(depth >= 0 and (depth > 0 or not any(momentum)), "TEMPORAL_RECONSTRUCTION_DRY_STATE")
    return tuple(work.fraction(value / depth) for value in momentum) if depth else momentum


def _cell(cell, stiffness, components, work):
    require(type(cell) is TemporalCell, "TEMPORAL_RECONSTRUCTION_CELL")
    area, span, opening, closing, damping = (
        _exact(value, work)
        for value in (cell.measure, cell.span, cell.opening_depth, cell.closing_depth, cell.damping)
    )
    require(area > 0 and span > 0 and damping >= 1, "TEMPORAL_RECONSTRUCTION_CELL")
    first = _vector(cell.opening_momentum, components, work)
    last = _vector(cell.closing_momentum, components, work)
    opening_velocity = _velocity(opening, first, work)
    closing_velocity = _velocity(closing, last, work)
    predrag_velocity = tuple(work.fraction(damping * speed) for speed in closing_velocity)
    change = work.fraction(closing - opening)
    velocity_difference_squared = work.fraction(sum(
        ((b - a) ** 2 for a, b in zip(opening_velocity, predrag_velocity, strict=True)), ZERO,
    ))
    bregman = work.fraction(area * (stiffness * change ** 2 + closing * velocity_difference_squared) / 2)
    measure = work.fraction(area * span)
    half_measure = work.fraction(measure / 2)
    deeper_velocity = predrag_velocity if closing > opening else opening_velocity
    deeper_measure = work.fraction(half_measure * max(opening, closing))
    smaller = min(opening, closing)
    return TemporalReconstructionBound(
        cell_count=1,
        max_span=span,
        space_time_measure=measure,
        closing_carrier=work.fraction(measure * closing),
        max_drag_rate=work.fraction((damping - 1) / span),
        bregman_defect=bregman,
        depth_l1=work.fraction(half_measure * abs(change)),
        momentum_l1=tuple(work.fraction(half_measure * abs(b - a)) for a, b in zip(first, last, strict=True)),
        depth_moment=work.fraction(half_measure * span / stiffness),
        velocity_moment=work.fraction(half_measure * span * smaller ** 2 / closing) if closing else ZERO,
        deeper_kinetic_moments=tuple(work.fraction(deeper_measure * speed ** 2) for speed in deeper_velocity),
        closing_kinetic_moments=tuple(work.fraction(measure * closing * speed ** 2) for speed in closing_velocity),
        drag_l1=tuple(work.fraction(half_measure * (damping - 1) * abs(value)) for value in last),
    )


def temporal_reconstruction_bound(cells, stiffness, *, components, budget=None):
    """Enclose the componentwise L1 difference of a held and affine reconstruction.

    The held trajectory uses the opening state on each slab. The affine
    reconstruction joins the same conservative opening and closing states.
    Integrating the affine weight gives exactly half the slab length times
    the absolute endpoint change. Spatial cell measures and disjoint clock
    supports are supplied by the caller.

    The actual closing momentum equals the pre-drag momentum divided by
    the supplied damping factor. For opening depth h and velocity u and
    pre-drag depth k and velocity v, the Bregman defect is
    A*(g*(k-h)^2 + k*|v-u|^2)/2. The pre-drag momentum change is
    min(h,k)*(v-u) + (k-h)*u_deeper. Cauchy--Schwarz bounds the two
    terms separately, since min(h,k)^2/k <= min(h,k) when k is wet,
    and |k-h| <= max(h,k). At vacuum the corresponding velocity-weight
    contribution is zero. Momentum component i is therefore bounded by
    sqrt(velocity_radicand) + sqrt(momentum_depth_radicands[i])
    + drag_l1[i]. No lower bound on nonzero depth is required.

    If each damping factor comes from an admitted linear drag law
    1 + dt*r, drag_l1[i] <= max_span*max_drag_rate/2 times
    sqrt(closing_carrier*closing_kinetic_moments[i]). Family convergence
    additionally requires uniform bounds on the measured moments and
    the total Bregman defect. This is an estimate for the two numerical
    reconstructions on their shared support.
    """
    work = budget if budget is not None else Budget()
    gravity = _exact(stiffness, work)
    require(gravity > 0, "TEMPORAL_RECONSTRUCTION_STIFFNESS")
    require(type(components) is int and 0 < components <= work.limits.objects,
            "TEMPORAL_RECONSTRUCTION_COMPONENTS")

    def local_bounds():
        for index, cell in enumerate(cells, 1):
            require(index <= work.limits.objects, "RESOURCE_LIMIT", "Temporal reconstruction cell roster")
            yield _cell(cell, gravity, components, work)

    return merge_temporal_reconstruction_bounds(local_bounds(), components=components, budget=work)


def merge_temporal_reconstruction_bounds(bounds, *, components, budget=None):
    """Sum computed bounds across disjoint cell and clock supports."""
    work = budget if budget is not None else Budget()
    require(type(components) is int and 0 < components <= work.limits.objects,
            "TEMPORAL_RECONSTRUCTION_COMPONENTS")
    scalars = ("space_time_measure", "closing_carrier", "bregman_defect", "depth_l1", "depth_moment", "velocity_moment")
    vectors = ("momentum_l1", "deeper_kinetic_moments", "closing_kinetic_moments", "drag_l1")
    scalar_totals = dict.fromkeys(scalars, ZERO)
    vector_totals = dict.fromkeys(vectors, (ZERO,) * components)
    count, max_span, max_drag = 0, ZERO, ZERO
    for index, bound in enumerate(bounds, 1):
        require(index <= work.limits.objects, "RESOURCE_LIMIT", "Temporal reconstruction support roster")
        require(type(bound) is TemporalReconstructionBound and type(bound.cell_count) is int and bound.cell_count >= 0,
                "TEMPORAL_RECONSTRUCTION_BOUND")
        count += bound.cell_count
        span, drag = (_exact(value, work) for value in (bound.max_span, bound.max_drag_rate))
        require(span >= 0 and drag >= 0, "TEMPORAL_RECONSTRUCTION_BOUND")
        max_span, max_drag = max(max_span, span), max(max_drag, drag)
        for name in scalars:
            value = _exact(getattr(bound, name), work)
            require(value >= 0, "TEMPORAL_RECONSTRUCTION_BOUND")
            scalar_totals[name] = work.fraction(scalar_totals[name] + value)
        for name in vectors:
            shares = _vector(getattr(bound, name), components, work)
            require(all(value >= 0 for value in shares), "TEMPORAL_RECONSTRUCTION_BOUND")
            vector_totals[name] = tuple(
                work.fraction(total + value) for total, value in zip(vector_totals[name], shares, strict=True)
            )
    return TemporalReconstructionBound(
        cell_count=count, max_span=max_span, max_drag_rate=max_drag, **scalar_totals, **vector_totals,
    )
