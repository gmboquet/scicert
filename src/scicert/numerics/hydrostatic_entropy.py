"""Exact oriented entropy accounting for quadratic-pressure carrier fluxes."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

ZERO = Fraction(0)
Exact = int | Fraction
Vector = tuple[Fraction, ...]
Trace = tuple[Exact, tuple[Exact, ...], Exact]


@dataclass(frozen=True)
class OrientedEntropy:
    entropy_flux: Fraction
    dissipation: Fraction


@dataclass(frozen=True)
class HydrostaticEntropy:
    water: Fraction
    common_momentum: Vector
    left_momentum: Vector
    right_momentum: Vector
    clipped_depths: tuple[Fraction, Fraction]
    raw_donor_rates: tuple[Fraction, Fraction]
    applied_donor_rates: tuple[Fraction, Fraction]
    entropy_flux: Fraction
    dissipation: Fraction
    raw_dissipation: Fraction
    clipped_dissipation: Fraction
    clipped_dissipation_lower: Fraction
    head_dissipation: Fraction
    donor_correction_dissipation: Fraction
    clipped_depth_jump_coefficient: Fraction
    clipped_velocity_jump_coefficient: Fraction
    clipped_combined_dissipation_lower: Fraction


def _exact(value, work):
    require(type(value) in (int, Fraction), "ENTROPY_EXACT_OPERAND")
    return work.fraction(Fraction(value))


def _vector(value, size, work):
    require(type(value) in (tuple, list) and len(value) == size, "ENTROPY_VECTOR_SHAPE")
    return tuple(_exact(component, work) for component in value)


def _dot(left, right, work):
    result = ZERO
    for a, b in zip(left, right, strict=True):
        result = work.fraction(result + work.fraction(a * b))
    return result


def oriented_entropy_exchange(
    left_variables, right_variables, left_potential, right_potential, left_flux, right_flux, *, budget=None,
) -> OrientedEntropy:
    """Combine admitted entropy variables, potentials and sided fluxes.

    All fluxes and potentials point from left to right and already carry
    the same physical face measure. Each sided contraction is its entropy
    variable dotted with its flux, less its entropy potential. The signed
    entropy flux is their mean. Dissipation is the left contraction less
    the right contraction, so a positive result removes entropy.
    """
    work = budget if budget is not None else Budget()
    require(type(left_variables) in (tuple, list) and len(left_variables) > 0, "ENTROPY_VECTOR_SHAPE")
    size = len(left_variables)
    require(4 * size <= work.limits.objects, "RESOURCE_LIMIT", "Entropy exchange vector roster exceeds object limit")
    variables_l, variables_r, flux_l, flux_r = (
        _vector(value, size, work) for value in (left_variables, right_variables, left_flux, right_flux)
    )
    left = work.fraction(_dot(variables_l, flux_l, work) - _exact(left_potential, work))
    right = work.fraction(_dot(variables_r, flux_r, work) - _exact(right_potential, work))
    return OrientedEntropy(work.fraction((left + right) / 2), work.fraction(left - right))


def _trace(raw, size, work):
    require(type(raw) in (tuple, list) and len(raw) == 3, "HYDROSTATIC_ENTROPY_TRACE")
    depth, velocity, bed = raw
    depth = _exact(depth, work)
    require(depth >= 0, "HYDROSTATIC_ENTROPY_DEPTH")
    return depth, _vector(velocity, size, work), _exact(bed, work)


def _wet_wave(depth, normal_speed, speed, stiffness, work):
    if depth > 0:
        slack = work.fraction(speed - abs(normal_speed))
        require(slack >= 0 and work.fraction(slack ** 2) >= work.fraction(stiffness * depth),
                "HYDROSTATIC_ENTROPY_WAVE")


def _variables(depth, velocity, bed, datum, stiffness, work):
    carrier = work.fraction(stiffness * (depth + bed - datum) - _dot(velocity, velocity, work) / 2)
    return carrier, *velocity


def hydrostatic_llf_entropy(
    left: Trace, right: Trace, *, crest: Exact, normal: tuple[Exact, ...], width: Exact, speed: Exact,
    stiffness: Exact, datum: Exact = 0, donor_rates=None, budget: Budget | None = None,
) -> HydrostaticEntropy:
    """Audit an oriented hydrostatic local Lax–Friedrichs face exactly.

    Use carrier depth, primitive load per carrier, and fixed reference
    level on each side. The quadratic pressure is stiffness times depth
    squared over two. A primitive at vacuum selects the corresponding
    finite supporting gradient of the extended kinetic energy. The normal
    is a unit vector pointing from the left into the right.

    The wet-side wave guards certify the uncorrected dissipation and a
    lower bound from squared jumps in clipped depth and primitive velocity.
    An optional pair of applied gross donor rates replaces the two raw rates.
    It is integrated over the full width, ordered left donor then right
    donor, and carries each donor's same primitive vector. The resulting
    signed dissipation change is returned separately. The caller binds
    every computed transfer to its own native face evidence.
    """
    work = budget if budget is not None else Budget()
    require(type(normal) in (tuple, list) and len(normal) > 0, "HYDROSTATIC_ENTROPY_NORMAL")
    size = len(normal)
    require(4 * (size + 1) <= work.limits.objects, "RESOURCE_LIMIT", "Hydrostatic entropy vector roster exceeds object limit")
    direction = _vector(normal, size, work)
    crest, width, speed, stiffness, datum = (_exact(value, work) for value in (crest, width, speed, stiffness, datum))
    h_l, v_l, z_l = _trace(left, size, work)
    h_r, v_r, z_r = _trace(right, size, work)
    require(width > 0 and speed >= 0 and stiffness > 0 and crest >= max(z_l, z_r)
            and _dot(direction, direction, work) == 1, "HYDROSTATIC_ENTROPY_GEOMETRY")

    relative_l, relative_r = (work.fraction(h + z - crest) for h, z in ((h_l, z_l), (h_r, z_r)))
    star_l, star_r = max(ZERO, relative_l), max(ZERO, relative_r)
    u_l, u_r = _dot(v_l, direction, work), _dot(v_r, direction, work)
    _wet_wave(star_l, u_l, speed, stiffness, work)
    _wet_wave(star_r, u_r, speed, stiffness, work)
    raw_l = work.fraction(width * star_l * (speed + u_l) / 2)
    raw_r = work.fraction(width * star_r * (speed - u_r) / 2)
    a_l, a_r = (raw_l, raw_r) if donor_rates is None else _vector(donor_rates, 2, work)
    require(a_l >= 0 and a_r >= 0 and (star_l > 0 or a_l == 0) and (star_r > 0 or a_r == 0),
            "HYDROSTATIC_ENTROPY_DONORS")

    p_l, p_r, p_star_l, p_star_r = (
        work.fraction(stiffness * width * h ** 2 / 2) for h in (h_l, h_r, star_l, star_r)
    )
    average = work.fraction((p_star_l + p_star_r) / 2)
    water = work.fraction(a_l - a_r)
    common = tuple(work.fraction(a_l * v - a_r * w + average * n)
                   for v, w, n in zip(v_l, v_r, direction, strict=True))
    correction_l, correction_r = work.fraction(p_l - p_star_l), work.fraction(p_r - p_star_r)
    momentum_l = tuple(work.fraction(c + correction_l * n) for c, n in zip(common, direction, strict=True))
    momentum_r = tuple(work.fraction(c + correction_r * n) for c, n in zip(common, direction, strict=True))
    variables_l = _variables(h_l, v_l, z_l, datum, stiffness, work)
    variables_r = _variables(h_r, v_r, z_r, datum, stiffness, work)
    exchange = oriented_entropy_exchange(
        variables_l, variables_r, work.fraction(p_l * u_l), work.fraction(p_r * u_r),
        (water, *momentum_l), (water, *momentum_r), budget=work,
    )

    velocity_jump = tuple(work.fraction(w - v) for v, w in zip(v_l, v_r, strict=True))
    jump_squared = _dot(velocity_jump, velocity_jump, work)
    depth_jump_squared = work.fraction((star_r - star_l) ** 2)
    pressure_coefficient = work.fraction(width * stiffness / 4)
    pressure_jump = work.fraction(pressure_coefficient * depth_jump_squared)
    gross_donor = work.fraction(raw_l + raw_r)
    velocity_jump_coefficient = work.fraction(gross_donor / 4)
    clipped_lower = work.fraction(velocity_jump_coefficient * jump_squared)
    clipped_dissipation = work.fraction(pressure_jump * (2 * speed - u_r + u_l) + 2 * clipped_lower)

    # The wet wave bound on each side gives pressure_jump <= gross_donor * speed / 2.
    # For positive speed, the part left after subtracting both squared-jump terms
    # dominates pressure_jump * (u_r - u_l - speed)**2 / (2 * speed).
    depth_jump_coefficient = work.fraction(3 * speed * pressure_coefficient / 2)
    combined_lower = work.fraction(clipped_lower + work.fraction(depth_jump_coefficient * depth_jump_squared))
    require(work.fraction(2 * pressure_jump) <= work.fraction(gross_donor * speed), "HYDROSTATIC_ENTROPY_WAVE_MOMENT")
    head_dissipation = work.fraction(
        stiffness * (max(ZERO, -relative_r) - max(ZERO, -relative_l)) * (raw_l - raw_r)
    )
    require(clipped_dissipation >= combined_lower and head_dissipation >= 0, "HYDROSTATIC_ENTROPY_RAW_DECOMPOSITION")
    raw_dissipation = work.fraction(clipped_dissipation + head_dissipation)

    delta_l, delta_r = work.fraction(a_l - raw_l), work.fraction(a_r - raw_r)
    correction_flux = (
        work.fraction(delta_l - delta_r),
        *(work.fraction(delta_l * v - delta_r * w) for v, w in zip(v_l, v_r, strict=True)),
    )
    contrast = tuple(work.fraction(v - w) for v, w in zip(variables_l, variables_r, strict=True))
    donor_change = _dot(contrast, correction_flux, work)
    require(exchange.dissipation == work.fraction(raw_dissipation + donor_change), "HYDROSTATIC_ENTROPY_CORRECTION_IDENTITY")
    return HydrostaticEntropy(
        water=water, common_momentum=common, left_momentum=momentum_l, right_momentum=momentum_r,
        clipped_depths=(star_l, star_r), raw_donor_rates=(raw_l, raw_r), applied_donor_rates=(a_l, a_r),
        entropy_flux=exchange.entropy_flux, dissipation=exchange.dissipation, raw_dissipation=raw_dissipation,
        clipped_dissipation=clipped_dissipation, clipped_dissipation_lower=clipped_lower,
        head_dissipation=head_dissipation, donor_correction_dissipation=donor_change,
        clipped_depth_jump_coefficient=depth_jump_coefficient,
        clipped_velocity_jump_coefficient=velocity_jump_coefficient,
        clipped_combined_dissipation_lower=combined_lower,
    )
