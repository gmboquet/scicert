"""Exact diffusion-moment envelopes for finite-volume local Lax–Friedrichs stencils."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = Fraction | int
ZERO = Fraction(0)


def _exact(value, work):
    require(type(value) in (int, Fraction), "STENCIL_ENTROPY_EXACT")
    return work.fraction(Fraction(value))


def _vector(values, size, work):
    require(type(values) in (tuple, list) and len(values) == size, "STENCIL_ENTROPY_COMPONENTS")
    return tuple(_exact(value, work) for value in values)


@dataclass(frozen=True)
class StencilFace:
    """One face on one held clock slab and the velocity of its deeper clipped trace."""

    span: Exact
    width: Exact
    distance: Exact
    wave_speed: Exact
    carrier_velocity: tuple[Exact, ...]


@dataclass(frozen=True)
class StencilMomentBounds:
    mass: Fraction
    momentum_depth: tuple[Fraction, ...]
    momentum_velocity: Fraction

    def diffusion_radicands(self, dissipation, *, budget=None):
        """Multiply moment bounds by a nonnegative dissipation allowance for the same roster."""
        work = budget if budget is not None else Budget()
        scale = _exact(dissipation, work)
        require(scale >= 0, "STENCIL_ENTROPY_DISSIPATION")
        return StencilMomentBounds(
            work.fraction(scale * self.mass),
            tuple(work.fraction(scale * value) for value in self.momentum_depth),
            work.fraction(scale * self.momentum_velocity),
        )


@dataclass(frozen=True)
class StencilEntropyEnvelope:
    face_count: int
    space_time_measure: Fraction
    max_distance: Fraction
    weighted_distance: Fraction
    weighted_distance_squared: Fraction
    geometry_density: Fraction
    max_wave_speed: Fraction
    max_component_speeds: tuple[Fraction, ...]
    moments: StencilMomentBounds


def stencil_entropy_envelope(faces, stiffness, *, space_time_measure, components, budget=None):
    """Bound moments on a complete finite roster that the caller has independently established.

    With wave cap alpha, width w, distance d and elapsed time dt, the
    depth-jump entropy weight 3*w*g*alpha/8 yields a mass moment at most
    2*dt*w*alpha*d^2/(3*g). Multiply that quantity by the square of each
    deeper trace velocity component to bound its corresponding depth
    contribution to momentum diffusion.

    For the velocity jump, a wet wave guard gives
    alpha*(alpha +/- u_n) >= g*h on either side. With m the smaller
    clipped depth, the sum of the gross LLF donors is at least w*g*m^2/alpha
    when both sides are wet. The moment from dividing the squared
    coefficient (w*alpha*d*m/2)^2 by one fourth of the summed donors is
    thus bounded by dt*w*d^2*alpha^3/g. When m is zero this term vanishes.

    These inequalities use the raw stencil and its wet wave guards.
    The caller supplies exact geometry, clock coverage and the measured
    space-time domain measure. All extrema are finite roster observations.
    """
    work = budget if budget is not None else Budget()
    gravity = _exact(stiffness, work)
    measure = _exact(space_time_measure, work)
    require(gravity > 0 and measure > 0, "STENCIL_ENTROPY_SCALE")
    require(type(components) is int and 0 < components <= work.limits.objects, "STENCIL_ENTROPY_COMPONENTS")
    mass = velocity = width_distance = width_distance_sq = max_distance = max_wave = ZERO
    depth = [ZERO] * components
    speeds = [ZERO] * components
    face_count = 0
    for face_count, face in enumerate(faces, 1):
        require(face_count <= work.limits.objects, "RESOURCE_LIMIT", "Entropy stencil face roster")
        require(type(face) is StencilFace, "STENCIL_ENTROPY_FACE")
        span, width, distance, wave = (
            _exact(value, work) for value in (face.span, face.width, face.distance, face.wave_speed)
        )
        require(span > 0 and width > 0 and distance >= 0 and wave >= 0, "STENCIL_ENTROPY_FACE")
        carrier = _vector(face.carrier_velocity, components, work)
        first = work.fraction(span * width * distance)
        second = work.fraction(first * distance)
        width_distance = work.fraction(width_distance + first)
        width_distance_sq = work.fraction(width_distance_sq + second)
        max_distance = max(max_distance, distance)
        max_wave = max(max_wave, wave)
        local_mass = work.fraction(2 * second * wave / (3 * gravity))
        mass = work.fraction(mass + local_mass)
        velocity = work.fraction(velocity + second * wave ** 3 / gravity)
        for index, component in enumerate(carrier):
            speeds[index] = max(speeds[index], abs(component))
            depth[index] = work.fraction(depth[index] + local_mass * component ** 2)
    return StencilEntropyEnvelope(
        face_count, measure, max_distance, width_distance, width_distance_sq,
        work.fraction(width_distance / measure), max_wave, tuple(speeds),
        StencilMomentBounds(mass, tuple(depth), velocity),
    )


def merge_stencil_entropy_envelopes(envelopes, *, space_time_measure, components, budget=None):
    """Aggregate finite bounds for one stencil group on disjoint time slabs.

    The caller supplies the authenticated aggregate measure and ensures
    that the input volumes cover disjoint time supports of the same
    spatial domain. The measure may cover slabs with no input stencil
    faces. The density uses this aggregate measure and each observed
    supremum is taken over the supplied support envelopes.
    """
    work = budget if budget is not None else Budget()
    measure = _exact(space_time_measure, work)
    require(measure >= 0, "STENCIL_ENTROPY_MERGE_MEASURE")
    require(type(components) is int and 0 < components <= work.limits.objects, "STENCIL_ENTROPY_COMPONENTS")
    face_count = 0
    subtotal = mass = velocity = width_distance = width_distance_sq = max_distance = max_wave = ZERO
    depth = [ZERO] * components
    speeds = [ZERO] * components
    for index, envelope in enumerate(envelopes, 1):
        require(index <= work.limits.objects, "RESOURCE_LIMIT", "Entropy stencil envelope roster")
        require(type(envelope) is StencilEntropyEnvelope and type(envelope.moments) is StencilMomentBounds
                and type(envelope.face_count) is int and envelope.face_count >= 0, "STENCIL_ENTROPY_MERGE_ENVELOPE")
        part = _exact(envelope.space_time_measure, work)
        subtotal = work.fraction(subtotal + part)
        require(part > 0 and subtotal <= measure, "STENCIL_ENTROPY_MERGE_MEASURE")
        distance, first, second, density, wave, part_mass, part_velocity = (
            _exact(value, work) for value in (
                envelope.max_distance, envelope.weighted_distance, envelope.weighted_distance_squared,
                envelope.geometry_density, envelope.max_wave_speed, envelope.moments.mass,
                envelope.moments.momentum_velocity,
            )
        )
        part_speeds = _vector(envelope.max_component_speeds, components, work)
        part_depth = _vector(envelope.moments.momentum_depth, components, work)
        observed = (distance, first, second, density, wave, part_mass, part_velocity, *part_speeds, *part_depth)
        require(min(observed) >= 0 and (envelope.face_count > 0 or max(observed) == 0)
                and work.fraction(density * part) == first and second <= work.fraction(distance * first),
                "STENCIL_ENTROPY_MERGE_ENVELOPE")
        face_count = work.fraction(Fraction(face_count + envelope.face_count)).numerator
        max_distance = max(max_distance, distance)
        max_wave = max(max_wave, wave)
        width_distance = work.fraction(width_distance + first)
        width_distance_sq = work.fraction(width_distance_sq + second)
        mass = work.fraction(mass + part_mass)
        velocity = work.fraction(velocity + part_velocity)
        for component in range(components):
            depth[component] = work.fraction(depth[component] + part_depth[component])
            speeds[component] = max(speeds[component], part_speeds[component])
    return StencilEntropyEnvelope(
        face_count, measure, max_distance, width_distance, width_distance_sq,
        work.fraction(width_distance / measure) if measure else ZERO, max_wave, tuple(speeds),
        StencilMomentBounds(mass, tuple(depth), velocity),
    )


def stencil_family_envelope(distance_cap, geometry_density_cap, space_time_measure_cap,
                            wave_speed_cap, component_speed_caps, stiffness_lower, *, budget=None):
    """Bound any level covered by the caller's uniform geometry and velocity warrants.

    At a level with distances bounded by delta, width-weighted distances
    divided by domain measure bounded by kappa, and domain measure at
    most M, the width-weighted squared distances integrate to at most
    delta*kappa*M. Under a uniform dissipation cap the resulting weak
    diffusion bounds vanish with the square root of delta. This
    calculation assigns no authority to a proposed family warrant.
    """
    work = budget if budget is not None else Budget()
    distance, density, measure, wave, gravity = (
        _exact(value, work) for value in (distance_cap, geometry_density_cap, space_time_measure_cap,
                                          wave_speed_cap, stiffness_lower)
    )
    require(gravity > 0 and min(distance, density, measure, wave) >= 0, "STENCIL_ENTROPY_FAMILY_CAP")
    require(type(component_speed_caps) in (tuple, list)
            and 0 < len(component_speed_caps) <= work.limits.objects, "STENCIL_ENTROPY_COMPONENTS")
    speeds = _vector(component_speed_caps, len(component_speed_caps), work)
    require(all(speed >= 0 for speed in speeds), "STENCIL_ENTROPY_FAMILY_CAP")
    geometry = work.fraction(distance * density * measure)
    mass = work.fraction(2 * geometry * wave / (3 * gravity))
    return StencilMomentBounds(
        mass,
        tuple(work.fraction(mass * speed ** 2) for speed in speeds),
        work.fraction(geometry * wave ** 3 / gravity),
    )
