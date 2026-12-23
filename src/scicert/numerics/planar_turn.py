"""Exact planar frame actions and decomposition of signed axial resultants."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = int | Fraction
Axis = tuple[Exact, Exact] | list[Exact]
Vector = tuple[Fraction, Fraction]


def _exact(value: Exact, work: Budget) -> Fraction:
    require(type(value) in (int, Fraction), "PLANAR_TURN_RATIONAL",
            "Expected exact integer or fraction components and amplitudes")
    result = Fraction(value)
    require(max(result.numerator.bit_length(), result.denominator.bit_length())
            <= work.limits.input_integer_bits,
            "INTEGER_LIMIT", "A planar turn input exceeds the integer input limit")
    return work.fraction(result)


def _unit_axis(axis: Axis, work: Budget) -> Vector:
    require(type(axis) in (list, tuple) and len(axis) == 2, "PLANAR_TURN_AXIS",
            "Expected two Cartesian axis components")
    east, north = (_exact(value, work) for value in axis)
    norm_squared = work.fraction(work.fraction(east * east) + work.fraction(north * north))
    require(norm_squared == 1, "PLANAR_TURN_UNIT_AXIS", "Expected an exact unit axis")
    return east, north


@dataclass(frozen=True)
class FaceFrameProjection:
    dot: Fraction
    determinant: Fraction
    components: Vector


def project_face_vector(
    cell_tangent: Axis,
    face_tangent: Axis,
    face_axial: Exact,
    face_transverse: Exact,
    *,
    budget: Budget | None = None,
) -> FaceFrameProjection:
    """Express one signed face vector in a cell's planar frame.

    The global tangents are exact unit directions. Each positive
    transverse axis points to the left of its tangent. The returned
    coefficients are the tangents' dot product and their determinant,
    in cell-then-face order. Components preserve the input support,
    sign convention, and units.
    """
    work = budget if budget is not None else Budget()
    cx, cy = _unit_axis(cell_tangent, work)
    fx, fy = _unit_axis(face_tangent, work)
    axial = _exact(face_axial, work)
    transverse = _exact(face_transverse, work)
    dot = work.fraction(work.fraction(cx * fx) + work.fraction(cy * fy))
    determinant = work.fraction(work.fraction(cx * fy) - work.fraction(cy * fx))
    components = (
        work.fraction(work.fraction(dot * axial) - work.fraction(determinant * transverse)),
        work.fraction(work.fraction(determinant * axial) + work.fraction(dot * transverse)),
    )
    return FaceFrameProjection(dot, determinant, components)


def split_axial_resultant(
    incoming_axis: Axis,
    outgoing_axis: Axis,
    incoming_axial: Exact,
    outgoing_axial: Exact,
    *,
    budget: Budget | None = None,
) -> tuple[Vector, Vector, Vector]:
    """Return direction change, amplitude change, and their total, in that order.

    The axes use one global Cartesian frame. The signed amplitudes have
    compatible units and support. The direction term is the mean amplitude
    times the incoming-minus-outgoing axis. The amplitude term is the
    incoming-minus-outgoing amplitude times the mean axis. Their sum is
    the incoming axial vector minus the outgoing axial vector.
    """
    work = budget if budget is not None else Budget()
    incoming = _unit_axis(incoming_axis, work)
    outgoing = _unit_axis(outgoing_axis, work)
    before = _exact(incoming_axial, work)
    after = _exact(outgoing_axial, work)
    mean = work.fraction(work.fraction(before + after) / 2)
    difference = work.fraction(before - after)

    def component(incoming_coordinate: Fraction, outgoing_coordinate: Fraction):
        axis_change = work.fraction(incoming_coordinate - outgoing_coordinate)
        mean_axis = work.fraction(work.fraction(incoming_coordinate + outgoing_coordinate) / 2)
        turn = work.fraction(mean * axis_change)
        changed_amplitude = work.fraction(difference * mean_axis)
        return turn, changed_amplitude, work.fraction(turn + changed_amplitude)

    east_direction, east_amplitude, east_total = component(incoming[0], outgoing[0])
    north_direction, north_amplitude, north_total = component(incoming[1], outgoing[1])
    return (east_direction, north_direction), (east_amplitude, north_amplitude), (east_total, north_total)
