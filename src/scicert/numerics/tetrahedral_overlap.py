"""Volume and first physical-coordinate moments for common tetrahedral overlays."""
from fractions import Fraction

from scicert.core.errors import require
from . import spacetime_mesh as geom


ZERO = Fraction(0)
EMPTY = (ZERO, (ZERO, ZERO, ZERO))


def _tetrahedron(vertices, volume, budget):
    # The mean of each affine coordinate is its value at the vertex centroid.
    center = (budget.fraction(sum(axis, ZERO) / 4) for axis in zip(*vertices, strict=True))
    return volume, tuple(budget.fraction(volume * value) for value in center)


def _add(first, second, budget):
    volume = budget.fraction(first[0] + second[0])
    moment = tuple(budget.fraction(x + y) for x, y in zip(first[1], second[1], strict=True))
    return volume, moment


def _intersection(donor, receiver, budget):
    if donor.vertices == receiver.vertices:
        return _tetrahedron(donor.vertices, donor.volume, budget)
    faces = donor.faces
    for normal, offset in receiver.planes:
        faces = geom._cut(faces, normal, offset, budget)
        if not faces:
            return EMPTY
    if faces is donor.faces:
        return _tetrahedron(donor.vertices, donor.volume, budget)

    # A convex solid is the union of pyramids over its boundary faces
    # with apex at an interior point. Absolute determinants handle both
    # windings and zero-volume triangles along collinear polygon edges.
    vertices = {p for face in faces for p in face}
    center = tuple(budget.fraction(sum(axis, ZERO) / len(vertices)) for axis in zip(*vertices, strict=True))
    integral = EMPTY
    for face in faces:
        for j in range(1, len(face) - 1):
            tetra = (center, face[0], face[j], face[j + 1])
            volume = budget.fraction(abs(geom._det(*tetra)) / 6)
            if volume:
                integral = _add(integral, _tetrahedron(tetra, volume, budget), budget)
    return integral


def overlay_moments(donors, receivers, budget):
    """Return exact (volume, (∫x, ∫y, ∫z)) for each intersecting cell pair.

    Inputs are collections of positive-volume Element objects describing two
    internally disjoint partitions in the same frame. Their unions must agree
    up to zero volume. Multiple elements may carry the same logical cell ID.
    """
    donors, receivers = tuple(donors), tuple(receivers)
    require(donors and receivers, "SPACETIME_DOMAIN_COVERAGE")
    covered_donors = {id(element): EMPTY for element in donors}
    covered_receivers = {id(element): EMPTY for element in receivers}
    result = {}
    for donor, receiver in geom.candidates(donors, receivers, budget):
        integral = _intersection(donor, receiver, budget)
        if integral[0]:
            pair = donor.cell, receiver.cell
            result[pair] = _add(result.get(pair, EMPTY), integral, budget)
            covered_donors[id(donor)] = _add(covered_donors[id(donor)], integral, budget)
            covered_receivers[id(receiver)] = _add(covered_receivers[id(receiver)], integral, budget)
    for partition, covered in ((donors, covered_donors), (receivers, covered_receivers)):
        for element in partition:
            require(covered[id(element)] == _tetrahedron(element.vertices, element.volume, budget),
                    "SPACETIME_DOMAIN_COVERAGE")
    return result
