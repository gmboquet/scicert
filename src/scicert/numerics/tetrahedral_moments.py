"""Exact physical-coordinate polynomial integrals over Cartesian-clipped tetrahedra."""
from fractions import Fraction
from math import factorial, prod

from . import spacetime_mesh as geom
from .fem_refinement_family import _compose_polynomial

ZERO = Fraction(0)
ORIGIN = (0, 0, 0)
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def clipped_tetrahedra(element, bounds, budget):
    """Yield (vertices, volume) for disjoint interiors covering the intersection."""
    faces = element.faces
    for axis, (lo, hi) in enumerate(bounds):
        lower, upper = element.lower[axis], element.upper[axis]
        if max(lower, lo) >= min(upper, hi):
            return
        normal = AXES[axis]
        if lower < lo:
            faces = geom._cut(faces, tuple(-n for n in normal), -lo, budget)
            if not faces:
                return
        if upper > hi:
            faces = geom._cut(faces, normal, hi, budget)
            if not faces:
                return
    if faces is element.faces:
        yield element.vertices, element.volume
        return
    vertices = {p for face in faces for p in face}
    center = tuple(budget.fraction(sum(axis, ZERO) / len(vertices)) for axis in zip(*vertices, strict=True))
    # For a full-dimensional convex intersection the mean of all vertices lies
    # in its interior. Face fans and that common center therefore partition it.
    for face in faces:
        for j in range(1, len(face) - 1):
            tetra = (center, face[0], face[j], face[j + 1])
            volume = budget.fraction(abs(geom._det(*tetra)) / 6)
            if volume:
                yield tetra, volume


def clipped_moments(element, bounds, polynomial, budget):
    """Integrate 1 and a sparse polynomial in physical x, y and t."""
    volume = integral = ZERO
    for vertices, measure in clipped_tetrahedra(element, bounds, budget):
        volume = budget.fraction(volume + measure)
        if not polynomial:
            continue
        if polynomial.keys() == {ORIGIN}:
            integral = budget.fraction(integral + polynomial[ORIGIN] * measure)
            continue
        base, *others = vertices
        coordinates = []
        for axis, intercept in enumerate(base):
            terms = {k: end[axis] - intercept for k, end in zip(AXES, others, strict=True) if end[axis] != intercept}
            if intercept:
                terms[ORIGIN] = intercept
            coordinates.append(terms)
        pullback = _compose_polynomial(polynomial, coordinates, budget)
        reference = ZERO
        for powers, coefficient in pullback.items():
            moment = Fraction(prod(factorial(p) for p in powers), factorial(3 + sum(powers)))
            reference = budget.fraction(reference + coefficient * moment)
        integral = budget.fraction(integral + 6 * measure * reference)
    return volume, integral
