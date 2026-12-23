"""Produce a source FEM witness from a prescribed single-simplex problem."""

from ..core.budget import Budget
from ..core.codec import canonical, decode
from ..core.errors import require
from .fem_source import FORMAT, MAX_BYTES, validate_claim, verify_certificate
from .rational import format_q, rational
from .rt0_moments import _bounded_determinant


def _conormals(edges, determinant, budget):
    """Compute |det A| A^-T times each outward reference conormal."""
    dimension = len(edges)
    sign = 1 if determinant > 0 else -1
    cofactors = []
    for row in range(dimension):
        minors = [
            [values[:column] + values[column + 1:]
             for index, values in enumerate(edges) if index != row]
            for column in range(dimension)
        ]
        cofactors.append([
            budget.fraction(sign * (-1) ** (row + column) * _bounded_determinant(minor, budget))
            for column, minor in enumerate(minors)
        ])
    return [
        [format_q(budget.fraction(sum(row))) for row in cofactors],
        *[
            [format_q(-row[axis]) for row in cofactors]
            for axis in range(dimension)
        ],
    ]


def produce_simplex_certificate(request_raw, *, budget=None):
    """Construct and check a finite RT0 witness for the independently chosen claim.

    The supported trial is the zero nodal field, since all vertices of a single
    simplex lie on the homogeneous Dirichlet boundary. A constant source f
    gives the reference flux -(abs(det A)*f/d) * xi in dimension d.
    """
    budget = budget or Budget()
    limits = budget.limits
    require(type(request_raw) is bytes, "FEM_SIMPLEX_ORIGINAL_REQUEST")
    require(len(request_raw) <= min(limits.bytes, MAX_BYTES), "BYTE_LIMIT")
    request = validate_claim(decode(request_raw, limits), budget)
    model = request["model"]
    dimension = model["dimension"]
    face_count = dimension + 1
    points = model["points"]
    cells = model["cells"]
    require(len(points) == face_count and all(len(row) == dimension for row in points)
            and len(cells) == len(model["loads"]) == 1
            and sorted(cells[0]) == list(range(face_count)), "FEM_SIMPLEX_GEOMETRY")
    require(request["candidate"]["nodal_values"] == ["0/1"] * face_count, "FEM_SIMPLEX_DIRICHLET")

    bits = min(limits.input_integer_bits, 4096)
    vertices = [[budget.fraction(rational(value, bits)) for value in points[node]] for node in cells[0]]
    edges = [
        [budget.fraction(vertex[axis] - vertices[0][axis]) for vertex in vertices[1:]]
        for axis in range(dimension)
    ]
    determinant = _bounded_determinant(edges, budget)
    require(determinant != 0, "FEM_SOURCE_DEGENERATE")
    load = budget.fraction(rational(model["loads"][0], bits))
    drift = budget.fraction(budget.fraction(-abs(determinant) * load) / dimension)
    zeros = ["0/1"] * dimension
    # The self entries of the separation tables have no cross-cell assertion.
    placeholder_plane = {"normal": zeros, "level": "0/1"}
    first_coordinates = [vertex[0] for vertex in vertices]
    packet = canonical({
        "format": FORMAT,
        "model": model,
        "candidate": request["candidate"],
        "witness": {
            "geometry": {
                "separations": [[placeholder_plane]],
                "mates": list(range(face_count)),
                "permutations": [list(range(dimension)) for _ in range(face_count)],
                "boundary_separations": [[placeholder_plane] for _ in range(face_count)],
                "slab": {"lower": format_q(min(first_coordinates)), "upper": format_q(max(first_coordinates))},
            },
            "gradients": [zeros],
            "conormals": _conormals(edges, determinant, budget),
            "flux_constants": [zeros],
            "flux_drifts": [format_q(drift)],
            "energy_radius": request["energy_radius"],
        },
    }, limits)
    return verify_certificate(packet, requested_claim=request_raw, budget=budget)
