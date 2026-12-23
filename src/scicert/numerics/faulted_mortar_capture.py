"""Bind the original DuMuX facet capture to both exported triangular meshes."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, pairwise
import re
from xml.etree import ElementTree


MARKER = b"W42_MORTAR_FACE_V1"
SIDES = {"domain_2": 1, "fault_0": -1}
HEIGHT = Fraction(17, 20)
SUPPORT = (Fraction(29, 40), Fraction(31, 40))
HEX_FLOAT = re.compile(rb"(-?)0x([0-9a-f])(?:\.([0-9a-f]{1,13}))?p([+-][0-9]{1,4})")
VTK_DECIMAL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]{1,3}))?")


def digest(raw):
    return "sha256:" + sha256(raw).hexdigest()


def native_number(token):
    match = HEX_FLOAT.fullmatch(token)
    if match is None:
        raise ValueError("Expected a finite hexadecimal native number")
    sign, leading, tail, exponent = match.groups()
    tail = tail or b""
    exponent = int(exponent)
    if not -1022 <= exponent <= 1023:
        raise ValueError("Native exponent is outside the binary64 encoding")
    value = int(leading + tail, 16) * Fraction(2) ** (exponent - 4 * len(tail))
    if leading not in (b"0", b"1") or (leading == b"0" and value and exponent != -1022):
        raise ValueError("Unexpected native binary64 significand")
    return -value if sign else value


def rational(value):
    return f"{value.numerator}/{value.denominator}"


def vtk_number(token):
    """Read a bounded finite decimal word from an ASCII VTK field."""
    match = VTK_DECIMAL.fullmatch(token) if len(token) <= 128 else None
    if not match or abs(int(match[1] or "0")) > 324:
        raise ValueError("Expected a bounded finite VTK decimal")
    return Fraction(token)


def vtk_array(piece, selector, components, convert):
    arrays = piece.findall(selector)
    if len(arrays) != 1 or arrays[0].get("format") != "ascii":
        raise ValueError(f"Expected one ASCII mesh array at {selector}")
    array = arrays[0]
    if int(array.get("NumberOfComponents", "1")) != components:
        raise ValueError(f"Wrong component count at {selector}")
    return list(map(convert, (array.text or "").split()))


def read_mesh(raw):
    root = ElementTree.fromstring(raw)
    pieces = root.findall("UnstructuredGrid/Piece")
    if root.tag != "VTKFile" or root.get("type") != "UnstructuredGrid" or len(pieces) != 1:
        raise ValueError("Expected a single VTK unstructured-grid piece")
    piece = pieces[0]
    cell_count, point_count = (int(piece.attrib[name]) for name in ("NumberOfCells", "NumberOfPoints"))
    position = iter(vtk_array(piece, "Points/DataArray", 3, vtk_number))
    coordinates = list(zip(position, position, position, strict=True))
    points = [(x, y) for x, y, _ in coordinates]
    if len(points) != point_count or len(set(points)) != point_count or any(z for _, _, z in coordinates):
        raise ValueError("Mesh points must be distinct planar coordinates")
    indices = iter(vtk_array(piece, "Cells/DataArray[@Name='connectivity']", 1, int))
    cells = list(zip(indices, indices, indices, strict=True))
    offsets = vtk_array(piece, "Cells/DataArray[@Name='offsets']", 1, int)
    types = vtk_array(piece, "Cells/DataArray[@Name='types']", 1, int)
    pressure = vtk_array(piece, "CellData/DataArray[@Name='p']", 1, vtk_number)
    if (cell_count <= 0 or len(cells) != cell_count or len(pressure) != cell_count
            or offsets != list(range(3, 3 * cell_count + 1, 3)) or types != [5] * cell_count):
        raise ValueError("Expected a complete planar triangular mesh and one pressure per cell")
    triangles = {}
    for index, nodes in enumerate(cells):
        if len(set(nodes)) != 3 or not all(0 <= node < point_count for node in nodes):
            raise ValueError("Invalid triangle connectivity")
        triangle = tuple(sorted(points[node] for node in nodes))
        if triangle in triangles or not triangle_determinant(triangle):
            raise ValueError("Duplicate or degenerate triangle")
        triangles[triangle] = (index, pressure[index])
    return points, triangles


def triangle_determinant(vertices):
    (ax, ay), (bx, by), (cx, cy) = vertices
    return (bx - ax) * (cy - ay) - (cx - ax) * (by - ay)


class MeshCorrespondence:
    def __init__(self, raw, tolerance):
        points, self.triangles = read_mesh(raw)
        self.points = sorted(points)
        self.x_coordinates = [x for x, _ in self.points]
        self.tolerance = tolerance
        self.native_to_vtk = {}
        self.vtk_to_native = {}

    def point(self, native):
        if native in self.native_to_vtk:
            return self.native_to_vtk[native]
        x, y = native
        tolerance = self.tolerance
        first = bisect_left(self.x_coordinates, x - tolerance)
        stop = bisect_right(self.x_coordinates, x + tolerance)
        matches = [point for point in self.points[first:stop] if abs(point[1] - y) <= tolerance]
        if len(matches) != 1:
            raise ValueError("Native vertex has missing or ambiguous VTK correspondence")
        match = matches[0]
        if self.vtk_to_native.setdefault(match, native) != native:
            raise ValueError("Two native vertices correspond to the same VTK coordinate")
        self.native_to_vtk[native] = match
        return match


def native_point(x, y):
    return native_number(x), native_number(y)


def native_cell(row, mesh):
    if len(row) != 28 or int(row[3]) != 0:
        raise ValueError("Expected one phase-zero row with three native facets")
    element = int(row[2])
    vertices = [native_point(x, y) for x, y in zip(row[4:10:2], row[5:10:2], strict=True)]
    if element < 0 or not triangle_determinant(vertices):
        raise ValueError("Invalid native element identity or triangle")
    reported = [mesh.point(point) for point in vertices]
    key = tuple(sorted(reported))
    if key not in mesh.triangles:
        raise ValueError("Native triangle does not correspond to a VTK cell")
    vtk_cell, pressure = mesh.triangles[key]
    facets = {}
    for start in range(10, 28, 6):
        face, x0, y0, x1, y1, flux = row[start:start + 6]
        face = int(face)
        edge = tuple(sorted((native_point(x0, y0), native_point(x1, y1))))
        if face not in range(3) or face in facets:
            raise ValueError("Invalid or duplicate native local facet identity")
        facets[face] = (edge, native_number(flux))
    if {edge for edge, _ in facets.values()} != {tuple(sorted(edge)) for edge in combinations(vertices, 2)}:
        raise ValueError("Native facets do not form the complete triangle boundary")
    return element, vtk_cell, pressure, vertices, facets


def interface_facet(edge, triangle, side, mesh):
    (x0, y0), (x1, y1) = sorted(mesh.point(point) for point in edge)
    minimum, maximum = SUPPORT
    if y0 != HEIGHT or y1 != HEIGHT or x1 <= minimum or maximum <= x0:
        return None
    opposite = next(point for point in triangle if point not in edge)
    if side * (mesh.point(opposite)[1] - HEIGHT) <= 0:
        return None
    if not minimum <= x0 < x1 <= maximum:
        raise ValueError("A selected native facet crosses the registered support boundary")
    return x0, x1


def common_partition(domain, fault):
    for faces in (domain, fault):
        faces.sort(key=lambda face: face["interval"])
        intervals = [face["interval"] for face in faces]
        if (not intervals or (intervals[0][0], intervals[-1][1]) != SUPPORT
                or any(left[1] != right[0] for left, right in pairwise(intervals))):
            raise ValueError("Each side must partition the complete registered support exactly once")
    knots = sorted({value for faces in (domain, fault) for face in faces for value in face["interval"]})
    overlaps = []
    left, right = 0, 0
    for lower, upper in pairwise(knots):
        domain_face, fault_face = domain[left], fault[right]
        pair = (domain_face, fault_face)
        flux = [(upper - lower) * face["flux"] / (face["interval"][1] - face["interval"][0]) for face in pair]
        overlaps.append({
            "registered_interval": list(map(rational, (lower, upper))),
            "native_facets": [[face["element"], face["local_facet"]] for face in pair],
            "domain_2_outward_flux": rational(flux[0]),
            "fault_0_outward_flux": rational(flux[1]),
            "signed_mismatch": rational(sum(flux)),
        })
        left += domain_face["interval"][1] == upper
        right += fault_face["interval"][1] == upper
    return overlaps


def project(capture, originals, tolerance):
    if tolerance < 0:
        raise ValueError("Coordinate tolerance must be nonnegative")
    meshes = {name: MeshCorrespondence(originals[name], tolerance) for name in SIDES}
    components = {name: {"native_cells": {}, "interface_faces": []} for name in SIDES}
    seen_cells = {name: set() for name in SIDES}
    labels = {name.encode("ascii"): name for name in SIDES}
    for line_number, line in enumerate(capture.splitlines(), 1):
        if not line.startswith(MARKER):
            continue
        row = line.split(b"\t")
        if row[0] != MARKER or len(row) != 28 or not row[1]:
            raise ValueError(f"Invalid native capture row {line_number}")
        name = labels.get(row[1])
        if name is None:
            continue
        mesh = meshes[name]
        component = components[name]
        try:
            element, vtk_cell, pressure, vertices, facets = native_cell(row, mesh)
            if element in component["native_cells"] or vtk_cell in seen_cells[name]:
                raise ValueError("Duplicate captured native element or paired VTK cell")
            seen_cells[name].add(vtk_cell)
            component["native_cells"][element] = {
                "original_capture_line": line_number,
                "vtk_cell": vtk_cell,
                "vtk_pressure": rational(pressure),
                "native_vertices": [list(map(rational, point)) for point in vertices],
                "native_facets": {
                    face: {"endpoints": [list(map(rational, point)) for point in edge],
                           "signed_integrated_volume_flux": rational(flux)}
                    for face, (edge, flux) in facets.items()
                },
            }
            for face, (edge, flux) in facets.items():
                interval = interface_facet(edge, vertices, SIDES[name], mesh)
                if interval is not None:
                    component["interface_faces"].append(
                        {"element": element, "local_facet": face, "interval": interval, "flux": flux},
                    )
        except ValueError as error:
            raise ValueError(f"Native capture line {line_number}: {error}") from error
    for name, mesh in meshes.items():
        if len(seen_cells[name]) != len(mesh.triangles):
            raise ValueError(f"Native capture does not cover the complete {name} mesh")
    domain = components["domain_2"]["interface_faces"]
    fault = components["fault_0"]["interface_faces"]
    overlaps = common_partition(domain, fault)
    totals = {name: sum((face["flux"] for face in row["interface_faces"]), Fraction())
              for name, row in components.items()}
    for name, component in components.items():
        component["vtk_sha256"] = digest(originals[name])
        component["signed_outward_total"] = rational(totals[name])
        for face in component["interface_faces"]:
            face["interval"] = list(map(rational, face["interval"]))
            face["flux"] = rational(face["flux"])
    return {
        "format": "scicert-w42-faulted-facet-projection/1",
        "capture_sha256": digest(capture),
        "coordinate_tolerance": rational(tolerance),
        "components": components,
        "signed_total_mismatch": rational(sum(totals.values())),
        "registered_interface_overlaps": overlaps,
        "scope": "Native integrated volume records with proportional projection on the registered printed coordinates.",
    }


def _volume_budget(component):
    interface = {(face["element"], face["local_facet"]) for face in component["interface_faces"]}
    incidence = {}
    rt0_cells = {}
    total_divergence = Fraction()
    for element, record in sorted(component["native_cells"].items()):
        first, second, third = sorted(tuple(map(Fraction, point)) for point in record["native_vertices"])
        determinant = triangle_determinant((first, second, third))
        if determinant < 0:
            second, third = third, second
            determinant = -determinant

        face_flux = {}
        for local_facet, facet in record["native_facets"].items():
            edge = tuple(tuple(map(Fraction, point)) for point in facet["endpoints"])
            flux = Fraction(facet["signed_integrated_volume_flux"])
            opposite = next(point for point in (first, second, third) if point not in edge)
            side = triangle_determinant((*edge, opposite)) > 0
            incidence.setdefault(edge, []).append(((element, local_facet), flux, side))
            face_flux[edge] = local_facet, flux

        # The Piola map preserves these integrated outward moments. On the
        # reference triangle the bottom and left moments are -c_y and -c_x,
        # and the diagonal moment is c_x + c_y + drift.
        diagonal_face = face_flux[tuple(sorted((second, third)))]
        left_face = face_flux[first, third]
        bottom_face = face_flux[first, second]
        reference_faces = (diagonal_face, left_face, bottom_face)
        drift = sum(flux for _, flux in reference_faces)
        total_divergence += drift
        rt0_cells[element] = {
            "vertices": [list(map(rational, point)) for point in (first, second, third)],
            "reference_facets": [
                {"native_local_facet": face, "signed_integrated_volume_flux": rational(flux)}
                for face, flux in reference_faces
            ],
            "reference_constant": [rational(-left_face[1]), rational(-bottom_face[1])],
            "reference_drift": rational(drift),
            "physical_divergence": rational(2 * drift / determinant),
            "integrated_divergence": rational(drift),
        }

    interior, exterior = [], []
    total_interior = total_exterior = maximum_interior = Fraction()
    for uses in incidence.values():
        if len(uses) == 1:
            facet, flux, _ = uses[0]
            if facet not in interface:
                exterior.append({"native_facet": list(facet), "signed_outward_flux": rational(flux)})
                total_exterior += flux
            continue
        if len(uses) != 2 or uses[0][2] == uses[1][2] or any(facet in interface for facet, _, _ in uses):
            raise ValueError("Native facet incidence must pair two opposite cells or bound the component")
        (first_facet, first_flux, _), (second_facet, second_flux, _) = uses
        mismatch = first_flux + second_flux
        total_interior += mismatch
        maximum_interior = max(maximum_interior, abs(mismatch))
        interior.append({
            "native_facets": [list(first_facet), list(second_facet)],
            "signed_outward_fluxes": [rational(first_flux), rational(second_flux)],
            "signed_mismatch": rational(mismatch),
        })
    return {
        "rt0_cells": rt0_cells,
        "interior_facets": interior,
        "exterior_facets_excluding_interface": exterior,
        "signed_interface_flux": component["signed_outward_total"],
        "signed_exterior_flux_excluding_interface": rational(total_exterior),
        "signed_interior_mismatch": rational(total_interior),
        "maximum_absolute_interior_mismatch": rational(maximum_interior),
        "integrated_cell_divergence": rational(total_divergence),
    }


def project_volume_budget(capture, originals, tolerance):
    """Derive exact RT0 fields and numerical volume budgets from the original facet records."""
    projection = project(capture, originals, tolerance)
    return {
        "format": "scicert-w42-faulted-rt0-volume-budget/1",
        "projection": projection,
        "volume_budgets": {name: _volume_budget(component) for name, component in projection["components"].items()},
    }


def _lean_q(value):
    numerator, denominator = value.split("/")
    return f"({numerator} : ℚ) / {denominator}"


def _lean_cell(name, element, line, raw, cell):
    label = f"{name}_{element}"
    vertices = ["⟨" + ", ".join(map(_lean_q, point)) + "⟩" for point in cell["vertices"]]
    facets = cell["reference_facets"]
    indices = ", ".join(str(face["native_local_facet"]) for face in facets)
    moments = ", ".join(_lean_q(face["signed_integrated_volume_flux"]) for face in facets)
    byte_list = ",".join(map(str, raw))
    return f"""def {label}_line : Nat := {line}

def {label}_raw : List UInt8 := [{byte_list}]

def {label} : FacetMomentCell :=
  ⟨"{name}", {element}, {", ".join(vertices)}, {indices}, {moments}⟩

theorem {label}_decoded : decode {label}_raw = some {label} := by decide +kernel

theorem {label}_positive_orientation : 0 < {label}.orientedDeterminant := by decide +kernel

theorem {label}_nondegenerate : (rationalEdges {label}.vertices).det ≠ 0 := by
  rw [FacetMomentCell.determinant_vertices]
  exact ne_of_gt {label}_positive_orientation

theorem {label}_integrals : OriginalFacetIntegrals {label}_raw {label} {label}_nondegenerate :=
  checked_native_facet_integrals {label}_decoded {label}_nondegenerate

#print axioms {label}_integrals
"""


def render_geolean_source(capture, originals, tolerance):
    """Export the exact captured rows of every cell incident on the selected interface."""
    audit = project_volume_budget(capture, originals, tolerance)
    return render_checked_facets(capture, audit)


def render_checked_facets(capture, audit):
    """Render a proof from a projection of these exact original bytes."""
    projection = audit["projection"]
    if digest(capture) != projection["capture_sha256"]:
        raise ValueError("Native capture differs from the projected facet rows")
    lines = capture.splitlines()
    source = [
        "import GeoLean.FEM.NativeRT0FacetSource",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
        "namespace W42NativeFacetProof",
        "open GeoLean.FEM.NativeRT0FacetSource GeoLean.FEM.SimplexIntegration",
        f'def captureSHA256 : String := "{projection["capture_sha256"]}"',
    ]
    for name, record in projection["components"].items():
        source.append(f'def {name}_meshSHA256 : String := "{record["vtk_sha256"]}"')
        source.append("")
        cells = audit["volume_budgets"][name]["rt0_cells"]
        for element in sorted({face["element"] for face in record["interface_faces"]}):
            line = record["native_cells"][element]["original_capture_line"]
            source.append(_lean_cell(name, element, line, lines[line - 1], cells[element]))
    source.append("end W42NativeFacetProof\n")
    return "\n".join(source)
