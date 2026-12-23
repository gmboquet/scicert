"""Original finite FEM model/candidate data and bounded exact witness replay.

Python checks propose/replay finite data. The separate owned Lean byte decoder
and Source.Witness.sound establish the actual normalized PDE error statement.
"""
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from .rational import rational, format_q
from .rt0_moments import _bounded_determinant, rt0_cell_moments

FORMAT = 'scicert-fem-energy-certificate/0.1'
CLAIM_FORMAT = 'scicert-fem-energy-claim/0.1'
PROFILE = 'fem-energy/v1'
MAX_BYTES = 16384


def _fields(value, names):
    require(type(value) is dict and set(value) == set(names), 'FEM_SOURCE_FIELDS')
    return value


def _array(value, length=None):
    require(type(value) is list and (length is None or len(value) == length), 'FEM_SOURCE_SHAPE')
    return value


def _nat(value, maximum):
    require(type(value) is int and 0 <= value <= maximum, 'FEM_SOURCE_INDEX')
    return value


def _dot(left, right, budget):
    total = Fraction(0)
    for a, b in zip(left, right, strict=True):
        total = budget.fraction(total + budget.fraction(a*b))
    return total


@dataclass(frozen=True)
class Certificate:
    packet: bytes
    document: bytes
    request: bytes
    numeric: bytes
    dimension: int
    residual_squared: Fraction
    majorant_squared: Fraction
    energy_radius: Fraction
    requested_radius: Fraction

    def claim(self):
        return ingress(self.request)

    def outcome(self):
        return ingress(self.numeric)

    @property
    def source_sha256(self):
        return raw_digest(self.packet)

    @property
    def claim_sha256(self):
        return raw_digest(canonical(self.claim()))


def validate_claim(claim, budget=None):
    """Validate source-claim syntax; truth and FEM membership remain obligations.

    An assumed formula may have a false mathematical meaning. Do not require
    witness existence, positivity, mesh validity or a proved energy bound here.
    """
    budget = budget or Budget()
    c = _fields(claim, ['format', 'model', 'candidate', 'energy_radius'])
    require(c['format'] == CLAIM_FORMAT, 'FEM_SOURCE_CLAIM_FORMAT')
    m = _fields(c['model'], ['dimension', 'coordinate_system', 'points', 'cells', 'loads', 'diffusion'])
    require(_nat(m['dimension'], 3) in (2, 3), 'FEM_SOURCE_DIMENSION')
    require(m['coordinate_system'] == 'normalized-cartesian/v1', 'FEM_SOURCE_FRAME')
    bits = min(budget.limits.input_integer_bits, 4096)
    def q(x):
        budget.tick()
        return budget.fraction(rational(x, bits))
    for row in _array(m['points']):
        for x in _array(row):q(x)
    for row in _array(m['cells']):
        for x in _array(row):
            budget.tick()
            _nat(x, 100000)
    for x in _array(m['loads']):q(x)
    q(m['diffusion'])
    candidate = _fields(c['candidate'], ['nodal_values'])
    for x in _array(candidate['nodal_values']):q(x)
    q(c['energy_radius'])
    return c


def verify_certificate(value, *, requested_claim=None, budget=None):
    budget = budget or Budget()
    raw = value if type(value) is bytes else canonical(value, budget.limits)
    require(len(raw) <= MAX_BYTES, 'BYTE_LIMIT')
    document = _fields(ingress(raw, budget.limits), ['format', 'model', 'candidate', 'witness'])
    require(document['format'] == FORMAT, 'FEM_SOURCE_FORMAT')
    model = _fields(document['model'], ['dimension', 'coordinate_system', 'points', 'cells', 'loads', 'diffusion'])
    dimension = _nat(model['dimension'], 3)
    require(dimension in (2, 3), 'FEM_SOURCE_DIMENSION')
    require(model['coordinate_system'] == 'normalized-cartesian/v1', 'FEM_SOURCE_FRAME')
    bits = min(budget.limits.input_integer_bits, 4096)

    def q(value):
        return budget.fraction(rational(value, bits))

    def vector(value, size):
        return [q(x) for x in _array(value, size)]

    def matrix(value, rows, columns):
        return [vector(row, columns) for row in _array(value, rows)]

    points = [vector(row, dimension) for row in _array(model['points'])]
    require(points, 'FEM_SOURCE_EMPTY_NODES')
    cells = [[_nat(x, 100000) for x in _array(row, dimension+1)] for row in _array(model['cells'])]
    require(cells, 'FEM_SOURCE_EMPTY_MESH')
    require(all(x < len(points) for row in cells for x in row), 'FEM_SOURCE_INDEX')
    count, face_count = len(cells), dimension+1
    slots = count*face_count
    vertices = [[points[x] for x in row] for row in cells]
    edges, jacobians = [], []
    for cell in vertices:
        edge = [[budget.fraction(cell[k+1][j]-cell[0][j]) for k in range(dimension)] for j in range(dimension)]
        jacobian = abs(_bounded_determinant(edge, budget))
        require(jacobian > 0, 'FEM_SOURCE_DEGENERATE')
        edges.append(edge)
        jacobians.append(jacobian)
    loads = vector(model['loads'], count)
    diffusion = q(model['diffusion'])
    require(diffusion > 0, 'FEM_SOURCE_DIFFUSION')
    candidate = _fields(document['candidate'], ['nodal_values'])
    nodal = vector(candidate['nodal_values'], len(points))
    witness = _fields(document['witness'], ['geometry', 'gradients', 'conormals', 'flux_constants', 'flux_drifts', 'energy_radius'])
    geometry = _fields(witness['geometry'], ['separations', 'mates', 'permutations', 'boundary_separations', 'slab'])

    def plane(value):
        p = _fields(value, ['normal', 'level'])
        return vector(p['normal'], dimension), q(p['level'])

    separations = [[plane(p) for p in _array(row, count)] for row in _array(geometry['separations'], count)]
    boundary_planes = [[plane(p) for p in _array(row, count)] for row in _array(geometry['boundary_separations'], slots)]
    mates = [_nat(x, 1000000) for x in _array(geometry['mates'], slots)]
    require(all(x < slots for x in mates), 'FEM_SOURCE_MATE_RANGE')
    require(all(mates[mates[s]] == s for s in range(slots)), 'FEM_SOURCE_MATE_INVOLUTION')
    permutations = [[_nat(x, 3) for x in _array(row, dimension)] for row in _array(geometry['permutations'], slots)]
    require(all(sorted(row) == list(range(dimension)) for row in permutations), 'FEM_SOURCE_FACET_PERMUTATION')
    slab = _fields(geometry['slab'], ['lower', 'upper'])
    lower, upper = q(slab['lower']), q(slab['upper'])
    require(lower <= upper and all(lower <= point[0] <= upper for cell in vertices for point in cell), 'FEM_SOURCE_SLAB')

    def separates(p, left, right):
        normal, level = p
        return (any(normal) and all(_dot(normal, x, budget) <= level for x in left)
                and all(level <= _dot(normal, x, budget) for x in right))

    for i in range(count):
        for j in range(count):
            budget.tick()
            if i != j:
                require(separates(separations[i][j], vertices[i], vertices[j]), 'FEM_SOURCE_SEPARATION')

    def facet_indices(face):
        return [k for k in range(face_count) if k != face]

    gradients = matrix(witness['gradients'], count, dimension)
    conormals = matrix(witness['conormals'], slots, dimension)
    constants = matrix(witness['flux_constants'], count, dimension)
    drifts = vector(witness['flux_drifts'], count)
    for i, cell in enumerate(cells):
        for k in range(dimension):
            column = [edges[i][j][k] for j in range(dimension)]
            difference = budget.fraction(nodal[cell[k+1]]-nodal[cell[0]])
            require(_dot(gradients[i], column, budget) == difference, 'FEM_SOURCE_GRADIENT')
        source = budget.fraction(budget.fraction(jacobians[i]*loads[i]) + budget.fraction(dimension*drifts[i]))
        require(source == 0, 'FEM_SOURCE_EQUILIBRIUM')
    for s in range(slots):
        i, face = divmod(s, face_count)
        mate_i, mate_face = divmod(mates[s], face_count)
        left, right = facet_indices(face), facet_indices(mate_face)
        for k in range(dimension):
            normal = Fraction(1 if face == 0 else (-1 if k == face-1 else 0))
            expected = budget.fraction(jacobians[i]*normal)
            require(_dot(conormals[s], [edges[i][j][k] for j in range(dimension)], budget) == expected, 'FEM_SOURCE_CONORMAL')
        if mates[s] != s:
            for k in range(dimension):
                require(vertices[mate_i][right[k]] == vertices[i][left[permutations[s][k]]], 'FEM_SOURCE_FACET_MATCH')
                require(nodal[cells[mate_i][right[k]]] == nodal[cells[i][left[permutations[s][k]]]], 'FEM_SOURCE_VALUE_MATCH')
            require(all(budget.fraction(a+b) == 0 for a, b in zip(conormals[s], conormals[mates[s]], strict=True)), 'FEM_SOURCE_NORMAL_CANCELLATION')
        else:
            require(all(nodal[cells[i][k]] == 0 for k in left), 'FEM_SOURCE_BOUNDARY_VALUE')
            for j in range(count):
                if j != i:
                    p = boundary_planes[s][j]
                    require(separates(p, vertices[i], vertices[j]) and
                            any(_dot(p[0], vertices[i][k], budget) < p[1] for k in left), 'FEM_SOURCE_BOUNDARY_GEOMETRY')

    def trace(i, face):
        if face:
            return -constants[i][face-1]
        return budget.fraction(_dot(constants[i], [Fraction(1)]*dimension, budget)+drifts[i])

    for s in range(slots):
        if mates[s] != s:
            i, face = divmod(s, face_count)
            j, other = divmod(mates[s], face_count)
            require(budget.fraction(trace(i, face)+trace(j, other)) == 0, 'FEM_SOURCE_FLUX_TRACE')
    residual = Fraction(0)
    for cell, constant, drift, gradient in zip(vertices, constants, drifts, gradients, strict=True):
        residual = budget.fraction(residual + rt0_cell_moments(cell, constant, drift, diffusion, gradient, budget=budget).residual_squared)
    majorant = budget.fraction(residual/diffusion)
    radius = q(witness['energy_radius'])
    require(radius >= 0 and majorant <= budget.fraction(radius*radius), 'FEM_SOURCE_ENERGY_RADIUS')
    claim = {'format': CLAIM_FORMAT, 'model': model, 'candidate': candidate, 'energy_radius': format_q(radius)}
    request = canonical(claim, budget.limits)
    requested_radius = radius
    if requested_claim is not None:
        request = requested_claim if type(requested_claim) is bytes else canonical(requested_claim, budget.limits)
        require(len(request) <= MAX_BYTES, 'BYTE_LIMIT')
        supplied = _fields(ingress(request, budget.limits), claim.keys())
        requested_radius = q(supplied['energy_radius'])
        expected = dict(claim, energy_radius=supplied['energy_radius'])
        require(canonical(supplied, budget.limits) == canonical(expected, budget.limits), 'FOREIGN_FEM_SOURCE_REQUEST')
        require(radius <= requested_radius, 'FEM_SOURCE_REQUEST_RADIUS')
    outcome = {'format': 'scicert-fem-energy-result/0.1', 'status': 'EXACT_FINITE_WITNESSES_CHECKED',
               'dimension': dimension, 'cells': count, 'nodes': len(points),
               'residual_squared': format_q(residual), 'energy_majorant_squared': format_q(majorant),
               'energy_radius': format_q(radius), 'requested_energy_radius': format_q(requested_radius),
               'kernel_checked': False, 'continuum_error_established': False,
               'physical_qualification_established': False, 'production_admitted': False}
    return Certificate(raw, canonical(document, budget.limits), request, canonical(outcome, budget.limits),
                       dimension, residual, majorant, radius, requested_radius)


def render_source_certificate(certificate, limits=None):
    limits = limits or Limits()
    document = ingress(certificate.document, limits)
    model, witness = document['model'], document['witness']
    geometry = witness['geometry']
    bits, d = min(limits.input_integer_bits, 4096), certificate.dimension-1

    def rat(value):
        value = rational(value, bits) if type(value) is str else value
        require(type(value) is Fraction, 'FEM_SOURCE_LITERAL_RATIONAL')
        return f'(({value.numerator}:ℚ)/{value.denominator})'

    def listing(values):
        return '['+','.join(values)+']'

    def nats(values):
        require(type(values) is list and all(type(x) is int and x >= 0 for x in values), 'FEM_SOURCE_LITERAL_NAT')
        return listing(map(str, values))

    def qs(values):
        return listing(map(rat, values))

    def plane(p):
        return f'⟨{qs(p["normal"])},{rat(p["level"])}⟩'

    def planes(values):
        return listing(listing(map(plane, row)) for row in values)

    from ..core.lean_source import kernel_decision
    def checked(proposition):
        return kernel_decision(proposition, 'FEM_FINITE_CHECK_FALSE')

    byte_definitions = []

    def bytes_literal(raw, label):
        require(len(raw) <= min(limits.bytes, MAX_BYTES), 'BYTE_LIMIT')
        parts = []
        for i in range(0, len(raw), 256):
            name = label+'Chunk'+str(i//256)
            byte_definitions.append('def '+name+' : List UInt8 := (('+nats(list(raw[i:i+256]))+
                                    ' : List Nat).map UInt8.ofNat)')
            parts.append(name)
        def balanced(parts):
            if not parts:
                return '[]'
            if len(parts) == 1:
                return parts[0]
            split = len(parts)//2
            return '('+balanced(parts[:split])+' ++ '+balanced(parts[split:])+')'
        # Bound each declaration's elaboration work without increasing Lean's
        # heartbeat limit. The kernel still reduces the complete original list.
        return balanced(parts)

    model_literal = f'⟨{listing(map(qs, model["points"]))},{listing(map(nats, model["cells"]))},{qs(model["loads"])},{rat(model["diffusion"])}⟩'
    geometry_literal = f'⟨{planes(geometry["separations"])},{nats(geometry["mates"])},{listing(map(nats, geometry["permutations"]))},{planes(geometry["boundary_separations"])},{rat(geometry["slab"]["lower"])},{rat(geometry["slab"]["upper"])}⟩'
    witness_literal = f'⟨{geometry_literal},{listing(map(qs, witness["gradients"]))},{listing(map(qs, witness["conormals"]))},{listing(map(qs, witness["flux_constants"]))},{qs(witness["flux_drifts"])},{rat(witness["energy_radius"])}⟩'
    packet_literal = bytes_literal(certificate.packet, 'packet')
    request_literal = bytes_literal(certificate.request, 'request')
    return f'''import SciCert.FEM.SourceWire
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace SciCert.FEMInput
open SciCert.FEM.Source SciCert.FEM.Source.Wire
def data : Packet := ⟨{model_literal},⟨{qs(document['candidate']['nodal_values'])}⟩,{witness_literal}⟩
def requested : Claim := ⟨data.model,data.candidate,{rat(certificate.requested_radius)}⟩
{chr(10).join(byte_definitions)}
def packetBytes : List UInt8 := {packet_literal}
def requestBytes : List UInt8 := {request_literal}
def wireLimits : SciCert.Wire.Limits := ⟨{min(limits.bytes,MAX_BYTES)},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def reportedResidual : ℚ := {rat(certificate.residual_squared)}
def reportedMajorant : ℚ := {rat(certificate.majorant_squared)}
theorem numeric_witness : data.witness.Valid data.model data.candidate {d} := {checked(f'data.witness.Valid data.model data.candidate {d}')}
theorem radius_widening : data.witness.radius≤requested.radius := {checked(f'data.witness.radius≤requested.radius')}
theorem source_packet : SciCert.Wire.Fields.decodeBytes (decodePacket {bits} {d}) packetBytes wireLimits=some data := {checked(f'SciCert.Wire.Fields.decodeBytes (decodePacket {bits} {d}) packetBytes wireLimits=some data')}
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeClaim {bits} {d}) requestBytes wireLimits=some requested := {checked(f'SciCert.Wire.Fields.decodeBytes (decodeClaim {bits} {d}) requestBytes wireLimits=some requested')}
theorem reported_residual : data.witness.residualSquared data.model {d}=reportedResidual := {checked(f'data.witness.residualSquared data.model {d}=reportedResidual')}
theorem reported_majorant : data.model.diffusion⁻¹*reportedResidual=reportedMajorant := {checked(f'data.model.diffusion⁻¹*reportedResidual=reportedMajorant')}
def certificate : OriginalCertificate packetBytes requestBytes wireLimits {bits} {d} requested :=
  ⟨data,source_packet,source_request,rfl,rfl,numeric_witness,radius_widening⟩
theorem numerical_bound : (Claim.mk data.model data.candidate data.witness.radius).Holds {d} :=
  Witness.sound numeric_witness (le_refl _)
theorem original_meaning : Meaning packetBytes requestBytes wireLimits {bits} {d} requested := certificate.source_meaning
theorem conclusion : requested.Holds {d} := certificate.sound.2
#print axioms SciCert.FEMInput.numeric_witness
#print axioms SciCert.FEMInput.radius_widening
#print axioms SciCert.FEMInput.source_packet
#print axioms SciCert.FEMInput.source_request
#print axioms SciCert.FEMInput.reported_residual
#print axioms SciCert.FEMInput.reported_majorant
#print axioms SciCert.FEMInput.numerical_bound
#print axioms SciCert.FEMInput.original_meaning
#print axioms SciCert.FEMInput.conclusion
end SciCert.FEMInput
'''


# Bounded original-byte constant-SPD/affine-scalar RT0 replay. This deliberately
# does not reuse the scalar normalized-PDE Source.Witness theorem: its conclusion
# is finite only, with no continuum/refinement closure or empirical validation.
TENSOR_SOURCE_FORMAT = 'scicert-equilibrated-flux-certificate/0.2'
TENSOR_REQUEST_FORMAT = 'scicert-equilibrated-flux-request/0.1'
TENSOR_SOURCE_MAX_BYTES = 16384


@dataclass(frozen=True)
class TensorSourceCertificate:
    packet: bytes
    document: bytes
    request: bytes
    numeric: bytes
    residual_squared: Fraction
    material_coercivity: Fraction
    energy_radius: Fraction
    requested_radius: Fraction
    # The existing host EnergyDualQoI value; Lean recomputes every numeric field.
    qoi: object = None

    def claim(self):
        return ingress(self.request)

    def outcome(self):
        return ingress(self.numeric)

    @property
    def source_sha256(self):
        return raw_digest(self.packet)

    @property
    def claim_sha256(self):
        return raw_digest(canonical(self.claim()))


TENSOR_SOURCE_MAX_CELLS = 16
TENSOR_SOURCE_MAX_VERTICES = 32
TENSOR_SOURCE_MAX_BOUNDARIES = 32
TENSOR_SOURCE_MAX_DIRICHLET = 32
TENSOR_SOURCE_MAX_WIRE_INDEX = 1_000_000


def _tensor_source_shape(document):
    """Bounded 2D constant-SPD/affine-scalar shape for AnisotropicSourceWire."""
    names = ['format', 'mesh', 'load', 'candidate_nodal_values', 'dirichlet_values',
             'flux', 'energy_error_bound', 'qoi']
    require(type(document) is dict and set(document) == set(names), 'TENSOR_SOURCE_FIELDS')
    require(document['format'] == TENSOR_SOURCE_FORMAT, 'TENSOR_SOURCE_SHAPE')
    qoi = document['qoi']
    if qoi is not None:
        require(type(qoi) is dict and set(qoi) == {
            'kind', 'offset', 'weights', 'dual_constant_bound', 'output_radius'} and
            qoi['kind'] == 'cellwise-constant-energy-dual/v1', 'TENSOR_SOURCE_QOI')
    mesh = document['mesh']
    mesh_names = ['format', 'dimension', 'vertices', 'elements', 'diffusion',
                  'shape_regularity', 'boundaries']
    require(type(mesh) is dict and set(mesh) == set(mesh_names), 'TENSOR_SOURCE_MESH_FIELDS')
    require(mesh['format'] == 'scicert-fem-certificate/0.2' and mesh['dimension'] == 2,
            'TENSOR_SOURCE_DIMENSION')

    def index(value):
        return (type(value) is int and 0 <= value <= TENSOR_SOURCE_MAX_WIRE_INDEX)

    vertices = mesh['vertices']
    require(type(vertices) is list and 0 < len(vertices) <= TENSOR_SOURCE_MAX_VERTICES and
            all(type(point) is list and len(point) == 2 for point in vertices),
            'TENSOR_SOURCE_VERTICES')
    elements = mesh['elements']
    require(type(elements) is list and 0 < len(elements) <= TENSOR_SOURCE_MAX_CELLS and
            all(type(cell) is list and len(cell) == 3 and all(index(vertex) for vertex in cell)
                for cell in elements), 'TENSOR_SOURCE_ELEMENT')
    materials = mesh['diffusion']
    require(type(materials) is list and len(materials) == len(elements),
            'TENSOR_SOURCE_MATERIAL')
    for material in materials:
        require(type(material) is dict and 'kind' in material, 'TENSOR_SOURCE_MATERIAL')
        if material['kind'] == 'constant-symmetric-tensor/v1':
            require(set(material) == {'kind', 'tensor'} and
                    type(material['tensor']) is list and len(material['tensor']) == 2 and
                    all(type(row) is list and len(row) == 2 for row in material['tensor']),
                    'TENSOR_SOURCE_MATERIAL')
        else:
            require(material['kind'] == 'affine-positive-scalar/v1' and
                    set(material) == {'kind', 'vertices', 'coercivity_lower', 'coercivity_upper'} and
                    type(material['vertices']) is list and len(material['vertices']) == 3 and
                    all(type(record) is dict and set(record) == {'vertex', 'value'} and
                        index(record['vertex']) for record in material['vertices']),
                    'TENSOR_SOURCE_MATERIAL')
    boundaries = mesh['boundaries']
    require(type(boundaries) is list and len(boundaries) <= TENSOR_SOURCE_MAX_BOUNDARIES,
            'TENSOR_SOURCE_BOUNDARIES')
    for record in boundaries:
        require(type(record) is dict and set(record) == {'vertices', 'kind', 'unit'} and
                type(record['vertices']) is list and len(record['vertices']) == 2 and
                all(index(vertex) for vertex in record['vertices']) and
                record['kind'] in {'dirichlet/v1', 'neumann/v1'} and
                record['unit'] == [0]*7, 'TENSOR_SOURCE_BOUNDARIES')
    require(type(document['load']) is list and len(document['load']) == len(elements) and
            type(document['candidate_nodal_values']) is list and
            len(document['candidate_nodal_values']) == len(vertices), 'TENSOR_SOURCE_MODEL')
    records = document['dirichlet_values']
    require(type(records) is list and len(records) <= TENSOR_SOURCE_MAX_DIRICHLET,
            'TENSOR_SOURCE_DIRICHLET')
    for record in records:
        require(type(record) is dict and set(record) == {'vertex', 'value'} and
                index(record['vertex']), 'TENSOR_SOURCE_DIRICHLET')
    fluxes = document['flux']
    require(type(fluxes) is list and len(fluxes) == len(elements), 'TENSOR_SOURCE_FLUX')
    for flux in fluxes:
        require(type(flux) is dict and set(flux) == {'offset', 'scale'} and
                type(flux['offset']) is list and len(flux['offset']) == 2,
                'TENSOR_SOURCE_FLUX')
    if qoi is not None:
        require(type(qoi['weights']) is list and len(qoi['weights']) == len(elements) and
                all(type(weights) is list and len(weights) == 2 for weights in qoi['weights']),
                'TENSOR_SOURCE_QOI')
    return document


def verify_tensor_source_certificate(value, *, requested_claim=None, budget=None):
    """Host proposal for the bounded native finite replay, never its proof."""
    from .equilibrated_flux_certificates import verify_equilibrated_flux

    budget = budget or Budget()
    raw = value if type(value) is bytes else canonical(value, budget.limits)
    require(len(raw) <= TENSOR_SOURCE_MAX_BYTES, 'BYTE_LIMIT')
    document = _tensor_source_shape(ingress(raw, budget.limits))
    result = verify_equilibrated_flux(document, budget=budget)
    claim = {'format': TENSOR_REQUEST_FORMAT, 'mesh': document['mesh'], 'load': document['load'],
             'candidate_nodal_values': document['candidate_nodal_values'],
             'dirichlet_values': document['dirichlet_values'],
             'energy_error_bound': document['energy_error_bound'], 'qoi': document['qoi']}
    request = canonical(claim, budget.limits)
    requested_radius = result.energy_error
    if requested_claim is not None:
        request = requested_claim if type(requested_claim) is bytes else canonical(requested_claim, budget.limits)
        require(len(request) <= TENSOR_SOURCE_MAX_BYTES, 'BYTE_LIMIT')
        supplied = ingress(request, budget.limits)
        require(type(supplied) is dict and set(supplied) == set(claim), 'TENSOR_REQUEST_FIELDS')
        requested_radius = budget.fraction(rational(
            supplied['energy_error_bound'], min(budget.limits.input_integer_bits, 4096)))
        expected = dict(claim, energy_error_bound=supplied['energy_error_bound'])
        require(canonical(supplied, budget.limits) == canonical(expected, budget.limits),
                'FOREIGN_TENSOR_SOURCE_REQUEST')
        require(result.energy_error <= requested_radius, 'TENSOR_SOURCE_REQUEST_RADIUS')
    outcome = {'format': 'scicert-equilibrated-flux-finite-replay/0.1',
               'status': 'EXACT_FINITE_SPD_RT0_REPLAY_CHECKED',
               'residual_squared': format_q(result.energy_error_squared),
               'material_coercivity_lower': format_q(result.material_coercivity),
               'energy_error_bound': format_q(result.energy_error),
               'requested_energy_error_bound': format_q(requested_radius),
               'cells': result.elements, 'vertices': len(document['mesh']['vertices']),
               'interior_facets': result.interior_facets,
               'qoi': None if result.qoi is None else result.qoi.as_dict(),
               'kernel_checked': False, 'continuum_error_established': False,
               'uniform_family_established': False, 'uniform_integral_output_established': False,
               'physical_qualification_established': False, 'production_admitted': False}
    return TensorSourceCertificate(raw, canonical(document, budget.limits), request,
                                   canonical(outcome, budget.limits), result.energy_error_squared,
                                   result.material_coercivity, result.energy_error, requested_radius,
                                   result.qoi)


def render_tensor_source_certificate(certificate, limits=None):
    """Render verifier-owned literals and proofs; packet bytes remain data."""
    from ..core.lean_source import byte_source, kernel_decision

    limits = limits or Limits()
    document = ingress(certificate.document, limits)
    bits = min(limits.input_integer_bits, 4096)

    def rat(value):
        value = rational(value, bits) if type(value) is str else value
        require(type(value) is Fraction, 'TENSOR_SOURCE_LITERAL_RATIONAL')
        return f'(({value.numerator}:ℚ)/{value.denominator})'

    def vec(value):
        return f'⟨{rat(value[0])},{rat(value[1])}⟩'

    def listing(values):
        return '['+','.join(values)+']'

    def cell(value):
        require(type(value) is list and len(value) == 3 and
                all(type(index) is int for index in value), 'TENSOR_SOURCE_LITERAL_INDEX')
        return f'⟨{value[0]},{value[1]},{value[2]}⟩'

    def material(value):
        if value['kind'] == 'affine-positive-scalar/v1':
            vertices = cell([record['vertex'] for record in value['vertices']])
            values = ','.join(rat(record['value']) for record in value['vertices'])
            return (f'Material.affine ⟨{vertices},⟨{values}⟩,'
                    f'{rat(value["coercivity_lower"])},{rat(value["coercivity_upper"])}⟩')
        rows = value['tensor']
        return (f'Material.constant ⟨{rat(rows[0][0])},{rat(rows[0][1])},'
                f'{rat(rows[1][0])},{rat(rows[1][1])}⟩')

    def boundary(value):
        kind = {'dirichlet/v1': 'BoundaryKind.dirichlet',
                'neumann/v1': 'BoundaryKind.neumann'}[value['kind']]
        return f'⟨{value["vertices"][0]},{value["vertices"][1]},{kind}⟩'

    def dirichlet(value):
        return f'⟨{value["vertex"]},{rat(value["value"])}⟩'

    def flux(value):
        return f'⟨{vec(value["offset"])},{rat(value["scale"])}⟩'

    def qoi_literal(value):
        if value is None:
            return 'none'
        return (f'some ⟨{rat(value["offset"])},{listing(map(vec, value["weights"]))},'
                f'{rat(value["dual_constant_bound"])},{rat(value["output_radius"])}⟩')

    mesh = document['mesh']
    mesh_literal = (f'⟨{listing(map(vec, mesh["vertices"]))},'
                    f'{listing(map(cell, mesh["elements"]))},'
                    f'{listing(map(material, mesh["diffusion"]))},'
                    f'{rat(mesh["shape_regularity"])},'
                    f'{listing(map(boundary, mesh["boundaries"]))}⟩')
    model_literal = (f'⟨{mesh_literal},{listing(map(rat, document["load"]))},'
                     f'{listing(map(rat, document["candidate_nodal_values"]))},'
                     f'{listing(map(dirichlet, document["dirichlet_values"]))}⟩')
    packet_literal = (f'⟨{model_literal},{listing(map(flux, document["flux"]))},'
                      f'{rat(document["energy_error_bound"])},{qoi_literal(document["qoi"])}⟩')

    def checked(proposition):
        return kernel_decision(proposition, 'TENSOR_FINITE_CHECK_FALSE')

    qoi_proof = ''
    if certificate.qoi is not None:
        qoi = certificate.qoi
        qoi_proof = f'''def reportedQoiCenter : ℚ := {rat(qoi.center)}
def reportedDualNormSquared : ℚ := {rat(qoi.dual_norm_squared)}
def reportedQoiRadius : ℚ := {rat(qoi.radius)}
def reportedQoiLower : ℚ := {rat(qoi.lower)}
def reportedQoiUpper : ℚ := {rat(qoi.upper)}
theorem reported_qoi_center : qoiCenter data=reportedQoiCenter := {checked('qoiCenter data=reportedQoiCenter')}
theorem reported_dual_norm : dualNormSquared data=reportedDualNormSquared := {checked('dualNormSquared data=reportedDualNormSquared')}
theorem reported_qoi_radius : data.qoi=some ⟨{rat(qoi.offset)},{listing(map(vec, document['qoi']['weights']))},{rat(qoi.dual_constant_bound)},reportedQoiRadius⟩ := {checked(f"data.qoi=some ⟨{rat(qoi.offset)},{listing(map(vec, document['qoi']['weights']))},{rat(qoi.dual_constant_bound)},reportedQoiRadius⟩")}
theorem reported_qoi_lower : reportedQoiCenter-reportedQoiRadius=reportedQoiLower := {checked('reportedQoiCenter-reportedQoiRadius=reportedQoiLower')}
theorem reported_qoi_upper : reportedQoiCenter+reportedQoiRadius=reportedQoiUpper := {checked('reportedQoiCenter+reportedQoiRadius=reportedQoiUpper')}
theorem qoi_enclosure : QoIBound data := finite_qoi_bound numeric_witness
#print axioms SciCert.TensorFEMInput.reported_qoi_center
#print axioms SciCert.TensorFEMInput.reported_dual_norm
#print axioms SciCert.TensorFEMInput.reported_qoi_radius
#print axioms SciCert.TensorFEMInput.reported_qoi_lower
#print axioms SciCert.TensorFEMInput.reported_qoi_upper
#print axioms SciCert.TensorFEMInput.qoi_enclosure
'''

    require(len(certificate.packet) <= min(limits.bytes, TENSOR_SOURCE_MAX_BYTES) and
            len(certificate.request) <= min(limits.bytes, TENSOR_SOURCE_MAX_BYTES), 'BYTE_LIMIT')
    return f'''import SciCert.FEM.AnisotropicSourceWire
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace SciCert.TensorFEMInput
open SciCert.FEM.AnisotropicSource SciCert.FEM.AnisotropicSource.Wire
def data : Packet := {packet_literal}
def requested : Request := ⟨data.model,{rat(certificate.requested_radius)},data.qoi⟩
def packetBytes : List UInt8 := {byte_source(certificate.packet)}
def requestBytes : List UInt8 := {byte_source(certificate.request)}
def wireLimits : SciCert.Wire.Limits := ⟨{min(limits.bytes,TENSOR_SOURCE_MAX_BYTES)},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def reportedResidual : ℚ := {rat(certificate.residual_squared)}
def reportedCoercivity : ℚ := {rat(certificate.material_coercivity)}
theorem numeric_witness : FiniteValid data := {checked('FiniteValid data')}
theorem radius_widening : data.energyRadius≤requested.energyRadius := {checked('data.energyRadius≤requested.energyRadius')}
theorem source_packet : SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) packetBytes wireLimits=some data := {checked(f'SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) packetBytes wireLimits=some data')}
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits=some requested := {checked(f'SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits=some requested')}
theorem exact_qoi : data.qoi=requested.qoi := rfl
theorem reported_residual : residualSquared data=reportedResidual := {checked('residualSquared data=reportedResidual')}
theorem reported_coercivity : meshCoercivity data.model.mesh=reportedCoercivity := {checked('meshCoercivity data.model.mesh=reportedCoercivity')}
{qoi_proof}def certificate : OriginalCertificate packetBytes requestBytes wireLimits {bits} requested :=
  ⟨data,source_packet,source_request,rfl,exact_qoi,numeric_witness,radius_widening⟩
theorem original_meaning : Meaning packetBytes requestBytes wireLimits {bits} requested := certificate.source_meaning
theorem conclusion : 0≤requested.energyRadius ∧ residualSquared data≤requested.energyRadius^2 ∧ QoIBound data :=
  ⟨certificate.sound.2.1,certificate.sound.2.2⟩
#print axioms SciCert.TensorFEMInput.numeric_witness
#print axioms SciCert.TensorFEMInput.radius_widening
#print axioms SciCert.TensorFEMInput.source_packet
#print axioms SciCert.TensorFEMInput.source_request
#print axioms SciCert.TensorFEMInput.exact_qoi
#print axioms SciCert.TensorFEMInput.reported_residual
#print axioms SciCert.TensorFEMInput.reported_coercivity
#print axioms SciCert.TensorFEMInput.original_meaning
#print axioms SciCert.TensorFEMInput.conclusion
end SciCert.TensorFEMInput
'''
