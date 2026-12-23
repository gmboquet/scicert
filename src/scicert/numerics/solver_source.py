"""Immutable source/claim parameters for owned discrete linear-system proofs."""
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from .rational import rational, format_q
from .solver_certificates import verify_certificate as check_numeric

CLAIM_FORMAT = 'scicert-linear-solve-claim/0.1'
MAX_BYTES = 8192


@dataclass(frozen=True)
class Certificate:
    packet: bytes
    document: bytes
    request: bytes
    numeric: bytes
    eta: Fraction
    algebraic_radius: Fraction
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


def verify_certificate(value, *, requested_claim=None, budget=None, native_source_limit=True):
    """Bind the original solve, with the renderer limit on native-source routes."""
    budget = budget or Budget()
    bytes_limit = min(budget.limits.bytes, MAX_BYTES) if native_source_limit else budget.limits.bytes
    raw = value if type(value) is bytes else canonical(value, budget.limits)
    require(len(raw) <= bytes_limit, 'BYTE_LIMIT')
    document = ingress(raw, budget.limits)
    result = check_numeric(document, budget=budget)
    claim = {'format': CLAIM_FORMAT, 'operator': document['operator'],
             'rhs': document['rhs'], 'candidate': document['candidate'],
             'qoi': document['qoi'], 'coordinate_radius': format_q(result.algebraic_radius)}
    request = canonical(claim, budget.limits)
    radius = result.algebraic_radius
    if requested_claim is not None:
        request = requested_claim if type(requested_claim) is bytes else canonical(requested_claim, budget.limits)
        require(len(request) <= bytes_limit, 'BYTE_LIMIT')
        supplied = ingress(request, budget.limits)
        require(type(supplied) is dict and set(supplied) == set(claim), 'SOLVER_REQUEST_FIELDS')
        radius = budget.fraction(rational(supplied['coordinate_radius'], min(budget.limits.input_integer_bits,4096)))
        expected = dict(claim, coordinate_radius=supplied['coordinate_radius'])
        require(canonical(supplied, budget.limits) == canonical(expected, budget.limits), 'FOREIGN_SOLVER_REQUEST')
        require(result.algebraic_radius <= radius, 'SOLVER_REQUEST_RADIUS')
    else:
        rational(claim['coordinate_radius'], min(budget.limits.input_integer_bits,4096))
    eta = result.inverse_evidence.transformed_residual_upper if result.inverse_evidence is not None else Fraction(0)
    return Certificate(raw, canonical(document, budget.limits), request,
                       canonical(result.as_dict(), budget.limits), eta, result.algebraic_radius, radius)


def render_source_certificate(certificate: Certificate, limits: Limits | None = None):
    limits = limits or Limits()
    d = ingress(certificate.document, limits)
    bits = min(limits.input_integer_bits, 4096)

    def rat(q):
        q = rational(q, bits) if type(q) is str else q
        require(type(q) is Fraction, 'RATIONAL_TYPE')
        return f'(({q.numerator}:ℚ)/{q.denominator})'

    def nats(xs):
        require(type(xs) is list and all(type(x) is int and x >= 0 for x in xs), 'SOLVER_LITERAL_NAT')
        return '['+','.join(map(str, xs))+']'

    def qs(xs):
        return '['+','.join(rat(x) for x in xs)+']'

    def csr(a):
        require(type(a['n']) is int and a['n'] > 0, 'OPERATOR_DIMENSION')
        return f'⟨{a["n"]},{nats(a["rows"])},{nats(a["columns"])},{qs(a["values"])}⟩'

    g = d['qoi']
    qoi = 'none' if g is None else f'(some ⟨{rat(g["offset"])},{qs(g["weights"])}⟩)'
    approximation = f'⟨{csr(d["operator"])},{qs(d["rhs"])},{qs(d["candidate"])},{qoi}⟩'
    s = d['stability']
    stability = (f'(.dominance {rat(s["lower"])})' if s['model'] == 'symmetric-diagonal-dominance/v1'
                 else f'(.approximate {csr(s["inverse"])} {rat(s["contraction"])})')
    packet = f'⟨{approximation},{stability},{rat(d["residual"]["upper"])}⟩'
    witness = d['arithmetic'].get('residual_upper_enclosure')
    arithmetic_theorem = arithmetic_audit = ''
    if witness is None:
        data_type = 'Packet'
        approximation_expression = 'data.approximation'
        numeric_data = 'data'
        packet_decoder = 'decodePacket'
        certificate_type = 'OriginalCertificate'
        meaning_type = 'Meaning'
        certificate_valid = 'valid_mono data eta _ _ numeric_witness radius_widening'
    else:
        # Keep the established legacy source path unchanged.  The additive IEEE
        # path wraps the same exact linear packet with its checked bit strings.
        def enclosure(row):
            return (
                f'⟨SciCert.General.IEEEResidual.{row["format"]},'
                f'{int(row["lower"], 16)},{int(row["upper"], 16)}⟩'
            )

        magnitudes = d['arithmetic'].get('residual_magnitude_enclosures')
        components = ('none' if magnitudes is None else
                      '(some [' + ','.join(enclosure(row) for row in magnitudes) + '])')
        packet = f'⟨{packet},{enclosure(witness)},{components}⟩'
        data_type = 'SourcePacket'
        approximation_expression = 'data.linear.approximation'
        numeric_data = 'data.linear'
        packet_decoder = 'decodeIEEEPacket'
        certificate_type = 'IEEEOriginalCertificate'
        meaning_type = 'IEEEMeaning'
        native_arithmetic = 'arithmetic_witness'
        if magnitudes is None:
            arithmetic_theorem = """theorem arithmetic_witness : ValidArithmetic data := by
  decide +kernel
"""
        else:
            squared = Fraction(certificate.outcome()['arithmetic']['residual_magnitude_squared_upper'])
            arithmetic_theorem = f"""theorem arithmetic_witness : ValidArithmetic data ∧
    SciCert.General.IEEEResidual.roundedSquaredUpper (data.magnitudeEnclosures.getD []) = {rat(squared)} := by
  decide +kernel
"""
            native_arithmetic = 'arithmetic_witness.1'
        certificate_valid = (
            f'valid_mono data.linear eta _ _ numeric_witness radius_widening,{native_arithmetic}')
        arithmetic_audit = '#print axioms arithmetic_witness\n'
    require(len(certificate.packet) <= min(limits.bytes, MAX_BYTES) and
            len(certificate.request) <= min(limits.bytes, MAX_BYTES), 'BYTE_LIMIT')
    source_module = ('SciCert.General.SolverIEEESource' if witness is not None else
                     'SciCert.General.SolverSource')
    return f'''import {source_module}
set_option maxRecDepth 10000

namespace SciCert.SolverInput
open SciCert.General.LinearSystem
open SciCert.General.SolverSource
def data : {data_type} := {packet}
def eta : ℚ := {rat(certificate.eta)}
def algebraicRadius : ℚ := {rat(certificate.algebraic_radius)}
def requested : Claim := ⟨{approximation_expression},{rat(certificate.requested_radius)}⟩
def packetBytes : List UInt8 := {nats(list(certificate.packet))}
def requestBytes : List UInt8 := {nats(list(certificate.request))}
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes,MAX_BYTES)},{limits.depth},{limits.nodes},{limits.string_chars}⟩

theorem numeric_witness : Valid {numeric_data} eta algebraicRadius := by
  decide +kernel
{arithmetic_theorem}theorem radius_widening : algebraicRadius ≤ requested.radius := by
  decide +kernel
theorem source_packet : SciCert.Wire.Fields.decodeBytes ({packet_decoder} {bits}) packetBytes wireLimits = some data := by
  decide +kernel
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeClaim {bits}) requestBytes wireLimits = some requested := by
  decide +kernel
def certificate : {certificate_type} packetBytes requestBytes wireLimits {bits} requested :=
  ⟨data,eta,source_packet,source_request,rfl,{certificate_valid}⟩
theorem numerical_bound : (Claim.mk {approximation_expression} algebraicRadius).denotation :=
  claim_sound {numeric_data} eta algebraicRadius numeric_witness
theorem original_meaning : {meaning_type} packetBytes requestBytes wireLimits {bits} requested :=
  certificate.source_meaning
theorem conclusion : requested.denotation := certificate.sound.2

#print axioms numeric_witness
{arithmetic_audit}#print axioms radius_widening
#print axioms source_packet
#print axioms source_request
#print axioms numerical_bound
#print axioms original_meaning
#print axioms conclusion
end SciCert.SolverInput
'''
