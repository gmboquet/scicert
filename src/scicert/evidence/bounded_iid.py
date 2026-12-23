"""Exact numeric witnesses for conditional bounded-real IID mean coverage.

The method theorem is SciCert.Statistics.BoundedIID.coverage. Sampling and
per-execution numerical accuracy are explicit mathematical hypotheses, never
established by a producer's digest or a declaration of ``study_sampling``.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from ..numerics.exp_witness import exp_lower, hoeffding_exponent
from ..numerics.rational import format_q, rational

FORMAT = 'scicert-bounded-iid/0.1'
CLAIM_FORMAT = 'scicert-bounded-iid-claim/0.1'
MAX_DEGREE = 32
MAX_COUNT = 2**31 - 1
MAX_RATIONAL_BITS = 256
ASSUMPTIONS = (
    'probability-measure', 'independent-ae-measurable-observations',
    'declared-support-almost-everywhere', 'common-expectation',
    'uniform-per-observation-numerical-error-for-every-execution',
)


def _fields(value: Any, expected: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == expected, code)
    return value


@dataclass(frozen=True)
class Certificate:
    count: int
    lower: Fraction
    upper: Fraction
    numerical_error: Fraction
    sampling_radius: Fraction
    total_radius: Fraction
    risk: Fraction
    degree: int
    argument: Fraction
    exponential_lower: Fraction
    source_sha256: str
    claim_sha256: str

    def claim(self) -> dict[str, Any]:
        return {
            'format': CLAIM_FORMAT, 'count': self.count,
            'support': {'lower': format_q(self.lower), 'upper': format_q(self.upper)},
            'numerical_error': format_q(self.numerical_error),
            'sampling_radius': format_q(self.sampling_radius),
            'total_radius': format_q(self.total_radius), 'risk': format_q(self.risk),
            'target': 'common-expectation/v1',
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            'status': 'CONDITIONAL_TAIL_WITNESS_CHECKED',
            'claim': self.claim(), 'exponent': format_q(self.argument),
            'exponential_lower': format_q(self.exponential_lower),
            'witness': {'degree': self.degree},
            'source_sha256': self.source_sha256, 'claim_sha256': self.claim_sha256,
            'theorem': 'SciCert.Statistics.BoundedIID.coverage',
            'conditional_on': list(ASSUMPTIONS),
            'kernel_checked': False, 'actual_study_sampling_established': False,
            'numerical_accuracy_established': False, 'physical_qualification': 'NOT_ESTABLISHED',
            'source_to_parameter_binding': 'HOST_PYTHON_BRIDGE',
            'scope': 'All probability laws and bounded real observation families satisfying the explicit hypotheses; not a fixed realized-interval membership assertion.',
        }


def verify_certificate(value: Any, *, requested_claim: Any = None,
                       budget: Budget | None = None) -> Certificate:
    budget = budget or Budget()
    raw = value if type(value) is bytes else canonical(value, budget.limits)
    require(len(raw) <= 8192, 'BYTE_LIMIT')
    document = ingress(raw, budget.limits)
    document = _fields(document, {'format', 'claim', 'witness'}, 'BOUNDED_IID_FIELDS')
    require(document['format'] == FORMAT, 'BOUNDED_IID_FORMAT')
    claim = _fields(document['claim'], {
        'format', 'count', 'support', 'numerical_error', 'sampling_radius',
        'total_radius', 'risk', 'target',
    }, 'BOUNDED_IID_CLAIM_FIELDS')
    require(claim['format'] == CLAIM_FORMAT and claim['target'] == 'common-expectation/v1', 'BOUNDED_IID_TARGET')
    if requested_claim is not None:
        request = ingress(requested_claim, budget.limits)
        require(canonical(request, budget.limits) == canonical(claim, budget.limits), 'FOREIGN_STATISTICAL_REQUEST')
    count = claim['count']
    require(type(count) is int and 0 < count <= MAX_COUNT, 'BOUNDED_IID_COUNT')
    support = _fields(claim['support'], {'lower', 'upper'}, 'BOUNDED_IID_SUPPORT')

    def q(value):
        return budget.fraction(rational(value, min(budget.limits.input_integer_bits, MAX_RATIONAL_BITS)))

    lower, upper = q(support['lower']), q(support['upper'])
    require(lower < upper, 'BOUNDED_IID_WIDTH')
    numerical = q(claim['numerical_error'])
    sampling = q(claim['sampling_radius'])
    total = q(claim['total_radius'])
    risk = q(claim['risk'])
    require(numerical >= 0 and sampling >= 0, 'BOUNDED_IID_ERROR_RANGE')
    require(0 < risk <= 1, 'BOUNDED_IID_RISK')
    require(sampling + numerical <= total, 'BOUNDED_IID_TOTAL_ERROR')
    witness = _fields(document['witness'], {'degree'}, 'BOUNDED_IID_WITNESS')
    degree = witness['degree']
    require(type(degree) is int and 0 <= degree <= MAX_DEGREE, 'BOUNDED_IID_DEGREE')
    argument = hoeffding_exponent(count, upper - lower, sampling, budget)
    exponential = exp_lower(argument, degree, budget.fraction(2 / risk), budget)
    return Certificate(count, lower, upper, numerical, sampling, total, risk, degree,
                       argument, exponential, raw_digest(raw), raw_digest(canonical(claim, budget.limits)))


def _parameter_literal(certificate: Certificate) -> str:
    def rat(value):
        return f'(({value.numerator} : ℚ) / {value.denominator})'

    p = certificate
    return ', '.join([str(p.count), *(rat(q) for q in [p.lower, p.upper,
        p.numerical_error, p.sampling_radius, p.total_radius, p.risk]), str(p.degree)])


def render_kernel_certificate(certificate: Certificate) -> str:
    """Owned template with numeric literals only. Not a parser soundness proof.

    The replay command first obtains this immutable object from verify_certificate.
    Source/claim binding still trusts that host decoder; the kernel independently
    checks the actual rational condition and derives the probability statement.
    """
    values = _parameter_literal(certificate)
    return f'''import SciCert.Statistics.BoundedIID

namespace SciCert.BoundedIIDInput
def parameters : SciCert.Statistics.BoundedIID.Parameters := ⟨{values}⟩

theorem exact_witness : SciCert.Statistics.BoundedIID.Valid parameters := by
  decide +kernel

theorem conclusion : SciCert.Statistics.BoundedIID.Coverage parameters :=
  SciCert.Statistics.BoundedIID.coverage parameters exact_witness

#print axioms exact_witness
#print axioms conclusion
end SciCert.BoundedIIDInput
'''


def render_source_certificate(certificate: Certificate, packet: bytes,
                              request: bytes, limits: Limits | None = None) -> str:
    """Embed primitive bytes, then let the owned Lean decoder interpret them.

    Parameter corruption cannot produce an accepted theorem: source_packet and
    source_request independently check the original packet and separate goal.
    No producer text is interpolated into Lean syntax.
    """
    limits = limits or Limits()
    require(type(packet) is bytes and type(request) is bytes, 'BYTE_INPUT_REQUIRED')
    require(len(packet) <= min(limits.bytes, 8192) and
            len(request) <= min(limits.bytes, 8192), 'BYTE_LIMIT')
    packet_literal = ','.join(str(byte) for byte in packet)
    request_literal = ','.join(str(byte) for byte in request)
    return f'''import SciCert.Statistics.BoundedIIDSource

namespace SciCert.BoundedIIDInput
open SciCert.Statistics
def parameters : BoundedIID.Parameters := ⟨{_parameter_literal(certificate)}⟩
def packetBytes : List UInt8 := [{packet_literal}]
def requestBytes : List UInt8 := [{request_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 8192)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def requested : BoundedIIDSource.Claim := BoundedIIDSource.claim parameters

theorem exact_witness : BoundedIID.Valid parameters := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem source_packet :
    BoundedIIDSource.decodeBytes BoundedIIDSource.decodePacket packetBytes wireLimits =
      some parameters := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem source_request :
    BoundedIIDSource.decodeBytes BoundedIIDSource.decodeClaim requestBytes wireLimits =
      some requested := by
  decide +kernel

def certificate : BoundedIIDSource.OriginalCertificate packetBytes requestBytes wireLimits requested :=
  ⟨parameters, source_packet, source_request, rfl, exact_witness⟩

theorem original_meaning : BoundedIIDSource.Meaning packetBytes requestBytes wireLimits requested :=
  certificate.source_meaning

theorem conclusion : requested.coverage := certificate.sound.2

#print axioms exact_witness
#print axioms source_packet
#print axioms source_request
#print axioms original_meaning
#print axioms conclusion
end SciCert.BoundedIIDInput
'''
