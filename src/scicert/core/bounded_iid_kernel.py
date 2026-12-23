"""Fresh Lean checking of original bytes, request and bounded-mean coverage.

The owned Lean JSON and rational decoders reconstruct the actual source goal.
Sampling, numerical and physical premises remain explicit and unestablished.
"""
from __future__ import annotations

from importlib.resources import files
from pathlib import Path
import tempfile

from .budget import Budget
from .codec import canonical, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .lean_audit import ALLOWED, audit
from ..evidence.bounded_iid import verify_certificate, render_source_certificate

PACKAGE = Path(str(files('scicert'))).resolve()

PARAMETER_MODULES = ['SciCert.Analysis', 'SciCert.BoundedMean', 'SciCert.Statistics.BoundedIID']
PARAMETER_METHOD_AUDITS = ['SciCert.Statistics.BoundedIID.exponential_witness_sound',
                          'SciCert.Statistics.BoundedIID.coverage']
PARAMETER_INPUT_AUDITS = ['SciCert.BoundedIIDInput.exact_witness', 'SciCert.BoundedIIDInput.conclusion']
MODULES = PARAMETER_MODULES + ['SciCert.Wire.' + name for name in [
    'StrictJson', 'FormalGrammar', 'GrammarLemmas', 'ParserSoundness',
    'RecursiveSoundness', 'ResourceSoundness', 'RationalText', 'Fields',
]] + ['SciCert.Statistics.BoundedIIDSource']
METHOD_AUDITS = PARAMETER_METHOD_AUDITS + [
    'SciCert.Wire.Grammar.decoder_sound',
    'SciCert.Statistics.BoundedIIDSource.rational_has_text_meaning',
    'SciCert.Statistics.BoundedIIDSource.decodeBytes_sound',
    'SciCert.Statistics.BoundedIIDSource.OriginalCertificate.source_meaning',
    'SciCert.Statistics.BoundedIIDSource.meaning_coverage',
    'SciCert.Statistics.BoundedIIDSource.OriginalCertificate.sound',
]
INPUT_AUDITS = ['SciCert.BoundedIIDInput.' + name for name in [
    'exact_witness', 'source_packet', 'source_request', 'original_meaning', 'conclusion',
]]


def replay(packet, request, installation, proof_source=None, budget=None):
    require(isinstance(installation, LeanInstallation), 'UNSUPPORTED_LEAN_BACKEND')
    budget = budget or Budget()
    packet = packet if type(packet) is bytes else canonical(packet, budget.limits)
    request = request if type(request) is bytes else canonical(request, budget.limits)
    require(len(packet) <= 8192 and len(request) <= 8192, 'BYTE_LIMIT')
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix='scicert-bounded-iid-proof-') as folder:
            return replay(packet, request, installation, Path(folder)/'Certificate.lean', budget)
    certificate = verify_certificate(packet, requested_claim=request, budget=budget)
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(installation, MODULES, METHOD_AUDITS, INPUT_AUDITS,
        render_source_certificate(certificate, packet, request, budget.limits), proof_source, budget,
        helpers=[Path(__file__), PACKAGE/'evidence/bounded_iid.py'])
    return {
        'format': 'scicert-bounded-iid-kernel-replay/0.2',
        **evidence,
        'universal_conditional_coverage': True,
        'claim': certificate.claim(), 'source_sha256': certificate.source_sha256,
        'claim_sha256': certificate.claim_sha256, 'request_sha256': raw_digest(request),
        'conditional_on': certificate.as_dict()['conditional_on'],
        'numeric_witness': certificate.as_dict(),
        'kernel_json_source_correspondence_established': True,
        'kernel_separate_request_correspondence_established': True,
        'primitive_input_capture_in_host_tcb': True,
        'json_parameter_interpretation_in_host_tcb': False,
        'host_bridge': 'Host captures primitive packet/request bytes, measures identities and supplies the owned byte-literal template. JSON, rational text and claim correspondence are checked independently inside Lean.',
        'actual_study_sampling_established': False, 'numerical_accuracy_established': False,
        'physical_qualification_established': False, 'production_admitted': False,
    }

