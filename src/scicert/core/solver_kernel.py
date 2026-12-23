"""Owned original-byte solver proof replay through the shared kernel engine."""
from contextlib import nullcontext
from pathlib import Path
import tempfile

from .budget import Budget
from .codec import raw_digest
from .errors import VerificationError, require
from .lean_bridge import LeanInstallation, compiler_resource_exhausted
from .owned_kernel import PACKAGE, check_owned_source
from ..numerics.solver_certificates import IEEE_MAGNITUDE_WITNESS, IEEE_WITNESSES
from ..numerics.solver_source import verify_certificate, render_source_certificate


def _decisive_rejection_with_pretty_printing_resource(error):
    """Do not mistake a timeout rendering a Lean rejection for proof exhaustion."""
    if error.code != 'RESOURCE_LIMIT' or 'Tactic `decide` failed for proposition' not in error.message:
        return False
    resource_blocks = [block for block in error.message.split('\n\n')
                       if compiler_resource_exhausted(block)]
    return bool(resource_blocks) and all(
        '[Error pretty printing:' in block for block in resource_blocks)


MODULES = ['SciCert.Analysis', 'SciCert.MatrixBounds', 'SciCert.General.ApproximateInverse'] + [
    'SciCert.Wire.'+name for name in ['StrictJson','FormalGrammar','GrammarLemmas','ParserSoundness',
        'RecursiveSoundness','ResourceSoundness','RationalText','Fields']
] + ['SciCert.General.LinearSystem','SciCert.General.SolverSource']
IEEE_MODULES = MODULES+['SciCert.General.IEEEResidual','SciCert.General.SolverIEEESource']
METHOD_AUDITS = ['SciCert.General.ApproximateInverse.'+name for name in [
    'apply_defect','coordinate_error','unique_solution','affine_qoi_error']] + [
    'SciCert.Wire.Grammar.decoder_sound','SciCert.Wire.Fields.rational_has_text_meaning',
    'SciCert.Wire.Fields.decodeBytes_sound','SciCert.General.LinearSystem.numerical_sound',
    'SciCert.General.LinearSystem.claim_sound','SciCert.General.SolverSource.OriginalCertificate.source_meaning',
    'SciCert.General.SolverSource.meaning_sound','SciCert.General.SolverSource.OriginalCertificate.sound']
IEEE_METHOD_AUDITS = ['SciCert.General.SolverSource.'+name for name in [
    'IEEEOriginalCertificate.source_meaning','ieee_meaning_sound','IEEEOriginalCertificate.sound']]
INPUT_AUDITS = ['SciCert.SolverInput.'+name for name in ['numeric_witness','radius_widening',
    'source_packet','source_request','numerical_bound','original_meaning','conclusion']]
IEEE_INPUT_AUDITS = ['SciCert.SolverInput.'+name for name in ['numeric_witness','arithmetic_witness',
    'radius_widening','source_packet','source_request','numerical_bound','original_meaning','conclusion']]


def replay(packet, request, installation, proof_source=None, budget=None):
    require(isinstance(installation, LeanInstallation), 'UNSUPPORTED_LEAN_BACKEND')
    budget = budget or Budget()
    certificate = verify_certificate(packet, requested_claim=request, budget=budget)
    arithmetic = certificate.outcome().get('arithmetic')
    rounding = None if arithmetic is None else arithmetic['outward_rounding']
    ieee = rounding in IEEE_WITNESSES
    magnitudes = rounding == IEEE_MAGNITUDE_WITNESS
    temporary = tempfile.TemporaryDirectory(prefix='scicert-solver-proof-') if proof_source is None else nullcontext()
    with temporary as directory:
        destination = Path(directory)/'Certificate.lean' if proof_source is None else proof_source
        helpers = [Path(__file__), PACKAGE/'numerics/solver_source.py',
                   PACKAGE/'numerics/solver_certificates.py', PACKAGE/'numerics/inverse_certificates.py']
        if ieee:
            helpers.append(PACKAGE/'numerics/ieee.py')
        try:
            evidence = check_owned_source(installation, IEEE_MODULES if ieee else MODULES,
                METHOD_AUDITS+(IEEE_METHOD_AUDITS if ieee else []),
                IEEE_INPUT_AUDITS if ieee else INPUT_AUDITS,
                render_source_certificate(certificate, budget.limits), destination, budget, helpers=helpers)
        except VerificationError as error:
            if _decisive_rejection_with_pretty_printing_resource(error):
                raise VerificationError('INPUT_KERNEL_REJECTED', error.message) from error
            raise
    scope = ['unique-original-discrete-solution','algebraic-coordinate-radius','affine-qoi-formula',
             'requested-coordinate-bound','auxiliary-source-contract-decoding']
    if ieee:
        scope.append('finite-ieee-residual-upper-directed-rounding')
    if magnitudes:
        scope.append('finite-ieee-original-residual-magnitude-norm')
    report = {'format':'scicert-solver-kernel-replay/0.1', **evidence,
        'claim':certificate.claim(), 'source_sha256':certificate.source_sha256,
        'claim_sha256':certificate.claim_sha256, 'request_sha256':raw_digest(certificate.request),
        'algebraic_coordinate_radius':str(certificate.algebraic_radius.numerator)+'/'+str(certificate.algebraic_radius.denominator),
        'kernel_json_source_correspondence_established':True,
        'kernel_separate_request_correspondence_established':True,
        'kernel_scope':scope,
        'excluded_source_fields':[],
        'kernel_auxiliary_source_decoding_established':True,
        'kernel_auxiliary_physical_or_resource_semantics_established':False,
        'physical_error_channel_bounds_established':False,
        'physical_qualification_established':False,'production_admitted':False,
        'primitive_input_capture_in_host_tcb':True,'json_parameter_interpretation_in_host_tcb':False}
    if ieee:
        report.update(
            native_finite_ieee_residual_enclosure_replay_established=True,
            residual_upper_enclosure=arithmetic['residual_upper_enclosure'],
            host_ieee_rounding_fallback_used=False)
    if magnitudes:
        report.update(
            native_finite_ieee_residual_magnitudes_replay_established=True,
            residual_magnitude_enclosures=arithmetic['residual_magnitude_enclosures'],
            residual_magnitude_squared_upper=arithmetic['residual_magnitude_squared_upper'])
    return report
