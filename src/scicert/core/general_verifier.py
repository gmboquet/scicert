"""Unified public verification for owned general certificate documents."""
from __future__ import annotations

from collections.abc import Mapping
from contextlib import nullcontext
from fractions import Fraction
from typing import Any

from .codec import canonical, ingress, raw_digest
from .budget import Budget
from .errors import require
from .proof_program import FORMAT as PROOF_FORMAT, elaborate as elaborate_proof
from ..frontend.model_graph import FORMAT as MODEL_GRAPH_FORMAT, PROFILE as MODEL_GRAPH_PROFILE, verify as verify_model_graph
from .scientific_transport import (
    PUBLIC_AFFINE_TARGET_SET_FORMAT, PUBLIC_AFFINE_TARGET_SET_PROFILE,
    verify_affine_target_transport, verify_transport,
)
from .temporal_target_kernel import (
    CERTIFICATE_FORMAT as TEMPORAL_TARGET_FORMAT,
    NATIVE_PROFILE as TEMPORAL_TARGET_PROFILE,
    replay_temporal_target,
)
from .assemblage_likelihood_kernel import (
    CERTIFICATE_FORMAT as ASSEMBLAGE_LIKELIHOOD_FORMAT,
    NATIVE_PROFILE as ASSEMBLAGE_LIKELIHOOD_PROFILE,
    replay_assemblage_likelihood,
)
from .native_evidence_graph import (
    FORMAT as NATIVE_GRAPH_FORMAT, PROFILE as NATIVE_GRAPH_PROFILE,
    verify_native_graph,
)
from ..evidence.quantitative_validation import (
    evaluate_interval_validation, evaluate_real_validation, evaluate_validation,
)
from ..evidence.discrepancy_transfer import (
    PROFILE as DISCREPANCY_TRANSFER_PROFILE, REPORT as DISCREPANCY_TRANSFER_FORMAT,
    prepare_original_discrepancy_transfer,
)
from ..evidence.calibration_prediction_composition import (
    PROFILE as CALIBRATION_PREDICTION_PROFILE, REPORT as CALIBRATION_PREDICTION_FORMAT,
    prepare_original_calibration_prediction,
)
from ..evidence.shared_systematic_consistency import (
    PROFILE as SHARED_SYSTEMATIC_PROFILE, REPORT as SHARED_SYSTEMATIC_FORMAT,
    prepare_original_shared_systematic,
)
from ..evidence.statistical_procedures import (
    ADAPTIVE_FORMAT, verify_adaptive_composition, verify_procedure,
)
from ..evidence.finite_stopping import (
    FORMAT as FINITE_STOPPING_FORMAT, PROFILE as FINITE_STOPPING_PROFILE, verify_finite_stopping,
)
from ..evidence.bounded_iid import verify_certificate as verify_bounded_iid
from ..evidence.observation_score import (
    FORMAT as OBSERVATION_SCORE_FORMAT, PROFILE as OBSERVATION_SCORE_PROFILE, evaluate_observation_score,
)
from ..evidence.polynomial_ouq import (
    FORMAT as POLYNOMIAL_OUQ_FORMAT, PROFILE as POLYNOMIAL_OUQ_PROFILE, verify_polynomial_ouq,
)
from ..evidence.proxy_dependence import PROXY_DEPENDENCE_FORMAT, verify_proxy_dependence
from ..evidence.chronology_inference import CHRONOLOGY_INFERENCE_FORMAT, verify_chronology_inference
from ..evidence.historical_uq import HISTORICAL_UQ_FORMAT, verify_historical_uq
from ..evidence.chronology_observations import CHRONOLOGY_OBSERVATIONS_FORMAT, verify_chronology_observations
from ..evidence.fossil_observations import FOSSIL_OBSERVATIONS_FORMAT, verify_fossil_observations
from ..evidence.joint_discrepancy import (
    FORMAT as JOINT_DISCREPANCY_FORMAT, PROFILE as JOINT_DISCREPANCY_PROFILE, verify_joint_discrepancy,
)
from ..evidence.historical_identification import HISTORICAL_IDENTIFICATION_FORMAT, verify_historical_identification
from ..evidence.scientific_chain import SCIENTIFIC_CHAIN_FORMAT, verify_scientific_chain
from ..evidence.scientific_chain_replay import (
    FORMAT as SCIENTIFIC_REPLAY_FORMAT, PROFILE as SCIENTIFIC_REPLAY_PROFILE,
    verify_scientific_replay,
)
from ..evidence.uq_certificates import REQUEST_FORMAT as STRICT_UQ_REQUEST_FORMAT, verify_uq, verify_uq_source
from ..evidence.navier_stokes_stefan_validation import verify_real_verification
from ..evidence.reviewed_real_validation import (
    FORMAT as REVIEWED_REAL_VALIDATION_FORMAT, PROFILE as REVIEWED_REAL_VALIDATION_PROFILE,
    verify_reviewed_real_validation,
)
from ..numerics.dynamics_certificates import verify_coupling, verify_dynamics
from ..numerics.multirate_coupling import (
    FORCED_MULTIRATE_FORMAT, MULTIRATE_FORMAT,
    verify_forced_multirate_history, verify_multirate_coupling,
)
from ..numerics.multiscale_transfer import (
    MULTISCALE_TRANSFER_FORMAT, MULTISCALE_TRANSFER_PROFILE, verify_multiscale_transfer,
)
from ..numerics.model_reduction import REDUCED_MODEL_FORMAT, verify_model_reduction
from ..numerics.independent_producer_reference import (
    FORMAT as INDEPENDENT_PRODUCER_REFERENCE_FORMAT,
    PROFILE as INDEPENDENT_PRODUCER_REFERENCE_PROFILE,
    verify_independent_producer_reference,
)
from ..numerics.long_horizon_dynamics import LONG_HORIZON_FORMAT, NONLINEAR_HORIZON_FORMAT, verify_long_horizon_dynamics
from ..numerics.fem_certificates import verify_geometry_and_assembly
from ..numerics.fem_refinement import FEM_REFINEMENT_FORMAT, FEM_REFINEMENT_PROFILE, verify_fem_refinement
from ..numerics.fem_transfer import FEM_TRANSFER_FORMAT, FEM_TRANSFER_PROFILE, verify_fem_transfer
from ..numerics.fem_operator_transfer import FEM_OPERATOR_TRANSFER_FORMAT, FEM_OPERATOR_TRANSFER_PROFILE, verify_fem_operator_transfer
from ..numerics.fem_functional_transfer import FEM_FUNCTIONAL_TRANSFER_FORMAT, FEM_FUNCTIONAL_TRANSFER_PROFILE, verify_fem_functional_transfer
from ..numerics.fem_galerkin_transfer import FEM_GALERKIN_TRANSFER_FORMAT, FEM_GALERKIN_TRANSFER_PROFILE, verify_fem_galerkin_transfer
from ..numerics.fem_refinement_error import FEM_REFINEMENT_ERROR_FORMAT, FEM_REFINEMENT_ERROR_PROFILE, verify_fem_refinement_error
from ..numerics.fem_refinement_family import FEM_REFINEMENT_FAMILY_FORMAT, FEM_REFINEMENT_FAMILY_PROFILE, verify_fem_refinement_family
from ..numerics.fem_source import FORMAT as FEM_SOURCE_FORMAT, verify_certificate as verify_fem_source
from ..numerics.equilibrated_flux_certificates import (
    AFFINE_LOAD_FORMAT, AFFINE_LOAD_PROFILE, MIXED_BOUNDARY_FORMAT, MIXED_BOUNDARY_PROFILE,
    verify_affine_load_source, verify_equilibrated_flux, verify_mixed_boundary_source,
)
from ..numerics.equilibrated_stress_certificates import verify_equilibrated_stress
from ..numerics.interval_poisson import (
    FORMAT as INTERVAL_POISSON_FORMAT, PROFILE as INTERVAL_POISSON_PROFILE, verify_interval_poisson,
)
from ..numerics.rational import format_q
from ..numerics.solver_certificates import verify_certificate
from ..numerics.thermoelastic_certificates import verify_thermoelastic, verify_twoway_thermoelastic
from ..numerics.thermoelastic_fem_certificates import verify_thermoelastic_fem
from ..numerics.thermoelastic_elasticity_certificates import verify_thermoelastic_elasticity
from ..numerics.thermoelastic_continuum_certificates import verify_thermoelastic_continuum
from ..numerics.thermoelastic_coupled_continuum_certificates import verify_coupled_continuum
from ..numerics.thermoelastic_full_field_joint_certificates import verify_full_field_joint
from ..numerics.navier_stokes_stefan_certificates import verify_navier_stokes_stefan
from ..policy.trust_snapshot import TrustSnapshot


RESULT_FORMAT = "scicert-general-receipt/0.1"
UQ_INPUT_FORMAT = "scicert-uq-certificate/0.1"
STRICT_UQ_PROFILE = "uq-source/v2"
REQUEST_PROFILES = {UQ_INPUT_FORMAT: {STRICT_UQ_REQUEST_FORMAT: STRICT_UQ_PROFILE}}

FORMATS = {
    PROOF_FORMAT: ("proof-program/v1", elaborate_proof),
    MODEL_GRAPH_FORMAT: (MODEL_GRAPH_PROFILE, verify_model_graph),
    "scicert-solver-certificate/0.1": ("solver/v1", verify_certificate),
    "scicert-fem-certificate/0.1": ("fem-p1/v1", verify_geometry_and_assembly),
    FEM_REFINEMENT_FORMAT: (FEM_REFINEMENT_PROFILE, verify_fem_refinement),
    FEM_TRANSFER_FORMAT: (FEM_TRANSFER_PROFILE, verify_fem_transfer),
    FEM_OPERATOR_TRANSFER_FORMAT: (FEM_OPERATOR_TRANSFER_PROFILE, verify_fem_operator_transfer),
    FEM_FUNCTIONAL_TRANSFER_FORMAT: (FEM_FUNCTIONAL_TRANSFER_PROFILE, verify_fem_functional_transfer),
    FEM_GALERKIN_TRANSFER_FORMAT: (FEM_GALERKIN_TRANSFER_PROFILE, verify_fem_galerkin_transfer),
    FEM_REFINEMENT_ERROR_FORMAT: (FEM_REFINEMENT_ERROR_PROFILE, verify_fem_refinement_error),
    FEM_REFINEMENT_FAMILY_FORMAT: (FEM_REFINEMENT_FAMILY_PROFILE, verify_fem_refinement_family),
    FEM_SOURCE_FORMAT: ("fem-energy/v1", verify_fem_source),
    "scicert-equilibrated-flux-certificate/0.1": ("equilibrated-flux-p1/v1", verify_equilibrated_flux),
    "scicert-equilibrated-flux-certificate/0.2": ("equilibrated-flux-p1-tensor/v1", verify_equilibrated_flux),
    AFFINE_LOAD_FORMAT: (AFFINE_LOAD_PROFILE, verify_affine_load_source),
    MIXED_BOUNDARY_FORMAT: (MIXED_BOUNDARY_PROFILE, verify_mixed_boundary_source),
    INTERVAL_POISSON_FORMAT: (INTERVAL_POISSON_PROFILE, verify_interval_poisson),
    "scicert-equilibrated-stress-certificate/0.1": ("equilibrated-stress-p1/v1", verify_equilibrated_stress),
    "scicert-dynamics-certificate/0.1": ("dynamics/v1", verify_dynamics),
    "scicert-dynamics-certificate/0.2": ("dynamics/v2", verify_dynamics),
    "scicert-dynamics-certificate/0.3": ("dynamics/v3", verify_dynamics),
    "scicert-dynamics-certificate/0.4": ("dynamics/v4", verify_dynamics),
    "scicert-dynamics-certificate/0.5": ("dynamics/v5", verify_dynamics),
    "scicert-dynamics-certificate/0.6": ("dynamics/v6", verify_dynamics),
    "scicert-dynamics-certificate/0.7": ("dynamics/v7", verify_dynamics),
    "scicert-coupling-certificate/0.1": ("coupling/v1", verify_coupling),
    "scicert-coupling-certificate/0.2": ("coupling/v2", verify_coupling),
    MULTIRATE_FORMAT: ("coupling/v3", verify_multirate_coupling),
    FORCED_MULTIRATE_FORMAT: ("coupling/v4", verify_forced_multirate_history),
    MULTISCALE_TRANSFER_FORMAT: (MULTISCALE_TRANSFER_PROFILE, verify_multiscale_transfer),
    REDUCED_MODEL_FORMAT: ("reduction/v1", verify_model_reduction),
    INDEPENDENT_PRODUCER_REFERENCE_FORMAT: (
        INDEPENDENT_PRODUCER_REFERENCE_PROFILE, verify_independent_producer_reference,
    ),
    LONG_HORIZON_FORMAT: ("long-horizon/v1", verify_long_horizon_dynamics),
    NONLINEAR_HORIZON_FORMAT: ("long-horizon/v2", verify_long_horizon_dynamics),
    "scicert-thermoelastic-certificate/0.1": ("thermoelastic/v1", verify_thermoelastic),
    "scicert-thermoelastic-certificate/0.2": ("thermoelastic-two-way/v1", verify_twoway_thermoelastic),
    "scicert-thermoelastic-fem-certificate/0.1": ("thermoelastic-fem-two-way/v1", verify_thermoelastic_fem),
    "scicert-thermoelastic-elasticity-certificate/0.1": ("thermoelastic-elasticity-two-way/v1", verify_thermoelastic_elasticity),
    "scicert-thermoelastic-thermal-continuum-certificate/0.1": ("thermoelastic-thermal-continuum/v1", verify_thermoelastic_continuum),
    "scicert-thermoelastic-thermal-continuum-certificate/0.2": ("thermoelastic-dual-continuum/v1", verify_thermoelastic_continuum),
    "scicert-thermoelastic-coupled-continuum-certificate/0.1": ("thermoelastic-coupled-continuum/v1", verify_coupled_continuum),
    "scicert-thermoelastic-full-field-joint-certificate/0.1": ("thermoelastic-full-field-joint/v1", verify_full_field_joint),
    "scicert-navier-stokes-stefan-certificate/0.1": ("navier-stokes-stefan/v1", verify_navier_stokes_stefan),
    "scicert-navier-stokes-stefan-real-verification/0.1": ("navier-stokes-stefan-real/v1", verify_real_verification),
    REVIEWED_REAL_VALIDATION_FORMAT: (REVIEWED_REAL_VALIDATION_PROFILE, verify_reviewed_real_validation),
    "scicert-statistical-procedure/0.1": ("statistics/v1", verify_procedure),
    ADAPTIVE_FORMAT: ("adaptive-statistical-composition/v1", verify_adaptive_composition),
    FINITE_STOPPING_FORMAT: (FINITE_STOPPING_PROFILE, verify_finite_stopping),
    PROXY_DEPENDENCE_FORMAT: ("proxy-dependence/v1", verify_proxy_dependence),
    CHRONOLOGY_INFERENCE_FORMAT: ("chronology-inference/v1", verify_chronology_inference),
    HISTORICAL_UQ_FORMAT: ("historical-uq/v1", verify_historical_uq),
    CHRONOLOGY_OBSERVATIONS_FORMAT: ("chronology-observations/v1", verify_chronology_observations),
    FOSSIL_OBSERVATIONS_FORMAT: ("fossil-observations/v1", verify_fossil_observations),
    HISTORICAL_IDENTIFICATION_FORMAT: ("historical-identification/v1", verify_historical_identification),
    JOINT_DISCREPANCY_FORMAT: (JOINT_DISCREPANCY_PROFILE, verify_joint_discrepancy),
    SCIENTIFIC_CHAIN_FORMAT: ("scientific-chain/v1", verify_scientific_chain),
    SCIENTIFIC_REPLAY_FORMAT: (SCIENTIFIC_REPLAY_PROFILE, verify_scientific_replay),
    "scicert-bounded-iid/0.1": ("bounded-iid/v1", verify_bounded_iid),
    UQ_INPUT_FORMAT: ("uq/v1", verify_uq),
    POLYNOMIAL_OUQ_FORMAT: (POLYNOMIAL_OUQ_PROFILE, verify_polynomial_ouq),
    "scicert-quantitative-validation/0.1": ("validation/v1", evaluate_validation),
    OBSERVATION_SCORE_FORMAT: (OBSERVATION_SCORE_PROFILE, evaluate_observation_score),
    "scicert-real-quantitative-validation/0.1": ("real-validation/v1", evaluate_real_validation),
    "scicert-interval-quantitative-validation/0.1": (
        "interval-validation/v1", evaluate_interval_validation,
    ),
    DISCREPANCY_TRANSFER_FORMAT: (DISCREPANCY_TRANSFER_PROFILE, prepare_original_discrepancy_transfer),
    CALIBRATION_PREDICTION_FORMAT: (CALIBRATION_PREDICTION_PROFILE, prepare_original_calibration_prediction),
    SHARED_SYSTEMATIC_FORMAT: (SHARED_SYSTEMATIC_PROFILE, prepare_original_shared_systematic),
    "scicert-scientific-transport/0.1": ("transport/v1", verify_transport),
    PUBLIC_AFFINE_TARGET_SET_FORMAT: (PUBLIC_AFFINE_TARGET_SET_PROFILE, verify_affine_target_transport),
    TEMPORAL_TARGET_FORMAT: (TEMPORAL_TARGET_PROFILE, replay_temporal_target),
    ASSEMBLAGE_LIKELIHOOD_FORMAT: (
        ASSEMBLAGE_LIKELIHOOD_PROFILE, replay_assemblage_likelihood,
    ),
    NATIVE_GRAPH_FORMAT: (NATIVE_GRAPH_PROFILE, verify_native_graph),
}


def is_general_document(value: Any) -> bool:
    return type(value) is dict and type(value.get("format")) is str and value["format"] in FORMATS


def _json(value: Any) -> Any:
    if isinstance(value, Fraction):
        return format_q(value)
    if hasattr(value, "as_dict"):
        return _json(value.as_dict())
    if hasattr(value, "__dataclass_fields__"):
        return {name: _json(getattr(value, name)) for name in value.__dataclass_fields__}
    if type(value) is dict:
        return {key: _json(entry) for key, entry in value.items()}
    if type(value) in {list, tuple}:
        return [_json(entry) for entry in value]
    return value


def _require_kernel_identity(report, *, claim, source_sha256, limits, request=None,
                             claim_sha256=None, code='KERNEL_CLAIM_BINDING'):
    """Shared exact claim/raw-byte checks for owned original-source replays."""
    require(canonical(report['claim'], limits) == canonical(claim, limits)
            and report['source_sha256'] == source_sha256
            and (claim_sha256 is None or report['claim_sha256'] == claim_sha256)
            and (request is None or report['request_sha256'] == raw_digest(request)),
            code)


def _require_report_fields(report, outcome, fields, *, code='KERNEL_NUMERIC_BINDING'):
    require(all(report[key] == outcome[key] for key in fields), code)


def _require_quantitative_projection(report, outcome, document, limits):
    """Bind covariance classifications to the original measurement roles and scope."""
    code = 'KERNEL_COVARIANCE_MEASUREMENT_BINDING'
    measurements = []
    for measurement, covariance in zip(document['measurements'], outcome['covariance_checks'], strict=True):
        require(measurement['id'] == covariance['measurement_id'], code)
        measurements.append({
            'measurement_id': measurement['id'],
            'source_digest': measurement['source_digest'],
            'origin': measurement['origin'],
            'partition': measurement['partition'],
            'definiteness': covariance['definiteness'],
        })
    expected = {
        'protocol_version': document['protocol']['version'],
        'intended_use': document['protocol']['intended_use'],
        'measurements': measurements,
        'discrepancy_bound': document['discrepancy']['bound'],
        'discrepancy_threshold': document['discrepancy']['threshold'],
        **{key: outcome[key] for key in (
            'status', 'held_out_measurement_count', 'synthetic_evidence_only',
            'extrapolation_warrant_required',
        )},
    }
    require(canonical(report.get('native_result'), limits) == canonical(expected, limits), code)


def _require_uq_source_binding(report, outcome, source, request):
    """Bind the adopted mode and scope as well as the original numeric result."""
    from ..evidence import uq_certificates as uq

    mode = outcome["mode"]
    receipt, namespace, digest_field, digest, scope, theorem = {
        "forward/v2": (uq.FORWARD_REPLAY_FORMAT, "UQForwardInput", "forward_source_sha256",
                       uq.FORWARD_SOURCE_DIGEST, uq.FORWARD_KERNEL_SCOPE,
                       "forward_affine_pushforward_enclosure"),
        "continuous-posterior/v2": (uq.POSTERIOR_REPLAY_FORMAT, "UQPosteriorInput", "posterior_source_sha256",
                                    uq.POSTERIOR_SOURCE_DIGEST, uq.POSTERIOR_KERNEL_SCOPE,
                                    "posterior_expectation_transport_with_errors"),
        "robust-global-dual/v2": (uq.ROBUST_REPLAY_FORMAT, "UQRobustInput", "robust_source_sha256",
                                  uq.ROBUST_SOURCE_DIGEST, uq.ROBUST_KERNEL_SCOPE, "global_affine_dual_upper"),
    }[mode]
    code = "KERNEL_NUMERIC_BINDING"
    require(type(report) is dict, code)

    artifacts = outcome["source_artifacts"]
    affine = mode == "continuous-posterior/v2" and "realization" in artifacts[1]
    required_inputs = [f"SciCert.{namespace}.{name}"
                       for name in ("request_accepts", "original_meaning", "conclusion")]
    if mode == "forward/v2":
        required_inputs.append(f"SciCert.{namespace}.conditional_joint_failure")
        require(report.get("confidence_source_sha256") == uq.CONFIDENCE_DIGEST, code)
    if affine:
        scope = (*scope, uq.AFFINE_POSTERIOR_KERNEL_SCOPE)
        required_inputs.extend(uq.AFFINE_POSTERIOR_INPUT_AUDITS)
        require(report.get("affine_posterior_source_sha256") == uq.AFFINE_POSTERIOR_DIGEST
                and report.get("native_affine_posterior_application_established") is True, code)
    else:
        require("affine_posterior_source_sha256" not in report
                and "native_affine_posterior_application_established" not in report, code)

    def passed(audits, names):
        return type(audits) is dict and all(
            type(row := audits.get(name)) is dict and row.get("passed") is True for name in names)

    # The wire identifier includes the import module. Lean audits the declaration namespace.
    require(report.get("format") == receipt and report.get("native_mode") == mode
            and report.get(digest_field) == digest
            and outcome["theorem"] == f"{uq.TRANSPORT_MODULE}.{theorem}"
            and report.get("transport_source_sha256") == outcome["theorem_source_digest"]
            and report.get("kernel_scope") == list(scope)
            and all(report.get(field) is True for field in (
                "accepted", "kernel_checked", "per_input_kernel_proof",
                "native_original_byte_decoding_established", "native_declaration_projection_established"))
            and passed(report.get("method_audits"), [f"SciCert.UQ.{theorem}"])
            and passed(report.get("input_audits"), required_inputs), code)

    require(report.get("source_result") == outcome
            and report.get("source_sha256") == raw_digest(source)
            and report.get("request_sha256") == raw_digest(request)
            and report.get("attachment_sha256") == {entry["kind"]: entry["digest"] for entry in artifacts}
            and report.get("native_raw_sha256_computed") is False
            and report.get("host_raw_sha256_binding_in_tcb") is True
            and report.get("native_unresolved_channel_coercion") is False
            and report.get("source_mathematical_premises_established") is False
            and report.get("production_admitted") is False
            and all(report.get(field) == outcome[field]
                    for field in ("empirical_qualification", "physical_qualification", "qualification_status")), code)


def _replay_context_ingress(records, *, proof_backend, budget, expected_targets=None, expected_context=None):
    from .lean_bridge import LeanInstallation
    from .scientific_kernel import replay_declaration
    from .scientific_types import resolve_context_ingress
    from .source_correspondence import require_native_declaration_binding

    require(type(proof_backend) is LeanInstallation, "UNSUPPORTED_LEAN_BACKEND",
            "Scientific context ingress requires an approved per-input Lean installation")
    environment = proof_backend.proof_environment.identity
    compiler = proof_backend.compiler_digest

    def replay(raw, request_raw, declaration, request):
        result = replay_declaration(raw, request_raw, declaration, request, proof_backend,
                                    budget=budget)
        require_native_declaration_binding(
            result, declaration, request, environment=environment, compiler=compiler,
        )
        return result

    return resolve_context_ingress(
        records, replay=replay, expected_targets=expected_targets, expected_context=expected_context,
        limits=budget.limits,
    )


def verify_context_ingress(records, *, proof_backend=None, limits=None, expected_targets=None) -> dict[str, Any]:
    """Resolve a closed context exclusively through actual per-declaration Lean replay."""
    return _replay_context_ingress(
        records, proof_backend=proof_backend, budget=Budget(limits), expected_targets=expected_targets,
    ).receipt()


def verify_resolved_fem_request(
    records, source, request, attachments, qoi, *,
    proof_backend, expected_request, expected_ingress, expected_target,
    report=None, expected_report=None, intended_use=None, limits=None,
) -> dict[str, Any]:
    """Collect fresh evidence for the declaration context and its selected reference FEM request."""
    budget = Budget(limits)
    context = _replay_context_ingress(records, proof_backend=proof_backend, budget=budget)
    return _verify_resolved_fem_in_context(
        context, source, request, attachments, qoi,
        proof_backend=proof_backend, expected_request=expected_request, expected_ingress=expected_ingress,
        expected_target=expected_target, report=report, expected_report=expected_report,
        intended_use=intended_use, budget=budget,
    )


def _verify_resolved_fem_in_context(
    context, source, request, attachments, qoi, *, proof_backend, expected_request, expected_ingress,
    expected_target, report=None, expected_report=None, intended_use=None, budget,
):
    from .proof_program_kernel import original_root_proof, replay, require_original_evidence
    from .scientific_context import (
        prepare_resolved_fem_request, require_resolved_fem_scope, resolved_fem_context_pins,
    )

    prepared = prepare_resolved_fem_request(
        source, request, attachments, context, qoi,
        expected_request=expected_request, expected_ingress=expected_ingress, expected_target=expected_target,
        report=report, expected_report=expected_report, budget=budget,
    )
    scope = prepared['scope']
    goal = ingress(request, budget.limits)
    evidence = replay(source, request, attachments, proof_backend, budget=budget)
    code = 'SCIENTIFIC_FEM_REFERENCE_REPLAY'
    require_original_evidence(evidence, installation=proof_backend, code=code)
    _require_kernel_identity(
        evidence, claim=goal['claim'], source_sha256=scope['source'], limits=budget.limits,
        request=request, claim_sha256=raw_digest(canonical(goal['claim'], budget.limits)), code=code,
    )
    require(evidence.get('root') == goal['expected']
            and evidence.get('assumptions') == sorted(ref['digest'] for ref in goal['assumptions']), code)
    require_resolved_fem_scope(evidence, scope, code)
    result = {
        'format': 'scicert-resolved-fem-correspondence-replay/1',
        'status': 'OPEN',
        'correspondence_request': prepared,
        'context_receipt': context.receipt(),
        'reference_kernel_evidence': evidence,
        'reference_root_proof': original_root_proof(evidence),
    }
    if intended_use is not None:
        from ..policy.resolved_fem_requirement import assess

        originals = resolved_fem_context_pins(result['context_receipt'])
        originals.update(row['sha256'] for row in ingress(source, budget.limits)['attachments'])
        originals.update((scope['source'], scope['request'], scope['ingress'], scope['context']))
        result['intended_use_decision'] = assess(
            prepared, evidence, intended_use, original_dependencies=originals, budget=budget,
        )
    return result


def _replay_strict_uq(source, request, attachments, outcome, proof_backend, budget):
    from .lean_bridge import LeanInstallation
    from ..evidence.uq_certificates import replay_uq_forward_source, replay_uq_posterior_source, replay_uq_robust_source

    require(type(proof_backend) is LeanInstallation, 'UNSUPPORTED_LEAN_BACKEND')
    methods = {
        'forward/v2': replay_uq_forward_source,
        'continuous-posterior/v2': replay_uq_posterior_source,
        'robust-global-dual/v2': replay_uq_robust_source,
    }
    require(outcome['mode'] in methods, 'UNSUPPORTED_UQ_NATIVE_MODE',
            'Owned native UQ replay supports the three strict UQ modes')
    result = _json(methods[outcome['mode']](
        source, requested_claim=request, attachments=attachments, installation=proof_backend, budget=budget,
    ))
    _require_uq_source_binding(result, outcome, source, request)
    return result


def verify_general(
    document: dict[str, Any], *,
    proof_backend=None,
    limits=None,
    source_bytes: bytes | None = None,
    requested_claim=None,
    admitted_profiles: frozenset[str] = frozenset(),
    trust_snapshot: TrustSnapshot | None = None,
    now: int | None = None,
    max_age: int = 0,
    attachments=None,
    environment_approval=None,
    fem_intended_uses=None,
) -> dict[str, Any]:
    require(is_general_document(document), "UNSUPPORTED_PROFILE")
    profile, checker = FORMATS[document["format"]]
    budget = Budget(limits)
    source = canonical(document, budget.limits) if source_bytes is None else source_bytes
    require(type(source) is bytes and
            canonical(ingress(source, budget.limits), budget.limits) == canonical(document, budget.limits),
            'SOURCE_DOCUMENT_MISMATCH')
    require(checker is verify_model_graph or environment_approval is None,
            'UNSUPPORTED_PROFILE_APPROVAL')
    require(checker is verify_native_graph or fem_intended_uses is None, 'UNSUPPORTED_PROFILE_REQUEST')
    if checker is verify_model_graph:
        require(attachments is None, 'UNSUPPORTED_MODEL_GRAPH_ATTACHMENTS')
        outcome = checker(source, requested_claim, approval=environment_approval,
                          proof_backend=proof_backend, budget=budget)
    elif checker is elaborate_proof:
        from .proof_program import outcome as proof_outcome, root_obligations
        program = elaborate_proof(source, requested_claim, attachments, budget)
        outcome = proof_outcome(program,budget)
        if proof_backend is not None:
            from .proof_program_kernel import original_root_proof, replay, require_original_evidence
            report = replay(source, program.request, attachments, proof_backend, budget=budget)
            require_original_evidence(report, installation=proof_backend)
            goal = program.goal()
            _require_kernel_identity(
                report, claim=goal['claim'], source_sha256=raw_digest(source), limits=budget.limits,
                request=program.request, claim_sha256=raw_digest(canonical(goal['claim'], budget.limits)),
            )
            require(report.get('root') == goal['expected']
                    and report['assumptions'] == list(program.effects)
                    and report['validation_assumptions'] == list(program.validation_assumptions)
                    and report.get('validation_checks', []) == outcome.get('validation_checks', [])
                    and report.get('dependencies') == outcome['dependencies']
                    and report.get('root_semantic_conditions') == outcome['root_semantic_conditions']
                    and report.get('statistical_semantic_conditions') == outcome['statistical_semantic_conditions'],
                    'KERNEL_CLAIM_BINDING')
            if 'uniform_bounds' in outcome:
                require(all(outcome[key] == report[key] for key in ['uniform_bounds','output_dimension',
                    'output_type','model_family_identity','uniform_numerical_accuracy_established','root_semantic_conditions']),
                    'KERNEL_NUMERIC_BINDING')
            if 'measurement_calculation' in outcome:
                require(outcome['measurement_calculation']==report['measurement_calculation'],'KERNEL_NUMERIC_BINDING')
            if 'display_unit' in outcome:
                require(all(outcome[key]==report[key] for key in ['display_unit','display_radius','radius_type']),
                        'KERNEL_NUMERIC_BINDING')
            if 'conformal_cutoff' in outcome:
                require(outcome['conformal_cutoff']==report['conformal_cutoff'],'KERNEL_NUMERIC_BINDING')
            if 'sampling_law' in outcome:
                require(all(outcome[key]==report[key] for key in ['sampling_law','target_identity',
                    'mathematical_sampling_conditions_discharged','acquisition_law_conformance_established']),
                    'KERNEL_CLAIM_BINDING')
            if 'fem_mean' in outcome:
                require(canonical(outcome['fem_mean'], budget.limits) == canonical(report['fem_mean'], budget.limits)
                        and all(outcome.get(key) == report.get(key) for key in [
                            'target_identity', 'canonical_law_identity', 'root_semantic_conditions',
                            'acquisition_law_conformance_established', 'actual_study_sampling_established',
                            'realized_target_membership_established',
                        ]),
                        'KERNEL_NUMERIC_BINDING')
                for key in ['conditional_fem_mean_theorem_established','canonical_fem_mean_coverage_established',
                            'mathematical_sampling_conditions_discharged']:
                    outcome[key]=report[key]
            if 'fem_integral' in outcome:
                require(canonical(outcome['fem_integral'],budget.limits)==canonical(report['fem_integral'],budget.limits),
                        'KERNEL_NUMERIC_BINDING')
                outcome.update(uniform_integral_output_established=report['uniform_integral_output_established'],
                               uniform_numerical_accuracy_established=report['uniform_numerical_accuracy_established'])
            if 'fem_family' in outcome:
                require(canonical(outcome['fem_family'],budget.limits)==canonical(report['fem_family'],budget.limits),
                        'KERNEL_NUMERIC_BINDING')
                outcome.update(uniform_pde_energy_established=report['uniform_pde_energy_established'],
                               uniform_numerical_accuracy_established=report['uniform_numerical_accuracy_established'])
            if 'unit_scale' in outcome:
                require(canonical(outcome['unit_scale'],budget.limits)==canonical(report['unit_scale'],budget.limits)
                        and outcome['target_identity']==report['target_identity'] and
                        outcome['physical_unit_calibration_established']==report['physical_unit_calibration_established'],
                        'KERNEL_NUMERIC_BINDING')
                outcome['unit_scale_bounds_established']=report['unit_scale_bounds_established']
            if 'unit_fem_mean' in outcome:
                require(canonical(outcome['unit_fem_mean'],budget.limits)==canonical(report['unit_fem_mean'],budget.limits)
                        and all(outcome[key]==report[key] for key in ['target_identity','reference_target_identity',
                            'physical_unit_calibration_established','physical_coordinate_correspondence_established',
                            'converted_center_enclosure_established','floating_execution_established',
                            'actual_study_sampling_established','realized_target_membership_established']),
                        'KERNEL_NUMERIC_BINDING')
                for key in ['scientific_reference_context_established','unit_scale_bounds_established',
                    'unit_reading_coverage_established','reference_mean_theorems_established','uniform_pde_energy_established',
                    'uniform_integral_output_established','uniform_numerical_accuracy_established',
                    'mathematical_sampling_conditions_discharged']:
                    outcome[key]=report[key]
            if 'typed_fem' in outcome:
                require(canonical(outcome['typed_fem'],budget.limits)==canonical(report['typed_fem'],budget.limits)
                        and outcome['target_identity']==report['target_identity'] and
                        all(outcome[key]==report[key] for key in ['physical_coordinate_correspondence_established',
                            'physical_qualification_established','floating_execution_established',
                            'actual_study_sampling_established','realized_target_membership_established']),
                        'KERNEL_NUMERIC_BINDING')
                for key in ['scientific_reference_context_established','uniform_pde_energy_established',
                    'uniform_integral_output_established','uniform_numerical_accuracy_established',
                    'typed_numerical_statistical_composition_established']:
                    outcome[key]=report[key]
                if program.goal()['claim']['profile']=='fem-typed-mean/v1':
                    for key in ['conditional_fem_mean_theorem_established','canonical_fem_mean_coverage_established',
                        'mathematical_sampling_conditions_discharged']:
                        outcome[key]=report[key]
            if 'risk_budget' in outcome:
                require(all(outcome[k]==report[k] for k in ['risk_budget','report_coverage_risk','canonical_faulty_coverage_established','actual_failure_rates_established']),'KERNEL_NUMERIC_BINDING')
            if 'importance_event_report' in outcome:
                require(all(outcome[k]==report[k] for k in ['importance_event_report',
                    'canonical_importance_coverage_established','numerical_event_enclosures_established',
                    'actual_proposal_sampling_established','observed_record_acquisition_established',
                    'floating_execution_established','realized_target_membership_established','output_type']),
                    'KERNEL_NUMERIC_BINDING')
            if 'input_bridge' in outcome:
                require(all(outcome[key]==report[key] for key in
                    ['input_bridge','canonical_quantized_coverage_established']),'KERNEL_NUMERIC_BINDING')
            if 'observed_mean_report' in outcome:
                require(all(outcome[key]==report[key] for key in ['observed_mean_report',
                    'observed_record_arithmetic_established','application_conditions']), 'KERNEL_NUMERIC_BINDING')
            outcome.update(kernel_checked=True, kernel_evidence=report,
                           original_root_proof=original_root_proof(report),
                           source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
        outcome['open_obligations'] = root_obligations(outcome)
    elif checker is verify_fem_source:
        certificate = checker(source, requested_claim=requested_claim, budget=budget)
        outcome = certificate.outcome()
        outcome.update(kernel_claim=certificate.claim(), request_supplied_by_caller=requested_claim is not None)
        if proof_backend is not None:
            from .fem_kernel import replay
            report = replay(source, certificate.request, proof_backend, budget=budget)
            require(canonical(report['claim'], budget.limits) == canonical(certificate.claim(), budget.limits)
                    and report['source_sha256'] == certificate.source_sha256
                    and report['claim_sha256'] == certificate.claim_sha256
                    and report['request_sha256'] == raw_digest(certificate.request)
                    and report['dimension'] == certificate.dimension
                    and all(report[key] == outcome[key] for key in
                            ['residual_squared', 'energy_majorant_squared', 'requested_energy_radius']),
                    'KERNEL_CLAIM_BINDING')
            outcome.update(kernel_checked=True, kernel_evidence=report, continuum_error_established=True,
                           kernel_checked_scope=report['kernel_scope'],
                           source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
    elif checker is verify_bounded_iid:
        certificate = checker(source, requested_claim=requested_claim, budget=budget)
        outcome = certificate.as_dict()
        outcome['request_supplied_by_caller'] = requested_claim is not None
        if proof_backend is not None:
            from .bounded_iid_kernel import replay
            request = (requested_claim if type(requested_claim) is bytes else
                       canonical(certificate.claim() if requested_claim is None else requested_claim, budget.limits))
            report = replay(source, request, proof_backend, budget=budget)
            require(canonical(report['claim'], budget.limits) == canonical(certificate.claim(), budget.limits)
                    and report['source_sha256'] == certificate.source_sha256
                    and report['claim_sha256'] == certificate.claim_sha256, 'KERNEL_CLAIM_BINDING')
            outcome.update(kernel_checked=True, kernel_evidence=report,
                           source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
    elif (checker is verify_equilibrated_flux and
          document['format'] == 'scicert-equilibrated-flux-certificate/0.2' and
          (requested_claim is not None or proof_backend is not None)):
        from ..numerics.fem_source import verify_tensor_source_certificate
        require(requested_claim is not None or proof_backend is None,
                'TENSOR_SOURCE_REQUEST_REQUIRED',
                'Bounded SPD native replay requires a separate original request')
        certificate = verify_tensor_source_certificate(
            source, requested_claim=requested_claim, budget=budget)
        outcome = certificate.outcome()
        outcome.update(kernel_claim=certificate.claim(),
                       request_supplied_by_caller=requested_claim is not None,
                       native_original_byte_closure_established=False)
        if proof_backend is not None:
            from .fem_kernel import replay_tensor_source
            report = replay_tensor_source(source, certificate.request, proof_backend, budget=budget)
            _require_kernel_identity(
                report, claim=certificate.claim(), source_sha256=certificate.source_sha256,
                claim_sha256=certificate.claim_sha256, request=certificate.request,
                limits=budget.limits)
            _require_report_fields(
                report, outcome, ['residual_squared', 'material_coercivity_lower',
                                  'requested_energy_error_bound'],
                code='KERNEL_CLAIM_BINDING')
            outcome.update(kernel_checked=True, kernel_evidence=report,
                           native_finite_spd_rt0_replay_established=True,
                           continuum_error_established=False, uniform_family_established=False,
                           uniform_integral_output_established=False,
                           native_original_byte_closure_established=False,
                           kernel_checked_scope=report['kernel_scope'],
                           source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
    elif checker is verify_affine_load_source:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        require(attachments is None, 'UNSUPPORTED_AFFINE_LOAD_ATTACHMENTS')
        outcome = checker(source, requested_claim=requested_claim, budget=budget)
    elif checker in (verify_finite_stopping, verify_interval_poisson, verify_mixed_boundary_source):
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        require(attachments is None, 'UNSUPPORTED_PROFILE_ATTACHMENTS')
        outcome = checker(source, requested_claim=requested_claim, budget=budget)
    elif checker is verify_procedure:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_STATISTICAL_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            require(document['procedure']['method'] == 'measurable-joint-calibration/v1',
                    'UNSUPPORTED_LEAN_BACKEND',
                    'Only the bounded measurable-joint-calibration wrapper has native replay')
            from ..evidence.joint_procedure_kernel import replay_joint_procedure
            report = replay_joint_procedure(source, proof_backend, budget=budget)
            composition = document['premises']['composition']
            _require_kernel_identity(
                report, claim=composition['claim'], source_sha256=raw_digest(source),
                request=canonical(composition['claim'], budget.limits), limits=budget.limits)
            require(report['native_profile'] ==
                    'bounded-canonical-continuous-joint-procedure-wrapper/v1'
                    and report['composition_source_sha256'] == outcome['composition_source_sha256']
                    and report['procedure_source_sha256'] == document['procedure']['source_digest']
                    and report['theorem_profile'] == document['procedure']['theorem_profile']
                    and report['measurable_space'] == document['law']['parameter_space']
                    and report['stopping'] == document['execution']['stopping']
                    and report['selection_family'] == document['execution']['selection_family']
                    and report['numerical_failure'] == document['execution']['numerical_failure']
                    and report['kernel_wrapper_coverage_authority'] is False,
                    'KERNEL_CLAIM_BINDING')
            _require_report_fields(
                report, outcome, ['study_sampling', 'risk_total', 'joint_coverage_lower_bound'],
                code='KERNEL_CLAIM_BINDING')
            _require_report_fields(
                report, {
                    'statistical_risk': document['risk']['statistical'],
                    'numerical_risk': document['risk']['numerical'],
                    'execution_failure_risk': document['risk']['failure'],
                    'selection_risk': document['risk']['selection'],
                }, ['statistical_risk', 'numerical_risk', 'execution_failure_risk', 'selection_risk'],
                code='KERNEL_CLAIM_BINDING')
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                resolution='NATIVE_REPLAY_CHECKED',
                coverage_scope='MODEL_CONDITIONAL_JOINT_COVERAGE_NATIVE_REPLAY_CHECKED',
                open_obligations=[
                    'Resolve the measurable law, stopping, selection, prediction and execution-failure premises; model-conditional coverage does not establish empirical risk.',
                ],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
        # Other statistical declarations remain host-only even when a backend is
        # supplied; the bounded wrapper gains no empirical or admission authority.
    elif checker is verify_adaptive_composition:
        require(attachments is None, 'UNSUPPORTED_ADAPTIVE_ATTACHMENTS')
        outcome = checker(source, requested_claim=requested_claim, budget=budget)
        outcome['request_supplied_by_caller'] = requested_claim is not None
        if proof_backend is not None:
            from ..evidence.statistical_procedures import replay_adaptive_composition
            request = (requested_claim if type(requested_claim) is bytes else
                       canonical(outcome['claim'] if requested_claim is None else
                                 requested_claim, budget.limits))
            report = replay_adaptive_composition(source, request, proof_backend, budget=budget)
            _require_kernel_identity(
                report, claim=outcome['claim'], source_sha256=raw_digest(source),
                request=request, limits=budget.limits)
            require(report['native_source_sha256'] == outcome['native_source_sha256']
                    and report['native_profile'] == 'bounded-canonical-continuous-adaptive-composition/v1',
                    'KERNEL_CLAIM_BINDING')
            _require_report_fields(
                report, outcome, ['selection_risk', 'prediction_risk', 'execution_failure_risk',
                                  'terminal_risk', 'joint_coverage_lower_bound'],
                code='KERNEL_CLAIM_BINDING')
            outcome.update(kernel_checked=True, kernel_evidence=report,
                           resolution='NATIVE_REPLAY_CHECKED',
                           source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
        # Native replay changes no admission or qualification decision. The
        # bounded canonical continuous profile and all empirical limits remain
        # explicit in the attached evidence.
    elif checker is verify_proxy_dependence:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_PROXY_DEPENDENCE_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            from ..evidence.distribution import replay_proxy_dependence_outcome
            outcome = replay_proxy_dependence_outcome(
                source, outcome, proof_backend, budget)
        # Only the bounded three-record reference has native semantics. Other
        # host-valid identities and re-encoded replications never fall back.
    elif checker is verify_multiscale_transfer:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_MULTISCALE_ATTACHMENTS')
        outcome = _json(checker(document, budget=budget))
        if proof_backend is not None:
            from .multiscale_kernel import NATIVE_PROFILE, replay
            report = replay(source, proof_backend, budget=budget)
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] == NATIVE_PROFILE,
                    'KERNEL_NUMERIC_BINDING')
            _require_report_fields(
                report, outcome, ['component_facets', 'exchanges_checked'],
                code='KERNEL_NUMERIC_BINDING')
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_original_byte_multiscale_replay_established=True,
                native_exact_overlap_geometry_replay_established=True,
                native_complete_facet_partition_replay_established=True,
                native_local_mass_energy_closure_replay_established=True,
                native_component_budget_replay_established=True,
                integrated_fluxes_pde_derived=False,
                general_fem_closure_established=False,
                continuum_conservation_established=False,
                empirical_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False,
                not_established=[
                    'public registry admission' if entry ==
                    'public registry admission or original-byte native replay' else entry
                    for entry in outcome['not_established']
                ])
    elif checker is verify_forced_multirate_history:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_MULTIRATE_ATTACHMENTS')
        raw_outcome = checker(document)
        outcome = _json(raw_outcome)
        if proof_backend is not None:
            from .multirate_kernel import (
                FORCED_NATIVE_PROFILES, forced_host_claim, replay_forced,
            )
            report = replay_forced(source, proof_backend, budget=budget)
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] in FORCED_NATIVE_PROFILES and
                    report['claim'] == forced_host_claim(document, raw_outcome),
                    'KERNEL_NUMERIC_BINDING')
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_original_byte_forced_multirate_replay_established=True,
                native_forcing_recurrence_replay_established=True,
                native_output_interval_replay_established=True,
                native_output_tolerance_replay_established=True,
                native_variable_ratio_two_stage_forced_replay_established=report[
                    'native_variable_ratio_two_stage_forced_replay_established'],
                native_replay={
                    'status': 'NATIVE_REPLAY_CHECKED', 'established': True,
                    'profile': report['native_profile'],
                    'scope': report['kernel_scope'],
                },
                not_established=[entry for entry in outcome['not_established']
                                 if entry != 'native_original_byte_forced_multirate_replay'],
                general_solving_established=False,
                empirical_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif checker is verify_multirate_coupling:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_MULTIRATE_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            from .multirate_kernel import NATIVE_PROFILES, host_claim, replay
            report = replay(source, proof_backend, budget=budget)
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] in NATIVE_PROFILES and
                    report['claim'] == host_claim(document, outcome),
                    'KERNEL_NUMERIC_BINDING')
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_original_byte_multirate_replay_established=True,
                native_stage_equations_replay_established=True,
                native_continuous_defect_replay_established=True,
                native_declared_defect_roundoff_replay_established=True,
                native_gronwall_replay_established=True,
                native_bounded_trajectory_replay_established=True,
                native_variable_ratio_two_stage_replay_established=report[
                    'native_variable_ratio_two_stage_replay_established'],
                stiff_convergence_established=False,
                empirical_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif (checker is verify_dynamics and
          document['format'] == 'scicert-dynamics-certificate/0.6'):
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_DYNAMICS_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            from .dynamics_kernel import NATIVE_PROFILES, replay
            report = replay(source, proof_backend, budget=budget)
            stage = outcome['stage_bounds'][0]
            final_stage = outcome['stage_bounds'][-1]
            component_bounds = [[half[0] for half in component]
                                for component in stage['component_half_defects']]
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] in NATIVE_PROFILES and
                    report['midpoint'] == stage['midpoint'] and
                    report['next_state'] == stage['state'] and
                    report['midpoint_equation_residuals'] == stage['midpoint_equation_residuals'] and
                    report['next_equation_residuals'] == stage['next_equation_residuals'] and
                    report['component_half_defect_bounds'] == component_bounds and
                    report['actual_defect'] == stage['actual_defect'] and
                    report['domain_lipschitz'] == outcome['domain_lipschitz'] and
                    report['growth_enclosure'] == outcome['growth_enclosure'] and
                    report['trajectory_error'] == outcome['trajectory_error'] ==
                        final_stage['accumulated_error'],
                    'KERNEL_NUMERIC_BINDING')
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_stage_defect_replay_established=True,
                native_full_trajectory_replay_established=report[
                    'native_full_trajectory_replay_established'],
                native_box_lipschitz_replay_established=True,
                native_gronwall_replay_established=True,
                native_one_step_error_recurrence_established=True,
                native_two_step_error_recurrence_established=report.get(
                    'native_two_step_error_recurrence_established', False),
                empirical_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif checker is verify_dynamics and document['format'] == 'scicert-dynamics-certificate/0.1':
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                'This profile has no owned per-input kernel reconstruction yet')
        outcome = _json(checker(document, budget=budget))
    elif checker is verify_polynomial_ouq:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        outcome = checker(source, request=requested_claim, attachments=attachments, budget=budget)
    elif checker is verify_uq and requested_claim is not None:
        profile = STRICT_UQ_PROFILE
        outcome = _json(verify_uq_source(source, requested_claim=requested_claim,
                                        attachments=attachments, budget=budget))
        if proof_backend is not None:
            report = _replay_strict_uq(source, requested_claim, attachments, outcome, proof_backend, budget)
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_binding='KERNEL_ORIGINAL_BYTE_DECODING_WITH_HOST_RAW_SHA256')
    elif checker is verify_joint_discrepancy:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        outcome = checker(source, request=requested_claim, attachments=attachments, budget=budget)
    elif checker is evaluate_observation_score:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                'The observation score profile has an exact host implementation')
        outcome = _json(checker(source, request=requested_claim, attachments=attachments, budget=budget))
    elif checker in (prepare_original_discrepancy_transfer, prepare_original_calibration_prediction):
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                'This original validation route has no owned kernel adapter yet')
        diagnostic = ('DISCREPANCY_TRANSFER' if checker is prepare_original_discrepancy_transfer
                      else 'CALIBRATION_PREDICTION')
        require(type(requested_claim) is bytes, diagnostic + '_REQUEST')
        require(isinstance(attachments, Mapping), diagnostic + '_ORIGINALS')
        outcome = checker(
            requested_claim, source, adopted_request_sha256=raw_digest(requested_claim),
            originals=attachments.__getitem__, budget=budget,
        )
    elif checker is prepare_original_shared_systematic:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                'The original shared-systematic route has no owned kernel adapter yet')
        require(type(requested_claim) is bytes, 'SHARED_SYSTEMATIC_REQUEST')
        outcome = checker(
            requested_claim, source, adopted_request_sha256=raw_digest(requested_claim),
            originals=attachments, budget=budget,
        )
    elif checker is evaluate_validation:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_VALIDATION_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            from .quantitative_validation_kernel import native_validation_profile, replay_quantitative_validation
            report = replay_quantitative_validation(source, proof_backend, budget=budget)
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] == native_validation_profile(document) and
                    report.get('kernel_covariance_quadratic_form_established') is True,
                    'KERNEL_CLAIM_BINDING')
            _require_report_fields(
                report, outcome,
                ['status', 'empirical_decision', 'mathematical_result',
                 'physical_qualification', 'synthetic_evidence_only',
                 'held_out_measurement_count', 'covariance_checks',
                 'extrapolation_warrant_required'])
            _require_quantitative_projection(report, outcome, document, budget.limits)
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['native_profile'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_original_byte_validation_replay_established=True,
                native_covariance_definiteness_replay_established=True,
                native_covariance_quadratic_form_established=True,
                native_discrepancy_decision_replay_established=True,
                empirical_adequacy_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif checker in (evaluate_real_validation, evaluate_interval_validation):
        if requested_claim is None:
            require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                    'Owned validation replay requires the original adopted request')
            outcome = _json(checker(document, attachments=attachments))
        else:
            from ..evidence.validation_allowances import verify_adopted_validation
            require(type(requested_claim) is bytes, 'VALIDATION_ALLOWANCE_REQUEST')
            outcome = _json(verify_adopted_validation(
                source, request=requested_claim, attachments=attachments,
                proof_backend=proof_backend, budget=budget,
            ))
            if proof_backend is not None:
                native = outcome['native_allowance_evidence']
                outcome.update(
                    kernel_checked=True, kernel_evidence=native['kernel_evidence'],
                    kernel_checked_scope=native['profile'],
                    source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING_WITH_HOST_RAW_SHA256',
                )
    elif checker is verify_historical_uq:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_HISTORICAL_UQ_ATTACHMENTS')
        outcome = _json(checker(document))
        if proof_backend is not None:
            from .historical_uq_kernel import (
                BASE_NATIVE_PROFILE, NATIVE_PROFILE, native_base_result, replay_historical_uq,
            )
            report = replay_historical_uq(source, proof_backend, budget=budget)
            continuous = outcome['continuous_reference']
            native = report['native_result']
            expected_profile = NATIVE_PROFILE if continuous is not None else BASE_NATIVE_PROFILE
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] == expected_profile, 'KERNEL_NUMERIC_BINDING')
            if continuous is None:
                require(native == native_base_result(outcome), 'KERNEL_NUMERIC_BINDING')
            else:
                require(native['analysis_state_enclosure'] == outcome['analysis_state_enclosure'] and
                        native['global_inverse_enclosure'] == outcome['global_inverse_enclosure'] and
                        native['global_prediction_enclosure'] == outcome['global_prediction_enclosure'] and
                        native['retained_histories'] == outcome['retained_histories'] and
                        native['retained_components'] == continuous['retained_components'] and
                        native['normalizer'] == continuous['normalizer'] and
                        native['model_conditional_coverage'] == continuous['model_conditional_coverage'] and
                        native['pointwise_model_conditional_coverage'] == continuous['pointwise_model_conditional_coverage'] and
                        report['native_pointwise_coverage_replay_established'] is True and
                        native['components'] == [{
                            'component_id': component['component_id'],
                            'history_id': component['history_id'],
                            'age_mode_id': component['age_mode_id'],
                            'unnormalized_mass': component['unnormalized_mass'],
                            'posterior_weight': component['posterior_weight'],
                            'age_mean': component['age_mean'],
                            'age_enclosure': component['age_enclosure'],
                            'state_mean': component['state_mean'],
                            'state_enclosure': component['state_enclosure'],
                            'inverse_enclosure': component['inverse_enclosure'],
                            'prediction_enclosure': component['prediction_enclosure'],
                            'nominal_uplift_enclosed': component['nominal_uplift_enclosed'],
                            'held_out_observation_compatible': component['held_out_observation_compatible'],
                        } for component in continuous['components']],
                        'KERNEL_NUMERIC_BINDING')
                continuous['pointwise_coverage_kernel_checked'] = True
            _require_report_fields(report, outcome, ['status', 'resolution'])
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=report['kernel_scope'],
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_profile_replay_established=True,
                native_original_byte_historical_uq_replay_established=True,
                native_base_two_history_historical_uq_replay_established=True,
                native_chronology_state_prior_integration_replay_established=True,
                native_base_inverse_prediction_enclosure_replay_established=True,
                native_affine_inverse_prediction_enclosure_replay_established=True,
                native_continuous_four_component_replay_established=(
                    report['native_continuous_four_component_replay_established']),
                native_unnormalized_mass_normalizer_coverage_replay_established=(
                    report['native_unnormalized_mass_normalizer_coverage_replay_established']),
                frequentist_or_empirical_coverage_established=False,
                actual_acquisition_independence_established=False,
                empirical_history_selection_or_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif checker is verify_historical_identification:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        transported = 'target_transport' in document
        if proof_backend is not None and not transported:
            require(attachments is None, 'UNSUPPORTED_IDENTIFICATION_ATTACHMENTS')
        if transported and proof_backend is not None:
            from ..frontend.model_graph import ModelGraphBackend
            require(isinstance(proof_backend, ModelGraphBackend), 'UNSUPPORTED_LEAN_BACKEND')
            # One locked, measured environment scope covers both common-source
            # replays and the transported certificate. Nested sessions retain
            # their fresh input proofs without repeating full inventory scans.
            environment_session = proof_backend.installation.session(budget)
        else:
            environment_session = nullcontext()
        with environment_session:
            host_outcome = checker(
                document, attachments=attachments, proof_backend=proof_backend, budget=budget)
            outcome = _json(host_outcome)
            if proof_backend is not None:
                from .historical_identification_kernel import (
                    CONTINUOUS_NESTED_REPLAY_BOUNDARY, NESTED_REPLAY_BOUNDARY, NATIVE_PROFILE,
                    TRANSPORTED_NATIVE_PROFILE, replay_historical_identification,
                )
                from .historical_uq_kernel import (
                    BASE_NATIVE_PROFILE, NATIVE_PROFILE as CONTINUOUS_UQ_NATIVE_PROFILE,
                    native_base_result, native_continuous_result,
                )
                report = replay_historical_identification(
                    source, proof_backend, budget=budget, attachments=attachments,
                    host=host_outcome)
        if proof_backend is not None:
            native = report['native_result']
            nested_host = verify_historical_uq(document['historical_uq'])
            nested_continuous = nested_host['continuous_reference'] is not None
            expected_native_profile = TRANSPORTED_NATIVE_PROFILE if transported else NATIVE_PROFILE
            expected_nested_profile = (
                CONTINUOUS_UQ_NATIVE_PROFILE if nested_continuous else BASE_NATIVE_PROFILE)
            expected_nested_boundary = (
                CONTINUOUS_NESTED_REPLAY_BOUNDARY if nested_continuous else NESTED_REPLAY_BOUNDARY)
            expected_nested_result = (native_continuous_result(nested_host) if nested_continuous
                                      else native_base_result(nested_host))
            require(report['source_sha256'] == raw_digest(source) and
                    report['native_profile'] == expected_native_profile and
                    report['target_transport_supported'] is transported and
                    report['native_target_transport_replay_established'] is transported and
                    report['nested_historical_uq_native_profile'] == expected_nested_profile and
                    report['nested_historical_uq_replay_boundary'] == expected_nested_boundary and
                    report['kernel_historical_uq_native_replay_established'] is True and
                    report['nested_chronology_native_replay_established'] is True and
                    report['nested_continuous_historical_uq_native_replay_established'] is
                        nested_continuous and
                    report['nested_continuous_component_coverage_native_replay_established'] is
                        nested_continuous and
                    report['nested_continuous_pointwise_coverage_native_replay_established'] is
                        nested_continuous and
                    native['unit_scale'] == outcome['target']['unit_scale'] and
                    native['unit_offset'] == outcome['target']['unit_offset'] and
                    native['nested_historical_uq'] == expected_nested_result and
                    (not transported or native.get('target_transport') ==
                        outcome['target_transport']) and
                    sorted(set(native['baseline_evidence_source_digests'])) ==
                        outcome['baseline_observation_source_digests'] and
                    native['claim'] == {
                        'baseline_compatible_worlds': outcome['baseline_compatible_worlds'],
                        'retained_worlds': outcome['retained_worlds'],
                        'identified_target_enclosure': outcome['identified_target_enclosure'],
                        'mechanism_selection': outcome['mechanism_selection'],
                        'target_identification': outcome['target_identification'],
                    }, 'KERNEL_NUMERIC_BINDING')
            _require_report_fields(report, outcome, ['status', 'resolution'])
            outcome.update(
                kernel_checked=True, kernel_evidence=report,
                kernel_checked_scope=expected_native_profile,
                source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
                native_profile_replay_established=True,
                native_identification_interval_retention_replay_established=True,
                native_target_mechanism_decision_replay_established=True,
                kernel_baseline_overlap_from_native_nested_enclosures_replay_established=True,
                kernel_historical_uq_native_replay_established=True,
                nested_historical_uq_native_profile=expected_nested_profile,
                nested_historical_uq_replay_boundary=expected_nested_boundary,
                nested_chronology_native_replay_established=True,
                nested_base_inverse_prediction_enclosure_native_replay_established=True,
                nested_held_out_compatibility_native_replay_established=True,
                nested_continuous_historical_uq_native_replay_established=nested_continuous,
                nested_continuous_component_retention_native_replay_established=nested_continuous,
                nested_continuous_inverse_prediction_enclosure_native_replay_established=(
                    nested_continuous),
                nested_continuous_held_out_native_replay_established=nested_continuous,
                nested_continuous_component_coverage_native_replay_established=nested_continuous,
                nested_continuous_pointwise_coverage_native_replay_established=nested_continuous,
                target_transport_supported=transported,
                native_target_transport_replay_established=transported,
                native_affine_context_and_output_maps_replay_established=transported,
                native_source_destination_membership_replay_established=transported,
                native_transport_model_roots_dimensions_replay_established=transported,
                native_transport_error_propagation_replay_established=transported,
                native_transport_authority_failure_budget_replay_established=transported,
                native_public_program_request_replay_established=transported,
                transport_membership_warrants_proved=False,
                empirical_correspondence_established=False,
                transport_establishes_empirical_authority=False,
                frequentist_or_empirical_coverage_established=False,
                continuous_posterior_coverage_established=False,
                complete_world_class_coverage_established=False,
                actual_acquisition_independence_established=False,
                empirical_causal_identification_established=False,
                empirical_history_selection_or_validation_established=False,
                physical_qualification_established=False,
                production_admitted=False)
    elif checker is replay_assemblage_likelihood:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_ASSEMBLAGE_LIKELIHOOD_ATTACHMENTS')
        require(proof_backend is not None, 'UNSUPPORTED_LEAN_BACKEND',
                'Joint-assemblage likelihood has no host-only native path; an approved Lean backend is required')
        report = checker(source, proof_backend, budget=budget)
        require(report['accepted'] is True and report['kernel_checked'] is True and
                report['source_sha256'] == raw_digest(source) and
                report['native_profile'] == ASSEMBLAGE_LIKELIHOOD_PROFILE and
                report['host_fallback_used'] is False and
                report['qualification_status'] == 'NOT_QUALIFIED',
                'KERNEL_NUMERIC_BINDING')
        outcome = {key: report[key] for key in [
            'source_sha256', 'native_profile', 'status', 'resolution', 'native_result',
        ]}
        outcome.update(
            kernel_checked=True, kernel_evidence=report,
            kernel_checked_scope=ASSEMBLAGE_LIKELIHOOD_PROFILE,
            source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
            native_original_byte_assemblage_likelihood_replay_established=True,
            native_calibrated_path_mixture_replay_established=True,
            native_censoring_unknown_semantics_replay_established=True,
            native_history_posterior_consumer_replay_established=True,
            host_only_verification='NOT_DEFINED', host_fallback_used=False,
            calibration_reference_records_replayed=False,
            calibration_confidence_bounds_recomputed=False,
            chronology_or_age_integration_replayed=False,
            field_transfer_established=False, real_observation_validation_established=False,
            empirical_adequacy_established=False, physical_qualification_established=False,
            production_admitted=False)
    elif checker is replay_temporal_target:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(attachments is None, 'UNSUPPORTED_TEMPORAL_TARGET_ATTACHMENTS')
        require(proof_backend is not None, 'UNSUPPORTED_LEAN_BACKEND',
                'Temporal-target conversion has no host-only verification path; an approved Lean backend is required')
        report = checker(source, proof_backend, budget=budget)
        require(report['accepted'] is True and report['kernel_checked'] is True and
                report['source_sha256'] == raw_digest(source) and
                report['native_profile'] == TEMPORAL_TARGET_PROFILE and
                report['source_identity'] == report['converted_identity'] ==
                    report['native_result']['identity'] and
                report['canonical_support'] == report['native_result']['canonical_support'] and
                report['host_fallback_used'] is False,
                'KERNEL_NUMERIC_BINDING')
        outcome = {key: report[key] for key in [
            'source_sha256', 'native_profile', 'source_identity', 'converted_identity',
            'canonical_support', 'destination', 'native_result',
        ]}
        outcome.update(
            kernel_checked=True, kernel_evidence=report,
            kernel_checked_scope=TEMPORAL_TARGET_PROFILE,
            source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING',
            native_original_byte_temporal_target_replay_established=True,
            host_only_verification='NOT_DEFINED', host_fallback_used=False,
            averaging_integrals_computed=False,
            physical_calibration_established=False, empirical_validity_established=False,
            physical_qualification_established=False, production_admitted=False)
    elif checker is verify_independent_producer_reference:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        outcome = _json(checker(document, attachments=attachments,
                                proof_backend=proof_backend, budget=budget))
    elif checker is verify_affine_target_transport:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        outcome = _json(checker(document, attachments=attachments, proof_backend=proof_backend,
                                budget=budget))
    elif checker is verify_native_graph:
        outcome = checker(source, attachments=attachments, proof_backend=proof_backend,
                          budget=budget, requested_claim=requested_claim,
                          trust_snapshot=trust_snapshot, now=now, max_age=max_age,
                          fem_intended_uses=fem_intended_uses)
    elif checker is verify_scientific_replay:
        outcome = checker(source, requested_claim=requested_claim, proof_backend=proof_backend,
                          attachments=attachments, budget=budget, trust_snapshot=trust_snapshot,
                          now=now, max_age=max_age)
    elif checker is verify_chronology_observations:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        if requested_claim is None:
            outcome = _json(checker(document, attachments=attachments))
        else:
            from ..evidence.registered_dated_controls import verify_registered_dated_controls
            outcome = _json(verify_registered_dated_controls(
                document, request=requested_claim, attachments=attachments, budget=budget,
            ))
    elif checker is verify_fossil_observations:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        if requested_claim is None:
            outcome = _json(checker(document, attachments=attachments))
        else:
            from ..evidence.registered_fossil_observations import verify_registered_fossil_observations
            outcome = _json(verify_registered_fossil_observations(
                document, request=requested_claim, attachments=attachments, budget=budget,
            ))
    elif checker is verify_reviewed_real_validation:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        outcome = checker(document, source=source, requested_claim=requested_claim,
                          attachments=attachments, budget=budget, trust_snapshot=trust_snapshot,
                          now=now, max_age=max_age)
    elif checker is verify_certificate:
        if proof_backend is None and requested_claim is None:
            outcome = _json(checker(document, budget=budget))
        else:
            from ..numerics.solver_source import verify_certificate as check_source
            certificate = check_source(source, requested_claim=requested_claim, budget=budget)
            outcome = certificate.outcome()
            outcome.update(kernel_claim=certificate.claim(), request_supplied_by_caller=requested_claim is not None)
            if proof_backend is not None:
                from .solver_kernel import replay
                from ..numerics.solver_certificates import IEEE_MAGNITUDE_WITNESS, IEEE_WITNESSES
                report = replay(source, certificate.request, proof_backend, budget=budget)
                host_arithmetic = outcome.get('arithmetic')
                rounding = None if host_arithmetic is None else host_arithmetic['outward_rounding']
                ieee = rounding in IEEE_WITNESSES
                magnitudes = rounding == IEEE_MAGNITUDE_WITNESS
                require(canonical(report['claim'], budget.limits) == canonical(certificate.claim(), budget.limits)
                        and report['source_sha256'] == certificate.source_sha256
                        and report['claim_sha256'] == certificate.claim_sha256
                        and report['algebraic_coordinate_radius'] == format_q(certificate.algebraic_radius)
                        and (not ieee or (
                            report['native_finite_ieee_residual_enclosure_replay_established'] is True
                            and report['host_ieee_rounding_fallback_used'] is False
                            and report['residual_upper_enclosure'] ==
                                host_arithmetic['residual_upper_enclosure']))
                        and (not magnitudes or (
                            report['native_finite_ieee_residual_magnitudes_replay_established'] is True
                            and report['residual_magnitude_enclosures'] ==
                                host_arithmetic['residual_magnitude_enclosures']
                            and report['residual_magnitude_squared_upper'] ==
                                host_arithmetic['residual_magnitude_squared_upper'])),
                        'KERNEL_NUMERIC_BINDING')
                outcome.update(kernel_checked=True, kernel_evidence=report,
                               kernel_checked_scope=report['kernel_scope'],
                               source_to_parameter_binding='KERNEL_ORIGINAL_BYTE_DECODING')
                if ieee:
                    outcome['native_finite_ieee_residual_enclosure_replay_established'] = True
                if magnitudes:
                    outcome['native_finite_ieee_residual_magnitudes_replay_established'] = True
    else:
        require(requested_claim is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND',
                'This profile has no owned per-input kernel reconstruction yet')
        outcome = _json(checker(document, attachments=attachments)
                        if checker in (verify_real_verification, verify_scientific_chain)
                        else checker(document))
    admitted = profile in admitted_profiles and checker is not verify_model_graph
    trusted = trust_snapshot is not None and now is not None and trust_snapshot.fresh(now, max_age)
    local_status = outcome.get("status", "VERIFIED")
    incomplete = local_status in {
        "CONDITIONAL", "CONDITIONAL_PROOF_GRAPH_CHECKED", "INCONCLUSIVE", "INTERNAL_ERROR", "INVALID",
        "OPEN", "REJECTED", "RESOURCE_LIMIT", "UNSUPPORTED",
    }
    receipt_status = "CONTRACT_ACCEPTED" if admitted and trusted and not incomplete else "OPEN"
    return {
        "format": RESULT_FORMAT,
        "status": receipt_status,
        "profile": profile,
        "source_digest": raw_digest(source),
        "profile_admitted": admitted,
        "trust_current": trusted,
        "trust_snapshot": None if trust_snapshot is None else trust_snapshot.identity(),
        "authority": "DEVELOPMENT_CONTRACT_ONLY",
        "mathematical_qualification": "NOT_ESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
        "kernel_checked": bool(outcome.get('kernel_checked', False)),
        "outcome": outcome,
        "diagnostics": [],
    }


def verify_question_derivation(packet: bytes, *, request: bytes, request_pin: str,
                               attachments, proof_backend=None, limits=None):
    """Reconstruct a separately selected proof root. Never import a claimant's report."""
    from .proof_program_kernel import question_root_conditions

    require(type(packet) is bytes and type(request) is bytes and raw_digest(request) == request_pin,
            'QUESTION_PROOF_REQUEST')
    document = ingress(packet, limits)
    require(type(document) is dict and document.get('format') == PROOF_FORMAT, 'QUESTION_PROOF_FORMAT')
    result = verify_general(document, source_bytes=packet, requested_claim=request,
                            attachments=attachments, proof_backend=proof_backend, limits=limits)
    return question_root_conditions(result['outcome'], source=packet, request=request,
                                    installation=proof_backend)
