"""Reconstruct one common original-byte proof DAG with owned leaf proofs."""
from pathlib import Path
import re
import tempfile

from .budget import Budget
from .codec import canonical, ingress, raw_digest
from .errors import require
from .lean_audit import ALLOWED
from .lean_bridge import LeanInstallation
from .owned_kernel import PACKAGE, check_owned_source
from .proof_program import elaborate, outcome
from .proof_program_source import ROOT_INPUT_AUDITS, render
from .solver_kernel import MODULES as SOLVER_MODULES, METHOD_AUDITS as SOLVER_AUDITS
from .bounded_iid_kernel import MODULES as MEAN_MODULES, METHOD_AUDITS as MEAN_AUDITS
from .fem_kernel import MODULES as FEM_MODULES, METHOD_AUDITS as FEM_AUDITS

REPLAY_FORMAT = 'scicert-proof-program-kernel-replay/0.1'


def require_original_evidence(evidence, *, installation=None, extra_audits=(),
                              code='PROOF_PROGRAM_NATIVE_EVIDENCE_REQUIRED'):
    """Require an original-root proof and bind it to the selected installation."""
    require(type(evidence) is dict and evidence.get('format') == REPLAY_FORMAT, code)
    require(all(evidence.get(field) is True for field in (
        'accepted', 'kernel_checked', 'per_input_kernel_proof',
        'kernel_json_source_correspondence_established',
        'kernel_separate_request_correspondence_established',
    )), code)
    environment = evidence.get('proof_environment')
    require(type(environment) is dict, code)
    identities = (
        evidence.get('proof_source_sha256'), evidence.get('proof_object_sha256'),
        environment.get('manifest_sha256'),
    )
    require(all(type(value) is str and re.fullmatch(r'sha256:[0-9a-f]{64}', value) for value in identities), code)
    if isinstance(installation, LeanInstallation):
        command = evidence.get('input_command')
        require(environment['manifest_sha256'] == installation.proof_environment.identity
                and type(command) is dict and command.get('compiler_sha256') == installation.compiler_digest
                and type(command.get('returncode')) is int and command['returncode'] == 0, code)
    audits = evidence.get('input_audits')
    require(type(audits) is dict, code)
    for name in (*ROOT_INPUT_AUDITS, *extra_audits):
        row = audits.get(name)
        require(type(row) is dict and row.get('printed') is True and row.get('passed') is True, code)
        axioms = row.get('axioms')
        require(type(axioms) is list and all(type(axiom) is str and axiom in ALLOWED for axiom in axioms), code)


def original_root_proof(evidence):
    """Project identities from a verified report already bound to the selected root."""
    proof = {
        'root': evidence['root'],
        'source_sha256': evidence['source_sha256'],
        'request_sha256': evidence['request_sha256'],
        'claim_sha256': evidence['claim_sha256'],
        'proof_source_sha256': evidence['proof_source_sha256'],
        'proof_object_sha256': evidence['proof_object_sha256'],
        'environment_sha256': evidence['proof_environment']['manifest_sha256'],
        'input_audits_sha256': raw_digest(canonical(evidence['input_audits'])),
    }
    command = evidence.get('input_command')
    if type(command) is dict and 'compiler_sha256' in command:
        proof['compiler_sha256'] = command['compiler_sha256']
    return proof


MODULES = list(dict.fromkeys(SOLVER_MODULES + MEAN_MODULES + FEM_MODULES + [
    "SciCert.FEM.LoadFamily","SciCert.FEM.SourceFamily","SciCert.FEM.SourceFamilyWire",
    'SciCert.Units','SciCert.Scientific.Measures','SciCert.Scientific.MeasureCalculation',
    'SciCert.Scientific.MeasureSource','SciCert.General.AffineFamily','SciCert.Statistics.AffineMean',
    'SciCert.Statistics.UnitMean',
    'SciCert.General.AffineFamilySource',
    'SciCert.Statistics.Sequential','SciCert.Statistics.SequentialPredictable',
    'SciCert.Statistics.SequentialFamily','SciCert.Statistics.SequentialSource',
    'SciCert.Statistics.Conformal','SciCert.Statistics.ConformalFamily','SciCert.Statistics.ConformalCutoff',
    'SciCert.Statistics.ConformalReport','SciCert.Statistics.ConformalSource',
    'SciCert.Statistics.UniformUnit','SciCert.Statistics.ParameterBox','SciCert.Statistics.UniformBox','SciCert.Statistics.UniformBoxSource',
    'SciCert.Statistics.MeanReport','SciCert.Statistics.MeanReportSource',
    'SciCert.Statistics.InputBridge','SciCert.Statistics.InputBridgeSource',
    'SciCert.EventBounds','SciCert.Statistics.Risk','SciCert.Statistics.FailureBudget','SciCert.Statistics.FailureBudgetSource',
    'SciCert.Statistics.StratifiedProposal','SciCert.Statistics.Importance','SciCert.Statistics.NumericalEvents',
    'SciCert.Statistics.TwoStrata','SciCert.Statistics.ImportanceEvent','SciCert.Statistics.ImportanceEventSource',
    'SciCert.FEM.IntegralOutput','SciCert.FEM.SourceIntegral','SciCert.FEM.SourceIntegralWire','SciCert.Statistics.FEMMean','SciCert.Statistics.FEMMeanSource','SciCert.Scientific.Dimensions','SciCert.Scientific.DimensionSource','SciCert.Scientific.VariationalTransport','SciCert.Scientific.FEMContext',
    'SciCert.Scientific.TypedFEM','SciCert.Scientific.TypedFEMSource',
    'SciCert.Scientific.UnitScales','SciCert.Scientific.UnitScale','SciCert.Scientific.UnitScaleSource',
    'SciCert.Scientific.UnitFEMMean','SciCert.Scientific.UnitFEMMeanSource',
    'SciCert.Proof.Logic', 'SciCert.Proof.Program', 'SciCert.Proof.Source']))
METHOD_AUDITS = list(dict.fromkeys(SOLVER_AUDITS + MEAN_AUDITS + FEM_AUDITS + [
    'SciCert.Scientific.Shared.Logic.ProofDAG.sound',
    'SciCert.Scientific.Shared.Logic.cut_preserves_self',
    'SciCert.Proof.Program.Leaf.sound', 'SciCert.Proof.Program.Checked.sound',
    'SciCert.Proof.Source.OriginalCertificate.source_meaning',
    'SciCert.Proof.Source.OriginalCertificate.sound']))
METHOD_AUDITS += ['SciCert.General.AffineFamily.'+name for name in [
    'Model.value_independent','Model.output_independent','Model.input_nonempty','claim_sound','prediction_qoi',
    'qoi_error','report_interval','normalize_sound','compatible_sound']]
METHOD_AUDITS += ['SciCert.Statistics.AffineMean.compose']
METHOD_AUDITS += ['SciCert.Statistics.AffineMean.legacy_quantity_coverage',
    'SciCert.Statistics.UnitMean.average_from_reference','SciCert.Statistics.UnitMean.compose',
    'SciCert.Scientific.MeasureCalculation.Certificate.sound']
METHOD_AUDITS += ['SciCert.Scientific.Measures.'+name for name in [
    'point_difference_translation','from_to_reference','to_from_reference','convert_preserves_reference',
    'convert_composes','rational_conversion_real','reference_difference','error_scales','operation_rational_real','infer_complete']]
METHOD_AUDITS += ['SciCert.Statistics.Sequential.'+name for name in [
    'exp_neg_bound','linear_tail','countable_risk_bound','geometric_risk','coverage','stopped_coverage',
    'kernel_variance_mono','zero_subgaussian','zero_conditional','constant_process_admissible']]
METHOD_AUDITS += ['SciCert.Statistics.SequentialPredictable.'+name for name in [
    'bit_exp_bound','telescoping_risk','sum_proxy','cumulative_positive','predictable_tail',
    'coverage','stopped_coverage','constant_process_admissible']]
METHOD_AUDITS += ['SciCert.Statistics.SequentialFamily.compose']
METHOD_AUDITS += ['SciCert.Statistics.Conformal.'+name for name in [
    'lessCount_cast','lessCount_permutation','bad_count_bound','measurable_lessCount','measurable_badEvent',
    'equal_rank_risk','rank_coverage','numerical_rank_bound','constant_exchangeable','full_set_count',
    'score_coverage','residual_error','coverage']]
METHOD_AUDITS += ['SciCert.Statistics.ConformalCutoff.'+name for name in [
    'cutoff_characterization','vector_count','vector_eq','sound','interval_characterization']]
METHOD_AUDITS += ['SciCert.Statistics.ConformalFamily.compose','SciCert.Statistics.ConformalReport.compose']
METHOD_AUDITS += ['SciCert.Statistics.UniformBox.'+name for name in [
    'measurable_input','law_nonzero','input_fixed_coordinate','law_independent',
    'basisSolution_spec','value_eq_sum','measurable_output','output_integrable',
    'mean_independent','independent_outputs','sample_expectation','compose']]
METHOD_AUDITS += ['SciCert.Statistics.MeanReport.'+name for name in [
    'measurable_predictor','average_enclosure','predicted_real','recorded_execution',
    'recorded_center','canonical_binding','conditions_of_observation_bounds','shifted_execution_rejected',
    'observed_rule','application_coverage','compose']]

METHOD_AUDITS += ['SciCert.Statistics.InputBridge.'+name for name in [
    'measurable_floor','quantize_grid','quantize_error','measurable_quantize','error_nonnegative',
    'shift_nonnegative','inflated_valid','measurable_quantizedInput','input_error','predictor_error',
    'transport_conditions','canonical_conditions','coupled_coverage','canonical_coverage','measurable_actualInputs','grid_law_coverage','compose']]

METHOD_AUDITS += ['SciCert.EventBounds.finite_union','SciCert.EventBounds.success_inclusion']
METHOD_AUDITS += ['SciCert.Statistics.Risk.'+n for n in ['union','finite_union','idempotent','transfer','selected']]
METHOD_AUDITS += ['SciCert.Statistics.FailureBudget.'+n for n in ['coverage','unit_threshold','measurable_fault','fault_risk','canonical_conditions','canonical_coverage','compose']]
METHOD_AUDITS += ['SciCert.Statistics.UniformUnit.threshold_mass']
METHOD_AUDITS += ['SciCert.Statistics.StratifiedProposal.'+n for n in ['Partition.mass_sum','proposal_probability',
    'weighted_on','weighted_integrable','weighted_measurable','weighted_mono','weighted_range','integral_weighted']]
METHOD_AUDITS += ['SciCert.Statistics.Importance.'+n for n in ['enclosed_mean','clip_probability']]
METHOD_AUDITS += ['SciCert.Statistics.NumericalEvents.'+n for n in ['flag_range','enclosure','absent','flag_measurable']]
METHOD_AUDITS += ['SciCert.Statistics.TwoStrata.'+n for n in ['measurable_cell','lower_mass','partition']]
METHOD_AUDITS += ['SciCert.Statistics.ImportanceEvent.'+n for n in ['proposal_nonnegative','proposal_normalized',
    'prediction_normalized','noise_in_cell','stratum_upper','measurable_actual','measurable_event','model_error',
    'absent_on_stratum','ratio_cast','event_support','weighted_event_range','weighted_event_enclosure','integral_flag',
    'target_support_bound','coverage','recorded_binding','record_prediction','record_cell','record_values','record_interval','compose']]

METHOD_AUDITS += ['SciCert.FEM.Source.Family.Model.input_nonempty']
METHOD_AUDITS += ['SciCert.FEM.Variational.LoadFamily.Model.target_independent', 'SciCert.FEM.Variational.LoadFamily.Model.coefficient_equation', 'SciCert.FEM.Variational.LoadFamily.Model.value_eq_sum', 'SciCert.FEM.Variational.LoadFamily.Model.error', 'SciCert.FEM.Variational.LoadFamily.Model.uniform_error', 'SciCert.FEM.Variational.LoadFamily.Model.output_eq_sum', 'SciCert.FEM.DirichletGraph.LoadFamily.basis_eq', 'SciCert.FEM.DirichletGraph.LoadFamily.problem_eq', 'SciCert.FEM.DirichletGraph.LoadFamily.actual_value_eq_sum', 'SciCert.FEM.Source.Family.Model.envelope_nonnegative', 'SciCert.FEM.Source.Family.Model.weights_bounded', 'SciCert.FEM.Source.Family.Model.coefficient_mesh', 'SciCert.FEM.Source.Family.Model.coefficient_domain', 'SciCert.FEM.Source.Family.Model.problem_coefficient', 'SciCert.FEM.Source.Family.Model.actual_combined_problem', 'SciCert.FEM.Source.Family.Model.target_independent', 'SciCert.FEM.Source.Family.Model.state_unique', 'SciCert.FEM.Source.Family.Claim.compose', 'SciCert.FEM.Source.Family.Claim.from_coefficients', 'SciCert.Proof.Program.femConjunction_get']

METHOD_AUDITS += ['SciCert.FEM.DirichletGraph.IntegralOutput.energy_norm', 'SciCert.FEM.DirichletGraph.IntegralOutput.density_slope', 'SciCert.FEM.DirichletGraph.IntegralOutput.error_from_energy', 'SciCert.FEM.DirichletGraph.IntegralOutput.output_radius', 'SciCert.FEM.MeshVariationalBridge.IntegralOutput.density_norm_sq', 'SciCert.FEM.CartesianBridge.IntegralOutput.source_inner', 'SciCert.FEM.SimplexIntegration.IntegralOutput.field_product_integral', 'SciCert.FEM.SimplexIntegration.IntegralOutput.p1_integral', 'SciCert.FEM.MeshVariationalBridge.IntegralOutput.p1_pairing', 'SciCert.FEM.Source.Integral.Claim.target_independent', 'SciCert.FEM.Source.Integral.Claim.density_norm_sq', 'SciCert.FEM.Source.Integral.Claim.candidate_coefficient', 'SciCert.FEM.Source.Integral.Claim.predictor_eq', 'SciCert.FEM.Source.Integral.Claim.compose']

METHOD_AUDITS += ['SciCert.Statistics.ParameterBox.Box.'+n for n in ['input_val','input_nonempty','measurable_input','law_nonzero','law_independent','input_fixed_coordinate','coordinate_bounded','coordinate_integrable','independent_outputs','sample_expectation']]
METHOD_AUDITS += ['SciCert.Statistics.UniformBox.shared_noise_law','SciCert.Statistics.UniformBox.shared_law']
METHOD_AUDITS += ['SciCert.Statistics.FEMMean.Claim.'+n for n in ['product_interval','predictor_interval','conditional','measurable_input','law_nonzero','law_independent','input_fixed_coordinate','target_affine','measurable_target','target_integrable','mean_independent','independent_outputs','sample_expectation','canonical']]
METHOD_AUDITS += ['SciCert.Statistics.FEMMean.BoxClaim.compose']

METHOD_AUDITS += ['SciCert.Scientific.Dimensions.embed_product', 'SciCert.Scientific.Dimensions.embed_injective', 'SciCert.Scientific.Dimensions.point_translation', 'SciCert.Scientific.Dimensions.Magnitude.sqrt_square', 'SciCert.Scientific.Dimensions.Magnitude.square_sqrt', 'SciCert.Scientific.Dimensions.Elliptic.weak_form_coherent', 'SciCert.Scientific.Dimensions.Elliptic.square_energy', 'SciCert.Scientific.Dimensions.Elliptic.output_transport_coherent', 'SciCert.Scientific.Dimensions.Elliptic.slope_square_coherent', 'SciCert.Scientific.Dimensions.thermal_energy', 'SciCert.Scientific.Dimensions.thermal_output', 'SciCert.Scientific.Dimensions.thermal_energy_is_not_an_integer_dimension', 'SciCert.Scientific.VariationalTransport.Transport.solution_iff', 'SciCert.Scientific.VariationalTransport.Transport.defined', 'SciCert.Scientific.VariationalTransport.Transport.target', 'SciCert.Scientific.VariationalTransport.Transport.target_composes', 'SciCert.Scientific.VariationalTransport.Transport.norm_error', 'SciCert.Scientific.VariationalTransport.Transport.output_error', 'SciCert.Scientific.FEMContext.target_independent', 'SciCert.Scientific.FEMContext.energy_value', 'SciCert.Scientific.FEMContext.weak_form_units', 'SciCert.Scientific.FEMContext.output_error_units', 'SciCert.Scientific.FEMContext.energy_certificate', 'SciCert.Scientific.FEMContext.integral_value', 'SciCert.Scientific.FEMContext.integral_certificate']

METHOD_AUDITS += ['SciCert.Scientific.TypedFEM.'+n for n in
                 ['IntegralClaim.compose','MeanClaim.mean_value','MeanClaim.coverage','MeanClaim.compose']]
METHOD_AUDITS += ['SciCert.Scientific.UnitScales.'+n for n in
    ['System.scale_positive','System.scale_zero','System.scale_add','System.scale_neg','System.scale_sub',
     'System.scale_twice','System.scale_half','System.energy_scale','System.output_error_scale','System.scale_nat',
     'RootWitness.scale_power','RationalSystem.actual_power','BoundCertificate.sound','reference_roundtrip',
     'reading_roundtrip','convert_composes','error_scales','BoundCertificate.error_bound','thermal_scale',
     'understated_thermal_scale_rejected','thermal_fractional_exponents_retained']]
METHOD_AUDITS += ['SciCert.Scientific.UnitScale.Claim.'+n for n in
                 ['sound','scale_positive','radius_bound','interval_inclusion','coverage_transport']]
METHOD_AUDITS += ['SciCert.Scientific.UnitFEMMean.Claim.'+n for n in
                 ['energy_bound','integral_bound','mean_integral','coverage','compose']]

def replay(packet, request, attachments, installation, proof_source=None, budget=None):
    require(isinstance(installation, LeanInstallation), 'UNSUPPORTED_LEAN_BACKEND')
    budget = budget or Budget()
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix='scicert-proof-program-') as directory:
            return replay(packet, request, attachments, installation, Path(directory)/'Certificate.lean', budget)
    program = elaborate(packet, request, attachments, budget)
    tensor_profiles = {'fem-tensor-family/v1', 'fem-tensor-integral/v1'}
    require(not any(node['claim'].get('tag') == 'atom' and node['claim'].get('profile') in tensor_profiles
                    for node in program.selection()['nodes']),
            'UNSUPPORTED_LEAN_BACKEND',
            'Tensor FEM proof graphs have common host routing but no original-byte SPD mesh/proof-program native adapter')
    frozen_outcome = canonical(outcome(program,budget),budget.limits)
    bounds = ingress(frozen_outcome,budget.limits).get('uniform_bounds')
    calculation=ingress(frozen_outcome,budget.limits).get('measurement_calculation')
    arguments=({'reported_bounds':bounds} if bounds is not None else
               {'reported_calculation':calculation} if calculation is not None else {})
    report=ingress(frozen_outcome,budget.limits)
    if 'display_unit' in report:
        arguments['reported_display']={key:report[key] for key in ['display_unit','display_radius','radius_type']}
    if 'conformal_cutoff' in report:
        arguments['reported_cutoff']=report['conformal_cutoff']
    if 'observed_mean_report' in report:
        arguments['reported_mean']=report['observed_mean_report']
    if 'input_bridge' in report:arguments['reported_bridge']=report['input_bridge']
    if 'risk_budget' in report:arguments['reported_failure']=report['risk_budget']
    if 'importance_event_report' in report:arguments['reported_importance']=report['importance_event_report']
    if 'fem_family' in report:arguments['reported_fem_family']=report['fem_family']
    if 'fem_integral' in report:arguments['reported_fem_integral']=report['fem_integral']
    if 'fem_mean' in report:arguments['reported_fem_mean']=report['fem_mean']
    if 'typed_fem' in report:arguments['reported_typed_fem']=report['typed_fem']
    if 'unit_scale' in report:arguments['reported_unit_scale']=report['unit_scale']
    if 'unit_fem_mean' in report:arguments['reported_unit_fem_mean']=report['unit_fem_mean']
    source,audits=render(program,budget.limits,**arguments)
    evidence = check_owned_source(installation, MODULES, METHOD_AUDITS, audits,
        source, proof_source, budget, helpers=[Path(__file__), PACKAGE/'core/proof_program.py',
        PACKAGE/'core/proof_program_source.py', PACKAGE/'core/graph.py', PACKAGE/'core/lean_source.py',
        PACKAGE/'numerics/solver_source.py', PACKAGE/'numerics/solver_certificates.py',
        PACKAGE/'numerics/inverse_certificates.py', PACKAGE/'evidence/bounded_iid.py',
        PACKAGE/'numerics/fem_integral.py', PACKAGE/'numerics/fem_family.py', PACKAGE/'numerics/fem_source.py', PACKAGE/'numerics/rt0_moments.py',
        PACKAGE/'numerics/affine_family.py', PACKAGE/'core/measures.py', PACKAGE/'core/scientific_context.py',
        PACKAGE/'core/dimensions.py',PACKAGE/'core/unit_scale.py',PACKAGE/'core/unit_fem_mean.py',PACKAGE/'evidence/sequential.py',
        PACKAGE/'evidence/fem_mean.py', PACKAGE/'evidence/conformal.py', PACKAGE/'evidence/uniform_box.py', PACKAGE/'evidence/mean_report.py', PACKAGE/'evidence/input_bridge.py', PACKAGE/'evidence/failure_budget.py',PACKAGE/'evidence/importance_event.py'])
    proved={}
    if 'unit_scale' in report:proved['unit_scale_bounds_established']=not program.effects
    if 'unit_fem_mean' in report:
        proved.update({key:not program.effects for key in ['scientific_reference_context_established',
            'unit_scale_bounds_established','unit_reading_coverage_established','reference_mean_theorems_established',
            'uniform_pde_energy_established','uniform_integral_output_established',
            'uniform_numerical_accuracy_established','mathematical_sampling_conditions_discharged']})
    if 'typed_fem' in report:
        mean=program.goal()['claim']['profile']=='fem-typed-mean/v1'
        proved={'scientific_reference_context_established':not program.effects,
                'uniform_pde_energy_established':not program.effects,
                'uniform_integral_output_established':not program.effects,
                'uniform_numerical_accuracy_established':not program.effects,
                'typed_numerical_statistical_composition_established':mean and not program.effects}
        if mean:
            proved.update(conditional_fem_mean_theorem_established=not program.effects,
                canonical_fem_mean_coverage_established=not program.effects,
                mathematical_sampling_conditions_discharged=not program.effects)
    if 'fem_mean' in report:
        canonical_law=program.goal()['claim']['profile']=='fem-box-mean/v1'
        proved={'conditional_fem_mean_theorem_established':not program.effects,
                'canonical_fem_mean_coverage_established':canonical_law and not program.effects,
                'mathematical_sampling_conditions_discharged':canonical_law and not program.effects}
    if 'fem_integral' in report:
        proved={'uniform_integral_output_established':not program.effects,
                'uniform_numerical_accuracy_established':not program.effects}
    if 'fem_family' in report:
        proved={'uniform_pde_energy_established':not program.effects,
                'uniform_numerical_accuracy_established':not program.effects}
    return {'format': REPLAY_FORMAT, **ingress(frozen_outcome,budget.limits), **evidence, **proved,
            'claim_sha256': raw_digest(canonical(program.goal()['claim'], budget.limits)),
            'kernel_json_source_correspondence_established': True,
            'kernel_separate_request_correspondence_established': True,
            'source_to_parameter_binding': 'KERNEL_ORIGINAL_BYTE_DECODING',
            'primitive_input_capture_in_host_tcb': True,
            'content_identity_verification_in_host_tcb': True,
            'json_parameter_interpretation_in_host_tcb': False}


def question_root_conditions(checked, *, source, request, installation):
    """Project a fresh verify_general proof outcome, retaining all conditional scope."""
    from .proof_program import root_obligations

    require(checked['source_sha256'] == raw_digest(source)
            and checked['request_sha256'] == raw_digest(request)
            and checked['status'] == 'CONDITIONAL_PROOF_GRAPH_CHECKED',
            'QUESTION_PROOF_BINDING')
    projection = {
        'root': checked['root'], 'claim': checked['claim'],
        'dependencies': checked['dependencies'], 'conditions': root_obligations(checked),
    }
    if installation is not None:
        require(isinstance(installation, LeanInstallation) and checked['kernel_checked'] is True,
                'QUESTION_NATIVE_PROOF')
        report = checked['kernel_evidence']
        require_original_evidence(report, installation=installation)
        proof = original_root_proof(report)
        require(proof['source_sha256'] == raw_digest(source)
                and proof['request_sha256'] == raw_digest(request)
                and proof['root'] == checked['root'], 'QUESTION_NATIVE_BINDING')
        projection['original_root_proof'] = proof
    return projection
