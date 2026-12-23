"""Public API. Every ingress route shares bounded decoding and schema checks."""
import json
from importlib.resources import files

from .core.verifier import RESULT_FORMAT, SUPPORTED_BUNDLE_PROFILES, Verifier, require_verification_backend
from .core.errors import VerificationError, require
from .core.general_verifier import FORMATS, RESULT_FORMAT as GENERAL_RESULT_FORMAT, is_general_document, verify_general
from .core.codec import canonical, digest, ingress, raw_digest
from .evidence.scientific_chain_replay import FORMAT as SCIENTIFIC_REPLAY_FORMAT, NATIVE_OBSERVATION_SCOPE, NATIVE_SCOPE


def _require_requested_backend(document, backend, requested_claim, limits):
    if document["format"] == SCIENTIFIC_REPLAY_FORMAT:
        selection = ingress(requested_claim, limits) if type(requested_claim) is bytes else None
        if type(selection) is dict and selection.get("scope") == NATIVE_OBSERVATION_SCOPE:
            require(backend == "strict-lean", "SCIENTIFIC_REPLAY_NATIVE_BACKEND_REQUIRED")
            return
        if type(selection) is dict and selection.get("scope") == NATIVE_SCOPE:
            require(backend == "strict-lean", "UNSUPPORTED_NATIVE_SCIENTIFIC_CHAIN_REPLAY")
            return
        require(backend == "exact-rational", "UNSUPPORTED_NATIVE_SCIENTIFIC_CHAIN_REPLAY",
                "Select exact-rational explicitly to request the scoped host preview")

def _general_input(bundle, limits):
    if type(bundle) is bytes:
        document = ingress(bundle, limits)
        return (document, bundle) if is_general_document(document) else None
    if is_general_document(bundle):
        source = canonical(bundle, limits)
        return ingress(source, limits), source
    return None

def _failure(e):
    if isinstance(e,VerificationError):return {'format':RESULT_FORMAT,'status':e.status,'roots':[],'diagnostics':[e.diagnostic()]}
    return {'format':RESULT_FORMAT,'status':'INTERNAL_ERROR','roots':[],'diagnostics':[{'code':'INTERNAL_ERROR','message':type(e).__name__,'path':''}]}


def verification_result_schema():
    """Return the installed schema for public verification receipts."""
    return json.loads(files("scicert.spec").joinpath("result.schema.json").read_bytes())


def project_acceptance_evidence_schema():
    """Return the installed schema for host-derived project predicate evidence."""
    return json.loads(files("scicert.spec").joinpath("project-acceptance-evidence.schema.json").read_bytes())


def verification_profiles():
    """Discover installed verification routes. Admission and trust are per request."""
    from .core.general_verifier import REQUEST_PROFILES
    from .core.identity import build_identity, registry_manifest

    registry = registry_manifest()
    scopes = registry["general_profiles"]
    resources = registry["general_profile_contracts"]
    executable = {profile for profile, _ in FORMATS.values()}
    for routes_by_request in REQUEST_PROFILES.values():
        executable.update(routes_by_request.values())
    require(set(scopes) == set(resources) <= executable
            and set(resources.values()) <= registry["components"].keys(), "REGISTRY_PROFILE_INTEGRITY")
    contracts = {
        profile: {"resource": resource, "sha256": registry["components"][resource], "scope": scopes[profile]}
        for profile, resource in resources.items()
    }
    routes = [
        {"input_format": "scicert-bundle/0.2", "profile": profile, "result_format": RESULT_FORMAT}
        for profile in sorted(SUPPORTED_BUNDLE_PROFILES)
    ]
    for input_format, (profile, _) in sorted(FORMATS.items()):
        route = {"input_format": input_format, "profile": profile, "result_format": GENERAL_RESULT_FORMAT}
        if profile in contracts:
            route["contract"] = contracts[profile]
        if input_format in REQUEST_PROFILES:
            requested = REQUEST_PROFILES[input_format]
            route["request_profiles"] = requested.copy()
            route["request_contracts"] = {
                request: contracts[profile] for request, profile in requested.items() if profile in contracts
            }
        routes.append(route)
    return {"format": "scicert-verification-profiles/0.1", "checker_build": build_identity(),
            "registry_digest": digest(registry), "result_schema": "result.schema.json",
            "routes": routes}


def activate_admission(adapter,binding):
    """Activate only through the host-configured unified I08 consumer."""
    try:
        from .campaign.admission import PublicAdmissionAdapter
        require(type(adapter) is PublicAdmissionAdapter,'PUBLIC_ADMISSION_ADAPTER_REQUIRED')
        return PublicAdmissionAdapter.activate(adapter,binding)
    except Exception as e:return _failure(e)


def issue_admission_receipt(adapter,activation,stage,subject,evidence,*,prior_receipts=()):
    """Issue a stage receipt after fresh unified activation/lifecycle checks."""
    try:
        from .campaign.admission import PublicAdmissionAdapter
        require(type(adapter) is PublicAdmissionAdapter,'PUBLIC_ADMISSION_ADAPTER_REQUIRED')
        return PublicAdmissionAdapter.issue_receipt(
            adapter,activation,stage,subject,evidence,prior_receipts=prior_receipts,
        )
    except Exception as e:return _failure(e)


def replay_admission_receipt(adapter, activation, receipt, evidence, *, prior_receipts=()):
    """Reconstruct a retained I08 receipt after rechecking current authority."""
    try:
        from .campaign.admission import PublicAdmissionAdapter
        require(type(adapter) is PublicAdmissionAdapter, "PUBLIC_ADMISSION_ADAPTER_REQUIRED")
        return PublicAdmissionAdapter.replay_receipt(
            adapter, activation, receipt, evidence, prior_receipts=prior_receipts,
        )
    except Exception as error:
        return _failure(error)


def evaluate_producer_run(adapter,activation,run,*,expected_model,expected_law):
    """Bind a producer run through the host-controlled admission lifecycle."""
    try:
        from .campaign.admission import PublicAdmissionAdapter
        require(type(adapter) is PublicAdmissionAdapter,'PUBLIC_ADMISSION_ADAPTER_REQUIRED')
        return PublicAdmissionAdapter.evaluate_producer_run(
            adapter,activation,run,expected_model=expected_model,expected_law=expected_law,
        )
    except Exception as e:return _failure(e)


def verify_campaign_handoff(
    bundle, run_object, producer_run, attestation, *, attachments, admission, activation,
    recorder, campaign, expected_recorder_heads, coverage_root=None,
    risk_ledger=None, expected_risk_head=None, acquisition=None, joint_risk=None, joint_risk_sha256=None,
):
    """Verify a signed campaign handoff and its optional selected coverage or joint-risk inputs."""
    try:
        from .campaign.admission import PublicAdmissionAdapter
        require(type(admission) is PublicAdmissionAdapter, 'PUBLIC_ADMISSION_ADAPTER_REQUIRED')
        original = bundle
        if coverage_root is not None and type(original) is not bytes:
            original = canonical(original)
        verified = PublicAdmissionAdapter.verify_campaign_handoff(
            admission, activation, original, run_object, producer_run, attestation,
            attachments=attachments, recorder=recorder, campaign=campaign,
            expected_recorder_heads=expected_recorder_heads,
            risk_ledger=risk_ledger, expected_risk_head=expected_risk_head, acquisition=acquisition,
            joint_risk=joint_risk, joint_risk_sha256=joint_risk_sha256,
        )
        if coverage_root is None:
            return verified
        coverage = _bind_campaign_coverage(original, coverage_root, verified, attachments)
        return {**verified, 'coverage_verification': coverage}
    except Exception as e:
        return _failure(e)



def _bind_campaign_coverage(original, coverage_root, handoff, attachments):
    verifier = Verifier(original, backend='exact-rational', attachments=attachments)
    root = {'digest': coverage_root, 'kind': 'coverage-report', 'schema_version': '0.2'}
    require(type(coverage_root) is str and root in verifier.bundle['roots'], 'HANDOFF_COVERAGE_ROOT')
    report = verifier.payload(root)
    signed = handoff['statement']
    scope = signed['scope']
    require(report['run']['digest'] == signed['run_object']
            and report['target']['digest'] == scope['law']
            and report['procedure']['digest'] == scope['procedure'], 'HANDOFF_COVERAGE_SCOPE')

    receipt = verifier.check_root(root)
    verification_profile = None
    if receipt['status'] == 'ACCEPTED':
        certificate = verifier.payload(report['coverage'])
        verification_profile = verifier.payload(certificate['environment'])['profile']
    binding = {
        'format': 'scicert-campaign-coverage-verification/0.1',
        'handoff': handoff['handoff'],
        'trust_snapshot': handoff['trust_snapshot'],
        'producer': signed['producer'],
        'producer_record': signed['producer_record'],
        'run': signed['run'],
        'run_object': signed['run_object'],
        'campaign': scope['campaign'],
        'producer_profile': signed['profile'],
        'verification_profile': verification_profile,
        'source': raw_digest(original),
        'checker_build': verifier.build,
        'registry_digest': verifier.registry,
        'backend': verifier.backend,
        'receipt': receipt,
    }
    return {**binding, 'identity': digest(binding)}


def assess_producer_conformance(request, *, attachments, attestations, reviewer, trust, now, max_age):
    """Compare a source-replayed producer with a separately supplied scientific reference."""
    try:
        from .evidence.producer_conformance import assess
        return assess(request, attachments=attachments, attestations=attestations, reviewer=reviewer,
                      trust=trust, now=now, max_age=max_age)
    except Exception as e:
        return _failure(e)


def verify_context_ingress(records,*,proof_backend=None,limits=None,expected_targets=None):
    """Replay a closed scientific context; there is no host-only native shortcut."""
    try:
        from .core.general_verifier import verify_context_ingress as check_context
        return check_context(records,proof_backend=proof_backend,limits=limits,expected_targets=expected_targets)
    except Exception as e:return _failure(e)


def verify_resolved_fem_request(
    records, source, request, attachments, qoi, *,
    proof_backend, expected_request, expected_ingress, expected_target,
    report=None, expected_report=None, intended_use=None, limits=None,
):
    """Replay the original FEM claim and optionally its independently adopted use criterion."""
    try:
        from .core.general_verifier import verify_resolved_fem_request as verify_fem_request

        return verify_fem_request(
            records, source, request, attachments, qoi, proof_backend=proof_backend,
            expected_request=expected_request, expected_ingress=expected_ingress, expected_target=expected_target,
            report=report, expected_report=expected_report, intended_use=intended_use, limits=limits,
        )
    except Exception as error:
        return _failure(error)


def verify_resolved_uq_request(records, selection, selection_sha256, attachments, *,
                               proof_backend, trust, now, max_age, limits=None):
    """Bind conditional strict UQ originals to the independently selected context and effects."""
    try:
        from .evidence.resolved_uq_binding import verify_resolved_uq_request as consume

        return consume(records, selection, selection_sha256, attachments, proof_backend=proof_backend,
                       trust=trust, now=now, max_age=max_age, limits=limits)
    except Exception as error:
        return _failure(error)


def verify_resolved_fem_uq(selection, selection_sha256, originals, *, proof_backend, trust, now, max_age, limits=None):
    """Replay the selected FEM report and UQ procedure on the same resolved quantity."""
    try:
        from .evidence.resolved_fem_uq import verify_resolved_fem_uq as consume

        return consume(selection, selection_sha256, originals, proof_backend=proof_backend, trust=trust,
                       now=now, max_age=max_age, limits=limits)
    except Exception as error:
        return _failure(error)


def verify_spatial_support(selection, approved_selection_sha256, original, *, limits=None):
    """Check typed readings on an approved affine triangular refinement.

    ``original`` resolves a SHA-256 identity to its raw bytes. The result
    reports scoped exact field, mesh and flux checks on those originals.
    """
    from .language.v1.ast import LanguageError

    try:
        from .evidence.spatial_support import verify_spatial_support as consume

        return consume(selection, approved_selection_sha256, original, limits=limits)
    except LanguageError as error:
        return _failure(VerificationError(error.code, error.message))
    except Exception as error:
        return _failure(error)


def verify(bundle, *, backend='strict-lean', limits=None, attachments=None, proof_backend=None,
           admitted_profiles=frozenset(), trust_snapshot=None, now=None, max_age=0, requested_claim=None,
           environment_approval=None, admission_source=None, fem_intended_uses=None):
    """Verify input through its installed profile using independently selected host inputs.

    A native graph may also receive a host-selected `fem_intended_uses` mapping
    with `graph_sha256` and `nodes`. Each node selects the independent
    signed-use inputs accepted by `verify_resolved_fem_request` under the same
    current host trust snapshot.
    """
    try:
        require_verification_backend(backend)
        general = _general_input(bundle, limits)
        if general is not None:
            require(admission_source is None, 'UNSUPPORTED_PROFILE_REQUEST')
            document, source = general
            _require_requested_backend(document, backend, requested_claim, limits)
            return verify_general(
                document, source_bytes=source, requested_claim=requested_claim, proof_backend=proof_backend,
                limits=limits, admitted_profiles=frozenset(admitted_profiles), trust_snapshot=trust_snapshot,
                now=now, max_age=max_age, attachments=attachments, environment_approval=environment_approval,
                fem_intended_uses=fem_intended_uses,
            )
        require(fem_intended_uses is None, 'UNSUPPORTED_PROFILE_REQUEST')
        require(environment_approval is None, 'UNSUPPORTED_PROFILE_APPROVAL')
        return Verifier(bundle,backend=backend,limits=limits,attachments=attachments,proof_backend=proof_backend,requested_claim=requested_claim,admission_source=admission_source).verify()
    except Exception as e:return _failure(e)

def inspect(bundle,*,limits=None):
    try:
        general = _general_input(bundle, limits)
        if general is not None:
            from .core.budget import Budget
            from .core.native_evidence_graph import FORMAT as NATIVE_GRAPH_FORMAT, inspection as inspect_native_graph
            from .frontend.model_graph import FORMAT as MODEL_GRAPH_FORMAT, inspection as inspect_model_graph
            from .core.proof_program import FORMAT
            if general[0]['format'] == NATIVE_GRAPH_FORMAT:
                return inspect_native_graph(general[1], Budget(limits))
            if general[0]['format'] == MODEL_GRAPH_FORMAT:
                return inspect_model_graph(general[1], Budget(limits))
            if general[0]['format'] == FORMAT:
                from .core.proof_program import inventory
                _, document, graph = inventory(general[1], Budget(limits))
                kinds = {}
                for obj in graph.objects.values():
                    kinds[obj['kind']] = kinds.get(obj['kind'], 0) + 1
                return {'format':'scicert-inspection/0.2','objects':len(graph.objects),'kinds':kinds,
                        'roots':document['roots'],'mathematically_verified':False}
            return {'format':'scicert-inspection/0.2','objects':1,'kinds':{general[0]['format']:1},'roots':[],'mathematically_verified':False}
        v=Verifier(bundle,limits=limits);kinds={}
        for obj in v.graph.objects.values():kinds[obj['kind']]=kinds.get(obj['kind'],0)+1
        return {'format':'scicert-inspection/0.2','objects':len(v.graph.objects),'kinds':kinds,'roots':v.bundle['roots'],'mathematically_verified':False}
    except Exception as e:return _failure(e)

def explain(
    bundle, root, *, backend='strict-lean', limits=None, proof_backend=None,
    requested_claim=None, attachments=None, environment_approval=None,
    admission_source=None, trust_snapshot=None, now=None, max_age=0,
):
    try:
        require_verification_backend(backend)
        general = _general_input(bundle, limits)
        if general is not None:
            require(admission_source is None, 'UNSUPPORTED_PROFILE_REQUEST')
            document, source = general
            _require_requested_backend(document, backend, requested_claim, limits)
            from .frontend.model_graph import FORMAT as MODEL_GRAPH_FORMAT
            if document['format'] == MODEL_GRAPH_FORMAT:
                require(requested_claim is not None,'MODEL_GRAPH_REQUEST_REQUIRED')
                goal=ingress(requested_claim,limits)
                expected=goal.get('expected') if type(goal) is dict else None
                require(root is None or (type(expected) is dict and root==expected.get('digest')),'UNKNOWN_ROOT')
            else:
                identity=raw_digest(source)
                require(root is None or root==identity,'UNKNOWN_ROOT')
            receipt = verify_general(
                document, source_bytes=source, requested_claim=requested_claim, proof_backend=proof_backend,
                limits=limits, attachments=attachments, environment_approval=environment_approval,
                trust_snapshot=trust_snapshot, now=now, max_age=max_age,
            )
            outcome = receipt['outcome']
            dependencies = outcome.get('dependencies', outcome.get('source_dependencies',
                                       outcome.get('source_claim_dependency_digests', [])))
            return {'format':'scicert-explanation/0.2','receipt':receipt,'dependencies':dependencies,'interpretation':'General receipt authority and actual kernel-checked conditional theorems are distinct from physical qualification; inspect the receipt scope and trust closure.'}
        require(environment_approval is None, 'UNSUPPORTED_PROFILE_APPROVAL')
        require(root is not None,'UNKNOWN_ROOT')
        v=Verifier(bundle,backend=backend,limits=limits,proof_backend=proof_backend,requested_claim=requested_claim,admission_source=admission_source)
        with v.proof_session():
            receipt=v.check_root(root)
            return {'format':'scicert-explanation/0.2','receipt':receipt,'dependencies':[v.object_ref(k) for k in v.graph.order(root)],'interpretation':'An accepted mathematical derivation is conditional on its exposed assumptions. A coverage report does not prove fixed-target membership.'}
    except Exception as e:return _failure(e)

def _proof_program_diff_inventory(source):
    from .core.proof_program import inventory

    _, document, graph = inventory(source)
    for root in document['roots']:
        graph.order(root)
    references = {
        key: {'digest': key, 'kind': obj['kind'], 'schema_version': obj['schema_version']}
        for key, obj in graph.objects.items()
    }
    return references, document['roots']


def _diff_references(left, right, roots_before, roots_after):
    return {
        'format': 'scicert-diff/0.2',
        'added': [right[key] for key in sorted(right.keys() - left.keys())],
        'removed': [left[key] for key in sorted(left.keys() - right.keys())],
        'unchanged_objects': len(left.keys() & right.keys()),
        'roots_before': roots_before,
        'roots_after': roots_after,
        'semantic_equivalence_proved': False,
    }


def diff(first,second):
    try:
        from .core.native_evidence_graph import FORMAT as NATIVE_GRAPH_FORMAT, inspection as inspect_native_graph
        from .frontend.model_graph import FORMAT as MODEL_GRAPH_FORMAT, inventory as model_inventory
        from .core.proof_program import FORMAT as PROOF_PROGRAM_FORMAT

        left_input,right_input=_general_input(first,None),_general_input(second,None)
        left_format = left_input[0]['format'] if left_input is not None else None
        right_format = right_input[0]['format'] if right_input is not None else None
        if NATIVE_GRAPH_FORMAT in (left_format, right_format):
            require(left_format == right_format, 'UNSUPPORTED_DIFF',
                    'Native graph diff requires two graphs in the same current format')
            a, b = inspect_native_graph(left_input[1]), inspect_native_graph(right_input[1])
            left = {ref['digest']: ref for ref in a['node_references']}
            right = {ref['digest']: ref for ref in b['node_references']}
            result = _diff_references(left, right, a['roots'], b['roots'])
            result.update(
                graph_id_before=a['graph_id'], graph_id_after=b['graph_id'],
                source_sha256_before=a['source_sha256'], source_sha256_after=b['source_sha256'],
            )
            return result
        if PROOF_PROGRAM_FORMAT in (left_format, right_format):
            require(left_format == right_format, 'UNSUPPORTED_DIFF',
                    'Proof-program diff requires two programs in the same current format')
            left, roots_before = _proof_program_diff_inventory(left_input[1])
            right, roots_after = _proof_program_diff_inventory(right_input[1])
            return _diff_references(left, right, roots_before, roots_after)
        if MODEL_GRAPH_FORMAT in (left_format, right_format):
            require(left_format == right_format, 'UNSUPPORTED_DIFF')
            from .core.budget import Budget
            a,b=model_inventory(left_input[1],Budget()),model_inventory(right_input[1],Budget())
            left={n['digest']:a.reference(n) for n in a.nodes};right={n['digest']:b.reference(n) for n in b.nodes}
            return _diff_references(left, right, list(a.roots), list(b.roots))
        a=Verifier(first);b=Verifier(second);left=set(a.graph.objects);right=set(b.graph.objects)
        return {'format':'scicert-diff/0.2','added':[b.object_ref(k) for k in sorted(right-left)],'removed':[a.object_ref(k) for k in sorted(left-right)],'unchanged_objects':len(left&right),'roots_before':a.bundle['roots'],'roots_after':b.bundle['roots'],'semantic_equivalence_proved':False}
    except Exception as e:return _failure(e)

def assess(bundle, case, *, trust_snapshot, attachments, backend="strict-lean", limits=None,
           proof_backend=None, adopted_policy_sha256=None):
    """Assess under the given trust and optional independently selected policy definition."""
    from .policy.assess import Assessment
    try:
        v=Verifier(bundle,backend=backend,limits=limits,attachments=attachments,proof_backend=proof_backend)
        # Bind the complete graph, then check mathematical alternatives separately.
        # A valid but unsuccessful proof alternative must not poison another path.
        v.graph.order(case)
        if adopted_policy_sha256 is not None:
            from .policy.adoption import policy_definition_sha256

            policy = v.payload(v.payload(case)["policy"])
            require(policy_definition_sha256(policy, v.budget.limits) == adopted_policy_sha256,
                    "ASSESSMENT_POLICY_SELECTION")
            require(adopted_policy_sha256 not in trust_snapshot.withdrawn | trust_snapshot.advisories,
                    "ASSESSMENT_POLICY_RESTRICTED")
        with v.proof_session():
            result = Assessment(v, trust_snapshot, attachments).assess(case)
        if adopted_policy_sha256 is not None:
            result["adopted_policy_sha256"] = adopted_policy_sha256
        return result
    except Exception as e:
        result=_failure(e);result.update(format='scicert-assessment/0.2',decision='NOT_ASSESSABLE');return result


def evaluate_reward(receipt, contract=None, generation_authority=None, *, execution=None, admission=None):
    """Evaluate a receipt, or reopen a training record through host admission."""
    try:
        from .policy.training import evaluate_reward_eligibility
        return evaluate_reward_eligibility(
            receipt, contract, generation_authority, execution=execution, admission=admission,
        )
    except Exception as e:return _failure(e)


def export_training(receipt, contract=None, generation_authority=None, *, execution=None, admission=None,
                    scientific_exposure=None):
    """Export typed outcomes, empirical limits and bounded exploratory feedback."""
    try:
        from .policy.training import export_training_feedback
        from .core.general_verifier import _json
        return _json(export_training_feedback(
            receipt, contract, generation_authority, execution=execution, admission=admission,
            scientific_exposure=scientific_exposure,
        ))
    except Exception as e:return _failure(e)


def verify_native_scalar(source, request, *, proof_backend):
    """Verify a host-selected scalar training target with the approved Lean kernel."""
    from .policy.native_scalar_training import verify_native_scalar as evaluate
    try:
        return evaluate(source, request, proof_backend=proof_backend)
    except Exception as error:
        return _failure(error)


def prepare_routed_interval_record(inputs):
    """Replay a signed numerical criterion with authenticated fit custody and return its interval training row."""
    from .policy.routed_interval_training import reconstruct
    try:
        row, _ = reconstruct(inputs)
        return row
    except Exception as error:
        return _failure(error)


def verify_observed_scalar(source, request, *, origin, trust, now, max_age):
    """Reopen the publisher's original fit-only acquisition and verify the selected reading."""
    from .policy.observed_training import verify_observed_scalar as evaluate
    try:
        return evaluate(source, request, origin=origin, trust=trust, now=now, max_age=max_age)
    except Exception as error:
        return _failure(error)


def score_identification_decision(candidate, *, task, references, design_policy=None, design_evidence=None):
    """Score decisions or a priced joint design under separate host policy and original observations."""
    try:
        if design_policy is not None or design_evidence is not None:
            from .policy.measurement_design import evaluate as evaluate_design
            return evaluate_design(candidate, task=task, references=references, design_policy=design_policy,
                                   design_evidence=design_evidence)
        from .policy.identification_reward import evaluate
        return evaluate(candidate, task=task, references=references)
    except Exception as error:
        return _failure(error)


def validate_vector_observations(observed, predicted, *, protocol, expected_protocol_digest, run, attachments):
    """Recompute a joint residual region from the named measurement, run and host-adopted moment protocol."""
    try:
        from .evidence.vector_observations import evaluate
        return evaluate(observed, predicted, protocol=protocol, expected_protocol_digest=expected_protocol_digest,
                        run=run, attachments=attachments)
    except Exception as error:
        return _failure(error)


def verify_interval_workflow_receipt(workflow, *, selection, attachments):
    """Recheck a selected source-language interval-validation receipt."""
    try:
        from .evidence.language_observations import verify_selected_interval_workflow
        return verify_selected_interval_workflow(workflow, selection=selection, attachments=attachments)
    except Exception as error:
        return _failure(error)


def verify_registered_pirt(request, *, attachments):
    """Check selected original observations against an adopted PIRT hierarchy."""
    try:
        from .evidence.registered_pirt import verify_registered_pirt as verify_pirt
        return verify_pirt(request, attachments=attachments)
    except Exception as error:
        return _failure(error)


def verify_validation_provenance(packet, *, request, selection, adopted_selection_sha256, attachments,
                                 trust, now, max_age):
    """Check signed acquisition lineage against an adopted validation criterion."""
    try:
        from .evidence.validation_provenance import verify_validation_provenance as verify_provenance
        return verify_provenance(packet, request=request, selection=selection,
                                 adopted_selection_sha256=adopted_selection_sha256,
                                 attachments=attachments, trust=trust, now=now, max_age=max_age)
    except Exception as error:
        return _failure(error)


def verify_interval_workflow_provenance(workflow, *, selection, adopted_selection_sha256,
                                       attachments, trust, now, max_age):
    """Verify that a selected interval workflow used the signed acquisition originals."""
    try:
        from .evidence.language_observations import verify_selected_interval_workflow_provenance
        return verify_selected_interval_workflow_provenance(
            workflow, selection=selection, adopted_selection_sha256=adopted_selection_sha256,
            attachments=attachments, trust=trust, now=now, max_age=max_age,
        )
    except Exception as error:
        return _failure(error)
