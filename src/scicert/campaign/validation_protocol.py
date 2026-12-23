"""Recheck a validation decision under commitments made before managed holdout access."""
from .database import audit_chain
from .lineage import TrainingLineage, _attestation_identities, _identity, _stored_attestation
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.validation_allowances import FORMAT, PROFILE, verify_adopted_validation


def validation_plan(request: bytes, *, pirt, scope, world_analysis, method: str) -> bytes:
    """Construct the suite bytes an independent custodian signs at holdout registration."""
    require(type(request) is bytes, 'VALIDATION_ALLOWANCE_REQUEST')
    target = decode(request)
    require(type(target) is dict and target.get('format') == FORMAT
            and target.get('validation_profile') in PROFILE, 'VALIDATION_ALLOWANCE_REQUEST')
    require(all(type(section) is dict for section in (pirt, scope, world_analysis))
            and type(method) is str and method, 'VALIDATION_PLAN_FIELDS')
    return canonical({'format': 'scicert-protected-validation-plan/1', 'request': raw_digest(request),
                      'pirt': pirt, 'scope': scope, 'world_analysis': world_analysis, 'method': method})


def verify_protected_validation(packet: bytes, *, request: bytes, ledger: TrainingLineage,
                                exposures, generation, checkpoint, attachments, trust, now, max_age,
                                proof_backend=None, budget=None):
    """Replay signed local custody and the exact scientific calculation on its original bytes.

    Each distinct held-out source needs its own confirmation exposure and signed
    evaluator feedback binding the same packet. The custodian attests prior
    inaccessibility. The reported order concerns events within this ledger.
    """
    require(isinstance(ledger, TrainingLineage), 'VALIDATION_CUSTODY_REQUIRED')
    ledger._fresh(trust, now, max_age)
    require(type(packet) is bytes and type(exposures) is dict and exposures
            and all(type(k) is str and type(v) is str for k, v in exposures.items()),
            'VALIDATION_CONFIRMATION_INPUT')
    value = decode(packet)
    require(type(value) is dict and type(value.get('discrepancy')) is dict, 'VALIDATION_PLAN_FIELDS')
    suite = raw_digest(validation_plan(request, pirt=value.get('pirt'), scope=value.get('scope'),
                                      world_analysis=value.get('world_analysis'), method=value['discrepancy'].get('method')))
    result = verify_adopted_validation(value, request=request, attachments=attachments)
    witnesses = result['observation_records']
    sources = {w['source_digest'] for w in witnesses if w['partition'] in {'validation', 'replication'}}
    require(sources == set(exposures), 'VALIDATION_CONFIRMATION_INVENTORY')
    packet_id, request_id = raw_digest(packet), raw_digest(request)
    target = decode(request)
    dependencies = {packet_id, request_id, suite, checkpoint, generation, *sources}
    # Criterion warrants, like calibration inputs, must remain separate from the holdout.
    separate_inputs = {target['threshold_basis'], *result['allowance_support'],
                       *(item['basis'] for item in target['observations'].values())}
    for witness in witnesses:
        if witness['partition'] == 'calibration':
            separate_inputs.add(witness['source_digest'])
        separate_inputs.update(witness[k] for k in ('operator_digest', 'calibration_digest', 'calibration_source_digest')
                               if witness.get(k))
    dependencies.update(separate_inputs)
    custody = _confirmation_records(ledger=ledger, trust=trust, now=now, max_age=max_age,
                                   sources=sources, exposures=exposures, dependencies=dependencies,
                                   suite=suite, packet_id=packet_id, checkpoint=checkpoint, generation=generation,
                                   separate_inputs=separate_inputs)
    if proof_backend is not None:
        from ..evidence.validation_allowances import _attach_native_validation
        result = _attach_native_validation(result, packet, request, attachments, proof_backend, budget=budget)
    return {**result, **custody}


def _confirmation_records(*, ledger, trust, now, max_age, sources, exposures, dependencies,
                          suite, packet_id, checkpoint, generation, separate_inputs=(), acquisition_families=None,
                          incomplete_family_code="VALIDATION_ACQUISITION_FAMILY_INCOMPLETE"):
    require(isinstance(ledger, TrainingLineage), 'VALIDATION_CUSTODY_REQUIRED')
    ledger._fresh(trust, now, max_age)
    require(type(exposures) is dict and sources == set(exposures) and
            all(type(e) is str for e in exposures.values()), 'VALIDATION_CONFIRMATION_INVENTORY')
    receipts = []
    with ledger.connect() as con:
        con.execute('BEGIN')
        audit_chain(con)
        separate_inputs = set(separate_inputs)
        registered = [key for key in separate_inputs if con.execute(
            'SELECT 1 FROM lineage_sources WHERE source=?', (key,)).fetchone()]
        if registered:
            ancestry = ledger._source_authority(con, registered, trust)
            separate_inputs.update(ancestry['WITHDRAWN_SOURCE'])
            dependencies.update(set().union(*ancestry.values()))
        for source, exposure in sorted(exposures.items()):
            state = ledger._eligibility(con, exposure, trust)
            custody = state['confirmation']
            require(state['confirmation_eligible'] and state['source'] == source and custody is not None
                    and custody['suite_digest'] == suite and custody['purpose'] == 'confirmation'
                    and custody['generation'] == generation and custody['checkpoint'] == checkpoint,
                    'VALIDATION_CONFIRMATION_BINDING')
            if acquisition_families is not None:
                require(acquisition_families[source] <= set(custody['family_sources']), incomplete_family_code)
            # A related acquisition may have a different digest and still expose the held-out family.
            require({custody['family'], *custody['family_sources']}.isdisjoint(separate_inputs),
                    'VALIDATION_FAMILY_LEAKAGE')
            dependencies.update(state['authority_dependencies'])
            rows = con.execute('SELECT feedback,declaration,attestation,review_payload,review_signature '
                               'FROM lineage_feedback WHERE exposure=?', (exposure,)).fetchall()
            require(len(rows) == 1, 'VALIDATION_SIGNED_RESULT_REQUIRED')
            feedback_id, raw, *evidence = rows[0]
            declaration = decode(raw)
            require(_identity(declaration) == feedback_id and declaration.get('exposure') == exposure
                    and declaration['feedback'].get('validation') == {
                        'plan': suite, 'packet': packet_id}, 'VALIDATION_SIGNED_RESULT_MISMATCH')
            attestation, original = _stored_attestation(*evidence)
            ledger._verify_feedback(declaration, attestation, original, trust, evaluation_time=now,
                                    max_age=None, withdrawn=trust.withdrawn)
            require(attestation['signer_id'] == custody['evaluator'], 'FEEDBACK_EVALUATOR_MISMATCH')
            dependencies.update({feedback_id, *_attestation_identities(attestation)})
            receipts.append({'source': source, 'exposure': exposure, 'feedback': feedback_id,
                             'holdout': custody['holdout'], 'family': custody['family'],
                             'feedback_at': declaration['feedback_at'],
                             'feedback_issued_at': attestation['issued_at']})
    require(not dependencies.intersection(trust.withdrawn), 'VALIDATION_INPUT_WITHDRAWN')
    return {'request_adoption_chronology_authenticated': True,
            'chronology_scope': 'signed commitment before locally recorded confirmation exposure and feedback',
            'checkpoint': checkpoint, 'generation': generation, 'validation_plan': suite,
            'packet_digest': packet_id, 'confirmation_records': receipts,
            'authority_dependencies': sorted(dependencies), 'external_chronology_established': False,
            'independent_acquisition_established': False, 'checkpoint_execution_verified': False}


def protected_vector_plan(protocol: bytes) -> bytes:
    """Freeze the scoring rule, calibrated model and run before managed access to the held-out vector."""
    from ..evidence.vector_observations import DETECTION_PROTOCOL, LIMITS, METHOD, PARTIAL_PROTOCOL, PROTOCOL

    target = decode(protocol, LIMITS)
    require(type(target) is dict and target.get('format') in (PROTOCOL, PARTIAL_PROTOCOL, DETECTION_PROTOCOL) and
            target.get('method') == METHOD, 'VECTOR_PROTECTED_PROTOCOL')
    version = target['format'].rsplit('/', 1)[1]
    return canonical({'format': 'scicert-protected-vector-plan/' + version, 'protocol': raw_digest(protocol)})


def vector_feedback_packet(*, protocol: bytes, observed: bytes, predicted: bytes, run: bytes) -> bytes:
    """Original material the independent evaluator identifies in signed validation feedback."""
    return canonical({'format': 'scicert-vector-validation-material/1', 'protocol': raw_digest(protocol),
                      'observed': raw_digest(observed), 'predicted': raw_digest(predicted), 'run': raw_digest(run)})


def verify_protected_vector(observed, predicted, *, protocol, expected_protocol_digest, run, attachments,
                            ledger, exposure, generation, checkpoint, trust, now, max_age):
    """Verify vector fit against an independently reserved family and current evaluator decision."""
    from ..evidence.vector_observations import evaluate

    result = evaluate(observed, predicted, protocol=protocol, expected_protocol_digest=expected_protocol_digest,
                      run=run, attachments=attachments)
    # This profile names the model by the exact checkpoint bytes. A model specification or a wrapper
    # that points to weights needs an independent equivalence or execution verifier.
    require(result['model_digest'] == checkpoint, 'VECTOR_VALIDATION_CHECKPOINT')
    source = result['observed_digest']
    packet = vector_feedback_packet(protocol=protocol, observed=observed, predicted=predicted, run=run)
    packet_id = raw_digest(packet)
    suite = raw_digest(protected_vector_plan(protocol))
    dependencies = {source, expected_protocol_digest, result['predicted_digest'], result['run_digest'], suite,
                    packet_id, generation, checkpoint, *attachments}
    for part in result['components']:
        dependencies.update((part['support']['frame'], part['support']['time_datum']))
        for chart in (part['observed_unit'], part['predicted_unit']):
            if chart['type']['kind'] == 'point':
                dependencies.add(chart['type']['origin'])
    # Calibration, nuisance estimation, model fitting and run inputs may not be siblings
    # of the held-out observation. The custodian determines family membership.
    separate = {result['predicted_digest'], result['run_digest'], *attachments}
    custody = _confirmation_records(ledger=ledger, trust=trust, now=now, max_age=max_age, sources={source},
                                    exposures={source: exposure}, dependencies=dependencies, suite=suite,
                                    packet_id=packet_id, checkpoint=checkpoint, generation=generation,
                                    separate_inputs=separate)
    return {**result, **custody, 'prospective_threshold_adoption_established': True,
            'prospective_scope': 'before the recorded local confirmation exposure', 'signed_result_material': decode(packet)}
