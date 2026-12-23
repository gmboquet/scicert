"""Original-data binding from Mixle producers to Imbra campaign consumers."""

import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..core.verifier import Verifier
from ..evidence.attestations import attachment_bytes, require_independent_reviewer, verify_attestation
from ..evidence.code_qualification import evaluate_producer_run
from .client import ProductionRecorderClient
from .eligibility import eligibility, recorder_assessment_context
from .recorder import AuthenticatedRecorderCampaign
from .risk_ledger import FamilyLedger


FORMAT = "scicert-cross-project-campaign-handoff/0.1"
ACQUIRED_FORMAT = "scicert-cross-project-campaign-handoff/0.2"
ACQUISITION_FORMAT = "scicert-cross-project-campaign-acquisition/1"
JOINT_RISK_SELECTION = "scicert-campaign-joint-risk-selection/1"


def _bind_joint_risk(selection, selection_sha256, bundle, verifier, handoff, attachments, incidents):
    """Join a selected joint-risk request to this authenticated family allocation."""
    from ..evidence.geolean_handoff_common import fields, original_reader
    from ..evidence.joint_risk_intake import DIRECT_CHANNELS, prepare_joint_risk_proof_input
    from ..numerics.rational import format_q, probability

    code = "HANDOFF_JOINT_RISK"
    limits = Limits()
    require(type(selection) is bytes and 0 < len(selection) <= limits.bytes
            and raw_digest(selection) == selection_sha256, code + "_SELECTION")
    selected = fields(decode(selection, limits), (
        "format", "handoff", "run_object", "allocation", "family_head", "request_sha256", "report_sha256",
    ), code + "_SELECTION")
    statement = handoff["statement"]
    scope = statement["scope"]
    allocation = handoff["risk_accounting"]
    require((selected["format"], selected["handoff"], selected["run_object"],
             selected["allocation"], selected["family_head"])
            == (JOINT_RISK_SELECTION, handoff["handoff"], statement["run_object"],
                allocation["allocation"], allocation["audit"]["head"]), code + "_SCOPE")
    request_pin, report_pin = selected["request_sha256"], selected["report_sha256"]
    read = original_reader(attachments.__getitem__, incidents | {selection_sha256}, prefix=code)
    require(selection_sha256 not in incidents and request_pin != report_pin, code + "_SELECTION")
    request, report = (read(pin, limits.bytes) for pin in (request_pin, report_pin))

    class SelectedOriginals(dict):
        def __missing__(self, pin):
            return read(pin, limits.bytes)

    budget = Budget(limits)
    prepared = prepare_joint_risk_proof_input(request, report, adopted_request_sha256=request_pin,
                                              originals=SelectedOriginals(), budget=budget)
    declaration = prepared["declaration"]
    sources = declaration["originals"]
    for role in ("law", "procedure"):
        original = decode(read(sources[role]["sha256"], limits.bytes), limits)
        require(digest(original) == scope[role] and scope[role] not in incidents, code + "_SCOPE")
    candidate = decode(read(sources["candidate"]["sha256"], limits.bytes), limits)
    source_pin = raw_digest(bundle if type(bundle) is bytes else canonical(bundle))
    require(candidate == {"source_digest": source_pin, "build_digest": verifier.build,
                          "registry_digest": verifier.registry}
            and not incidents.intersection(candidate.values()), code + "_CANDIDATE")
    cap = probability(allocation["amount"])
    # Charge every branch before saturation so a cap of one cannot hide overspend.
    require(probability(declaration["maximum_risk"]) == cap, code + "_ALLOCATION")
    charged = 0
    for row in (*[declaration[name] for name in DIRECT_CHANNELS], *declaration["calibration"]):
        charged = budget.fraction(charged + probability(row["risk"]))
        require(charged <= cap, code + "_ALLOCATION")
    return {
        "format": "scicert-campaign-joint-risk-input/1", "status": "OPEN",
        "selection_sha256": selection_sha256, "handoff": handoff["handoff"],
        "run_object": statement["run_object"], "law": scope["law"], "procedure": scope["procedure"],
        "candidate": candidate, "trust_snapshot": handoff["trust_snapshot"], "allocation": allocation["allocation"],
        "family_head": allocation["audit"]["head"], "allocated_risk": format_q(cap), "charged_risk": format_q(charged),
        "proof_input": prepared, "formal_coverage_established": False, "scientific_result_qualified": False,
    }


def _verify_acquisition(selection, statement, run, attachments, trust, now):
    require(type(selection) is dict and set(selection) == {"original", "sha256", "attestation", "issuer"},
            "HANDOFF_ACQUISITION_SELECTION")
    raw, pin, envelope, issuer = (
        selection[key] for key in ("original", "sha256", "attestation", "issuer")
    )
    limits = Limits()
    require(type(raw) is bytes and len(raw) <= limits.bytes and raw_digest(raw) == pin,
            "HANDOFF_ACQUISITION_SELECTION")
    issuers = trust.issuers
    require(type(issuer) is str and issuer in issuers and type(envelope) is dict and
            envelope.get("signer_id") == issuer, "HANDOFF_ACQUISITION_ISSUER")
    payload = envelope.get("payload")
    require(type(payload) is dict and payload.get("sha256") == pin and attachments.get(pin) == raw,
            "HANDOFF_ACQUISITION_ORIGINAL")
    require_independent_reviewer(issuers, issuer, statement["producer"])
    incidents = trust.withdrawn | trust.advisories
    verified = verify_attestation(
        envelope, attachments, issuers, subject=pin, purpose="origin",
        evaluation_time=now, withdrawn=incidents,
    )
    require(type(verified) is dict and set(verified) == {
        "format", "handoff_scope", "run_origin", "draw_manifest", "first_outcome_at", "source_materials",
    } and verified["format"] == ACQUISITION_FORMAT and
            verified["handoff_scope"] == raw_digest(canonical(statement)) and
            verified["run_origin"] == run["origin_attestation"]["digest"] and
            verified["draw_manifest"] == digest(run["draws"]),
            "HANDOFF_ACQUISITION_SCOPE")
    first = verified["first_outcome_at"]
    require(type(first) is int and 0 <= first <= envelope["issued_at"], "HANDOFF_ACQUISITION_CHRONOLOGY")
    source_refs = verified["source_materials"]
    require(type(source_refs) is dict and bool(source_refs), "HANDOFF_ACQUISITION_SOURCES")
    source_pins = {}
    consumed_bytes = len(raw)
    for role, reference in source_refs.items():
        require(bool(role) and type(reference) is dict and
                type(reference.get("sha256")) is str and reference["sha256"] not in incidents and
                type(reference.get("media_type")) is str and bool(reference["media_type"]),
                "HANDOFF_ACQUISITION_SOURCES")
        material = attachment_bytes(reference, attachments)
        require(bool(material), "HANDOFF_ACQUISITION_SOURCES")
        consumed_bytes += len(material)
        require(consumed_bytes <= limits.bytes, "BYTE_LIMIT")
        source_pins[role] = reference["sha256"]
    envelope_pin = raw_digest(canonical(envelope))
    require(envelope_pin not in incidents, "HANDOFF_WITHDRAWN_EVIDENCE")
    return {
        "sha256": pin, "attestation_sha256": envelope_pin,
        "issuer": issuer, "issued_at": envelope["issued_at"], "source_materials": source_pins,
        "first_outcome_at": first,
    }


def verify_handoff(
    bundle, run_object, producer_run, attestation, *, attachments, registry, binding, trust,
    now, max_age, recorder, campaign, expected_recorder_heads, risk_ledger=None, expected_risk_head=None,
    acquisition=None, joint_risk=None, joint_risk_sha256=None,
):
    """Bind an active producer profile to one signed, sealed campaign run."""
    require(type(recorder) is ProductionRecorderClient and
            type(recorder.campaign) is AuthenticatedRecorderCampaign, "AUTHENTICATED_RECORDER_REQUIRED")
    require(type(expected_recorder_heads) is dict and bool(expected_recorder_heads), "RECORDER_ANCHOR_REQUIRED")
    require((joint_risk is None) == (joint_risk_sha256 is None), "HANDOFF_JOINT_RISK_SELECTION")
    bind_risk = any(value is not None for value in (acquisition, risk_ledger, expected_risk_head, joint_risk))
    if bind_risk:
        require(type(risk_ledger) is FamilyLedger and type(expected_risk_head) is str,
                "FAMILY_RISK_HEAD_REQUIRED")
    require(type(campaign) is str and bool(campaign), "HANDOFF_CAMPAIGN_IDENTITY")
    require(type(run_object) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", run_object) is not None,
            "HANDOFF_RUN_IDENTITY")

    verifier = Verifier(bundle, backend="exact-rational")
    run_ref = {"digest": run_object, "kind": "run", "schema_version": "0.2"}
    verifier.graph.order(run_ref)
    run = verifier.payload(run_ref)
    require(run["sealed"] is True and run["origin"] == "recorded-study"
            and type(run.get("origin_attestation")) is dict, "HANDOFF_RECORDED_RUN_REQUIRED")
    protocol_ref = run["protocol"]
    protocol = verifier.payload(protocol_ref)
    procedure_ref = protocol["procedure"]
    procedure = verifier.payload(procedure_ref)
    law_ref = procedure["experiment"]
    experiment = verifier.payload(law_ref)
    require(protocol["model"] == experiment["model"], "HANDOFF_MODEL_MISMATCH")
    scope = {
        "campaign": campaign,
        "protocol": protocol_ref["digest"],
        "law": law_ref["digest"],
        "procedure": procedure_ref["digest"],
        "family": protocol["family_id"],
    }
    producer = evaluate_producer_run(
        producer_run, registry, binding, trust,
        expected_model=protocol["model"]["digest"], expected_law=scope["law"],
        now=now, max_age=max_age,
    )
    require(producer_run["build"] == protocol["solver_build"], "HANDOFF_BUILD_MISMATCH")
    statement = {
        "format": FORMAT,
        "producer_project": "MIXLE",
        "consumer_project": "IMBRA",
        "scope": scope,
        "run_object": run_object,
        "run": raw_digest(canonical(run)),
        "producer": producer_run["producer"],
        "producer_record": producer["record_digest"],
        "profile": producer["profile"],
        "binding": producer["binding"],
    }
    acquired = None
    if acquisition is not None:
        acquired = _verify_acquisition(acquisition, statement, run, attachments, trust, now)
        statement.update(
            format=ACQUIRED_FORMAT, acquisition_sha256=acquired["sha256"],
            acquisition_attestation_sha256=acquired["attestation_sha256"],
        )
    identity = raw_digest(canonical(statement))
    require(type(attestation) is dict and attestation.get("signer_id") == statement["producer"],
            "HANDOFF_PRODUCER_SIGNATURE_REQUIRED")
    incidents = trust.withdrawn | trust.advisories
    require(not incidents.intersection({
        *scope.values(), run_object, statement["run"], producer["record_digest"],
        producer_run["source"], producer_run["build"], producer["profile"], producer["binding"],
    }), "HANDOFF_WITHDRAWN_EVIDENCE")
    body = verify_attestation(
        attestation, attachments, trust.issuers, subject=identity, purpose="origin",
        evaluation_time=now, withdrawn=incidents,
    )
    require(body == statement, "HANDOFF_SIGNED_STATEMENT_MISMATCH")

    receipts = []
    with recorder_assessment_context(
        recorder.campaign, max_age=max_age, receipts=receipts,
        expected_heads={statement["run"]: expected_recorder_heads}, expected_scope=scope,
    ):
        process = eligibility(verifier, run_ref, attachments, trust, now)
    require(process["status"] == "ELIGIBLE_UNDER_ATTESTATIONS", process["reason"])
    accounting, = receipts
    origin = verifier.payload(run["origin_attestation"])
    require(attestation["issued_at"] >= origin["issued_at"], "HANDOFF_ATTESTATION_CHRONOLOGY")

    result = {
        "format": ("scicert-cross-project-campaign-handoff-result/0.1" if acquired is None
                   else "scicert-cross-project-campaign-handoff-result/0.2"),
        "status": "CAMPAIGN_HANDOFF_VERIFIED",
        "handoff": identity,
        "statement": statement,
        "producer_attestation": raw_digest(canonical(attestation)),
        "trust_snapshot": trust.identity(),
        "recorder_accounting": accounting,
        "scope": "signed-producer-and-declared-campaign-accounting",
        "scientific_result_qualified": False,
        "qualification_status": "NOT_QUALIFIED",
    }
    if acquired is not None:
        require(acquired["first_outcome_at"] == accounting["first_outcome_at"] and
                origin["issued_at"] <= acquired["issued_at"] <= attestation["issued_at"],
                "HANDOFF_ACQUISITION_CHRONOLOGY")
        result["acquisition_accounting"] = {
            **acquired, "scope": "signed-acquisition-and-declared-run",
            "acquisition_law_validated": False, "global_hidden_study_completeness": False,
        }
    if bind_risk:
        require(expected_risk_head not in incidents, "HANDOFF_WITHDRAWN_EVIDENCE")
        result["risk_accounting"] = risk_ledger.verify_allocation(
            protocol["allocation_id"], procedure["failure_upper"], scope["protocol"],
            family=scope["family"], expected_head=expected_risk_head,
        )
    if joint_risk is not None:
        result["joint_risk_input"] = _bind_joint_risk(joint_risk, joint_risk_sha256, bundle, verifier, result,
                                                     attachments, incidents)
    return result
