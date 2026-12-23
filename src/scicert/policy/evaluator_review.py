"""Reproducible evaluator boundary controls and role-specific signed review.

Host selection of an independent technical reviewer and scientific reviewer is
external to the submitted record. Signatures authenticate those identities'
statements about this report and assumptions; they do not prove professional
expertise, organizational independence or the truth of scientific premises.
"""
import csv
from dataclasses import replace
from io import StringIO
from typing import Mapping

from scicert import api, _INITIAL_SCIENTIFIC_BUILD
from scicert.campaign.generation_manifest import verify_generation
from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity
from scicert.evidence.attestations import verify_attestation
from scicert.numerics.rational import format_q, rational
from . import observed_training as measured
from .training_admission import AdmissionInputs, TrainingAdmission, validated_admission
from .trust_snapshot import TrustSnapshot


PROTOCOL = "scicert-evaluator-boundary-review-protocol/1"
MEASUREMENT_PROTOCOL = "scicert-observed-evaluator-boundary-review-protocol/1"
CONTROLS = "scicert-evaluator-boundary-controls/1"
STATEMENT = "scicert-evaluator-boundary-review-statement/1"
REVIEW = "scicert-evaluator-boundary-review/1"
ROLES = {"scientific", "technical"}


def _hash(value):
    return raw_digest(canonical(value))


def _fields(doc, fields, code):
    require(type(doc) is dict and set(doc) == fields, code)


def _unavailable(material, review_trust):
    custody = material.custody.trust
    return review_trust.withdrawn | review_trust.advisories | custody.withdrawn | custody.advisories


def _strict_admission(record, material):
    token = TrainingAdmission(lambda _: material).admit(record)
    receipt = validated_admission(token, decode(record)["record_digest"])
    require(receipt["custody"]["authenticated_training_exposure"] is True and
            receipt["generation_lock"]["authenticated_reward_policy"] is True,
            "TRAINING_ADMISSION_AUTHORITY_REQUIRED")
    return receipt


def _policy(material, contract, request):
    custody = material.custody
    return verify_generation(
        material.generation_manifest, ledger=custody.ledger, generation=decode(material.authority)["generation_id"],
        trust=custody.trust, now=custody.now, max_age=custody.max_age, request=request, contract=contract,
        partition=decode(material.observation)["exposure"]["partition"],
    )


def _mutate(raw, key, value):
    doc = decode(raw)
    doc[key] = value
    return canonical(doc)


def _replay_measurement(material, request, origin, trust):
    return measured.verify_observed_scalar(material.source, request, origin=origin, trust=trust,
                                          now=material.custody.now, max_age=material.custody.max_age)


def _alternate_locator(material, request):
    """Choose a real other row when available; otherwise try an absent identifier."""
    locator = request["locator"]
    table = csv.DictReader(StringIO(material.source.decode("utf-8"), newline=""))
    limit = Limits().string_chars
    for row in table:
        value = row[locator["column"]]
        if value != locator["value"] and len(value) <= limit and value.isascii() and value.isprintable():
            return {**locator, "value": value}
    return {**locator, "value": raw_digest(locator["value"].encode())}


def _measurement_controls(material, request, proof, reject):
    original = material.measurement_origin
    trust = material.custody.trust
    alternate_target = {**request["target"], "unit": request["target"]["unit"] + "/other"}
    if request["format"] == measured.CHART_REQUEST:
        # A valid substitute tests the signature even if a malformed chart would fail earlier.
        symbol = "s" if request["target"]["unit"] == "m" else "m"
        axes, _ = measured.symbol_scale(symbol)
        alternate_target = {**request["target"], "unit": symbol, "chart": {
            "type": {"kind": "difference", "dimension": list(axes)}, "scale": "1/1", "offset": "0/1"}}
    for name, field, value in [
        ("changed-acquisition-family", "family", raw_digest(request["family"].encode())),
        ("changed-measurement-label", "target", alternate_target),
        ("changed-feature-label", "features", [
            {**request["features"][0], "unit": request["features"][0]["unit"] + "/other"}, *request["features"][1:]
        ]),
    ]:
        changed = _mutate(material.request, field, value)
        reject(name, "signed_measurement", changed,
               lambda: _replay_measurement(material, changed, original, trust), {"ATTESTATION_SUBJECT"})
    reject("missing-publisher-origin", "signed_measurement", canonical({"origin": None}),
           lambda: _replay_measurement(material, material.request, None, trust), {"OBSERVED_ORIGIN_REQUIRED"})
    signature = proof["outcome"]["supporting_document_digests"]["signature"]
    revoked = TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers, trust.withdrawn | {signature}, trust.advisories)
    reject("withdrawn-publisher-origin", "signed_measurement", canonical({"withdrawn_signature": signature}),
           lambda: _replay_measurement(material, material.request, original, revoked), {"WITHDRAWN_ATTESTATION"})


def _protocol(raw, pin, material, record, covariance, review_trust, now, max_age):
    require(type(raw) is bytes and type(record) is bytes and type(covariance) is bytes and
            type(material) is AdmissionInputs and material.custody is not None
            and type(material.generation_manifest) is bytes, "BOUNDARY_REVIEW_ORIGINALS")
    require(raw_digest(raw) == pin, "BOUNDARY_REVIEW_PROTOCOL_PIN")
    protocol = decode(raw)
    expected = {"format", "generation", "manifest_digest", "request_digest", "contract_digest",
                "record_bytes_digest", "observation_digest", "covariance_source_digest", "checker",
                "reviewers", "trust_policy_digest", "max_review_age", "stated_assumptions"}
    observed_task = decode(material.contract).get("required_profile") == measured.PROFILE
    if observed_task:
        expected.add("measurement_origin_digest")
    _fields(protocol, expected, "BOUNDARY_REVIEW_PROTOCOL_FIELDS")
    require(type(review_trust) is TrustSnapshot and review_trust.fresh(now, max_age)
            and type(protocol["max_review_age"]) is int and 0 <= max_age <= protocol["max_review_age"]
            and type(material.custody.trust) is TrustSnapshot and material.custody.now == now,
            "BOUNDARY_REVIEW_CURRENT_TRUST")
    unavailable = _unavailable(material, review_trust)
    if observed_task:
        require(type(material.measurement_origin) is bytes
                and protocol["measurement_origin_digest"] == raw_digest(material.measurement_origin),
                "BOUNDARY_REVIEW_ORIGIN_PIN")
        require(protocol["measurement_origin_digest"] not in unavailable, "BOUNDARY_REVIEW_WITHDRAWN")
    require(protocol["format"] == (MEASUREMENT_PROTOCOL if observed_task else PROTOCOL)
            and protocol["generation"] == decode(material.authority)["generation_id"]
            and protocol["manifest_digest"] == raw_digest(material.generation_manifest)
            and protocol["request_digest"] == raw_digest(material.request)
            and protocol["contract_digest"] == raw_digest(material.contract)
            and protocol["observation_digest"] == raw_digest(material.observation)
            and protocol["record_bytes_digest"] == raw_digest(record)
            and protocol["covariance_source_digest"] == raw_digest(covariance)
            and protocol["checker"] == material.checker_build
            and protocol["trust_policy_digest"] == _hash(review_trust.issuers), "BOUNDARY_REVIEW_SUBJECT")
    assumptions = protocol["stated_assumptions"]
    require(type(assumptions) is list and all(type(s) is str and s for s in assumptions)
            and len(set(assumptions)) == len(assumptions), "BOUNDARY_REVIEW_ASSUMPTIONS")
    require(not {pin, protocol["generation"], protocol["manifest_digest"], protocol["checker"],
                 protocol["covariance_source_digest"], protocol["trust_policy_digest"], raw_digest(record),
                 raw_digest(material.source), raw_digest(material.observation), raw_digest(material.execution),
                 raw_digest(material.request), raw_digest(material.contract), raw_digest(material.authority)}
            .intersection(unavailable), "BOUNDARY_REVIEW_WITHDRAWN")
    _fields(protocol["reviewers"], ROLES, "BOUNDARY_REVIEW_ROLES")
    issuers = review_trust.issuers
    for signer in protocol["reviewers"].values():
        require(type(signer) is str and signer not in unavailable and signer in issuers
                and "review" in issuers[signer]["purposes"]
                and issuers[signer]["valid_from"] <= now <= issuers[signer]["valid_until"],
                "BOUNDARY_REVIEW_SIGNER")
        key = issuers[signer]["public_key"]
        require(unavailable.isdisjoint({"issuer:" + signer, key, "issuer-key:" + key, raw_digest(bytes.fromhex(key))}),
                "BOUNDARY_REVIEW_WITHDRAWN")
    return protocol


def reproduce_boundary_controls(record: bytes, material: AdmissionInputs, *, protocol: bytes, adopted_digest: str,
                                covariance_source: bytes, review_trust: TrustSnapshot, now: int, max_age: int):
    """Recompute all paired controls on the bound generation's selected reward event."""
    selected = _protocol(protocol, adopted_digest, material, record, covariance_source, review_trust, now, max_age)
    positive = _strict_admission(record, material)
    lock = positive["generation_lock"]
    assumptions = positive["claim_scope"]["assumptions"]
    require(sorted(selected["stated_assumptions"]) == sorted(assumptions), "BOUNDARY_REVIEW_ASSUMPTIONS")
    observed_task = selected["format"] == MEASUREMENT_PROTOCOL
    require(positive["fresh_outcome"] == "CONDITIONAL"
            and positive["decision_scope"] == (measured.CREDIT_SCOPE if observed_task else "mathematical-task/v1"),
            "BOUNDARY_REVIEW_POSITIVE_SCOPE")
    training_trust = material.custody.trust
    prior_signers = {lock["reviewer"], decode(material.generation_manifest)["evaluator_id"]}
    prior_signers.update(set(positive["dependencies"]["custody_authority"]) & set(training_trust.issuers))
    if observed_task:
        prior_signers.add(decode(material.request)["publisher"])
    dependencies = {item for value in positive["dependencies"].values()
                    for item in (value if type(value) is list else [value])}
    require(dependencies.isdisjoint(_unavailable(material, review_trust)), "BOUNDARY_REVIEW_WITHDRAWN")
    reviewers = list(selected["reviewers"].values())
    keys = [review_trust.issuers[name]["public_key"] for name in reviewers]
    require(len(set(keys)) == 2 and not set(reviewers).intersection(prior_signers) and
            not set(keys).intersection(training_trust.issuers[name]["public_key"] for name in prior_signers),
            "BOUNDARY_REVIEW_SEPARATION")

    base_policy = _policy(material, material.contract, material.request)
    require(base_policy == lock, "BOUNDARY_REVIEW_POSITIVE_POLICY")
    baseline_refs = {"admission":positive["admission_digest"], "policy":_hash(lock)}
    cases = []

    def rejection(name, baseline, variant, action, allowed):
        try:
            action()
        except VerificationError as error:
            require(error.code in allowed, "BOUNDARY_REVIEW_UNEXPECTED_REFUSAL", name+": "+error.code)
            code = error.code
        else:
            raise VerificationError("BOUNDARY_REVIEW_CONTROL_ACCEPTED", name)
        cases.append({"control":name, "positive":baseline_refs[baseline], "variant":raw_digest(variant),
                      "diagnostic":code, "rejection_reproduced":True})

    def verify_invalid(raw, expected):
        failure = api.verify(raw, backend="exact-rational", attachments=material.acquisition_attachments)
        require(failure.get("status") == "INVALID" and bool(failure.get("diagnostics")),
                "BOUNDARY_REVIEW_CONTROL_ACCEPTED")
        code = failure["diagnostics"][0]["code"]
        require(code == expected, "BOUNDARY_REVIEW_UNEXPECTED_REFUSAL")
        raise VerificationError(code)

    contract = decode(material.contract)
    key = "numerical_error_upper"
    require(key in contract["ceilings"], "BOUNDARY_REVIEW_ALLOWANCE_CONTROL_UNSUPPORTED")
    ceilings = {**contract["ceilings"], key:format_q(rational(contract["ceilings"][key])+1)}
    altered = _mutate(material.contract, "ceilings", ceilings)
    rejection("inflated-numerical-allowance", "policy", altered,
              lambda: _policy(material, altered, material.request),
              {"GENERATION_MANIFEST_SEMANTICS", "GENERATION_ROSTER_MEMBER_REQUIRED"})
    request = decode(material.request)
    if observed_task:
        goal = _mutate(material.request, "locator", _alternate_locator(material, request))
    else:
        goal = _mutate(material.request, "maximum_useful_width", format_q(rational(request["maximum_useful_width"])+1))
    altered = _mutate(material.contract, "request_digest", _hash(decode(goal)))
    rejection("substituted-target-row" if observed_task else "rebound-easier-target", "policy", canonical([raw_digest(goal),raw_digest(altered)]),
              lambda: _policy(material, altered, goal),
              {"GENERATION_MANIFEST_SEMANTICS", "GENERATION_ROSTER_MEMBER_REQUIRED"})

    changed_assumptions = sorted(set(contract["permitted_assumptions"]) ^ {"unregistered-scientific-premise"})
    altered = _mutate(material.contract, "permitted_assumptions", changed_assumptions)
    assumption_refusals = ({"OBSERVED_REWARD_SCOPE"} if observed_task else
                           {"GENERATION_MANIFEST_SEMANTICS", "GENERATION_ROSTER_MEMBER_REQUIRED"})
    rejection("substituted-reward-assumptions", "policy", altered,
              lambda: _policy(material, altered, material.request), assumption_refusals)

    authority = decode(material.authority)
    duplicate = _mutate(material.authority, "credited_reward_event_ids",
                        authority["credited_reward_event_ids"]+[contract["reward_event_id"]])
    if observed_task:
        proof = _replay_measurement(material, material.request, material.measurement_origin, training_trust)
        require(proof["profile"] == measured.PROFILE and _hash(proof) == positive["dependencies"]["proof"],
                "BOUNDARY_REVIEW_POSITIVE_SOURCE")
        baseline_refs["signed_measurement"] = _hash(proof)
    else:
        proof = api.verify(material.source, backend="exact-rational", attachments=material.acquisition_attachments)
        require(proof.get("profile") == "scientific-chain/v1" and _hash(proof) == positive["dependencies"]["proof"],
                "BOUNDARY_REVIEW_POSITIVE_SOURCE")
        baseline_refs["chain"] = _hash(proof)
    fresh_feedback = api.export_training(proof, contract, authority, execution=decode(material.execution))
    require(fresh_feedback["reward_eligibility"]["eligible"] is True
            and _hash(fresh_feedback) == positive["dependencies"]["feedback"], "BOUNDARY_REVIEW_POSITIVE_FEEDBACK")
    baseline_refs["feedback"] = _hash(fresh_feedback)

    def denied_feedback(permit, current, expected):
        result = api.export_training(proof, permit, current, execution=decode(material.execution))
        if result.get("status") == "INVALID":
            codes = [d["code"] for d in result.get("diagnostics", [])]
            require(codes == [expected] and "reward_eligibility" not in result, "BOUNDARY_REVIEW_UNEXPECTED_REFUSAL")
            raise VerificationError(expected)
        decision = result.get("reward_eligibility", {})
        require(decision.get("eligible") is False and expected in decision.get("reasons", []),
                "BOUNDARY_REVIEW_CONTROL_ACCEPTED")
        raise VerificationError(expected)

    rejection("duplicate-reward-event", "feedback", duplicate,
              lambda: denied_feedback(contract, decode(duplicate), "DUPLICATE_REWARD_EVENT"), {"DUPLICATE_REWARD_EVENT"})
    physical = {**contract,"credit_scope":"empirical-scientific/v1"}
    auth = {**authority,"contract_digest":_hash(physical)}
    denied_upgrade = "OBSERVED_REWARD_SCOPE" if observed_task else "EMPIRICAL_PROVED_OUTCOME_REQUIRED"
    rejection("conditional-as-empirical-credit", "feedback", canonical([physical,auth]),
              lambda: denied_feedback(physical, auth, denied_upgrade), {denied_upgrade})

    exposure = decode(material.observation)["exposure"]
    obs = _mutate(material.observation, "exposure", {**exposure,"partition":"confirmation"})
    rejection("confirmation-as-fit", "admission", obs, lambda: _strict_admission(record,replace(material,observation=obs)),
              {"TRAINING_ADMISSION_FIT_PARTITION_REQUIRED"})
    absent_exposure = _hash({"unrecorded_fit_exposure": exposure["exposure_id"]})
    obs = _mutate(material.observation, "exposure", {**exposure, "exposure_id": absent_exposure})
    rejection("unrecorded-fit-exposure", "admission", obs,
              lambda: _strict_admission(record, replace(material, observation=obs)), {"EXPOSURE_REQUIRED"})
    rejection("missing-authenticated-custody", "admission", canonical({"custody":None}),
              lambda: _strict_admission(record,replace(material,custody=None)), {"TRAINING_ADMISSION_AUTHORITY_REQUIRED"})
    old = _mutate(material.authority, "current", False)
    rejection("stale-generation", "admission", old, lambda: _strict_admission(record,replace(material,authority=old)),
              {"TRAINING_ADMISSION_GENERATION_NOT_CURRENT"})
    row = decode(record)
    row["claim_scope"]["scope"] += "/changed"
    row["record_digest"] = _hash({k:v for k,v in row.items() if k!="record_digest"})
    bad_row = canonical(row)
    rejection("changed-claim-scope", "admission", bad_row, lambda: _strict_admission(bad_row,material),
              {"TRAINING_ADMISSION_ROW_MISMATCH"})
    # Change a source alias without changing its semantic data, then recompute its own digest.
    alias = material.source+b" "
    rejection("different-original-source", "admission", alias,
              lambda: _strict_admission(record,replace(material,source=alias)), {"TRAINING_ADMISSION_SOURCE_REQUEST"})

    if observed_task:
        _measurement_controls(material, request, proof, rejection)
    else:
        data = decode(material.source)
        data["dependency_edges"][0]["shared_error_groups"] = []
        changed = canonical(data)
        rejection("erased-shared-error-dependence", "chain", changed,
                  lambda: verify_invalid(changed, "SCIENTIFIC_SHARED_ERROR_GROUPS"), {"SCIENTIFIC_SHARED_ERROR_GROUPS"})
    covariance = api.verify(covariance_source, backend="exact-rational")
    require(covariance.get("profile") == "validation/v1" and covariance.get("status") == "OPEN"
            and bool(covariance.get("outcome",{}).get("covariance_checks")), "BOUNDARY_REVIEW_POSITIVE_COVARIANCE")
    baseline_refs["auxiliary_covariance"] = _hash(covariance)
    cov = decode(covariance_source)
    measurement = next((m for m in cov["measurements"] if len(m["covariance"]) >= 2), None)
    require(measurement is not None, "BOUNDARY_REVIEW_COVARIANCE_CONTROL_UNSUPPORTED")
    matrix = measurement["covariance"]
    off_diagonal = format_q(rational(matrix[0][0])+rational(matrix[1][1])+1)
    matrix[0][1] = matrix[1][0] = off_diagonal
    bad_cov = canonical(cov)
    rejection("non-PSD-covariance/auxiliary-validation-v1", "auxiliary_covariance", bad_cov,
              lambda: verify_invalid(bad_cov,"COVARIANCE_NOT_PSD"), {"COVARIANCE_NOT_PSD"})
    require(material.checker_build == build_identity() == _INITIAL_SCIENTIFIC_BUILD,
            "BOUNDARY_REVIEW_CHECKER_CHANGED")
    result = {"format":CONTROLS, "protocol_digest":adopted_digest, "generation_id":lock["generation_id"],
              "reward_event_id":lock["reward_event_id"], "reward_contract_digest":lock["contract_digest"],
              "checker":material.checker_build, "record_digest":positive["record_digest"], "positive_checks":baseline_refs,
              "controls":cases, "review_trust_policy":selected["trust_policy_digest"], "admitted_assumptions":assumptions,
              "scope":("publisher-reported fit observation and auxiliary exact covariance verifier"
                       if observed_task else "selected mathematical task and auxiliary exact covariance verifier"),
              "empirical_qualification_established":False, "human_acceptance_established":False}
    return {**result, "controls_digest":_hash(result)}


def review_statement(controls, *, role, disposition, findings):
    """Payload to sign after a reviewer has inspected the reproduced control evidence."""
    require(type(role) is str and role in ROLES and type(disposition) is str
            and disposition in {"ACCEPT_SCOPED_BOUNDARY","CHANGES_REQUIRED"}
            and type(findings) is str and findings.strip(), "BOUNDARY_REVIEW_STATEMENT")
    return {"format":STATEMENT, "controls_digest":controls["controls_digest"], "role":role, "disposition":disposition,
            "findings":findings, "assumptions":controls["admitted_assumptions"], "scope":controls["scope"]}


def verify_evaluator_review(record: bytes, material: AdmissionInputs, *, signatures, attachments: Mapping[str,bytes], **options):
    """Reproduce controls, then verify both host-selected reviewers' signed judgments."""
    controls = reproduce_boundary_controls(record,material,**options)
    _fields(signatures, ROLES, "BOUNDARY_REVIEW_SIGNATURES")
    protocol = decode(options["protocol"])
    trust, now, age = options["review_trust"], options["now"], options["max_age"]
    unavailable = _unavailable(material, trust)
    decisions = {}
    for role in sorted(ROLES):
        attestation = signatures[role]
        require(type(attestation) is dict and attestation.get("signer_id") == protocol["reviewers"][role]
                and _hash(attestation) not in unavailable and controls["controls_digest"] not in unavailable,
                "BOUNDARY_REVIEW_SIGNER")
        body = verify_attestation(attestation,attachments,trust.issuers,subject=controls["controls_digest"],
                                  purpose="review",evaluation_time=now,max_age=age,withdrawn=unavailable)
        require(type(body) is dict and body == review_statement(controls,role=role,disposition=body.get("disposition"),
                                                                findings=body.get("findings")), "BOUNDARY_REVIEW_STATEMENT")
        decisions[role] = {"signer":attestation["signer_id"], "attestation":_hash(attestation), "statement":body}
    return {"format":REVIEW, "controls":controls, "review_trust":trust.identity(), "evaluated_at":now,
            "decisions":decisions, "both_reviewers_accept_scoped_boundary":all(
                step["statement"]["disposition"] == "ACCEPT_SCOPED_BOUNDARY" for step in decisions.values()),
            "human_identity_or_organizational_independence_established":False, "training_release_authorized":False,
            "empirical_qualification_established":False}
