"""Prepare original profile-admission inputs for the GeoLean authority proof."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.profile_registry import reviewed_test_roles
from .geolean_handoff_common import fields, original_reader, verify_source_index


REQUEST = "scicert-profile-admission-proof-request/1"
RESULT = "scicert-profile-admission-proof-preparation/1"
INTAKE = "GEOLEAN-IN-W40-A01"
THEOREMS = (
    "GeoLean.General.ProfileAdmission.check_accepts",
    "GeoLean.General.ProfileAdmission.check_preserves_origin",
)
PREFIX = "PROFILE_ADMISSION_PROOF"
CONTRACT_ROLES = (
    "source", "build", "semantics", "evidenceRules", "claimScope",
    "positiveTests", "negativeTests", "resourceLimits",
)
LANGUAGE_REQUEST = "scicert-language-proof-consumer-request/1"
LANGUAGE_RESULT = "scicert-language-proof-consumer-preparation/1"
LANGUAGE_THEOREMS = (
    "GeoLean.General.ProfileAdmission.bindProofConsumer_accepts",
    "GeoLean.General.ProfileAdmission.bindProofConsumer_exact",
)
LANGUAGE_ROLES = ("request", "logicalFoundation", "answerSlot", "target")


def prepare_profile_admission(request_raw, *, adopted_request_sha256, originals, admission, trust, budget=None,
                              unavailable=()):
    """Bind an independently selected proof request to a current host admission."""
    budget = budget or Budget()
    require(type(request_raw) is bytes and isinstance(originals, Mapping), PREFIX + "_ORIGINALS")
    request_digest = raw_digest(request_raw)
    require(request_digest == adopted_request_sha256, PREFIX + "_SELECTION")
    blocked = frozenset({*trust.withdrawn, *trust.advisories, *unavailable})
    require(request_digest not in blocked, PREFIX + "_RESTRICTED")
    request = fields(
        decode(request_raw, budget.limits),
        ("format", "origin", "binding", "trust_snapshot", "contract", "producer", "reviewer",
         "review", "reviewed_tests", "verifier"),
        PREFIX + "_REQUEST",
    )
    binding = admission.binding
    require(request["format"] == REQUEST and request["binding"] == binding.identity
            and request["trust_snapshot"] == trust.identity(), PREFIX + "_ADMISSION")
    require(request["origin"] in ("builtIn", "independent"), PREFIX + "_ORIGIN")
    contract = fields(request["contract"], ("name", "version", *CONTRACT_ROLES), PREFIX + "_CONTRACT")
    manifest = admission.profile.manifest
    require((contract["name"], contract["version"]) == (manifest["name"], manifest["version"]),
            PREFIX + "_CONTRACT")
    read = original_reader(
        originals.__getitem__, blocked | {request_digest},
        prefix=PREFIX,
    )

    def material(index):
        return verify_source_index(index, read, budget, prefix=PREFIX)

    pins = {role: material(contract[role]) for role in CONTRACT_ROLES}
    producer = material(request["producer"])
    reviewer = material(request["reviewer"])
    review = material(request["review"])
    tests = material(request["reviewed_tests"])
    verifier = material(request["verifier"])
    require(pins["source"] == manifest["source"] and pins["build"] == manifest["build"]
            and pins["claimScope"] == binding.declaration["scope"]
            and pins["resourceLimits"] == raw_digest(canonical(manifest["limits"], budget.limits))
            and tests == manifest["tests"]["artifact"]
            and review == binding.binding_receipt["review_payload"], PREFIX + "_REVIEW_SCOPE")
    require(producer == raw_digest(canonical(manifest["producer"], budget.limits))
            and reviewer == raw_digest(canonical(binding.binding_receipt["reviewer"], budget.limits)),
            PREFIX + "_ISSUER_SCOPE")
    require(pins["positiveTests"] != pins["negativeTests"], PREFIX + "_TEST_ROLES")
    test_premise = "Use independent case review to relate the separate positive and negative originals to the reviewed test artifact."
    if admission.profile.reviewed_tests_raw is not None:
        roles = reviewed_test_roles(read(tests))
        require(all(contract[role] == reference for role, reference in roles.items()), PREFIX + "_TEST_ROLES")
        test_premise = "Replay the original reviewed positive and negative test roles on the selected build."

    method = admission.method
    charter = method.charter
    lifecycle = admission.lifecycle
    governance = {
        "format": "scicert-method-profile-governance-context/1",
        "binding": binding.identity,
        "charter": method.identity,
        "profile": admission.profile.identity,
        "method_release_receipt": method.receipt_identity,
        "profile_admission_receipt": admission.profile.receipt_identity,
        "binding_receipt": binding.receipt_identity,
        "dossier": {
            "scope": charter["scope"], "theorem": charter["theorem"], "bridge": charter["bridge"],
            "counterexamples": list(charter["counterexamples"]),
        },
        "trust_snapshot": lifecycle["trust_snapshot"],
        "lifecycle_sha256": raw_digest(canonical(lifecycle)),
        "admission_decision": lifecycle["admission_decision"],
        "scope": lifecycle["scope"],
        "qualification_status": lifecycle["qualification_status"],
    }
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": request_digest,
        "binding": binding.identity, "method": admission.method.identity, "profile": admission.profile.identity,
        "trust_snapshot": trust.identity(), "formal_intake": INTAKE, "required_theorems": list(THEOREMS),
        "governance": governance,
        "application": {"origin": request["origin"], "producer": request["producer"], "contract": contract},
        "approval": {
            "record": request["review"], "reviewer": request["reviewer"],
            "verifier": request["verifier"], "contract": contract,
        },
        "reviewed_tests_sha256": tests, "verifier_sha256": verifier,
        "remaining_premises": [
            "Bind the supplemental semantics and evidence rules to the independently approved profile.",
            test_premise,
            "Bind the selected verifier artifact to independent environment approval and replay the exact GeoLean request.",
        ],
        "kernel_checked": False, "third_party_deployment_established": False,
    }


def prepare_language_proof_consumer(
    expected_raw, supplied_raw, *, adopted_expected_sha256, originals, admission, trust, budget=None,
):
    """Prepare the exact selected proof consumer with both original binding documents."""
    budget = budget or Budget()
    prefix = "LANGUAGE_PROOF_CONSUMER"
    require(type(expected_raw) is bytes and type(supplied_raw) is bytes and isinstance(originals, Mapping),
            prefix + "_ORIGINALS")
    require(len(expected_raw) + len(supplied_raw) <= budget.limits.bytes, "BYTE_LIMIT")
    expected_sha256, supplied_sha256 = raw_digest(expected_raw), raw_digest(supplied_raw)
    require(expected_sha256 == adopted_expected_sha256, prefix + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint((expected_sha256, supplied_sha256)), prefix + "_RESTRICTED")
    expected = fields(
        decode(expected_raw, budget.limits), ("format", "profile_admission_request", *LANGUAGE_ROLES),
        prefix + "_REQUEST",
    )
    supplied = decode(supplied_raw, budget.limits)
    require(expected["format"] == LANGUAGE_REQUEST and canonical(expected, budget.limits)
            == canonical(supplied, budget.limits), prefix + "_BINDING")

    read = original_reader(
        originals.__getitem__, blocked | {expected_sha256, supplied_sha256}, prefix=prefix,
    )
    profile_index = expected["profile_admission_request"]
    profile_sha256 = verify_source_index(profile_index, read, budget, prefix=prefix)
    for role in LANGUAGE_ROLES:
        verify_source_index(expected[role], read, budget, prefix=prefix)
    profile = prepare_profile_admission(
        read(profile_sha256), adopted_request_sha256=profile_sha256, originals=originals,
        admission=admission, trust=trust, budget=budget,
    )
    binding = {"consumer": profile["application"]["contract"],
               **{role: expected[role] for role in LANGUAGE_ROLES}}
    return {
        "format": LANGUAGE_RESULT, "status": "OPEN", "expected_sha256": expected_sha256,
        "supplied_sha256": supplied_sha256, "profile_preparation": profile,
        "formal_intake": "GEOLEAN-IN-W40-LANG01", "required_theorems": list(LANGUAGE_THEOREMS),
        "proof_consumer_binding": binding, "kernel_checked": False, "qualification_status": "NOT_QUALIFIED",
        "remaining_premises": [
            "Elaborate the typed target and answer slot under the selected logical foundation.",
            "Verify the original proof and its independently approved environment, declaration and axiom audit.",
        ],
    }
