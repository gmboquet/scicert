"""Training targets for exact numbers and SI reference quantities of closed programs.

The host selects the program and the target independently. Lean checks the
translation, original bytes and execution outcome for this input, using the
existing v1 compiler validator. The result has no empirical interpretation.
"""
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from scicert import _INITIAL_SCIENTIFIC_BUILD
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity, registry_identity
from scicert.core.lean_audit import ALLOWED
from scicert.core.lean_bridge import LeanInstallation
from scicert.numerics.rational import rational


PROFILE = "native-scalar-result/v1"
BACKEND = "lean4/owned-compiler-native"
KERNEL_SCOPE = "ORIGINAL_SOURCE_AND_TYPED_IR_EXACT_SCALAR"
REQUEST = "scicert-native-scalar-training-request/1"
QUANTITY_REQUEST = "scicert-native-scalar-training-request/2"
VALUE_STATUS = "KERNEL_PROVED_SCALAR"
ORIGIN_SCOPE = "CLOSED_SCIENTIFIC_PROGRAM"
CLAIM_SCOPE = "dimensionless-exact-result-of-closed-program"
QUANTITY_CLAIM_SCOPE = "exact-si-reference-difference-quantity-of-closed-program"


def validate_request(q):
    require(type(q) is dict and q.get("format") in (REQUEST, QUANTITY_REQUEST), "NATIVE_SCALAR_REQUEST")
    keys = {"format", "request_id", "target_id", "binding", "expected_value", "source_digest", "environment_manifest"}
    if q["format"] == QUANTITY_REQUEST:
        keys.add("expected_quantity")
    require(set(q) == keys and q["binding"] == "result"
            and all(type(q[k]) is str and q[k].strip() for k in ("request_id", "target_id")),
            "NATIVE_SCALAR_REQUEST")
    for k in ("source_digest", "environment_manifest"):
        require(type(q[k]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", q[k]) is not None, "NATIVE_SCALAR_REQUEST")
    rational(q["expected_value"])
    if q["format"] == QUANTITY_REQUEST:
        # CompilerNative.Value.quantity contains its SI-reference rational and
        # seven-axis dimension. No affine point origin or requested display unit
        # is present in that theorem. Its own unit-token reductions fix all
        # source scales (e.g. cm to m) before the equality with this value.
        target = q["expected_quantity"]
        require(type(target) is dict and set(target) == {"dimension", "chart", "scale", "offset"} and
                target["chart"] == "si-reference-difference" and target["scale"] == "1/1" and
                target["offset"] == "0/1", "NATIVE_QUANTITY_CHART")
        dimension = target["dimension"]
        require(type(dimension) is list and len(dimension) == 7 and
                all(type(e) is int and -127 <= e <= 127 for e in dimension), "NATIVE_QUANTITY_DIMENSION")


def claim_scope_for_request(q):
    return QUANTITY_CLAIM_SCOPE if q["format"] == QUANTITY_REQUEST else CLAIM_SCOPE


def target_for_request(q):
    validate_request(q)
    result = {"target_id": q["target_id"], "binding": q["binding"], "value": q["expected_value"]}
    if q["format"] == QUANTITY_REQUEST:
        result["quantity"] = q["expected_quantity"]
    return result


def _require_kernel_value(execution, q):
    value = {"kind": "number", "value": q["expected_value"]}
    if q["format"] == QUANTITY_REQUEST:
        value.update(kind="quantity", dimension=q["expected_quantity"]["dimension"])
    require(execution["status"] == "SUCCESS" and canonical(execution["value"]) == canonical(value),
            "NATIVE_SCALAR_TARGET_MISMATCH")


def verify_native_scalar(source: bytes, request: bytes, *, proof_backend: LeanInstallation):
    """Fresh kernel verification for a previously selected source and point target.

    Only stable proof identifiers go into fit records so a repeat verification
    can compare them. Performance data for the training operation is supplied
    separately by the host.
    """
    from scicert.language.v1 import compiler_native as native
    from scicert.language.v1.ast import LanguageError

    q = decode(request)
    validate_request(q)
    require(type(source) is bytes and raw_digest(source) == q["source_digest"], "NATIVE_SCALAR_SOURCE")
    require(type(proof_backend) is LeanInstallation, "NATIVE_SCALAR_APPROVED_BACKEND_REQUIRED")
    require(proof_backend.proof_environment.identity == q["environment_manifest"], "NATIVE_SCALAR_ENVIRONMENT")
    require(build_identity() == _INITIAL_SCIENTIFIC_BUILD, "NATIVE_SCALAR_CHECKER_CHANGED")
    with TemporaryDirectory(prefix="scicert-native-scalar-") as directory:
        try:
            artifact = native.certify_native(source, proof_backend=proof_backend, proof_source=Path(directory)/"Scalar.lean")
        except LanguageError as error:
            raise VerificationError(error.code, error.message) from error

    verification, evidence = artifact["verification"], artifact["evidence"]
    require(verification["accepted"] is True and verification["kernel_checked"] is True
            and verification["per_input_kernel_proof"] is True and evidence["source_sha256"] == q["source_digest"]
            and verification["proof_environment"]["manifest_sha256"] == q["environment_manifest"]
            and verification["checker_build"] == build_identity() == _INITIAL_SCIENTIFIC_BUILD
            and verification["registry"] == registry_identity(), "NATIVE_SCALAR_KERNEL_BINDING")
    for key, names in (("method_audits", native.METHOD_AUDITS), ("input_audits", native.INPUT_AUDITS)):
        audits = verification[key]
        require(set(audits) == set(names) and all(r["printed"] and r["passed"] and set(r["axioms"]) <= ALLOWED
                for r in audits.values()), "NATIVE_SCALAR_THEOREM_AUDIT")
    execution = evidence["execution"]
    expected = q["expected_value"]
    _require_kernel_value(execution, q)
    roots = {"original_source": evidence["source_sha256"], "typed_ir": evidence["typed_ir_sha256"],
             "translated_evidence": raw_digest(canonical(evidence)), "kernel_theorem": verification["proof_source_sha256"],
             "axiom_audits": raw_digest(canonical([verification["input_audits"], verification["method_audits"]])),
             "proof_environment_manifest": q["environment_manifest"], **verification["method_sources"]}
    return {"status": "PROVED", "mathematical_qualification": "ESTABLISHED", "kernel_checked": True,
            "source_digest": q["source_digest"], "root_digest": q["source_digest"], "profile": PROFILE,
            "outcome": {"status": "PROVED", "request_digest": raw_digest(canonical(q)), "request_id": q["request_id"],
                        "target": target_for_request(q),
                        "identified_target_enclosure": {"lower": expected, "upper": expected},
                        "identified_target_values": [expected], "identified_target_width": "0/1", "maximum_useful_width": "0/1",
                        "numerical_error_upper": "0/1", "risk_upper": None, "task_useful_accuracy_met": True,
                        "kernel_scope": KERNEL_SCOPE, "native_profile_replay_established": True,
                        "empirical_validation_established": False, "actual_study_sampling_established": False,
                        "assumptions": [], "supporting_document_digests": roots,
                        "not_established":["EMPIRICAL_VALIDATION_NOT_ESTABLISHED"]}}
