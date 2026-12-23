"""Installed review of a stored solver result against separately adopted originals."""

import json

from scicert.api import verify
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.store import ContentStore
from scicert.evidence.geolean_handoff_common import original_reader
from scicert.evidence.solver_witness_intake import prepare_solver_witness

FORMAT = "scicert-language-supplied-solver-review/1"
MARKER = "supplied-result-review.json"
_CODE = "SUPPLIED_SOLVER_REVIEW"


def _artifact(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _review_projection(native):
    """Compare mathematical and checker identity across distinct proof captures."""
    return {
        "claim_sha256": native["claim_sha256"],
        "kernel_scope": native["kernel_scope"],
        "checker_build": native["checker_build"],
        "registry": native["registry"],
        "compiler_sha256": native["input_command"]["compiler_sha256"],
        "proof_environment_sha256": native["proof_environment"]["manifest_sha256"],
        "proof_source_sha256": native["proof_source_sha256"],
        "method_sources": native["method_sources"],
        "method_audits": {name: report["axioms"] for name, report in native["method_audits"].items()},
        "input_audits": {name: report["axioms"] for name, report in native["input_audits"].items()},
    }


def _retained_projection(raw, pin, originals, limits):
    require(type(raw) is bytes and raw_digest(raw) == pin, _CODE + "_REPLAY_PIN")
    manifest = decode(raw, limits)
    require(type(manifest) is dict and manifest.get("format") == FORMAT
            and manifest.get("status") == "CHECKED_DISCRETE_BOUND", _CODE + "_REPLAY_FORMAT")
    inventory = manifest.get("roles")
    require(type(inventory) is dict
            and all(inventory.get(role) == meta for role, meta in originals.items()),
            _CODE + "_REPLAY_ORIGINALS")
    projection = manifest.get("native_projection")
    require(type(projection) is dict, _CODE + "_REPLAY_FORMAT")
    return projection


def review_supplied_result(selection, packet, request, *, selected_sha256,
                           proof_backend=None, replay=None, limits=None):
    """Prepare original witnesses, or check them using the approved native environment.

    An optional replay selects an earlier manifest by its independently supplied
    raw digest. The current proof runs over the same original stored result and
    request, with separate source and object evidence retained for this capture.
    """
    limits = limits or Limits()
    prepared = prepare_solver_witness(selection, packet, request, adopted_digest=selected_sha256,
                                      budget=Budget(limits))
    selected = {"selection": selection, "stored_result": packet, "independent_request": request}
    original_roles = {role: _artifact(raw) for role, raw in selected.items()}
    expected = None
    if replay is not None:
        require(proof_backend is not None, _CODE + "_BACKEND")
        expected = _retained_projection(*replay, original_roles, limits)

    selected["prepared_witness"] = canonical(prepared, limits)
    manifest = {
        "format": FORMAT,
        "status": "HOST_WITNESS_PREPARED",
        "requested_claim": prepared["original_claim"],
        "requested_affine_quantity_enclosure": prepared["requested_quantity"],
        "unresolved_physical_error_channels": prepared["unresolved_channels"],
        "producer_execution": "UNESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
        "native_projection": None,
        "retained_manifest_sha256": replay[1] if replay is not None else None,
    }
    if proof_backend is not None:
        require(isinstance(proof_backend, LeanInstallation) and proof_backend.artifact_directory is not None,
                _CODE + "_BACKEND", "Select an approved Lean environment and proof store")
        result = verify(packet, requested_claim=request, proof_backend=proof_backend, limits=limits)
        selected["native_review"] = (json.dumps(result, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
        manifest["native_status"] = result["status"]
        manifest["native_diagnostic_codes"] = [item["code"] for item in result["diagnostics"]]
        if not result.get("kernel_checked"):
            manifest["status"] = "CHECKER_NOT_ESTABLISHED"
        else:
            native = result["outcome"]["kernel_evidence"]
            require(native["accepted"] and native["per_input_kernel_proof"]
                    and native["kernel_separate_request_correspondence_established"]
                    and native["source_sha256"] == original_roles["stored_result"]["sha256"]
                    and native["request_sha256"] == original_roles["independent_request"]["sha256"]
                    and native["claim"] == prepared["original_claim"], _CODE + "_NATIVE_BINDING")
            projection = _review_projection(native)
            if expected is not None:
                require(projection == expected, _CODE + "_REPLAY_MISMATCH")
            store = ContentStore(proof_backend.artifact_directory)
            read_original = original_reader(
                lambda pin: store.get_attachment(pin, max_bytes=limits.bytes), frozenset(), prefix=_CODE,
            )
            selected["proof_source"] = read_original(native["proof_source_sha256"])
            selected["proof_object"] = read_original(native["proof_object_sha256"])
            manifest["status"] = "CHECKED_DISCRETE_BOUND"
            manifest["native_projection"] = projection
    manifest["roles"] = {role: _artifact(raw) for role, raw in selected.items()}
    return manifest, {raw_digest(raw): raw for raw in selected.values()}
