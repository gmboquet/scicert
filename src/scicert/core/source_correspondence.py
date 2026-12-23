"""Exact source/request binding for the versioned scientific frontend.

A correspondence is a receipt of a separate kernel decision, never a proof
constructed by echoing Python data. Legacy migration preserves authority and
assumptions exactly and does not itself admit the migrated result.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from functools import lru_cache
import json
import re
from importlib.resources import files
from typing import Any

from .budget import Limits
from .codec import digest, ingress, raw_digest
from .errors import require
from .lean_audit import ALLOWED
from .scientific_types import Declaration, _model_target_identity, revalidate_declaration


_SHA256 = re.compile(r"sha256:[0-9a-f]{64}")


@lru_cache(maxsize=1)
def language_contract() -> dict[str, Any]:
    resource = files("scicert.spec").joinpath("language-versions.json")
    return json.loads(resource.read_text())


@dataclass(frozen=True)
class SourceRequest:
    root_kind: str
    target: str
    authority: str
    assumptions: tuple[str, ...]
    source_digest: str
    request_digest: str


@dataclass(frozen=True)
class Correspondence:
    declaration: Declaration
    request: SourceRequest
    conclusion_digest: str
    kernel_receipt: dict[str, Any]

    def receipt(self) -> dict[str, Any]:
        return {
            "format": language_contract()["correspondence_format"],
            "source": self.declaration.source_digest,
            "request": self.request.request_digest,
            "conclusion": self.conclusion_digest,
            "root_kind": self.request.root_kind,
            "authority": self.request.authority,
            "assumptions": list(self.request.assumptions),
            "kernel_receipt": deepcopy(self.kernel_receipt),
            "scientific_qualification": "separate profile-admission decision",
        }


def _is_digest(value: Any) -> bool:
    return type(value) is str and _SHA256.fullmatch(value) is not None


def decode_request(raw: bytes, *, source_digest: str, limits: Limits | None = None) -> SourceRequest:
    require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
    value = ingress(raw, limits)
    require(type(value) is dict, "REQUEST_SHAPE")
    require(set(value) == {"format", "root_kind", "target", "authority", "assumptions", "source"}, "REQUEST_FIELDS")
    require(value["format"] == language_contract()["request_format"], "REQUEST_FORMAT")
    require(_is_digest(source_digest) and value["source"] == source_digest, "REQUEST_SOURCE")
    require(value["root_kind"] in language_contract()["root_kinds"], "REQUEST_ROOT_KIND")
    require(_is_digest(value["target"]), "REQUEST_TARGET")
    require(value["authority"] in ("mathematical", "empirical", "review", "operational"), "REQUEST_AUTHORITY")
    require(type(value["assumptions"]) is list, "REQUEST_ASSUMPTIONS")
    require(all(_is_digest(item) for item in value["assumptions"]), "REQUEST_ASSUMPTION")
    require(len(set(value["assumptions"])) == len(value["assumptions"]), "DUPLICATE_ASSUMPTION")
    request = SourceRequest(
        value["root_kind"], value["target"], value["authority"], tuple(value["assumptions"]),
        source_digest, raw_digest(raw),
    )
    object.__setattr__(request, "_request_bytes", raw)
    return request


def revalidate_request(
    request: SourceRequest, source_digest: str, *, limits: Limits | None = None,
) -> SourceRequest:
    require(type(request) is SourceRequest, "REQUEST_IDENTITY")
    raw = getattr(request, "_request_bytes", None)
    require(type(raw) is bytes, "REQUEST_IDENTITY")
    original = decode_request(raw, source_digest=source_digest, limits=limits)
    require(original == request, "REQUEST_IDENTITY")
    return original


def declaration_request_target(declaration: Declaration) -> str:
    """Return the selector for a declaration already checked against its source."""
    return _model_target_identity(declaration) if declaration.kind == "target" else declaration.denotation_digest


def validate_declaration_request(declaration: Declaration, request: SourceRequest) -> None:
    require(request.source_digest == declaration.source_digest, "REQUEST_SOURCE")
    if request.root_kind == "coverage-report" and declaration.kind in ("qoi", "world"):
        require(request.authority == "mathematical", "REPORT_AUTHORITY")
    require(request.root_kind == "scientific-declaration", "UNSUPPORTED_ROOT_PROFILE")
    require(request.authority == "mathematical", "DECLARATION_REQUEST_AUTHORITY")
    require(request.target == declaration_request_target(declaration), "FOREIGN_REQUEST")


def conclusion_identity(declaration: Declaration, request: SourceRequest) -> str:
    return digest({
        "format": "scicert-denoted-conclusion/0.1",
        "source": declaration.source_digest,
        "request": request.request_digest,
        "target": request.target,
        "authority": request.authority,
        "assumptions": list(request.assumptions),
    })


def require_native_declaration_binding(
    result: Any,
    declaration: Declaration,
    request: SourceRequest,
    *,
    environment: str,
    compiler: str,
) -> None:
    """Check that the native proof report belongs to this correspondence and runtime."""
    code = "CONTEXT_INGRESS_NATIVE_BINDING"
    require(type(result) is dict, code)
    correspondence = result.get("correspondence")
    evidence = result.get("kernel_evidence")
    require(type(correspondence) is dict and type(evidence) is dict, code)
    receipt = correspondence.get("kernel_receipt")
    require(type(receipt) is dict and receipt.get("environment") == environment, code)
    require(evidence.get("declaration_binding") == {
        "source": declaration.source_digest,
        "request": request.request_digest,
        "conclusion": conclusion_identity(declaration, request),
    }, code)
    manifest = evidence.get("proof_environment")
    command = evidence.get("input_command")
    require(type(manifest) is dict and manifest.get("manifest_sha256") == environment, code)
    require(type(command) is dict and command.get("compiler_sha256") == compiler
            and type(command.get("returncode")) is int and command["returncode"] == 0, code)
    require(_is_digest(evidence.get("proof_source_sha256"))
            and _is_digest(evidence.get("proof_object_sha256")), code)


def _check_kernel_receipt(receipt: Any, source: str, request: str, conclusion: str) -> dict[str, Any]:
    require(type(receipt) is dict, "KERNEL_RECEIPT")
    expected = {"format", "backend", "source", "request", "conclusion", "accepted", "axioms", "environment"}
    require(set(receipt) == expected, "KERNEL_RECEIPT_FIELDS")
    require(receipt["format"] == "scicert-kernel-source-receipt/0.1", "KERNEL_RECEIPT_FORMAT")
    require(receipt["backend"] == "owned-lean-kernel/v1", "KERNEL_BACKEND")
    require(receipt["source"] == source and receipt["request"] == request, "KERNEL_REQUEST_BINDING")
    require(receipt["conclusion"] == conclusion, "KERNEL_CONCLUSION")
    require(receipt["accepted"] is True, "KERNEL_REJECTED")
    require(type(receipt["axioms"]) is list and all(type(axiom) is str for axiom in receipt["axioms"]),
            "KERNEL_AXIOMS")
    require(set(receipt["axioms"]) <= ALLOWED, "FORBIDDEN_AXIOM")
    require(_is_digest(receipt["environment"]), "PROOF_ENVIRONMENT")
    return deepcopy(receipt)


def bind_correspondence(
    declaration: Declaration,
    request: SourceRequest,
    kernel_receipt: dict[str, Any],
    *,
    limits: Limits | None = None,
) -> Correspondence:
    """Bind exact bytes and requested claim to an independent kernel receipt."""
    declaration = revalidate_declaration(declaration, limits=limits)
    request = revalidate_request(request, declaration.source_digest, limits=limits)
    validate_declaration_request(declaration, request)
    conclusion = conclusion_identity(declaration, request)
    checked = _check_kernel_receipt(kernel_receipt, declaration.source_digest, request.request_digest, conclusion)
    return Correspondence(declaration, request, conclusion, checked)


def migrate_legacy(
    receipt: dict[str, Any],
    *,
    source_version: str,
    target_version: str,
) -> dict[str, Any]:
    """Explicitly re-label a retained receipt without upgrading its meaning."""
    versions = language_contract()["versions"]
    require(source_version in versions and versions[source_version]["migration"] == "explicit-only", "LEGACY_VERSION")
    require(target_version == language_contract()["current"], "MIGRATION_TARGET")
    expected = {"source", "request", "conclusion", "authority", "assumptions"}
    require(type(receipt) is dict and set(receipt) == expected, "LEGACY_RECEIPT")
    require(type(receipt["assumptions"]) is list, "LEGACY_ASSUMPTIONS")
    migrated = deepcopy(receipt)
    migrated.update({
        "format": "scicert-explicit-migration/0.1",
        "source_version": source_version,
        "target_version": target_version,
        "admission": "NOT_ADMITTED",
    })
    # Recompute rather than trust a producer-provided preservation Boolean.
    require(migrated["authority"] == receipt["authority"], "AUTHORITY_UPGRADE")
    require(migrated["assumptions"] == receipt["assumptions"], "ASSUMPTION_UPGRADE")
    return migrated
