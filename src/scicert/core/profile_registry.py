"""Authenticated, version-bound scientific profile admission and receipts.

Manifests and producer declarations have no authority by themselves. Admission
requires a fresh independent Ed25519 review under a host-selected TrustSnapshot
and exact bytes for every reviewed artifact. No profile code is executed here.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from functools import lru_cache
import json
import re
from importlib.resources import files
from typing import Any

from jsonschema import Draft202012Validator, validators

from .budget import Limits
from .codec import canonical, decode, digest, raw_digest
from .errors import VerificationError, require
from .profile_witness import witness_schema
from ..evidence.attestations import attestation_dependencies, require_independent_reviewer, verify_attestation
from ..policy.trust_snapshot import TrustSnapshot


REVIEWED_TESTS_FORMAT = "scicert-profile-reviewed-tests/1"
_TEST_ROLES = ("positiveTests", "negativeTests")
_TEST_ROSTER_LIMITS = Limits(bytes=65_536, depth=8, nodes=4_096)
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def reviewed_test_roles(raw):
    """Read the original positive and negative roles in a signed test roster."""
    document = decode(raw, _TEST_ROSTER_LIMITS)
    require(type(document) is dict and document.keys() == {"format", *_TEST_ROLES}
            and document["format"] == REVIEWED_TESTS_FORMAT, "PROFILE_REVIEWED_TESTS")
    roles = {role: document[role] for role in _TEST_ROLES}
    for reference in roles.values():
        require(type(reference) is dict and reference.keys() == {"sha256", "bytes"}
                and type(reference["sha256"]) is str and _DIGEST.fullmatch(reference["sha256"])
                and type(reference["bytes"]) is int and reference["bytes"] > 0, "PROFILE_REVIEWED_TESTS")
    require(roles["positiveTests"]["sha256"] != roles["negativeTests"]["sha256"], "PROFILE_REVIEWED_TESTS")
    return roles


@lru_cache(maxsize=1)
def manifest_validator():
    schema = json.loads(files("scicert.spec").joinpath("profile-manifest.schema.json").read_text())
    checker = Draft202012Validator.TYPE_CHECKER.redefine("integer", lambda _, value: type(value) is int)
    cls = validators.extend(Draft202012Validator, type_checker=checker)
    return cls(schema)


def manifest_identity(manifest: dict[str, Any]) -> str:
    error = next(manifest_validator().iter_errors(manifest), None)
    if error is not None:
        path = "/".join(str(part) for part in error.absolute_path)
        raise VerificationError("PROFILE_MANIFEST", str(error.validator), path)
    return raw_digest(canonical(manifest))


def _version(value: str) -> tuple[int, int, int]:
    parts = value.split(".")
    require(all(part.isdigit() and (part == "0" or not part.startswith("0")) for part in parts), "PROFILE_VERSION")
    return tuple(int(part) for part in parts)


def _artifacts(manifest: dict[str, Any]) -> set[str]:
    return {
        manifest["source"],
        manifest["build"],
        manifest["theorem"]["artifact"],
        manifest["witness_schema"],
        manifest["tests"]["artifact"],
        manifest["code_qualification"],
    }


def _check_artifacts(manifest: dict[str, Any], artifacts: dict[str, bytes]) -> None:
    require(type(artifacts) is dict, "PROFILE_ARTIFACTS")
    for identity in sorted(_artifacts(manifest)):
        require(identity in artifacts, "PROFILE_ARTIFACT_MISSING", identity)
        raw = artifacts[identity]
        require(type(raw) is bytes and raw_digest(raw) == identity, "PROFILE_ARTIFACT_IDENTITY", identity)


@dataclass(frozen=True)
class AdmittedProfile:
    manifest: dict[str, Any]
    identity: str
    admission_receipt: dict[str, Any]
    receipt_identity: str
    review_dependencies: frozenset[str]
    witness_schema_raw: bytes | None = None
    reviewed_tests_raw: bytes | None = None


def _profile_copy(admitted: AdmittedProfile) -> AdmittedProfile:
    """Return a detached view; nested manifest collections remain caller-safe."""
    return AdmittedProfile(
        deepcopy(admitted.manifest), admitted.identity, deepcopy(admitted.admission_receipt),
        admitted.receipt_identity, admitted.review_dependencies,
        admitted.witness_schema_raw, admitted.reviewed_tests_raw,
    )


def reviewed_profile_artifacts(admitted: AdmittedProfile) -> set[str]:
    identities = _artifacts(admitted.manifest)
    if admitted.reviewed_tests_raw is not None:
        roles = reviewed_test_roles(admitted.reviewed_tests_raw)
        identities.update(reference["sha256"] for reference in roles.values())
    return identities


class ProfileRegistry:
    """A host-owned registry; built-ins and third-party profiles use this path."""

    def __init__(self) -> None:
        self._profiles: dict[str, AdmittedProfile] = {}
        self._names: dict[tuple[str, str], str] = {}
        self._versions: dict[tuple[str, str], dict[str, str]] = {}
        self._deprecated: dict[str, dict[str, Any]] = {}

    def _retained(self, identity: str) -> AdmittedProfile:
        require(identity in self._profiles, "UNKNOWN_PROFILE")
        admitted = self._profiles[identity]
        require(admitted.identity == identity and
                manifest_identity(admitted.manifest) == identity,
                "PROFILE_RETAINED_IDENTITY")
        receipt = admitted.admission_receipt
        require(receipt.get("format") == "scicert-profile-admission-receipt/0.1" and
                receipt.get("profile") == identity, "PROFILE_RETAINED_RECEIPT")
        require(raw_digest(canonical(receipt)) == admitted.receipt_identity,
                "PROFILE_RETAINED_RECEIPT_IDENTITY")
        raw, tests = admitted.witness_schema_raw, admitted.reviewed_tests_raw
        if "witness_codec" in admitted.manifest:
            require(type(raw) is bytes and raw_digest(raw) == admitted.manifest["witness_schema"],
                    "PROFILE_RETAINED_WITNESS_SCHEMA")
            require(type(tests) is bytes and raw_digest(tests) == admitted.manifest["tests"]["artifact"],
                    "PROFILE_RETAINED_TESTS")
        else:
            require(raw is None, "PROFILE_RETAINED_WITNESS_SCHEMA")
            require(tests is None, "PROFILE_RETAINED_TESTS")
        return admitted

    @property
    def profiles(self) -> dict[str, AdmittedProfile]:
        return {identity: _profile_copy(self._retained(identity))
                for identity in self._profiles}

    def admit(
        self,
        manifest: dict[str, Any],
        attestation: dict[str, Any],
        attachments: dict[str, bytes],
        artifacts: dict[str, bytes],
        trust: TrustSnapshot,
        *,
        now: int,
        max_age: int,
    ) -> AdmittedProfile:
        manifest = deepcopy(manifest)
        attestation = deepcopy(attestation)
        attachments = attachments.copy() if type(attachments) is dict else attachments
        artifacts = artifacts.copy() if type(artifacts) is dict else artifacts
        identity = manifest_identity(manifest)
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        require(identity not in trust.withdrawn, "WITHDRAWN_PROFILE")
        require(not trust.withdrawn.intersection(_artifacts(manifest)), "WITHDRAWN_PROFILE_ARTIFACT")
        issuers = trust.issuers
        body = verify_attestation(
            attestation,
            attachments,
            issuers,
            subject=identity,
            purpose="review",
            evaluation_time=now,
            max_age=max_age,
            withdrawn=trust.withdrawn,
        )
        expected = {
            "format", "manifest", "decision", "producer", "namespace", "name", "version",
            "source", "build", "theorem", "witness_schema", "tests", "code_qualification",
        }
        require(type(body) is dict and set(body) == expected, "PROFILE_REVIEW_FIELDS")
        require(body["format"] == "scicert-profile-admission-review/0.1", "PROFILE_REVIEW_FORMAT")
        require(body["manifest"] == identity and body["decision"] == "ADMIT", "PROFILE_REVIEW_DECISION")
        require_independent_reviewer(issuers, attestation["signer_id"], manifest["producer"])
        for name in ("producer", "namespace", "name", "version", "source", "build", "witness_schema", "code_qualification"):
            require(body[name] == manifest[name], "REVIEWED_MANIFEST_MISMATCH", name)
        require(body["theorem"] == manifest["theorem"]["artifact"], "REVIEWED_MANIFEST_MISMATCH", "theorem")
        require(body["tests"] == manifest["tests"]["artifact"], "REVIEWED_MANIFEST_MISMATCH", "tests")
        _check_artifacts(manifest, artifacts)
        schema_raw = tests_raw = None
        if "witness_codec" in manifest:
            schema_raw = artifacts[manifest["witness_schema"]]
            witness_schema(schema_raw)
            tests_raw = artifacts[manifest["tests"]["artifact"]]
            for reference in reviewed_test_roles(tests_raw).values():
                pin = reference["sha256"]
                require(pin not in trust.withdrawn, "WITHDRAWN_PROFILE_ARTIFACT")
                raw = artifacts.get(pin)
                require(type(raw) is bytes and len(raw) == reference["bytes"] and raw_digest(raw) == pin,
                        "PROFILE_REVIEWED_TEST_ORIGINAL", pin)

        key = (manifest["namespace"], manifest["name"])
        owner = self._names.get(key)
        require(owner is None or owner == manifest["producer"], "EXTENSION_NAMESPACE_COLLISION")
        versions = self._versions.setdefault(key, {})
        previous = versions.get(manifest["version"])
        if previous is not None:
            require(previous == identity, "PROFILE_VERSION_CONFLICT")
            return _profile_copy(ProfileRegistry._active(self, identity, trust))
        if versions:
            require(_version(manifest["version"]) > max(_version(item) for item in versions), "PROFILE_DOWNGRADE")
        for dependency in manifest["dependencies"]:
            require(dependency in self._profiles, "UNKNOWN_PROFILE_DEPENDENCY", dependency)
            ProfileRegistry._active(self, dependency, trust)

        receipt = {
            "format": "scicert-profile-admission-receipt/0.1",
            "profile": identity,
            "reviewer": attestation["signer_id"],
            "trust_snapshot": trust.identity(),
            "review_payload": attestation["payload"]["sha256"],
            "scope": "profile-admission-only",
        }
        admitted = AdmittedProfile(
            manifest, identity, receipt, raw_digest(canonical(receipt)),
            attestation_dependencies(attestation, issuers[attestation["signer_id"]]), schema_raw, tests_raw,
        )
        self._profiles[identity] = admitted
        self._names[key] = manifest["producer"]
        versions[manifest["version"]] = identity
        return _profile_copy(admitted)

    def _closure(self, identity: str) -> list[AdmittedProfile]:
        ordered = []
        seen = set()
        pending = [identity]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            admitted = self._retained(current)
            seen.add(current)
            ordered.append(admitted)
            pending.extend(sorted(admitted.manifest["dependencies"], reverse=True))
        return ordered

    def _active(self, identity: str, trust: TrustSnapshot) -> AdmittedProfile:
        closure = ProfileRegistry._closure(self, identity)
        for admitted in closure:
            require(admitted.identity not in trust.withdrawn, "WITHDRAWN_PROFILE")
            require(admitted.identity not in self._deprecated, "PROFILE_DEPRECATED")
            require(not trust.withdrawn.intersection(reviewed_profile_artifacts(admitted)), "WITHDRAWN_PROFILE_ARTIFACT")
            require(not trust.withdrawn.intersection(admitted.review_dependencies), "WITHDRAWN_PROFILE_REVIEW")
        snapshot = trust.identity()
        require(all(item.admission_receipt["trust_snapshot"] == snapshot for item in closure),
                "TRUST_SNAPSHOT_REBINDING")
        return closure[0]

    def require_active(self, identity: str, trust: TrustSnapshot) -> AdmittedProfile:
        """Return a detached active profile and revalidate its full dependency closure."""
        return _profile_copy(ProfileRegistry._active(self, identity, trust))

    def deprecate(
        self, identity: str, *, successor: str | None, reason: str, recorded_at: int,
    ) -> dict[str, Any]:
        """Apply a restrictive host lifecycle decision without erasing history."""
        old = self._retained(identity).manifest
        require(type(reason) is str and len(reason) == 71 and
                reason.startswith("sha256:") and
                all(character in "0123456789abcdef" for character in reason[7:]),
                "PROFILE_DEPRECATION_REASON")
        require(type(recorded_at) is int and recorded_at >= 0, "PROFILE_DEPRECATION_TIME")
        require(successor is None or type(successor) is str, "PROFILE_SUCCESSOR")
        if successor is not None:
            require(successor in self._profiles, "UNKNOWN_PROFILE_SUCCESSOR")
            require(successor != identity and successor not in self._deprecated,
                    "PROFILE_SUCCESSOR_INACTIVE")
            new = self._retained(successor).manifest
            require((old["producer"], old["namespace"], old["name"]) ==
                    (new["producer"], new["namespace"], new["name"]),
                    "PROFILE_SUCCESSOR_MISMATCH")
            require(_version(new["version"]) > _version(old["version"]),
                    "PROFILE_SUCCESSOR_DOWNGRADE")
        record = {
            "format": "scicert-profile-deprecation/0.1",
            "profile": identity,
            "successor": successor,
            "reason": reason,
            "recorded_at": recorded_at,
        }
        previous = self._deprecated.get(identity)
        if previous is not None:
            require(previous == record, "PROFILE_DEPRECATION_CONFLICT")
            return deepcopy(previous)
        self._deprecated[identity] = deepcopy(record)
        return deepcopy(record)

    def lifecycle(self, identity: str) -> dict[str, Any]:
        self._retained(identity)
        return {
            "status": "DEPRECATED" if identity in self._deprecated else "ACTIVE",
            "deprecation": deepcopy(self._deprecated.get(identity)),
            "qualification_status": "NOT_QUALIFIED",
        }

    def issue_receipt(
        self,
        identity: str,
        stage: str,
        subject: str,
        evidence: dict[str, Any],
        trust: TrustSnapshot,
        *,
        prior_receipts: tuple[dict[str, Any], ...] = (),
    ) -> dict[str, Any]:
        """Issue one stage-scoped receipt without upgrading another stage."""
        admitted = ProfileRegistry._active(self, identity, trust)
        require(stage in {"code-qualification", "mathematical", "physical"}, "RECEIPT_STAGE")
        require(type(subject) is str and subject.startswith("sha256:"), "RECEIPT_SUBJECT")
        require(type(evidence) is dict, "RECEIPT_EVIDENCE")
        if stage == "code-qualification":
            require(set(evidence) == {"artifact", "decision"}, "CODE_QUALIFICATION_EVIDENCE")
            require(evidence["artifact"] == admitted.manifest["code_qualification"], "CODE_QUALIFICATION_IDENTITY")
            require(evidence["decision"] == "QUALIFIED", "CODE_QUALIFICATION_DECISION")
        elif stage == "mathematical":
            require(set(evidence) == {"theorem", "source", "accepted", "axioms"}, "MATHEMATICAL_EVIDENCE")
            require(evidence["theorem"] == admitted.manifest["theorem"]["artifact"], "THEOREM_IDENTITY")
            require(evidence["source"] == subject and evidence["accepted"] is True, "MATHEMATICAL_CHECK")
            axioms = evidence["axioms"]
            require(type(axioms) is list and all(type(axiom) is str for axiom in axioms), "MATHEMATICAL_EVIDENCE")
            require(set(axioms) <= set(admitted.manifest["theorem"]["axioms"]), "FORBIDDEN_AXIOM")
        else:
            require(set(evidence) == {"mathematical_receipt", "review", "decision"}, "PHYSICAL_EVIDENCE")
            mathematical = next((item for item in prior_receipts if item.get("receipt") == evidence["mathematical_receipt"]), None)
            require(mathematical is not None and mathematical["stage"] == "mathematical", "MATHEMATICAL_RECEIPT_REQUIRED")
            require(mathematical["profile"] == identity and mathematical["subject"] == subject, "RECEIPT_PROFILE_MISMATCH")
            require(mathematical["trust_snapshot"] == trust.identity(), "TRUST_SNAPSHOT_REBINDING")
            require(evidence["review"].startswith("sha256:") and evidence["decision"] == "QUALIFIED", "PHYSICAL_QUALIFICATION")
        evidence_identity = raw_digest(canonical(evidence))
        receipt_identity = digest({
            "profile": identity,
            "stage": stage,
            "subject": subject,
            "evidence": evidence_identity,
            "trust": trust.identity(),
        })
        return {
            "format": "scicert-profile-stage-receipt/0.1",
            "receipt": receipt_identity,
            "profile": identity,
            "namespace": admitted.manifest["namespace"],
            "name": admitted.manifest["name"],
            "version": admitted.manifest["version"],
            "stage": stage,
            "subject": subject,
            "evidence": evidence_identity,
            "admission": admitted.admission_receipt["profile"],
            "trust_snapshot": trust.identity(),
            "scope": f"{stage}-only",
        }
