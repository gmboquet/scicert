"""Versioned method charters with reviewed dossiers and restrictive lifecycle.

Admission authenticates exact reviewed development artifacts. It does not prove
scientific adequacy, admit production use, or replace empirical/UQ validation.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
import re
from typing import Any

from .codec import canonical, digest, raw_digest
from .errors import require
from ..evidence.attestations import attestation_dependencies, require_independent_reviewer, verify_attestation
from ..policy.trust_snapshot import TrustSnapshot
from .profile_registry import AdmittedProfile, ProfileRegistry, _profile_copy, reviewed_profile_artifacts


_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_CHARTER_FIELDS = {"format", "producer", "namespace", "name", "version", "scope",
                   "theorem", "bridge", "counterexamples"}


def _digest(value: Any, code: str = "METHOD_DIGEST") -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _version(value: Any) -> tuple[int, int, int]:
    require(type(value) is str, "METHOD_VERSION")
    parts = value.split(".")
    require(len(parts) == 3 and all(
        part.isdigit() and (part == "0" or not part.startswith("0")) for part in parts
    ), "METHOD_VERSION")
    return tuple(int(part) for part in parts)


def method_charter_identity(charter: dict[str, Any]) -> str:
    require(type(charter) is dict and set(charter) == _CHARTER_FIELDS, "METHOD_CHARTER_FIELDS")
    require(charter["format"] == "scicert-method-charter/0.1", "METHOD_CHARTER_FORMAT")
    for key in ("producer", "namespace", "name"):
        require(type(charter[key]) is str and bool(charter[key]), "METHOD_CHARTER_IDENTITY")
    _version(charter["version"])
    for key in ("scope", "theorem", "bridge"):
        _digest(charter[key])
    counterexamples = charter["counterexamples"]
    require(type(counterexamples) is list and bool(counterexamples), "METHOD_COUNTEREXAMPLES")
    for item in counterexamples:
        _digest(item)
    require(counterexamples == sorted(set(counterexamples)), "METHOD_COUNTEREXAMPLES")
    return raw_digest(canonical(charter))


def _dossier_artifacts(charter: dict[str, Any]) -> set[str]:
    return {charter["scope"], charter["theorem"], charter["bridge"], *charter["counterexamples"]}


def _check_artifacts(charter: dict[str, Any], artifacts: dict[str, bytes]) -> None:
    require(type(artifacts) is dict, "METHOD_ARTIFACTS")
    for identity in sorted(_dossier_artifacts(charter)):
        require(identity in artifacts, "METHOD_ARTIFACT_MISSING", identity)
        raw = artifacts[identity]
        require(type(raw) is bytes and raw_digest(raw) == identity, "METHOD_ARTIFACT_IDENTITY", identity)


@dataclass(frozen=True)
class MethodRelease:
    charter: dict[str, Any]
    identity: str
    release_receipt: dict[str, Any]
    receipt_identity: str
    review_dependencies: frozenset[str]


def _release_copy(release: MethodRelease) -> MethodRelease:
    """Return a detached view; frozen dataclasses do not freeze nested JSON."""
    return MethodRelease(
        deepcopy(release.charter), release.identity, deepcopy(release.release_receipt),
        release.receipt_identity, release.review_dependencies,
    )


class MethodRegistry:
    """Host-owned version and lifecycle registry for scoped method releases."""

    def __init__(self) -> None:
        self._releases: dict[str, MethodRelease] = {}
        self._names: dict[tuple[str, str], str] = {}
        self._versions: dict[tuple[str, str], dict[str, str]] = {}
        self._deprecated: dict[str, dict[str, Any]] = {}
        self._advisories: dict[str, list[dict[str, Any]]] = {}

    def _retained(self, identity: str) -> MethodRelease:
        require(identity in self._releases, "UNSUPPORTED_METHOD")
        release = self._releases[identity]
        require(release.identity == identity and
                method_charter_identity(release.charter) == identity,
                "METHOD_RETAINED_IDENTITY")
        receipt = release.release_receipt
        require(receipt.get("format") == "scicert-method-release-receipt/0.1" and
                receipt.get("charter") == identity, "METHOD_RETAINED_RECEIPT")
        require(raw_digest(canonical(receipt)) == release.receipt_identity,
                "METHOD_RETAINED_RECEIPT_IDENTITY")
        return release

    @property
    def releases(self) -> dict[str, MethodRelease]:
        return {identity: _release_copy(self._retained(identity))
                for identity in self._releases}

    def admit(
        self,
        charter: dict[str, Any],
        attestation: dict[str, Any],
        attachments: dict[str, bytes],
        artifacts: dict[str, bytes],
        trust: TrustSnapshot,
        *,
        now: int,
        max_age: int,
    ) -> MethodRelease:
        charter = deepcopy(charter)
        attestation = deepcopy(attestation)
        identity = method_charter_identity(charter)
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        require(identity not in trust.withdrawn, "WITHDRAWN_METHOD")
        require(not trust.withdrawn.intersection(_dossier_artifacts(charter)), "WITHDRAWN_METHOD_ARTIFACT")
        issuers = trust.issuers
        body = verify_attestation(
            attestation, attachments, issuers, subject=identity, purpose="review",
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        expected = {"format", "charter", "decision", *_CHARTER_FIELDS - {"format"}}
        require(type(body) is dict and set(body) == expected, "METHOD_REVIEW_FIELDS")
        require(body["format"] == "scicert-method-release-review/0.1", "METHOD_REVIEW_FORMAT")
        require(body["charter"] == identity and body["decision"] == "ADMIT", "METHOD_REVIEW_DECISION")
        require_independent_reviewer(issuers, attestation["signer_id"], charter["producer"])
        for key in _CHARTER_FIELDS - {"format"}:
            require(body[key] == charter[key], "REVIEWED_CHARTER_MISMATCH", key)
        _check_artifacts(charter, artifacts)

        key = (charter["namespace"], charter["name"])
        owner = self._names.get(key)
        require(owner is None or owner == charter["producer"], "METHOD_NAMESPACE_COLLISION")
        versions = self._versions.setdefault(key, {})
        previous = versions.get(charter["version"])
        if previous is not None:
            require(previous == identity, "METHOD_VERSION_CONFLICT")
            return MethodRegistry.require_active(self, identity, trust)
        if versions:
            require(_version(charter["version"]) > max(_version(item) for item in versions),
                    "METHOD_DOWNGRADE")

        receipt = {
            "format": "scicert-method-release-receipt/0.1",
            "charter": identity,
            "reviewer": attestation["signer_id"],
            "trust_snapshot": trust.identity(),
            "review_payload": attestation["payload"]["sha256"],
            "scope": "reviewed-development-dossier-only",
            "qualification_status": "NOT_QUALIFIED",
        }
        release = MethodRelease(
            charter, identity, receipt, raw_digest(canonical(receipt)),
            attestation_dependencies(attestation, issuers[attestation["signer_id"]]),
        )
        self._releases[identity] = release
        self._names[key] = charter["producer"]
        versions[charter["version"]] = identity
        return _release_copy(release)

    def require_active(self, identity: str, trust: TrustSnapshot) -> MethodRelease:
        release = self._retained(identity)
        require(identity not in trust.withdrawn, "WITHDRAWN_METHOD")
        require(identity not in self._deprecated, "METHOD_DEPRECATED")
        require(not trust.withdrawn.intersection(_dossier_artifacts(release.charter)), "WITHDRAWN_METHOD_ARTIFACT")
        require(not trust.withdrawn.intersection(release.review_dependencies), "WITHDRAWN_METHOD_REVIEW")
        require(release.release_receipt["trust_snapshot"] == trust.identity(),
                "TRUST_SNAPSHOT_REBINDING")
        return _release_copy(release)

    def deprecate(
        self, identity: str, *, successor: str | None, reason: str, recorded_at: int,
    ) -> dict[str, Any]:
        """Apply a restrictive host lifecycle decision; history remains retained."""
        old = self._retained(identity).charter
        _digest(reason, "METHOD_DEPRECATION_REASON")
        require(type(recorded_at) is int and recorded_at >= 0, "METHOD_DEPRECATION_TIME")
        require(successor is None or type(successor) is str, "METHOD_SUCCESSOR")
        record = {
            "format": "scicert-method-deprecation/0.1",
            "charter": identity,
            "successor": successor,
            "reason": reason,
            "recorded_at": recorded_at,
        }
        previous = self._deprecated.get(identity)
        if previous is not None:
            require(previous == record, "METHOD_DEPRECATION_CONFLICT")
            return deepcopy(previous)

        if successor is not None:
            require(successor in self._releases, "UNSUPPORTED_METHOD_SUCCESSOR")
            require(successor != identity and successor not in self._deprecated,
                    "METHOD_SUCCESSOR_INACTIVE")
            new = self._retained(successor).charter
            require((old["producer"], old["namespace"], old["name"]) ==
                    (new["producer"], new["namespace"], new["name"]),
                    "METHOD_SUCCESSOR_MISMATCH")
            require(_version(new["version"]) > _version(old["version"]),
                    "METHOD_SUCCESSOR_DOWNGRADE")
        self._deprecated[identity] = deepcopy(record)
        return deepcopy(record)

    def record_advisory(
        self, identity: str, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Record a host-trusted advisory without upgrading method authority."""
        self._retained(identity)
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        require(identity in trust.advisories, "METHOD_ADVISORY_NOT_TRUSTED")
        record = {
            "format": "scicert-method-advisory/0.1",
            "charter": identity,
            "trust_snapshot": trust.identity(),
            "status": "ADVISORY_RECORDED",
            "qualification_status": "NOT_QUALIFIED",
        }
        records = self._advisories.setdefault(identity, [])
        if record not in records:
            records.append(deepcopy(record))
        return deepcopy(record)

    def lifecycle(self, identity: str) -> dict[str, Any]:
        self._retained(identity)
        return {
            "status": "DEPRECATED" if identity in self._deprecated else "ACTIVE",
            "deprecation": deepcopy(self._deprecated.get(identity)),
            "advisories": deepcopy(self._advisories.get(identity, [])),
            "qualification_status": "NOT_QUALIFIED",
        }


_BINDING_FIELDS = {"format", "method", "profile", "theorem", "scope", "decision"}


def method_profile_binding_identity(binding: dict[str, Any]) -> str:
    """Authenticate the exact declaration joining one method and one profile."""
    require(type(binding) is dict and set(binding) == _BINDING_FIELDS,
            "METHOD_PROFILE_BINDING_FIELDS")
    require(binding["format"] == "scicert-method-profile-binding/0.1",
            "METHOD_PROFILE_BINDING_FORMAT")
    for key in ("method", "profile", "theorem", "scope"):
        _digest(binding[key], "METHOD_PROFILE_BINDING_IDENTITY")
    require(binding["decision"] == "ADMIT", "METHOD_PROFILE_BINDING_DECISION")
    return raw_digest(canonical(binding))


@dataclass(frozen=True)
class MethodProfileBinding:
    declaration: dict[str, Any]
    identity: str
    binding_receipt: dict[str, Any]
    receipt_identity: str
    review_dependencies: frozenset[str]


@dataclass(frozen=True)
class EffectiveAdmission:
    binding: MethodProfileBinding
    method: MethodRelease
    profile: AdmittedProfile
    lifecycle: dict[str, Any]


def _binding_copy(binding: MethodProfileBinding) -> MethodProfileBinding:
    return MethodProfileBinding(
        deepcopy(binding.declaration), binding.identity, deepcopy(binding.binding_receipt),
        binding.receipt_identity, binding.review_dependencies,
    )


def _effective_copy(admission: EffectiveAdmission) -> EffectiveAdmission:
    return EffectiveAdmission(
        _binding_copy(admission.binding), _release_copy(admission.method),
        _profile_copy(admission.profile), deepcopy(admission.lifecycle),
    )


class UnifiedAdmissionRegistry:
    """Compose method review and profile admission without merging their authority.

    A separately signed exact binding is required. Current trust, withdrawal,
    deprecation and every profile dependency are rechecked at activation and
    receipt issuance. Development dossier review remains NOT_QUALIFIED.
    """

    def __init__(
        self, methods: MethodRegistry | None = None,
        profiles: ProfileRegistry | None = None,
    ) -> None:
        self.methods = methods if methods is not None else MethodRegistry()
        self.profiles = profiles if profiles is not None else ProfileRegistry()
        self._bindings: dict[str, MethodProfileBinding] = {}
        self._pairs: dict[tuple[str, str], str] = {}

    @property
    def bindings(self) -> dict[str, MethodProfileBinding]:
        return {identity: _binding_copy(self._retained(identity))
                for identity in self._bindings}

    def _retained(self, identity: str) -> MethodProfileBinding:
        require(identity in self._bindings, "UNKNOWN_METHOD_PROFILE_BINDING")
        binding = self._bindings[identity]
        require(binding.identity == identity and
                method_profile_binding_identity(binding.declaration) == identity,
                "METHOD_PROFILE_BINDING_RETAINED_IDENTITY")
        receipt = binding.binding_receipt
        require(receipt.get("format") == "scicert-method-profile-binding-receipt/0.1" and
                receipt.get("binding") == identity,
                "METHOD_PROFILE_BINDING_RETAINED_RECEIPT")
        require(raw_digest(canonical(receipt)) == binding.receipt_identity,
                "METHOD_PROFILE_BINDING_RETAINED_RECEIPT_IDENTITY")
        return binding

    def _profile_closure(self, identity: str) -> list[str]:
        return [item.identity for item in ProfileRegistry._closure(self.profiles, identity)]

    @staticmethod
    def _check_exact_artifacts(
        declaration: dict[str, Any], method: MethodRelease, profile: AdmittedProfile,
    ) -> None:
        require(declaration["method"] == method.identity and
                declaration["profile"] == profile.identity,
                "METHOD_PROFILE_BINDING_IDENTITY")
        require(declaration["theorem"] == method.charter["theorem"] ==
                profile.manifest["theorem"]["artifact"],
                "METHOD_PROFILE_THEOREM_MISMATCH")
        require(declaration["scope"] == method.charter["scope"],
                "METHOD_PROFILE_SCOPE_MISMATCH")

    def bind(
        self,
        declaration: dict[str, Any],
        attestation: dict[str, Any],
        attachments: dict[str, bytes],
        trust: TrustSnapshot,
        *,
        now: int,
        max_age: int,
    ) -> MethodProfileBinding:
        """Admit an independently reviewed exact method/profile pair."""
        declaration = deepcopy(declaration)
        attestation = deepcopy(attestation)
        identity = method_profile_binding_identity(declaration)
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        require(identity not in trust.withdrawn, "WITHDRAWN_METHOD_PROFILE_BINDING")
        issuers = trust.issuers
        body = verify_attestation(
            attestation, attachments, issuers, subject=identity, purpose="review",
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        expected = {"format", "binding", *_BINDING_FIELDS - {"format"}}
        require(type(body) is dict and set(body) == expected,
                "METHOD_PROFILE_BINDING_REVIEW_FIELDS")
        require(body["format"] == "scicert-method-profile-binding-review/0.1",
                "METHOD_PROFILE_BINDING_REVIEW_FORMAT")
        require(body["binding"] == identity and body["decision"] == "ADMIT",
                "METHOD_PROFILE_BINDING_REVIEW_DECISION")
        for key in _BINDING_FIELDS - {"format"}:
            require(body[key] == declaration[key],
                    "REVIEWED_METHOD_PROFILE_BINDING_MISMATCH", key)

        method = MethodRegistry.require_active(self.methods, declaration["method"], trust)
        profile = ProfileRegistry.require_active(self.profiles, declaration["profile"], trust)
        UnifiedAdmissionRegistry._check_exact_artifacts(declaration, method, profile)
        require_independent_reviewer(issuers, attestation["signer_id"],
                                     method.charter["producer"], profile.manifest["producer"])

        pair = (method.identity, profile.identity)
        previous = self._pairs.get(pair)
        if previous is not None:
            require(previous == identity, "METHOD_PROFILE_BINDING_CONFLICT")
            return UnifiedAdmissionRegistry.require_active(self, identity, trust, now=now, max_age=max_age).binding
        receipt = {
            "format": "scicert-method-profile-binding-receipt/0.1",
            "binding": identity,
            "method": method.identity,
            "profile": profile.identity,
            "reviewer": attestation["signer_id"],
            "trust_snapshot": trust.identity(),
            "review_payload": attestation["payload"]["sha256"],
            "scope": "method-profile-admission-only",
            "qualification_status": "NOT_QUALIFIED",
        }
        binding = MethodProfileBinding(
            declaration, identity, receipt, raw_digest(canonical(receipt)),
            attestation_dependencies(attestation, issuers[attestation["signer_id"]]),
        )
        self._bindings[identity] = binding
        self._pairs[pair] = identity
        return _binding_copy(binding)

    def effective_lifecycle(
        self, identity: str, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Return one restrictive lifecycle decision for the exact signed pair."""
        binding = self._retained(identity)
        declaration = binding.declaration
        method = self.methods._retained(declaration["method"])
        profile = self.profiles._retained(declaration["profile"])
        UnifiedAdmissionRegistry._check_exact_artifacts(declaration, method, profile)
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        closure = ProfileRegistry._closure(self.profiles, profile.identity)
        method_lifecycle = MethodRegistry.lifecycle(self.methods, method.identity)
        profile_lifecycle = ProfileRegistry.lifecycle(self.profiles, profile.identity)

        reasons: list[str] = []

        def reason(code: str) -> None:
            if code not in reasons:
                reasons.append(code)

        if identity in trust.withdrawn:
            reason("BINDING_WITHDRAWN")
        if method.identity in trust.withdrawn:
            reason("METHOD_WITHDRAWN")
        if profile.identity in trust.withdrawn:
            reason("PROFILE_WITHDRAWN")
        if method_lifecycle["status"] == "DEPRECATED":
            reason("METHOD_DEPRECATED")
        if profile_lifecycle["status"] == "DEPRECATED":
            reason("PROFILE_DEPRECATED")
        affected = {identity, method.identity, *binding.review_dependencies, *method.review_dependencies}
        method_artifacts = _dossier_artifacts(method.charter)
        affected.update(method_artifacts)
        if trust.withdrawn.intersection(method_artifacts):
            reason("METHOD_ARTIFACT_WITHDRAWN")
        if trust.withdrawn.intersection(method.review_dependencies):
            reason("METHOD_REVIEW_WITHDRAWN")
        if trust.withdrawn.intersection(binding.review_dependencies):
            reason("BINDING_REVIEW_WITHDRAWN")
        for admitted in closure:
            dependency = admitted.identity
            artifacts = reviewed_profile_artifacts(admitted)
            affected.update({dependency, *artifacts, *admitted.review_dependencies})
            category = "PROFILE" if dependency == profile.identity else "DEPENDENCY"
            if category == "DEPENDENCY":
                if dependency in trust.withdrawn:
                    reason("DEPENDENCY_WITHDRAWN")
                if dependency in self.profiles._deprecated:
                    reason("DEPENDENCY_DEPRECATED")
            if trust.withdrawn.intersection(artifacts):
                reason(f"{category}_ARTIFACT_WITHDRAWN")
            if trust.withdrawn.intersection(admitted.review_dependencies):
                reason(f"{category}_REVIEW_WITHDRAWN")

        snapshot = trust.identity()
        if not reasons:
            require(method.release_receipt["trust_snapshot"] == snapshot and
                    binding.binding_receipt["trust_snapshot"] == snapshot and
                    all(item.admission_receipt["trust_snapshot"] == snapshot for item in closure),
                    "TRUST_SNAPSHOT_REBINDING")

        return {
            "format": "scicert-effective-admission/0.1",
            "binding": identity,
            "method": method.identity,
            "profile": profile.identity,
            "dependencies": [item.identity for item in closure[1:]],
            "status": "INACTIVE" if reasons else "ACTIVE",
            "admission_decision": "REJECT" if reasons else "ADMIT",
            "withdrawal_deprecation_reasons": reasons,
            "advisories": sorted(trust.advisories.intersection(affected)),
            "method_lifecycle": method_lifecycle,
            "profile_lifecycle": profile_lifecycle,
            "trust_snapshot": trust.identity(),
            "scope": "method-profile-admission-only",
            "qualification_status": "NOT_QUALIFIED",
        }

    def require_active(
        self, identity: str, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> EffectiveAdmission:
        lifecycle = UnifiedAdmissionRegistry.effective_lifecycle(
            self, identity, trust, now=now, max_age=max_age,
        )
        require(lifecycle["status"] == "ACTIVE", "UNIFIED_ADMISSION_INACTIVE",
                ",".join(lifecycle["withdrawal_deprecation_reasons"]))
        binding = self._retained(identity)
        declaration = binding.declaration
        admission = EffectiveAdmission(
            _binding_copy(binding),
            _release_copy(self.methods._retained(declaration["method"])),
            _profile_copy(self.profiles._retained(declaration["profile"])),
            deepcopy(lifecycle),
        )
        return _effective_copy(admission)

    @staticmethod
    def _verify_mathematical_receipt(
        receipt: dict[str, Any], admission: EffectiveAdmission, subject: str,
        trust: TrustSnapshot,
    ) -> None:
        fields = {
            "format", "receipt", "profile_stage_receipt", "profile", "namespace",
            "name", "version", "stage", "subject", "evidence", "admission",
            "trust_snapshot", "scope", "method", "method_release", "binding",
            "binding_scope", "method_qualification_status",
        }
        require(type(receipt) is dict and set(receipt) == fields, "UNIFIED_RECEIPT_FIELDS")
        body = dict(receipt)
        receipt_identity = body.pop("receipt")
        _digest(receipt_identity, "UNIFIED_RECEIPT_IDENTITY")
        require(raw_digest(canonical(body)) == receipt_identity, "UNIFIED_RECEIPT_IDENTITY")
        profile = admission.profile
        require(receipt["stage"] == "mathematical", "MATHEMATICAL_RECEIPT_REQUIRED")
        require(receipt["format"] == "scicert-unified-profile-stage-receipt/0.1" and
                receipt["scope"] == "mathematical-only", "UNIFIED_RECEIPT_STAGE")
        require(receipt["binding"] == admission.binding.identity and
                receipt["method"] == admission.method.identity and
                receipt["method_release"] == admission.method.identity and
                receipt["profile"] == profile.identity and
                receipt["admission"] == profile.identity,
                "UNIFIED_RECEIPT_BINDING")
        require(receipt["namespace"] == profile.manifest["namespace"] and
                receipt["name"] == profile.manifest["name"] and
                receipt["version"] == profile.manifest["version"] and
                receipt["subject"] == subject and
                receipt["trust_snapshot"] == trust.identity(),
                "UNIFIED_RECEIPT_BINDING")
        require(receipt["binding_scope"] == "method-profile-admission-only" and
                receipt["method_qualification_status"] == "NOT_QUALIFIED",
                "UNIFIED_RECEIPT_SCOPE")
        expected_profile_receipt = digest({
            "profile": profile.identity,
            "stage": "mathematical",
            "subject": subject,
            "evidence": receipt["evidence"],
            "trust": trust.identity(),
        })
        require(receipt["profile_stage_receipt"] == expected_profile_receipt,
                "UNIFIED_RECEIPT_IDENTITY")

    def issue_receipt(
        self,
        identity: str,
        stage: str,
        subject: str,
        evidence: dict[str, Any],
        trust: TrustSnapshot,
        *,
        now: int,
        max_age: int,
        prior_receipts: tuple[dict[str, Any], ...] = (),
    ) -> dict[str, Any]:
        """Issue a stage-scoped receipt bound to the active exact signed pair."""
        admission = UnifiedAdmissionRegistry.require_active(
            self, identity, trust, now=now, max_age=max_age,
        )
        if stage == "physical":
            require(type(evidence) is dict, "RECEIPT_EVIDENCE")
            reference = evidence.get("mathematical_receipt")
            mathematical = next(
                (item for item in prior_receipts if item.get("receipt") == reference), None,
            )
            require(mathematical is not None, "MATHEMATICAL_RECEIPT_REQUIRED")
            UnifiedAdmissionRegistry._verify_mathematical_receipt(
                mathematical, admission, subject, trust,
            )
        stage_receipt = ProfileRegistry.issue_receipt(
            self.profiles, admission.profile.identity, stage, subject, evidence, trust,
            prior_receipts=prior_receipts,
        )
        profile_receipt = stage_receipt["receipt"]
        unified = deepcopy(stage_receipt)
        unified.pop("receipt")
        unified.update({
            "format": "scicert-unified-profile-stage-receipt/0.1",
            "profile_stage_receipt": profile_receipt,
            "method": admission.method.identity,
            "method_release": admission.method.release_receipt["charter"],
            "binding": identity,
            "binding_scope": "method-profile-admission-only",
            "method_qualification_status": "NOT_QUALIFIED",
        })
        unified["receipt"] = raw_digest(canonical(unified))
        return unified
