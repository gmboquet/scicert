"""Fail-closed public consumer of unified method/profile admission.

The host owns the current trust provider, clock and freshness policy.  Callers
cannot substitute those inputs at activation or receipt issuance.  Activation
records are detached, content-identified views; every receipt nevertheless
rechecks the retained signed binding and its current effective lifecycle.
"""
from __future__ import annotations

from copy import deepcopy
from typing import Any, Callable

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..core.method_governance import EffectiveAdmission, UnifiedAdmissionRegistry
from ..policy.trust_snapshot import TrustSnapshot


_ACTIVATION_FIELDS = {
    "format", "activation", "binding", "method", "profile", "trust_snapshot",
    "activated_at", "expires_at", "effective_lifecycle", "scope",
    "qualification_status",
}


class PublicAdmissionAdapter:
    """The only admission surface intended for public API/consumer routing.

    The registry's class methods are called explicitly so an instance attribute
    cannot replace lifecycle enforcement or receipt issuance.  This is not a
    defense against a malicious Python process; it keeps consumer routing from
    accidentally accepting host-installed convenience overrides.
    """

    def __init__(
        self,
        registry: UnifiedAdmissionRegistry,
        *,
        trust_provider: Callable[[], TrustSnapshot],
        clock: Callable[[], int],
        max_age: int,
    ) -> None:
        require(isinstance(registry, UnifiedAdmissionRegistry), "UNIFIED_REGISTRY_REQUIRED")
        require(callable(trust_provider) and callable(clock), "HOST_POLICY_REQUIRED")
        require(type(max_age) is int and max_age >= 0, "HOST_FRESHNESS_POLICY")
        self._registry = registry
        self._trust_provider = trust_provider
        self._clock = clock
        self._max_age = max_age

    def _now(self) -> int:
        now = self._clock()
        require(type(now) is int and now >= 0, "HOST_CLOCK")
        return now

    def _trust(self) -> TrustSnapshot:
        trust = self._trust_provider()
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        return trust

    def _activation(
        self, admission: EffectiveAdmission, trust: TrustSnapshot, activated_at: int,
    ) -> dict[str, Any]:
        body = {
            "format": "scicert-public-admission-activation/0.1",
            "binding": admission.binding.identity,
            "method": admission.method.identity,
            "profile": admission.profile.identity,
            "trust_snapshot": trust.identity(),
            "activated_at": activated_at,
            "expires_at": min(trust.expires_at, trust.as_of + self._max_age),
            "effective_lifecycle": deepcopy(admission.lifecycle),
            "scope": "activation-only",
            "qualification_status": "NOT_QUALIFIED",
        }
        return {"activation": raw_digest(canonical(body)), **body}

    def activate(self, binding: str) -> dict[str, Any]:
        """Activate only an exact currently admitted method/profile binding."""
        now, trust = self._now(), self._trust()
        admission = UnifiedAdmissionRegistry.require_active(
            self._registry, binding, trust, now=now, max_age=self._max_age,
        )
        return self._activation(admission, trust, now)

    def reviewed_package_sources(self, bindings: tuple[str, ...]) -> dict:
        """Resolve the reviewed source artifact of each host-selected method under one current snapshot."""
        now, trust = self._now(), self._trust()
        selected = {}
        for binding in bindings:
            admission = UnifiedAdmissionRegistry.require_active(
                self._registry, binding, trust, now=now, max_age=self._max_age,
            )
            source = admission.profile.manifest["source"]
            require(source not in trust.withdrawn, "WITHDRAWN_PACKAGE_SOURCE")
            require(source not in selected, "AMBIGUOUS_PACKAGE_ADMISSION")
            selected[source] = {
                "binding": binding, "method": admission.method.identity,
                "profile": admission.profile.identity, "trust_snapshot": trust.identity(),
                "build_artifact": admission.profile.manifest["build"],
                "binding_review": admission.binding.receipt_identity,
                "scope": "source-package-admission-only",
            }
        return selected

    @staticmethod
    def _activation_identity(activation: dict[str, Any], now: int) -> None:
        require(type(activation) is dict, "ACTIVATION_REQUIRED")
        require(set(activation) == _ACTIVATION_FIELDS, "ACTIVATION_FIELDS")
        body = dict(activation)
        identity = body.pop("activation")
        require(type(identity) is str and raw_digest(canonical(body)) == identity,
                "ACTIVATION_IDENTITY")
        activated_at, expires_at = activation["activated_at"], activation["expires_at"]
        require(type(activated_at) is int and type(expires_at) is int and
                0 <= activated_at <= expires_at, "ACTIVATION_EXPIRY")
        require(now >= activated_at, "ACTIVATION_CHRONOLOGY")
        require(now <= expires_at, "ACTIVATION_EXPIRED")

    def _current_admission(
        self, activation: dict[str, Any],
    ) -> tuple[EffectiveAdmission, TrustSnapshot, int]:
        require(type(activation) is dict, "ACTIVATION_REQUIRED")
        activation = deepcopy(activation)
        now, trust = self._now(), self._trust()
        self._activation_identity(activation, now)

        # Current lifecycle dominates an earlier activation.  In particular, a
        # new withdrawal snapshot must reject rather than merely mismatch the
        # old activation's trust identity.
        admission = UnifiedAdmissionRegistry.require_active(
            self._registry, activation["binding"], trust,
            now=now, max_age=self._max_age,
        )
        require(activation["trust_snapshot"] == trust.identity(),
                "ACTIVATION_TRUST_REBINDING")
        expected = self._activation(admission, trust, activation["activated_at"])
        require(activation == expected, "ACTIVATION_DECISION_MISMATCH")
        return admission, trust, now

    def issue_receipt(
        self,
        activation: dict[str, Any],
        stage: str,
        subject: str,
        evidence: dict[str, Any],
        *,
        prior_receipts: tuple[dict[str, Any], ...] = (),
    ) -> dict[str, Any]:
        """Issue a stage receipt only through a current authenticated activation."""
        evidence, prior_receipts = deepcopy(evidence), deepcopy(prior_receipts)
        active, trust, now = PublicAdmissionAdapter._current_admission(self, activation)

        # This second, unbound call closes the check/delegation gap: registry
        # state is revalidated by the actual receipt boundary as well.
        return UnifiedAdmissionRegistry.issue_receipt(
            self._registry, active.binding.identity, stage, subject, evidence, trust,
            now=now, max_age=self._max_age, prior_receipts=prior_receipts,
        )

    def replay_receipt(
        self,
        activation: dict[str, Any],
        receipt: dict[str, Any],
        evidence: dict[str, Any],
        *,
        prior_receipts: tuple[dict[str, Any], ...] = (),
    ) -> dict[str, Any]:
        """Reconstruct an exact retained receipt under current host authority."""
        require(type(receipt) is dict, "UNIFIED_RECEIPT_FIELDS")
        retained = deepcopy(receipt)
        require(type(retained.get("stage")) is str and type(retained.get("subject")) is str,
                "UNIFIED_RECEIPT_FIELDS")
        replayed = PublicAdmissionAdapter.issue_receipt(
            self, activation, retained["stage"], retained["subject"], evidence,
            prior_receipts=prior_receipts,
        )
        require(canonical(replayed) == canonical(retained), "UNIFIED_RECEIPT_REPLAY_MISMATCH")
        return replayed

    def prepare_profile_admission(self, activation, request_raw, *, adopted_request_sha256, originals, budget=None):
        """Prepare a formal profile obligation from the exact active host selection."""
        from ..evidence.profile_admission_intake import prepare_profile_admission

        admission, trust, _ = PublicAdmissionAdapter._current_admission(self, activation)
        return prepare_profile_admission(
            request_raw, adopted_request_sha256=adopted_request_sha256, originals=originals,
            admission=admission, trust=trust, budget=budget,
        )

    def prepare_language_proof_consumer(
        self, activation, expected_raw, supplied_raw, *, adopted_expected_sha256, originals, budget=None,
    ):
        """Prepare one independently selected original proof-consumer binding."""
        from ..evidence.profile_admission_intake import prepare_language_proof_consumer

        admission, trust, _ = PublicAdmissionAdapter._current_admission(self, activation)
        return prepare_language_proof_consumer(
            expected_raw, supplied_raw, adopted_expected_sha256=adopted_expected_sha256,
            originals=originals, admission=admission, trust=trust, budget=budget,
        )

    def evaluate_producer_run(
        self, activation: dict[str, Any], run: dict[str, Any], *,
        expected_model: str, expected_law: str,
    ) -> dict[str, Any]:
        """Evaluate a producer run through the same host-controlled activation."""
        active, trust, now = PublicAdmissionAdapter._current_admission(self, activation)
        from ..evidence.code_qualification import evaluate_producer_run
        return evaluate_producer_run(
            run, self._registry, active.binding.identity, trust,
            expected_model=expected_model, expected_law=expected_law,
            now=now, max_age=self._max_age,
        )

    def verify_campaign_handoff(
        self, activation, bundle, run_object, producer_run, attestation, *, attachments,
        recorder, campaign, expected_recorder_heads, risk_ledger=None, expected_risk_head=None,
        acquisition=None, joint_risk=None, joint_risk_sha256=None,
    ):
        """Consume a Mixle campaign handoff under one current host snapshot."""
        from .handoff import verify_handoff

        active, trust, now = PublicAdmissionAdapter._current_admission(self, activation)
        return verify_handoff(
            bundle, run_object, producer_run, attestation, attachments=attachments,
            registry=self._registry, binding=active.binding.identity, trust=trust, now=now,
            max_age=self._max_age, recorder=recorder, campaign=campaign,
            expected_recorder_heads=expected_recorder_heads,
            risk_ledger=risk_ledger, expected_risk_head=expected_risk_head, acquisition=acquisition,
            joint_risk=joint_risk, joint_risk_sha256=joint_risk_sha256,
        )
