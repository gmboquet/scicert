"""Production-facing recorder client with an explicit legacy migration opt-in."""
from __future__ import annotations

from .eligibility import recorder_assessment_context
from .federated import FederatedCampaign
from .recorder import AuthenticatedRecorderCampaign
from ..core.errors import require


class ProductionRecorderClient:
    """Use authenticated recorder enrollment/heads unless legacy is explicit."""

    def __init__(
        self, path, campaign: str, protocol: str, law: str, procedure: str, family: str,
        *, legacy_opt_in: bool = False,
    ) -> None:
        require(type(legacy_opt_in) is bool, "LEGACY_MIGRATION_OPT_IN")
        self.mode = "LEGACY_UNAUTHENTICATED" if legacy_opt_in else "AUTHENTICATED"
        implementation = FederatedCampaign if legacy_opt_in else AuthenticatedRecorderCampaign
        self._campaign = implementation(path, campaign, protocol, law, procedure, family)

    @property
    def campaign(self):
        return self._campaign

    def __getattr__(self, name):
        return getattr(self._campaign, name)

    def assess(
        self, bundle, case, *, trust_snapshot, attachments, max_age: int,
        backend="strict-lean", limits=None, proof_backend=None, expected_recorder_heads=None,
    ):
        """Assess with optional host-pinned heads keyed by canonical run byte digest."""
        from ..core.verifier import Verifier
        from ..policy.assess import Assessment

        verifier = Verifier(
            bundle, backend=backend, limits=limits, attachments=attachments,
            proof_backend=proof_backend,
        )
        verifier.graph.order(case)
        if self.mode == "LEGACY_UNAUTHENTICATED":
            require(expected_recorder_heads is None, "RECORDER_ANCHOR_REQUIRES_AUTHENTICATION")
            with verifier.proof_session():
                return Assessment(verifier, trust_snapshot, attachments).assess(case)
        receipts = []
        with verifier.proof_session(), recorder_assessment_context(
            self._campaign, max_age=max_age, receipts=receipts, expected_heads=expected_recorder_heads,
        ):
            result = Assessment(verifier, trust_snapshot, attachments).assess(case)
        result = dict(result)
        result["recorder_accounting"] = receipts
        result["recorder_client_mode"] = self.mode
        return result
