"""Authenticate permission to open and retain one exact confirmation result."""

from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

from scicert.core.budget import Limits
from scicert.core.codec import decode
from scicert.core.errors import require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.evidence.geolean_handoff_common import authenticate, fields
from scicert.evidence.host_originals import WithheldHostOriginals, read_guarded_original
from scicert.evidence.planned_artifacts import canonical_path
from scicert.evidence.workload_measurement import _digest
from scicert.policy.trust_snapshot import read_trust_snapshot


FORMAT = "scicert-language-confirmation-authority/1"
STATEMENT = "scicert-language-confirmation-authorization/1"
_CODE = "WORKFLOW_CONFIRMATION_AUTHORITY"
_LIMITS = Limits(bytes=131_072, nodes=4096, depth=12)
_ROLES = {"custodian": "origin", "reviewer": "review"}


def approval_statement(*, role, selection, campaign, head, attempt, observation, not_before, expires_at):
    """Return the role-specific signing body for exactly one selected access."""
    return {
        "format": STATEMENT, "role": role, "permission": "OPEN_AND_RETAIN_ONE_RESULT",
        "selection_sha256": selection, "campaign": campaign, "checkpoint_head": head,
        "attempt_sha256": attempt, "observation_sha256": observation,
        "not_before": not_before, "expires_at": expires_at,
    }


@dataclass(frozen=True)
class ConfirmationAuthority:
    """Host-selected approval inventory and trust, separate from workflow inputs."""

    path: Path
    sha256: str
    trust_path: Path
    trust_sha256: str
    max_age: int
    withheld_paths: tuple

    def authorize(self, *, selection, campaign, head, attempt, observation, authorities, clock, restricted):
        now = clock()
        require(type(now) is int and now >= 0, _CODE + "_WINDOW")
        require(all(map(_digest, (self.sha256, self.trust_sha256, selection, campaign, head, attempt, observation))), _CODE)
        authority_path = self.path.resolve(strict=True)
        raw = read_guarded_original(authority_path, self.sha256, withheld_paths=self.withheld_paths,
                                    limit=_LIMITS.bytes, diagnostic_prefix=_CODE)
        selected = fields(decode(raw, _LIMITS), (
            "format", "not_before", "expires_at", "attestations", "originals",
        ), _CODE)
        start, expires = selected["not_before"], selected["expires_at"]
        require(selected["format"] == FORMAT and type(start) is int and type(expires) is int
                and 0 <= start <= now <= expires, _CODE + "_WINDOW")
        trust_raw = read_guarded_original(self.trust_path, self.trust_sha256, withheld_paths=self.withheld_paths,
                                          limit=_LIMITS.bytes, diagnostic_prefix=_CODE)
        trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
        require(trust.fresh(now, self.max_age), _CODE + "_TRUST")
        blocked = trust.withdrawn | trust.advisories
        issuers = trust.issuers
        require(all(issuer in issuers and now <= issuers[issuer]["valid_until"] for issuer in authorities.values()),
                _CODE + "_TRUST")
        require_independent_reviewer(issuers, authorities["reviewer"], authorities["custodian"])

        attestations = fields(selected["attestations"], _ROLES, _CODE)
        inventory = selected["originals"]
        require(type(inventory) is dict and len(inventory) == 6 and all(map(_digest, inventory)), _CODE + "_ORIGINALS")
        require(all(map(_digest, attestations.values())) and len(set(attestations.values())) == len(_ROLES)
                and set(attestations.values()) <= inventory.keys(), _CODE + "_ORIGINALS")
        for original_pin, ref in inventory.items():
            fields(ref, ("path", "sha256"), _CODE + "_ORIGINALS")
            require(ref["sha256"] == original_pin and canonical_path(ref["path"]), _CODE + "_ORIGINALS")
        fixed = {self.sha256, self.trust_sha256, trust.identity(), selection, campaign, head, attempt, observation}
        require(fixed.isdisjoint(inventory) and blocked.isdisjoint(fixed | inventory.keys() | restricted),
                _CODE + "_RESTRICTED")
        require(inventory.keys().isdisjoint(restricted), _CODE + "_ALIAS")
        reader = WithheldHostOriginals(
            authority_path.parent, inventory, blocked, withheld_digests=[], withheld_paths=self.withheld_paths,
            diagnostic_prefix=_CODE, max_originals=max(6, len(self.withheld_paths)), per_file_limit=_LIMITS.bytes,
        )
        opened = set()

        def read(pin, limit):
            require(pin in inventory, _CODE + "_ORIGINALS")
            result = reader.read(pin, limit=limit)
            opened.add(pin)
            return result

        occupied = fixed | restricted | set(attestations.values())
        evidence = {}
        for role, purpose in _ROLES.items():
            body = approval_statement(role=role, selection=selection, campaign=campaign, head=head,
                                      attempt=attempt, observation=observation, not_before=start, expires_at=expires)
            issuer = authorities[role]
            at, signed = authenticate(attestations[role], body, signer=issuer, purpose=purpose, subject=selection,
                                      trust=trust, now=now, max_age=self.max_age, read=read,
                                      occupied=occupied, prefix=_CODE)
            require(at <= start, _CODE + "_WINDOW")
            evidence[role] = {"issuer": issuer, "issued_at": at, **signed}
        require(opened == inventory.keys(), _CODE + "_ORIGINALS")
        observed_at = clock()
        require(type(observed_at) is int and now <= observed_at <= expires and trust.fresh(observed_at, self.max_age)
                and all(observed_at - signed["issued_at"] <= self.max_age
                        and observed_at <= issuers[signed["issuer"]]["valid_until"] for signed in evidence.values()),
                _CODE + "_WINDOW")
        return observed_at, {
            "format": FORMAT, "authority_sha256": self.sha256, "trust_sha256": self.trust_sha256,
            "trust_snapshot_sha256": trust.identity(), "selection_sha256": selection,
            "not_before": start, "expires_at": expires, "attestations": evidence,
        }
