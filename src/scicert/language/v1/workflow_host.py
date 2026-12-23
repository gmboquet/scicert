"""Bind a composed source certificate to an independently selected installed host."""
from dataclasses import dataclass
from io import BytesIO
import re

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import require
from scicert.core.identity import build_identity, registry_manifest
from scicert.evidence.distribution import distribution_candidate_identity, distribution_profile_digests
from scicert.policy.trust_snapshot import read_trust_snapshot


SELECTION = "scicert-composed-workflow-host-selection/1"
SELECTION_LIMITS = Limits(bytes=65_536, nodes=4096, depth=16)
TRUST_BYTE_LIMIT = Limits().bytes
_CERTIFICATE_PROFILES = ("solver/v1", "bounded-iid/v1", "proof-program/v1")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def _installed_candidate():
    registry = registry_manifest()
    installed = build_identity()
    return {
        "source_digest": installed, "build_digest": installed, "registry_digest": digest(registry),
        "profile_digests": distribution_profile_digests(registry),
    }


def validate_recorded_host_binding(value):
    """Check that an inspected selector is a well-formed recorded identity."""
    code = "WORKFLOW_ARTIFACT"
    require(type(value) is dict and set(value) == {"selection_sha256", "trust_snapshot_sha256", "candidate"}
            and all(type(value[name]) is str and _DIGEST.fullmatch(value[name])
                    for name in ("selection_sha256", "trust_snapshot_sha256")), code)
    distribution_candidate_identity(value["candidate"])


@dataclass(frozen=True)
class ComposedWorkflowHostSelection:
    raw: bytes
    sha256: str
    trust_raw: bytes
    now: int
    max_age: int

    def bind(self, source, dependencies, request):
        """Check exact source/request inputs and current independently chosen trust."""
        require(type(self.raw) is bytes and 0 < len(self.raw) <= SELECTION_LIMITS.bytes
                and raw_digest(self.raw) == self.sha256, "COMPOSED_WORKFLOW_HOST_SELECTION")
        policy = decode(self.raw, SELECTION_LIMITS)
        require(type(policy) is dict and set(policy) == {
            "format", "candidate", "source_sha256", "dependency_sha256s", "request_sha256", "trust_snapshot_sha256",
        } and policy["format"] == SELECTION, "COMPOSED_WORKFLOW_HOST_SELECTION")
        require(type(request) is bytes and 0 < len(request)
                and policy["source_sha256"] == raw_digest(source)
                and policy["dependency_sha256s"] == [raw_digest(dependency) for dependency in dependencies]
                and policy["request_sha256"] == raw_digest(request), "COMPOSED_WORKFLOW_ORIGINALS")
        require(type(self.trust_raw) is bytes and 0 < len(self.trust_raw) <= TRUST_BYTE_LIMIT
                and policy["trust_snapshot_sha256"] == raw_digest(self.trust_raw), "COMPOSED_WORKFLOW_TRUST")
        trust = read_trust_snapshot(BytesIO(self.trust_raw), error_code="COMPOSED_WORKFLOW_TRUST")
        require(trust.fresh(self.now, self.max_age), "COMPOSED_WORKFLOW_TRUST")

        candidate = distribution_candidate_identity(policy["candidate"])
        require(candidate == _installed_candidate(), "COMPOSED_WORKFLOW_CANDIDATE")
        identities = {
            self.sha256, trust.identity(), policy["trust_snapshot_sha256"], policy["source_sha256"],
            policy["request_sha256"], *policy["dependency_sha256s"], candidate["build_digest"],
            candidate["registry_digest"],
        }
        for profile in _CERTIFICATE_PROFILES:
            identities.update((profile, "profile:" + profile, candidate["profile_digests"][profile]))
        require(identities.isdisjoint(trust.withdrawn | trust.advisories), "COMPOSED_WORKFLOW_RESTRICTED")
        return {
            "selection_sha256": self.sha256,
            "trust_snapshot_sha256": policy["trust_snapshot_sha256"],
            "candidate": candidate,
        }


def prepare_composed_host_selection(source, request, *, dependencies=(), trust_raw,
                                    expected_request_sha256, expected_trust_sha256, now, max_age):
    """Prepare exact host-selection bytes for a verifier to review and pin independently."""
    from .modules import MAX_SOURCE_BYTES

    require(type(dependencies) in (list, tuple), "COMPOSED_WORKFLOW_ORIGINALS")
    dependencies = tuple(dependencies)
    require(type(source) is bytes and 0 < len(source) <= MAX_SOURCE_BYTES
            and all(type(raw) is bytes and 0 < len(raw) <= MAX_SOURCE_BYTES for raw in dependencies),
            "COMPOSED_WORKFLOW_ORIGINALS")
    require(type(request) is bytes and 0 < len(request) <= Limits().bytes
            and raw_digest(request) == expected_request_sha256, "COMPOSED_WORKFLOW_ORIGINALS")
    require(type(trust_raw) is bytes and 0 < len(trust_raw) <= TRUST_BYTE_LIMIT
            and raw_digest(trust_raw) == expected_trust_sha256, "COMPOSED_WORKFLOW_TRUST")
    source_pin = raw_digest(source)
    dependency_pins = [raw_digest(raw) for raw in dependencies]
    selection = canonical({
        "format": SELECTION, "candidate": _installed_candidate(), "source_sha256": source_pin,
        "dependency_sha256s": dependency_pins, "request_sha256": expected_request_sha256,
        "trust_snapshot_sha256": expected_trust_sha256,
    }, SELECTION_LIMITS)
    selected = ComposedWorkflowHostSelection(selection, raw_digest(selection), trust_raw, now, max_age)
    binding = selected.bind(source, dependencies, request)
    return selection, {
        "status": "HOST_SELECTION_PREPARED", **binding, "source_sha256": source_pin,
        "dependency_sha256s": dependency_pins, "request_sha256": expected_request_sha256,
        "independent_host_selection_required": True,
    }
