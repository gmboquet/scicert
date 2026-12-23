"""Reconstruct the host's signed source-library admissions from original artifacts."""
import time

from scicert.campaign.admission import PublicAdmissionAdapter
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.method_governance import UnifiedAdmissionRegistry
from scicert.policy.trust_snapshot import TrustSnapshot
from .source_package import SourcePackagePolicy


FORMAT = "scicert-source-package-policy/1"


def load_package_policy(policy_path, trust_path, materials, *, read):
    """Load host-selected files. Declarations in the study never select file paths or trusted issuers."""
    policy_bytes = read(policy_path)

    def clock():
        return int(time.time())

    def current_trust():
        try:
            require(read(policy_path) == policy_bytes, "SOURCE_PACKAGE_POLICY_CHANGED")
            document = decode(read(trust_path))
        except OSError as error:
            raise VerificationError("SOURCE_PACKAGE_TRUST", "current package policy and trust files are required") from error
        required = {"issuers", "as_of", "expires_at"}
        require(type(document) is dict and required <= document.keys() <= required | {"withdrawn", "advisories"},
                "SOURCE_PACKAGE_TRUST")
        return TrustSnapshot(**document)

    return prepare_package_policy(policy_bytes, materials, trust_provider=current_trust, clock=clock)


def prepare_package_policy(policy_bytes, materials, *, trust_provider, clock, max_age=None):
    """Rebuild the normal source-package policy from original bytes and host trust."""
    policy = decode(policy_bytes)
    require(type(policy) is dict and set(policy) == {
        "format", "max_trust_age", "methods", "profiles", "bindings", "deprecations", "selected_bindings",
    } and policy["format"] == FORMAT, "SOURCE_PACKAGE_POLICY")
    age = policy["max_trust_age"]
    require(type(age) is int and age >= 0 and (max_age is None or type(max_age) is int and max_age >= 0),
            "SOURCE_PACKAGE_POLICY")
    age = age if max_age is None else min(age, max_age)
    require(all(type(policy[key]) is list for key in (
        "methods", "profiles", "bindings", "deprecations", "selected_bindings",
    )), "SOURCE_PACKAGE_POLICY")

    def original(pin):
        require(type(pin) is str and pin in materials, "SOURCE_PACKAGE_POLICY_ORIGINAL")
        raw = materials[pin]
        require(type(raw) is bytes and raw_digest(raw) == pin, "SOURCE_PACKAGE_POLICY_ORIGINAL")
        return decode(raw)

    registry = UnifiedAdmissionRegistry()
    current = dict(trust=trust_provider(), now=clock(), max_age=age)
    try:
        for stage in ("methods", "profiles", "bindings"):
            for row in policy[stage]:
                require(type(row) is dict and set(row) == {"declaration", "attestation"}, "SOURCE_PACKAGE_POLICY_REVIEW")
                doc, attestation = original(row["declaration"]), original(row["attestation"])
                if stage == "bindings":
                    registry.bind(doc, attestation, materials, **current)
                else:
                    target = registry.methods if stage == "methods" else registry.profiles
                    target.admit(doc, attestation, materials, materials, **current)
        for change in policy["deprecations"]:
            require(type(change) is dict and set(change) == {"kind", "identity", "successor", "reason", "recorded_at"}
                    and change["kind"] in ("method", "profile"), "SOURCE_PACKAGE_POLICY_DEPRECATION")
            target = registry.methods if change["kind"] == "method" else registry.profiles
            target.deprecate(change["identity"], successor=change["successor"], reason=change["reason"],
                             recorded_at=change["recorded_at"])
    except (KeyError, TypeError, AttributeError) as error:
        raise VerificationError("SOURCE_PACKAGE_POLICY_REVIEW", "malformed review or original") from error
    adapter = PublicAdmissionAdapter(registry, trust_provider=trust_provider, clock=clock, max_age=age)
    return SourcePackagePolicy(adapter, tuple(policy["selected_bindings"]))
