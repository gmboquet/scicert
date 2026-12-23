"""Identify a qualification policy independently of the evidence it receives."""

from ..core.codec import canonical, raw_digest


def policy_definition_sha256(policy, limits=None):
    """Return the digest for the host's original qualification policy definition."""
    definition = {
        **policy,
        "gates": [{key: value for key, value in gate.items() if key != "candidates"} for gate in policy["gates"]],
    }
    return raw_digest(canonical({
        "format": "scicert-qualification-policy-definition/1",
        "policy": definition,
    }, limits))
