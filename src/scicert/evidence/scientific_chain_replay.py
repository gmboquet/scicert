"""Installed replay of explicitly adopted original scientific-chain inputs."""
from __future__ import annotations

from collections.abc import Mapping
from importlib.resources import files
import re
from time import monotonic_ns
from typing import Any

from .. import _INITIAL_SCIENTIFIC_BUILD
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.store import StoredAttachments
from ..policy.trust_snapshot import TrustSnapshot
from .scientific_chain_semantic import (
    DISCOVERY_LIMITS, MAX_ARTIFACTS, MAX_TOTAL_ARTIFACT_BYTES,
    evaluate_scientific_chain_source,
)


FORMAT = "scicert-scientific-chain-replay/0.1"
REQUEST_FORMAT = "scicert-scientific-chain-replay-selection/0.1"
PROFILE = "scientific-chain-replay/v1"
CLIMATE_PROXY_FORMAT = "scicert-scientific-chain-climate-proxy-correspondence/1"
CONDITIONAL_TARGET_FORMAT = "scicert-scientific-chain-conditional-target/1"
CONDITIONAL_TARGET_PROFILE = "scientific-chain-conditional-target/v1"
HOST_SCOPE = "MODEL_CONDITIONAL_HOST_PREVIEW"
NATIVE_SCOPE = "FULL_NATIVE_SCIENTIFIC_CHAIN"
NATIVE_OBSERVATION_SCOPE = "NATIVE_ORIGINAL_OBSERVATION_LINKS"
SCOPES = {HOST_SCOPE, NATIVE_SCOPE, NATIVE_OBSERVATION_SCOPE}
HASH = re.compile(r"sha256:[0-9a-f]{64}")
SHIPPED_EXAMPLES = {
    "compatible": (
        "sha256:d5f456457a5f8ad82ab61bbd0161701b9eac9b3b4ec99c6a4961dafcb8ddb42b",
        "sha256:37563e229dd832cdddb69e54f83f267dd59aa6250a56c51391768e27fe731253",
    ),
    "contradictory": (
        "sha256:14c2837d39c3d06b1ba4b5fb9293a89652107c626aca3af50e2c613e1e2066f5",
        "sha256:7bca9231a8d9debd0a272233cb4fc5c3e1adf5fa327920301090614e9877f145",
    ),
}


def packaged_example(name: str) -> tuple[bytes, bytes]:
    """Load the two independently pinned synthetic originals from Core."""
    require(type(name) is str and name in SHIPPED_EXAMPLES, "SCIENTIFIC_REPLAY_EXAMPLE")
    root = files("scicert.evidence").joinpath("calibrated_history")

    def original(suffix, pin):
        with root.joinpath(name + suffix).open("rb") as stream:
            raw = stream.read(DISCOVERY_LIMITS.bytes + 1)
        require(len(raw) <= DISCOVERY_LIMITS.bytes and raw_digest(raw) == pin,
                "SCIENTIFIC_REPLAY_EXAMPLE_PIN")
        return raw

    source_pin, claim_pin = SHIPPED_EXAMPLES[name]
    return original(".json", source_pin), original(".claim.json", claim_pin)


def _fields(value, fields, code):
    require(type(value) is dict and set(value) == set(fields), code)
    return value


def _digest(value, code):
    require(type(value) is str and HASH.fullmatch(value), code)
    return value


def _reference(raw: bytes) -> dict[str, Any]:
    require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(raw) <= DISCOVERY_LIMITS.bytes, "BYTE_LIMIT")
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def package_replay(source: bytes, claim: bytes, *, observations: Mapping[str, bytes] | None = None):
    """Inventory original bytes to publish in a content-addressed store."""
    observations = {} if observations is None else observations
    require(isinstance(observations, Mapping) and len(observations) <= MAX_ARTIFACTS - 2,
            "SCIENTIFIC_REPLAY_INVENTORY")
    source_ref, claim_ref = map(_reference, (source, claim))
    artifacts = {source_ref["sha256"]: source, claim_ref["sha256"]: claim}
    require(len(artifacts) == 2, "SCIENTIFIC_REPLAY_INVENTORY")
    references = []
    for identity, raw in observations.items():
        ref = _reference(raw)
        require(ref["sha256"] == identity and identity not in artifacts, "SCIENTIFIC_REPLAY_MATERIAL")
        artifacts[identity] = raw
        references.append(ref)
    require(sum(map(len, artifacts.values())) <= MAX_TOTAL_ARTIFACT_BYTES, "BYTE_LIMIT")
    packet = canonical({"format": FORMAT, "source": source_ref, "claim": claim_ref,
                        "observations": sorted(references, key=lambda ref: ref["sha256"])})
    return packet, artifacts


def replay_selection(packet: bytes, *, scope: str, expected_scientific_sha256: str | None = None) -> bytes:
    """Select exact replay bytes and the host or native authority independently."""
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(type(scope) is str and scope in SCOPES, "SCIENTIFIC_REPLAY_SCOPE")
    if expected_scientific_sha256 is not None:
        _digest(expected_scientific_sha256, "SCIENTIFIC_REPLAY_EXPECTATION")
    return canonical({
        "format": REQUEST_FORMAT,
        "packet_sha256": raw_digest(packet),
        "scope": scope,
        "expected_scientific_sha256": expected_scientific_sha256,
    })


def _replay_budget(parent: Budget) -> Budget:
    caps = DISCOVERY_LIMITS.to_dict()
    bounded = Budget(Limits(**{name: min(value, caps[name]) for name, value in parent.limits.to_dict().items()}))
    bounded.started, bounded.steps = parent.started, parent.steps
    return bounded


def _inventory(packet: dict, budget: Budget) -> tuple[dict, dict, list[dict]]:
    _fields(packet, {"format", "source", "claim", "observations"}, "SCIENTIFIC_REPLAY_FIELDS")
    observations = packet["observations"]
    require(packet["format"] == FORMAT and type(observations) is list
            and len(observations) <= MAX_ARTIFACTS - 2, "SCIENTIFIC_REPLAY_INVENTORY")
    source, claim = packet["source"], packet["claim"]
    references = [source, claim, *observations]
    sizes = {}
    for item in references:
        _fields(item, {"sha256", "bytes"}, "SCIENTIFIC_REPLAY_REFERENCE")
        identity = _digest(item["sha256"], "SCIENTIFIC_REPLAY_REFERENCE")
        require(identity not in sizes and type(item["bytes"]) is int
                and item["bytes"] >= 0, "SCIENTIFIC_REPLAY_INVENTORY")
        require(item["bytes"] <= budget.limits.bytes, "BYTE_LIMIT")
        sizes[identity] = item["bytes"]
    require(sum(sizes.values()) <= MAX_TOTAL_ARTIFACT_BYTES, "BYTE_LIMIT")
    require([ref["sha256"] for ref in observations] == sorted(sizes.keys() - {source["sha256"], claim["sha256"]}),
            "SCIENTIFIC_REPLAY_INVENTORY")
    return source, claim, observations


def _read(ref, attachments, budget):
    budget.tick()
    key = ref["sha256"]
    if isinstance(attachments, StoredAttachments):
        raw = attachments.get_bounded(key, ref["bytes"])
    else:
        require(isinstance(attachments, Mapping), "SCIENTIFIC_REPLAY_STORE_REQUIRED")
        raw = attachments.get(key)
    require(type(raw) is bytes, "SCIENTIFIC_REPLAY_MISSING_ORIGINAL", key)
    require(len(raw) == ref["bytes"] and raw_digest(raw) == key, "SCIENTIFIC_REPLAY_MATERIAL", key)
    return raw


def _premise_digests(*documents: Any) -> set[str]:
    stack = list(documents)
    identities = set()
    while stack:
        value = stack.pop()
        if type(value) is dict:
            stack.extend(value.values())
        elif type(value) is list:
            stack.extend(value)
        elif type(value) is str and HASH.fullmatch(value):
            identities.add(value)
    return identities


def observation_proof_dependencies(installation):
    from ..core.scientific_chain_observation_kernel import PROFILE as LINK_PROFILE
    from ..core.lean_bridge import LeanInstallation

    require(isinstance(installation, LeanInstallation), "SCIENTIFIC_REPLAY_NATIVE_ENVIRONMENT_REQUIRED")
    return {LINK_PROFILE, "profile:" + LINK_PROFILE, installation.proof_environment.identity}


def verify_observation_link_node(source, observations, outcome, installation, budget, *, unavailable):
    """Freshly check the observed source bindings under the selected proof environment."""
    from ..core.scientific_chain_observation_kernel import replay_observation_links

    dependencies = observation_proof_dependencies(installation)
    require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
    node = replay_observation_links(source, observations, outcome, installation, budget)
    evidence = node["kernel_evidence"]
    require(evidence["accepted"] is True and evidence["kernel_checked"] is True
            and node["original_source_sha256"] == raw_digest(source),
            "SCIENTIFIC_REPLAY_NATIVE_MEASUREMENT_LINKS")
    dependencies.update(_premise_digests(node))
    require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
    budget.tick()
    return node, dependencies


def _climate_proxy_receipt(node, outcome, binding, originals, installation, limits):
    from ..core.scientific_chain_observation_kernel import CLIMATE_PROXY_THEOREM, PROFILE as LINK_PROFILE

    code = "SCIENTIFIC_REPLAY_CLIMATE_PROXY_CORRESPONDENCE"
    checked_links = [row for row in node["measurements"] if row["role"] == "climate-proxy"]
    replayed_records = [row for row in outcome["verified_acquisition_records"] if row["role"] == "climate-proxy"]
    require(len(checked_links) == len(replayed_records) == 1
            and node["native_profile"] == LINK_PROFILE
            and node["original_source_sha256"] == outcome["original_source_sha256"] == binding["source"]
            and outcome["original_request_sha256"] == binding["claim"], code)
    link = checked_links[0]
    record = replayed_records[0]
    pin = link["sha256"]
    raw = originals.get(pin)
    require(link["record_id"] == record["record_id"]
            and link["partition"] == record["partition"] == "withheld"
            and record["measurement_values_replayed"] is True
            and type(raw) is bytes and raw_digest(raw) == pin, code)
    require(decode(raw, limits) == record["measurement"], code)
    measurement_hash = raw_digest(canonical(record["measurement"], limits))
    require(record["content_digests"] == list(dict.fromkeys((pin, measurement_hash))), code)

    evidence = node["kernel_evidence"]
    environment = installation.proof_environment.identity
    require(evidence.get("per_input_kernel_proof") is True
            and evidence.get("checker_build") == binding["checker_build"]
            and evidence.get("registry") == binding["registry"]
            and evidence.get("proof_environment", {}).get("manifest_sha256") == environment
            and evidence.get("input_audits", {}).get(CLIMATE_PROXY_THEOREM, {}).get("passed") is True, code)
    body = {
        "format": CLIMATE_PROXY_FORMAT,
        "binding": binding,
        "checked_link": link,
        "measurement": record["measurement"],
        "measurement_sha256": measurement_hash,
        "host_model_projection": {
            "unit": record["model_unit"],
            "observed_interval": record["observed_model_interval"],
        },
        "proof": {
            "theorem": CLIMATE_PROXY_THEOREM,
            "environment": environment,
            "source": _digest(evidence.get("proof_source_sha256"), code),
            "object": _digest(evidence.get("proof_object_sha256"), code),
        },
        "authority": "CONDITIONAL_ORIGINAL_CLIMATE_PROXY_CORRESPONDENCE",
        "empirical_validation_established": False,
        "training_credit_authorized": False,
    }
    return {**body, "identity": raw_digest(canonical(body, limits))}


def _conditional_target_receipt(node, outcome, binding, installation, limits):
    from ..core.scientific_chain_observation_kernel import (
        METHODS, PROFILE as LINK_PROFILE, conditional_target_proof, project_target_readout,
    )

    expected = project_target_readout(outcome)
    proof = conditional_target_proof(expected)
    reported = node.get("propagated_target_readout")
    if proof is None:
        require(reported is None or "conditional_enclosure_proof" not in reported,
                "SCIENTIFIC_REPLAY_CONDITIONAL_TARGET_SCOPE")
        return None

    code = "SCIENTIFIC_REPLAY_CONDITIONAL_TARGET_SCOPE"
    require(node["native_profile"] == LINK_PROFILE
            and node["original_source_sha256"] == binding["source"]
            and outcome["original_source_sha256"] == binding["source"]
            and outcome["original_request_sha256"] == binding["claim"]
            and expected["target_id"] == outcome["target"]["target_id"]
            and reported == {**expected, "conditional_enclosure_proof": proof}, code)
    measurements = [
        {"role": row["role"], "record_id": row["record_id"], "partition": row["partition"],
         "sha256": row["content_digests"][0]}
        for row in outcome["verified_acquisition_records"]
    ]
    require(node["measurements"] == measurements, code)

    evidence = node["kernel_evidence"]
    environment = installation.proof_environment.identity
    require(evidence.get("per_input_kernel_proof") is True
            and evidence.get("checker_build") == binding["checker_build"]
            and evidence.get("registry") == binding["registry"]
            and evidence.get("proof_environment", {}).get("manifest_sha256") == environment
            and evidence.get("input_audits", {}).get(proof["theorem"], {}).get("passed") is True
            and all(evidence.get("method_audits", {}).get(name, {}).get("passed") is True for name in METHODS),
            code)
    body = {
        "format": CONDITIONAL_TARGET_FORMAT,
        "binding": binding,
        "measurements": measurements,
        "statement": {
            "target": outcome["target"],
            "method": expected["method"],
            "target_enclosure_intervals": expected["target_enclosure_intervals"],
            "target_enclosure": expected["target_enclosure"],
            "readout_sha256": raw_digest(canonical(expected, limits)),
        },
        "proof": {
            **proof,
            "environment": environment,
            "source": _digest(evidence.get("proof_source_sha256"), code),
            "object": _digest(evidence.get("proof_object_sha256"), code),
        },
        "authority": "CONDITIONAL_KERNEL_OUTER_ENCLOSURE",
        "empirical_validation_established": False,
        "training_credit_authorized": False,
    }
    return {**body, "identity": raw_digest(canonical(body, limits))}


def verify_scientific_replay(
    packet_raw: bytes, *, requested_claim, proof_backend, attachments,
    budget: Budget, trust_snapshot: TrustSnapshot | None, now, max_age,
) -> dict[str, Any]:
    """Recompute the composed result and any independently selected native observation links."""
    started_ns = monotonic_ns()
    bounded = _replay_budget(budget)
    require(type(requested_claim) is bytes, "SCIENTIFIC_REPLAY_SELECTION_REQUIRED")
    selection = decode(requested_claim, bounded.limits)
    _fields(selection, {"format", "packet_sha256", "scope", "expected_scientific_sha256"},
            "SCIENTIFIC_REPLAY_SELECTION")
    packet_id = raw_digest(packet_raw)
    require(selection["format"] == REQUEST_FORMAT and selection["packet_sha256"] == packet_id,
            "SCIENTIFIC_REPLAY_SELECTION_PIN")
    scope = selection["scope"]
    require(type(scope) is str and scope in SCOPES, "SCIENTIFIC_REPLAY_SCOPE")
    if scope == NATIVE_SCOPE:
        from .scientific_chain_verify import PublishedScientificChainReplay

        require(type(proof_backend) is PublishedScientificChainReplay, "UNSUPPORTED_NATIVE_SCIENTIFIC_CHAIN_REPLAY",
                "Select the independently approved publication, signed return and local verifier")
        require(attachments is None, "SCIENTIFIC_REPLAY_PUBLISHED_ORIGINALS",
                "The independently selected publication supplies the complete original roster")
        require(type(trust_snapshot) is TrustSnapshot and trust_snapshot.fresh(now, max_age),
                "SCIENTIFIC_REPLAY_CURRENT_TRUST")
        return proof_backend.replay(packet_raw, requested_claim, budget=budget, trust=trust_snapshot,
                                    now=now, max_age=max_age)
    require(scope != HOST_SCOPE or proof_backend is None, "UNSUPPORTED_NATIVE_SCIENTIFIC_CHAIN_REPLAY")
    native = scope == NATIVE_OBSERVATION_SCOPE
    proof_dependencies = observation_proof_dependencies(proof_backend) if native else set()
    expected = selection["expected_scientific_sha256"]
    if expected is not None:
        _digest(expected, "SCIENTIFIC_REPLAY_EXPECTATION")
    require(type(trust_snapshot) is TrustSnapshot and trust_snapshot.fresh(now, max_age),
            "SCIENTIFIC_REPLAY_CURRENT_TRUST")
    unavailable = trust_snapshot.withdrawn | trust_snapshot.advisories
    packet = decode(packet_raw, bounded.limits)
    source_ref, claim_ref, observation_refs = _inventory(packet, bounded)
    selection_id = raw_digest(requested_claim)
    build, registry = build_identity(), registry_identity()
    require(build == _INITIAL_SCIENTIFIC_BUILD, "SCIENTIFIC_REPLAY_INSTALLATION_CHANGED")
    dependencies = {packet_id, selection_id, build, registry, PROFILE, "profile:" + PROFILE,
                    "scientific-chain/v1", "profile:scientific-chain/v1"}
    dependencies.update(proof_dependencies)
    dependencies.update(ref["sha256"] for ref in (source_ref, claim_ref, *observation_refs))
    require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
    source = _read(source_ref, attachments, bounded)
    claim = _read(claim_ref, attachments, bounded)
    dependencies.update(_premise_digests(decode(source, bounded.limits), decode(claim, bounded.limits)))
    require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
    observations = {ref["sha256"]: _read(ref, attachments, bounded) for ref in observation_refs}
    checked = evaluate_scientific_chain_source(source, claim, budget=bounded, attachments=observations)
    if checked["outcome"] is None:
        diagnostic = checked["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    outcome = checked["outcome"]
    dependencies.update(_premise_digests(outcome))
    stable_result = {name: value for name, value in outcome.items() if name != "resource_use"}
    scientific_id = raw_digest(canonical(stable_result, bounded.limits))
    dependencies.add(scientific_id)
    require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
    if expected is not None:
        require(scientific_id == expected, "SCIENTIFIC_REPLAY_RESULT_MISMATCH")
    bounded.tick()
    kernel_nodes = []
    climate_proxy = None
    conditional_target = None
    if native:
        node, checked_dependencies = verify_observation_link_node(
            source, observations, outcome, proof_backend, budget, unavailable=unavailable,
        )
        dependencies.update(checked_dependencies)
        kernel_nodes.append(node)
        binding = {
            "packet": packet_id, "selection": selection_id,
            "source": source_ref["sha256"], "claim": claim_ref["sha256"],
            "scientific_result": scientific_id, "checker_build": build, "registry": registry,
        }
        climate_proxy = _climate_proxy_receipt(node, outcome, binding, observations, proof_backend, bounded.limits)
        conditional_target = _conditional_target_receipt(node, outcome, binding, proof_backend, bounded.limits)
        dependencies.update(_premise_digests(climate_proxy, conditional_target))
        require(dependencies.isdisjoint(unavailable), "SCIENTIFIC_REPLAY_WITHDRAWN")
        budget.tick()
    require(build_identity() == build, "SCIENTIFIC_REPLAY_INSTALLATION_CHANGED")
    return {
        "status": "OPEN",
        "resolution": "ORIGINAL_OBSERVATION_LINKS_KERNEL_CHECKED" if native else "MODEL_CONDITIONAL_HOST_REPLAY_ONLY",
        "scope": scope,
        "packet_sha256": packet_id,
        "request_digest": selection_id,
        "original_source_sha256": source_ref["sha256"],
        "original_claim_sha256": claim_ref["sha256"],
        "observations": observation_refs,
        "checker_build": build,
        "registry_digest": registry,
        "scientific_sha256": scientific_id,
        "expected_scientific_digest_matched": expected is not None,
        "scientific_result": outcome,
        "source_dependencies": sorted(dependencies),
        "elapsed_budget_seconds": bounded.limits.seconds,
        "observed_host_wall_ns": monotonic_ns() - started_ns,
        "adapter_steps": bounded.steps,
        "proof_coverage": {
            "kernel_nodes": kernel_nodes,
            "original_byte_native_obligations": [
                "coupled-physics", "dated-chronology", "fossil-observations", "historical-identification",
            ],
            **({"climate_proxy_correspondence": climate_proxy} if climate_proxy is not None else {}),
            **({"conditional_target": conditional_target} if conditional_target is not None else {}),
        },
        "kernel_checked": native,
        **({"native_observation_links_established": True} if native else {}),
        "native_profile_replay_established": False,
        "empirical_validation_established": False,
        "training_credit_authorized": False,
        "training_readiness_established": False,
        "qualification_status": "NOT_QUALIFIED",
        # Keep reward policy inputs at replay scope and the scientific
        # enclosure in its original, conditional result.
        "task_useful_accuracy_met": False,
        "unmet_obligations": ["APPLICABLE_ORIGINAL_BYTE_NATIVE_CLOSURE_REQUIRED"],
    }


def replay_conditional_target_node(node, packet, selection, originals, installation, budget, *,
                                   trust_snapshot, now, max_age):
    """Reopen the scoped proof from the complete graph-pinned original packet."""
    bounded = _replay_budget(budget)
    source_ref, claim_ref, observation_refs = _inventory(decode(packet, bounded.limits), bounded)
    selected = decode(selection, bounded.limits)
    require(type(selected) is dict and selected.get("scope") == NATIVE_OBSERVATION_SCOPE,
            "NATIVE_GRAPH_CONDITIONAL_TARGET_SCOPE")
    roles = {row["kind"]: row["digest"] for row in node["attachments"]}
    expected_roles = {"original:" + ref["sha256"]: ref["sha256"]
                      for ref in (source_ref, claim_ref, *observation_refs)}
    require(roles == expected_roles and set(originals) == set(expected_roles.values()),
            "NATIVE_GRAPH_CONDITIONAL_TARGET_ATTACHMENTS")

    replayed = verify_scientific_replay(
        packet, requested_claim=selection, proof_backend=installation, attachments=originals, budget=budget,
        trust_snapshot=trust_snapshot, now=now, max_age=max_age,
    )
    coverage = replayed["proof_coverage"]
    proof = coverage.get("conditional_target")
    require(proof is not None and proof["format"] == CONDITIONAL_TARGET_FORMAT
            and proof["binding"]["packet"] == node["source_sha256"]
            and proof["binding"]["selection"] == node["claim_sha256"]
            and proof["proof"]["environment"] == node["backend"]["environment_sha256"],
            "NATIVE_GRAPH_CONDITIONAL_TARGET_SCOPE")
    native, = coverage["kernel_nodes"]
    science = replayed["scientific_result"]
    original = decode(originals[source_ref["sha256"]], bounded.limits)
    return {
        "conditional_target": proof,
        "climate_proxy_correspondence": coverage["climate_proxy_correspondence"],
        "supporting_document_digests": science["supporting_document_digests"],
        "uncertainty_sources": original["uncertainties"],
        "shared_errors_counted_as_independent": science["shared_errors_counted_as_independent"],
        "unmet_obligations": replayed["unmet_obligations"],
    }, native["kernel_evidence"]
