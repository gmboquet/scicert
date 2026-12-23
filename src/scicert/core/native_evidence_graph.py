"""Bounded reusable graphs of independently replayed native evidence nodes.

Graph inventory, raw SHA-256 and dependency identities are host checked. Every
node then goes through its original-input native verifier with an explicit
approved Lean backend. Named dependency relations can bind the original
study context of two replayed nodes. Record execution nodes can consume an
earlier record node’s proved value as an exact typed input.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from .assemblage_likelihood_kernel import NATIVE_PROFILE as ASSEMBLAGE_PROFILE
from .budget import Budget
from .codec import canonical, digest, ingress, raw_digest
from . import coupled_fitted_graph
from .coupled_horizon_mean_graph import PROFILE as COUPLED_HORIZON_MEAN_PROFILE
from . import coupled_posterior_graph
from .errors import VerificationError, require
from .lean_bridge import LeanInstallation
from . import native_resolved_context_graph as resolved_context_graph
from . import signed_validation_graph as signed
from .store import StoredAttachments
from . import native_registration, native_families
from ..evidence import scientific_chain_replay as scientific_replay
from ..policy.trust_snapshot import TrustSnapshot


FORMAT = "scicert-native-evidence-graph/0.1"
PROFILE = "native-evidence-graph/v1"
BACKEND = "strict-lean/approved-native"
COUPLED_POSTERIOR_PROFILE = coupled_posterior_graph.PROFILE
BOUNDED_IID_PROFILE = "bounded-iid/v1"
PROOF_PROGRAM_PROFILE = "proof-program/v1"
RECORD_EXECUTION_PROFILE = "source-record-execution/v1"
RECORD_EXECUTION_CLAIM = "scicert-native-record-execution-claim/1"
REPORT_VALUE_RELATION = "uses-proved-mean-report-value/v1"
FEM_REPORT_VALUE_RELATION = "uses-resolved-fem-report-endpoint/v1"
_REPORT_INPUT_RELATIONS = {REPORT_VALUE_RELATION, FEM_REPORT_VALUE_RELATION}
STRATIGRAPHIC_PROFILE = "stratigraphic-posterior/v1"
STRATIGRAPHIC_CLAIM = "scicert-native-stratigraphic-posterior-claim/1"
THRESHOLD_PASSAGE_PROFILE = "coupled-threshold-passage/v1"
THRESHOLD_PASSAGE_CLAIM = "scicert-native-coupled-threshold-passage-claim/1"
GUARDED_RESPONSE_PROFILE = "coupled-guarded-response/v1"
GUARDED_RESPONSE_CLAIM = "scicert-native-coupled-guarded-response-claim/1"
GUARDED_OBSERVATIONS_PROFILE = "coupled-guarded-observations/v1"
GUARDED_OBSERVATIONS_CLAIM = "scicert-native-coupled-guarded-observations-claim/1"
GUARDED_EPOCH_PROFILE = "coupled-guarded-epoch/v1"
GUARDED_EPOCH_CLAIM = "scicert-native-coupled-guarded-epoch-claim/1"
OBSERVATION_RELATION = "conditions-guarded-response/v1"
PASSAGE_RELATION = "uses-first-attainment/v1"
FITTED_WINDOW_RELATION = "same-fitted-window/v1"
JOINT_FORECAST_RELATION = coupled_posterior_graph.JOINT_FORECAST_RELATION
_FITTED_WINDOW_PROFILES = frozenset({COUPLED_HORIZON_MEAN_PROFILE, THRESHOLD_PASSAGE_PROFILE, GUARDED_RESPONSE_PROFILE})
_RELATION_PROFILES = {FITTED_WINDOW_RELATION: (_FITTED_WINDOW_PROFILES, _FITTED_WINDOW_PROFILES),
                      resolved_context_graph.FEM_RELATION: ({PROOF_PROGRAM_PROFILE}, {resolved_context_graph.PROFILE}),
                      REPORT_VALUE_RELATION: ({RECORD_EXECUTION_PROFILE}, {PROOF_PROGRAM_PROFILE}),
                      FEM_REPORT_VALUE_RELATION: ({RECORD_EXECUTION_PROFILE}, {PROOF_PROGRAM_PROFILE}),
                      JOINT_FORECAST_RELATION: ({COUPLED_POSTERIOR_PROFILE}, {COUPLED_POSTERIOR_PROFILE}),
                      PASSAGE_RELATION: ({GUARDED_RESPONSE_PROFILE}, {THRESHOLD_PASSAGE_PROFILE}),
                      OBSERVATION_RELATION: ({GUARDED_OBSERVATIONS_PROFILE, GUARDED_EPOCH_PROFILE}, {GUARDED_RESPONSE_PROFILE}),
}
MAX_GRAPH_BYTES = 65_536
MAX_NODES = 8
MAX_DEPENDENCIES = 32
MAX_ATTACHMENTS_PER_NODE = 8
MAX_STRATIGRAPHIC_ATTACHMENTS = 24
MAX_TOTAL_ATTACHMENTS = 32
MAX_NODE_BYTES = 16_384
MAX_ATTACHMENT_BYTES = 1_048_576
MAX_TOTAL_ATTACHMENT_BYTES = 4_194_304

_SOURCE_BYTE_LIMITS = {
    resolved_context_graph.PROFILE: MAX_GRAPH_BYTES,
}

_SOURCE_ATTACHMENT_LIMITS = {
    STRATIGRAPHIC_PROFILE: MAX_STRATIGRAPHIC_ATTACHMENTS,
    COUPLED_POSTERIOR_PROFILE: MAX_TOTAL_ATTACHMENTS,
    COUPLED_HORIZON_MEAN_PROFILE: MAX_TOTAL_ATTACHMENTS,
    THRESHOLD_PASSAGE_PROFILE: MAX_TOTAL_ATTACHMENTS,
    GUARDED_RESPONSE_PROFILE: MAX_TOTAL_ATTACHMENTS,
    GUARDED_OBSERVATIONS_PROFILE: MAX_TOTAL_ATTACHMENTS,
    GUARDED_EPOCH_PROFILE: MAX_TOTAL_ATTACHMENTS,
    scientific_replay.CONDITIONAL_TARGET_PROFILE: scientific_replay.MAX_ARTIFACTS,
}
SUPPORTED_PROFILES = frozenset({
    BOUNDED_IID_PROFILE, ASSEMBLAGE_PROFILE, PROOF_PROGRAM_PROFILE, RECORD_EXECUTION_PROFILE,
    resolved_context_graph.PROFILE, signed.PROFILE, *_SOURCE_ATTACHMENT_LIMITS,
})

(_FAMILIES, _DEDICATED_NODES, _SOURCE_ATTACHMENT_LIMITS, _SOURCE_BYTE_LIMITS,
 _RELATION_PROFILES) = native_registration.register(
    native_families.FAMILIES, base=SUPPORTED_PROFILES, limits=_SOURCE_ATTACHMENT_LIMITS,
    relations=_RELATION_PROFILES, source_limits=_SOURCE_BYTE_LIMITS,
    capacity=MAX_TOTAL_ATTACHMENTS, maximum_bytes=MAX_TOTAL_ATTACHMENT_BYTES,
)
SUPPORTED_PROFILES = SUPPORTED_PROFILES.union(_FAMILIES)

_GRAPH_FIELDS = {"format", "graph_id", "nodes"}
_NODE_FIELDS = {
    "node_id", "profile", "backend", "required", "selected", "source_sha256",
    "claim_sha256", "attachments", "dependencies",
}
_BACKEND_FIELDS = {"identity", "environment_sha256"}
_ATTACHMENT_FIELDS = {"kind", "digest"}
_DEPENDENCY_FIELDS = {
    "dependency_id", "node_id", "source_sha256", "claim_sha256",
    "attachments_sha256",
}
_EVIDENCE_FIELDS = {"sources", "claims", "node_attachments"}
_NATIVE_RECEIPT_FORMAT = {
    BOUNDED_IID_PROFILE: "scicert-bounded-iid-kernel-replay/0.2",
    ASSEMBLAGE_PROFILE: "scicert-joint-assemblage-likelihood-kernel-replay/0.1",
}


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _is_digest(value: Any) -> bool:
    return (type(value) is str and len(value) == 71 and value.startswith("sha256:")
            and all(character in "0123456789abcdef" for character in value[7:]))


def _digest(value: Any, code: str) -> str:
    require(_is_digest(value), code)
    return value


def _attachment_digests(node: dict[str, Any]) -> dict[str, str]:
    return {row["kind"]: row["digest"] for row in node["attachments"]}


def _attachments_identity(node: dict[str, Any], budget: Budget) -> str:
    return raw_digest(canonical(_attachment_digests(node), budget.limits))


def _inventory(packet: bytes, budget: Budget) -> tuple[dict[str, Any], dict[str, dict[str, Any]], list[str]]:
    require(type(packet) is bytes and len(packet) <= min(
        MAX_GRAPH_BYTES, budget.limits.bytes), "NATIVE_GRAPH_BYTE_LIMIT")
    document = _fields(ingress(packet, budget.limits), _GRAPH_FIELDS, "NATIVE_GRAPH_FIELDS")
    require(document["format"] == FORMAT, "NATIVE_GRAPH_FORMAT")
    _text(document["graph_id"], "NATIVE_GRAPH_IDENTITY")
    nodes = document["nodes"]
    require(type(nodes) is list and 0 < len(nodes) <= MAX_NODES,
            "NATIVE_GRAPH_NODE_CAPACITY")

    reviewed: dict[str, dict[str, Any]] = {}
    dependency_ids: set[str] = set()
    dependency_count = 0
    attachment_count = 0
    for node in nodes:
        node = _fields(node, _NODE_FIELDS, "NATIVE_GRAPH_NODE_FIELDS")
        node_id = _text(node["node_id"], "NATIVE_GRAPH_NODE_IDENTITY")
        require(node_id not in reviewed, "NATIVE_GRAPH_DUPLICATE_NODE")
        require(_text(node["profile"], "NATIVE_GRAPH_PROFILE") in SUPPORTED_PROFILES, "NATIVE_GRAPH_PROFILE")
        backend = _fields(node["backend"], _BACKEND_FIELDS, "NATIVE_GRAPH_BACKEND_IDENTITY")
        require(backend["identity"] == BACKEND, "NATIVE_GRAPH_BACKEND_IDENTITY")
        _digest(backend["environment_sha256"], "NATIVE_GRAPH_BACKEND_IDENTITY")
        require(node["required"] is True and type(node["selected"]) is bool,
                "NATIVE_GRAPH_REQUIRED_NODE")
        _digest(node["source_sha256"], "NATIVE_GRAPH_SOURCE_DIGEST")
        _digest(node["claim_sha256"], "NATIVE_GRAPH_CLAIM_DIGEST")

        attachments = node["attachments"]
        attachment_limit = _SOURCE_ATTACHMENT_LIMITS.get(node["profile"], MAX_ATTACHMENTS_PER_NODE)
        require(type(attachments) is list and len(attachments) <= max(attachment_limit, MAX_TOTAL_ATTACHMENTS),
                "NATIVE_GRAPH_ATTACHMENT_CAPACITY")
        if node["profile"] in _DEDICATED_NODES:
            require(node_id == _DEDICATED_NODES[node["profile"]], "NATIVE_GRAPH_NODE_IDENTITY")
        else:
            attachment_count += len(attachments)
            require(attachment_count <= MAX_TOTAL_ATTACHMENTS, "NATIVE_GRAPH_ATTACHMENT_CAPACITY")
        kinds: set[str] = set()
        for attachment in attachments:
            attachment = _fields(attachment, _ATTACHMENT_FIELDS,
                                 "NATIVE_GRAPH_ATTACHMENT_FIELDS")
            kind = _text(attachment["kind"], "NATIVE_GRAPH_ATTACHMENT_IDENTITY")
            require(kind not in kinds, "NATIVE_GRAPH_DUPLICATE_ATTACHMENT")
            kinds.add(kind)
            _digest(attachment["digest"], "NATIVE_GRAPH_ATTACHMENT_DIGEST")

        dependencies = node["dependencies"]
        require(type(dependencies) is list, "NATIVE_GRAPH_DEPENDENCY_FIELDS")
        dependency_count += len(dependencies)
        require(dependency_count <= MAX_DEPENDENCIES,
                "NATIVE_GRAPH_DEPENDENCY_CAPACITY")
        targets: set[str] = set()
        for dependency in dependencies:
            fields = _DEPENDENCY_FIELDS
            if type(dependency) is dict and "relation" in dependency:
                relation = dependency["relation"]
                require(type(relation) is str and relation in _RELATION_PROFILES and node["profile"] in _RELATION_PROFILES[relation][0],
                        "NATIVE_GRAPH_DEPENDENCY_RELATION")
                fields = fields | {"relation"}
            dependency = _fields(dependency, fields, "NATIVE_GRAPH_DEPENDENCY_FIELDS")
            dependency_id = _text(dependency["dependency_id"],
                                  "NATIVE_GRAPH_DEPENDENCY_IDENTITY")
            require(dependency_id not in dependency_ids,
                    "NATIVE_GRAPH_DUPLICATE_DEPENDENCY")
            dependency_ids.add(dependency_id)
            target = _text(dependency["node_id"], "NATIVE_GRAPH_DEPENDENCY_GRAPH")
            require(target not in targets, "NATIVE_GRAPH_DUPLICATE_DEPENDENCY")
            targets.add(target)
            _digest(dependency["source_sha256"], "NATIVE_GRAPH_DEPENDENCY_SOURCE_DIGEST")
            _digest(dependency["claim_sha256"], "NATIVE_GRAPH_DEPENDENCY_CLAIM_DIGEST")
            _digest(dependency["attachments_sha256"],
                    "NATIVE_GRAPH_DEPENDENCY_ATTACHMENT_DIGEST")
        fem_count = sum(dependency.get("relation") == resolved_context_graph.FEM_RELATION for dependency in dependencies)
        require(fem_count <= 1, "NATIVE_GRAPH_CONTEXT_DEPENDENCY")
        solver_kinds = {kind for kind in kinds if resolved_context_graph.is_solver_role(kind)}
        require(not solver_kinds or (fem_count == 1 and resolved_context_graph.SOLVER_SELECTION_ROLE in solver_kinds),
                "NATIVE_GRAPH_FEM_SOLVER_ORIGINALS")
        require(len(kinds) - len(solver_kinds) <= attachment_limit, "NATIVE_GRAPH_ATTACHMENT_CAPACITY")
        if node["profile"] in _FAMILIES:
            _FAMILIES[node["profile"]].admit(node)
        reviewed[node_id] = node

    # Resolve only after the complete inventory so forward references are valid.
    for node in reviewed.values():
        for dependency in node["dependencies"]:
            target = reviewed.get(dependency["node_id"])
            require(target is not None, "NATIVE_GRAPH_DANGLING_DEPENDENCY")
            if "relation" in dependency:
                require(target["profile"] in _RELATION_PROFILES[dependency["relation"]][1], "NATIVE_GRAPH_DEPENDENCY_RELATION")
            require(dependency["source_sha256"] == target["source_sha256"],
                    "NATIVE_GRAPH_DEPENDENCY_SOURCE_DIGEST")
            require(dependency["claim_sha256"] == target["claim_sha256"],
                    "NATIVE_GRAPH_DEPENDENCY_CLAIM_DIGEST")
            require(dependency["attachments_sha256"] == _attachments_identity(target, budget),
                    "NATIVE_GRAPH_DEPENDENCY_ATTACHMENT_DIGEST")

    order: list[str] = []
    complete: set[str] = set()
    active: set[str] = set()

    def visit(node_id: str) -> None:
        budget.tick()
        if node_id in complete:
            return
        require(node_id not in active, "NATIVE_GRAPH_DEPENDENCY_CYCLE")
        active.add(node_id)
        for dependency in reviewed[node_id]["dependencies"]:
            visit(dependency["node_id"])
        active.remove(node_id)
        complete.add(node_id)
        order.append(node_id)

    for node_id in reviewed:
        visit(node_id)
    require(len(order) == len(reviewed), "NATIVE_GRAPH_DEPENDENCY_CYCLE")
    return document, reviewed, order


def inspection(packet: bytes, budget: Budget | None = None) -> dict[str, Any]:
    """Inspect the declared graph and dependency pins without replaying proofs."""
    budget = budget or Budget()
    document, reviewed, order = _inventory(packet, budget)
    kind = "native-evidence-node"
    references = [{
        "digest": digest(node, budget.limits),
        "kind": kind,
        "schema_version": "0.1",
        "node_id": node_id,
    } for node_id, node in reviewed.items()]
    return {
        "format": "scicert-inspection/0.2",
        "objects": len(references),
        "kinds": {kind: len(references)},
        "roots": [ref for ref in references if reviewed[ref["node_id"]]["selected"]],
        "mathematically_verified": False,
        "native_review_required": True,
        "source_sha256": raw_digest(packet),
        "graph_id": document["graph_id"],
        "nodes": document["nodes"],
        "node_references": references,
        "replay_order": order,
    }


def _stored_evidence(store: StoredAttachments, reviewed: dict[str, dict[str, Any]],
                     budget: Budget) -> dict[str, Any]:
    sources, claims, attachments = {}, {}, {}
    by_digest = {}
    total = 0
    for node_id, node in reviewed.items():
        budget.tick()
        source_limit = _SOURCE_BYTE_LIMITS.get(node["profile"], MAX_NODE_BYTES)
        sources[node_id] = store.get_bounded(node["source_sha256"], min(source_limit, budget.limits.bytes))
        claims[node_id] = store.get_bounded(node["claim_sha256"], min(MAX_NODE_BYTES, budget.limits.bytes))
        require(sources[node_id] is not None, "NATIVE_GRAPH_SOURCE_EVIDENCE_REQUIRED")
        require(claims[node_id] is not None, "NATIVE_GRAPH_CLAIM_EVIDENCE_REQUIRED")
        material = {}
        for identity in sorted(set(_attachment_digests(node).values())):
            maximum = min(MAX_ATTACHMENT_BYTES, MAX_TOTAL_ATTACHMENT_BYTES - total)
            raw = by_digest.get(identity)
            if raw is None:
                raw = store.get_bounded(identity, maximum)
                require(raw is not None, "NATIVE_GRAPH_ATTACHMENT_EVIDENCE_REQUIRED")
                by_digest[identity] = raw
            require(len(raw) <= maximum, "NATIVE_GRAPH_ATTACHMENT_CAPACITY")
            material[identity] = raw
            total += len(raw)
        attachments[node_id] = material
    return {"sources": sources, "claims": claims, "node_attachments": attachments}


def _byte_inputs(value: Any, reviewed: dict[str, dict[str, Any]], budget: Budget,
                 name: str) -> dict[str, bytes]:
    code = "NATIVE_GRAPH_" + name.upper() + "_EVIDENCE_REQUIRED"
    require(type(value) is dict and set(value) == set(reviewed), code)
    result = {}
    for node_id, raw in value.items():
        maximum = MAX_NODE_BYTES
        if name == "source":
            maximum = _SOURCE_BYTE_LIMITS.get(reviewed[node_id]["profile"], maximum)
        require(type(raw) is bytes and 0 < len(raw) <= min(maximum, budget.limits.bytes), "NATIVE_GRAPH_NODE_BYTE_LIMIT")
        field = "source_sha256" if name == "source" else "claim_sha256"
        require(raw_digest(raw) == reviewed[node_id][field],
                "NATIVE_GRAPH_" + name.upper() + "_DIGEST")
        result[node_id] = raw
    return result


def _node_attachments(value: Any, reviewed: dict[str, dict[str, Any]]) -> dict[str, dict[str, bytes]]:
    require(type(value) is dict and set(value) == set(reviewed),
            "NATIVE_GRAPH_ATTACHMENT_EVIDENCE_REQUIRED")
    result, by_digest = {}, {}
    total = 0
    for node_id, attachments in value.items():
        node = reviewed[node_id]
        expected = set(_attachment_digests(node).values())
        require(type(attachments) is dict and set(attachments) == expected,
                "NATIVE_GRAPH_ATTACHMENT_EVIDENCE_REQUIRED")
        checked = {}
        for identity, raw in attachments.items():
            _digest(identity, "NATIVE_GRAPH_ATTACHMENT_DIGEST")
            require(type(raw) is bytes and len(raw) <= MAX_ATTACHMENT_BYTES, "NATIVE_GRAPH_ATTACHMENT_DIGEST")
            previous = by_digest.get(identity)
            if previous is None:
                require(raw_digest(raw) == identity, "NATIVE_GRAPH_ATTACHMENT_DIGEST")
                by_digest[identity] = raw
            else:
                require(raw == previous, "NATIVE_GRAPH_ATTACHMENT_DIGEST")
            total += len(raw)
            require(total <= MAX_TOTAL_ATTACHMENT_BYTES,
                    "NATIVE_GRAPH_ATTACHMENT_CAPACITY")
            checked[identity] = raw
        result[node_id] = checked
    return result


def _backends(value: Any, reviewed: dict[str, dict[str, Any]]) -> dict[str, LeanInstallation]:
    identities = {node["backend"]["identity"] for node in reviewed.values()}
    require(value is not None, "UNSUPPORTED_LEAN_BACKEND",
            "Native evidence graphs require an explicit approved backend")
    if type(value) is LeanInstallation:
        require(len(identities) == 1, "NATIVE_GRAPH_BACKEND_REQUIRED")
        supplied = {next(iter(identities)): value}
    else:
        require(type(value) is dict and set(value) == identities,
                "NATIVE_GRAPH_BACKEND_REQUIRED")
        supplied = value
    for identity in identities:
        installation = supplied[identity]
        require(type(installation) is LeanInstallation, "NATIVE_GRAPH_BACKEND_REQUIRED")
    for node in reviewed.values():
        installation = supplied[node["backend"]["identity"]]
        require(installation.proof_environment.identity ==
                node["backend"]["environment_sha256"],
                "NATIVE_GRAPH_BACKEND_ENVIRONMENT")
    return supplied


def _raise_node_receipt(receipt: dict[str, Any], node_id: str) -> None:
    diagnostics = receipt.get("diagnostics")
    diagnostic = diagnostics[0] if type(diagnostics) is list and diagnostics else {}
    code = diagnostic.get("code", "NATIVE_GRAPH_NODE_REJECTED")
    message = diagnostic.get("message", code)
    raise VerificationError(code, node_id + ": " + message)


def _native_result(node: dict[str, Any], outcome: dict[str, Any],
                   evidence: dict[str, Any]) -> dict[str, Any]:
    if node["profile"] == ASSEMBLAGE_PROFILE:
        return outcome["native_result"]
    return {
        "claim": evidence["claim"],
        "exponent": outcome["exponent"],
        "exponential_lower": outcome["exponential_lower"],
        "witness": outcome["witness"],
        "theorem": outcome["theorem"],
        "conditional_on": outcome["conditional_on"],
    }


def _posterior_inputs(node, claim, attachments, budget, *, claim_format, code_prefix, extra_fields=()):
    """Open the adopted source binding, native claim and content-addressed study materials."""
    adopted = _fields(ingress(claim, budget.limits),
                      {"format", "binding", "request_sha256", "finding_sha256", "module_lock_sha256", *extra_fields},
                      code_prefix + "_CLAIM")
    require(adopted["format"] == claim_format, code_prefix + "_CLAIM")
    _text(adopted["binding"], code_prefix + "_BINDING")
    _digest(adopted["request_sha256"], code_prefix + "_REQUEST")
    _digest(adopted["finding_sha256"], code_prefix + "_FINDING")
    if adopted["module_lock_sha256"] is not None:
        _digest(adopted["module_lock_sha256"], code_prefix + "_LOCK")
    roles = _attachment_digests(node)
    request_id = adopted["request_sha256"]
    require(roles.get("request") == request_id, code_prefix + "_REQUEST")
    require(len(set(roles.values())) == len(roles), "NATIVE_GRAPH_DUPLICATE_ATTACHMENT")
    evidence, modules = {}, []
    for role, identity in sorted(roles.items()):
        if role == "request":
            continue
        if role == "module:" + identity:
            modules.append(attachments[identity])
        else:
            require(role == "evidence:" + identity, code_prefix + "_ATTACHMENT_ROLE")
            evidence[identity] = attachments[identity]
    return adopted, attachments[request_id], evidence, modules


def _checked_source_receipt(node, receipt, result, finding, lock, native_format, flags, code, audits, error_code):
    require(type(receipt) is dict and receipt.get("format") == native_format
            and receipt.get("binding") == result["binding"] and receipt.get("source_sha256") == node["source_sha256"]
            and receipt.get("adopted_request_sha256") == result["request_sha256"]
            and "module_lock_sha256" in receipt and receipt["module_lock_sha256"] == lock
            and receipt.get("finding") == finding and all(receipt.get(key) is True for key in flags), error_code)
    native = receipt.get("native")
    require(type(native) is dict and all(native.get(key) is True for key in ("accepted", "kernel_checked", "per_input_kernel_proof"))
            and type(native.get("proof_environment")) is dict
            and native["proof_environment"].get("manifest_sha256") == node["backend"]["environment_sha256"]
            and native.get("proof_source_sha256") == raw_digest(code.encode("utf-8"))
            and type(native.get("input_audits")) is dict and native["input_audits"].keys() == set(audits)
            and all(type(a) is dict and a.get("printed") is True and a.get("passed") is True
                    for a in native["input_audits"].values()), "NATIVE_GRAPH_NATIVE_EVIDENCE_REQUIRED")


def _replay_stratigraphic_node(node, source, claim, attachments, installation, budget):
    from ..language.v1.ast import LanguageError
    from ..language.v1 import stratigraphic_posterior_native as posterior

    adopted, request, evidence, modules = _posterior_inputs(
        node, claim, attachments, budget, claim_format=STRATIGRAPHIC_CLAIM, code_prefix="NATIVE_GRAPH_STRATIGRAPHIC")
    with TemporaryDirectory(prefix="scicert-native-graph-") as directory:
        try:
            receipt = posterior.certify(source, request, binding=adopted["binding"],
                                        adopted_digest=adopted["request_sha256"], attachments=evidence,
                                        installation=installation, proof_path=Path(directory) / "Posterior.lean",
                                        dependencies=modules, budget=budget)
        except LanguageError as error:
            raise VerificationError(error.code, error.message, node["node_id"]) from error
    native = receipt["native"]
    require(receipt["format"] in (posterior.FORMAT, posterior.COUPLED_FORMAT)
            and receipt["source_sha256"] == node["source_sha256"]
            and receipt["original_inputs_kernel_checked"] is True
            and receipt["reported_posterior_arithmetic_kernel_checked"] is True
            and native["accepted"] is True and native["kernel_checked"] is True
            and native["per_input_kernel_proof"] is True
            and native["proof_environment"]["manifest_sha256"] == node["backend"]["environment_sha256"],
            "NATIVE_GRAPH_NATIVE_EVIDENCE_REQUIRED")
    result = {"format": STRATIGRAPHIC_CLAIM, "binding": receipt["binding"],
              "request_sha256": receipt["adopted_request_sha256"], "module_lock_sha256": receipt["module_lock_sha256"],
              "finding_sha256": raw_digest(canonical(receipt["finding"], budget.limits))}
    require(result == adopted, "NATIVE_GRAPH_CLAIM_BINDING")
    return result, receipt


def _replay_proof_program(node, source, request, attachments, installation, budget):
    from .proof_program import inventory, root_obligations
    from .proof_program_kernel import original_root_proof, replay, require_original_evidence

    _, document, graph = inventory(source, budget)
    require(not graph.hash_errors, "HASH_MISMATCH")
    manifest = document["attachments"]
    expected = {"proof:" + entry["sha256"]: entry["sha256"] for entry in manifest}
    require(len(expected) == len(manifest) and _attachment_digests(node) == expected,
            "NATIVE_GRAPH_PROOF_ATTACHMENT_ROSTER")
    for entry in manifest:
        identity = entry["sha256"]
        require(type(attachments.get(identity)) is bytes and len(attachments[identity]) == entry["bytes"],
                "NATIVE_GRAPH_PROOF_ATTACHMENT_BYTES")

    evidence = replay(source, request, attachments, installation, budget=budget)
    require_original_evidence(evidence, installation=installation)
    goal = ingress(request, budget.limits)
    requested_claim = canonical(goal["claim"], budget.limits)
    require(evidence.get("status") == "CONDITIONAL_PROOF_GRAPH_CHECKED"
            and evidence.get("source_sha256") == node["source_sha256"]
            and evidence.get("request_sha256") == node["claim_sha256"]
            and evidence.get("root") == goal["expected"]
            and canonical(evidence.get("claim"), budget.limits) == requested_claim
            and evidence.get("claim_sha256") == raw_digest(requested_claim)
            and evidence.get("assumptions") == sorted(ref["digest"] for ref in goal["assumptions"])
            and type(evidence.get("validation_assumptions")) is list
            and evidence["proof_environment"]["manifest_sha256"] == node["backend"]["environment_sha256"]
            and evidence.get("production_admitted") is False,
            "NATIVE_GRAPH_PROOF_PROGRAM_BINDING")
    result = {
        "status": evidence["status"],
        "root": evidence["root"],
        "claim": evidence["claim"],
        "assumptions": evidence["assumptions"],
        "validation_assumptions": evidence["validation_assumptions"],
        **({"validation_checks": evidence["validation_checks"]} if "validation_checks" in evidence else {}),
        "proof_source_sha256": evidence["proof_source_sha256"],
        "proof_object_sha256": evidence["proof_object_sha256"],
        "proof_scope": "SELECTED_ORIGINAL_PROOF_PROGRAM_ROOT",
        "original_root_proof": original_root_proof(evidence),
        "open_obligations": root_obligations(evidence),
    }
    return result, evidence


def _replay_node(node: dict[str, Any], source: bytes, claim: bytes,
                 attachments: dict[str, bytes], installation: LeanInstallation,
                 budget: Budget) -> tuple[dict[str, Any], dict[str, Any]]:
    if node["profile"] == PROOF_PROGRAM_PROFILE:
        return _replay_proof_program(node, source, claim, attachments, installation, budget)
    if node["profile"] == COUPLED_POSTERIOR_PROFILE:
        return coupled_posterior_graph.replay(node, source, claim, attachments, installation, budget)
    if node["profile"] == GUARDED_EPOCH_PROFILE:
        from ..language.v1.answer_reference_profiles import GUARDED_EPOCH
        return coupled_fitted_graph.replay(node, source, claim, attachments, installation, budget,
                                           operator=GUARDED_EPOCH, claim_format=GUARDED_EPOCH_CLAIM,
                                           prefix="NATIVE_GRAPH_GUARDED_EPOCH")
    if node["profile"] == GUARDED_OBSERVATIONS_PROFILE:
        from ..language.v1.answer_reference_profiles import GUARDED_OBSERVATIONS
        return coupled_fitted_graph.replay(node, source, claim, attachments, installation, budget,
                                           operator=GUARDED_OBSERVATIONS, claim_format=GUARDED_OBSERVATIONS_CLAIM,
                                           prefix="NATIVE_GRAPH_GUARDED_OBSERVATIONS")
    if node["profile"] == GUARDED_RESPONSE_PROFILE:
        from ..language.v1.answer_reference_profiles import GUARDED_RESPONSE
        return coupled_fitted_graph.replay(node, source, claim, attachments, installation, budget,
                                           operator=GUARDED_RESPONSE, claim_format=GUARDED_RESPONSE_CLAIM,
                                           prefix="NATIVE_GRAPH_GUARDED_RESPONSE")
    if node["profile"] == THRESHOLD_PASSAGE_PROFILE:
        from ..language.v1.answer_reference_profiles import THRESHOLD_PASSAGE
        return coupled_fitted_graph.replay(node, source, claim, attachments, installation, budget,
                                           operator=THRESHOLD_PASSAGE, claim_format=THRESHOLD_PASSAGE_CLAIM,
                                           prefix="NATIVE_GRAPH_THRESHOLD_PASSAGE")
    if node["profile"] == COUPLED_HORIZON_MEAN_PROFILE:
        from .coupled_horizon_mean_graph import replay
        return replay(node, source, claim, attachments, installation, budget)
    if node["profile"] == STRATIGRAPHIC_PROFILE:
        return _replay_stratigraphic_node(node, source, claim, attachments, installation, budget)
    # Local import avoids a module cycle; this is the same public dispatch used
    # for standalone native source certificates, not a host-receipt adapter.
    from ..api import verify

    if attachments:
        require(node["profile"] != BOUNDED_IID_PROFILE,
                "NATIVE_GRAPH_UNSUPPORTED_ATTACHMENTS")
    receipt = verify(source, requested_claim=(claim if node["profile"] == BOUNDED_IID_PROFILE
                                              else None),
                     attachments=(attachments or None), proof_backend=installation,
                     limits=budget.limits)
    if receipt.get("status") != "OPEN":
        _raise_node_receipt(receipt, node["node_id"])
    outcome = receipt.get("outcome", {})
    evidence = outcome.get("kernel_evidence", {})
    require(receipt.get("format") == "scicert-general-receipt/0.1" and
            receipt.get("profile") == node["profile"] and
            receipt.get("source_digest") == node["source_sha256"] and
            receipt.get("kernel_checked") is True and
            receipt.get("authority") == "DEVELOPMENT_CONTRACT_ONLY" and
            receipt.get("mathematical_qualification") == "NOT_ESTABLISHED" and
            receipt.get("physical_qualification") == "NOT_ESTABLISHED",
            "NATIVE_GRAPH_RECEIPT_BINDING")
    require(outcome.get("kernel_checked") is True and
            outcome.get("source_sha256") == node["source_sha256"] and
            outcome.get("source_to_parameter_binding") == "KERNEL_ORIGINAL_BYTE_DECODING" and
            outcome.get("host_fallback_used", False) is False and
            outcome.get("production_admitted", False) is False,
            "NATIVE_GRAPH_OUTCOME_BINDING")
    require(type(evidence) is dict and
            evidence.get("format") == _NATIVE_RECEIPT_FORMAT[node["profile"]] and
            evidence.get("accepted") is True and evidence.get("kernel_checked") is True and
            evidence.get("per_input_kernel_proof") is True and
            evidence.get("source_sha256") == node["source_sha256"] and
            evidence.get("kernel_json_source_correspondence_established") is True and
            evidence.get("json_parameter_interpretation_in_host_tcb") is False and
            evidence.get("host_fallback_used", False) is False and
            evidence.get("proof_environment", {}).get("manifest_sha256") ==
                node["backend"]["environment_sha256"] and
            evidence.get("production_admitted") is False,
            "NATIVE_GRAPH_NATIVE_EVIDENCE_REQUIRED")
    if node["profile"] == BOUNDED_IID_PROFILE:
        require(evidence.get("request_sha256") == node["claim_sha256"] and
                evidence.get("kernel_separate_request_correspondence_established") is True,
                "NATIVE_GRAPH_CLAIM_BINDING")
    result = _native_result(node, outcome, evidence)
    expected_claim = result["claim"] if node["profile"] == BOUNDED_IID_PROFILE else result
    require(canonical(ingress(claim, budget.limits), budget.limits) ==
            canonical(expected_claim, budget.limits), "NATIVE_GRAPH_CLAIM_BINDING")
    return result, receipt


def _node_result(node, result, receipt):
    return {
        "node_id": node["node_id"],
        "profile": node["profile"],
        "backend": node["backend"],
        "required": True,
        "selected": node["selected"],
        "source_sha256": node["source_sha256"],
        "claim_sha256": node["claim_sha256"],
        "attachment_sha256": _attachment_digests(node),
        "native_profile": node["profile"],
        "native_result": result,
        "native_receipt": receipt,
        "kernel_checked": True,
        "host_fallback_used": False,
        "dependency_composition_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }


def _report_quantity(value, reference_type, budget, *, point=False):
    from .dimensions import rational_exponents

    dimension = rational_exponents(reference_type["dimension"], budget)
    require(all(entry.denominator == 1 and -127 <= entry <= 127 for entry in dimension),
            "NATIVE_GRAPH_RECORD_REPORT_FIELD")
    wire = {"kind": "quantity", "value": value, "dimension": [int(entry) for entry in dimension]}
    if point:
        wire.update(kind="affine_point", origin=reference_type["origin"])
    return wire


def _proved_mean_report_input(ancestor, name, budget):
    from .proof_program_kernel import require_original_evidence
    from ..evidence.mean_report import display
    from ..numerics.affine_family import output_type

    evidence = ancestor["native_receipt"]
    code = "NATIVE_GRAPH_RECORD_REPORT_FIELD"
    require_original_evidence(evidence, extra_audits=(
        "SciCert.ProofInput.mean_report_binding", "SciCert.ProofInput.mean_report_display",
    ), code=code)
    claim = evidence["claim"]
    report = evidence.get("observed_mean_report")
    require(claim.get("tag") == "atom" and claim.get("profile") == "mean-report/v1"
            and type(report) is dict
            and name in {"center", "lower", "upper", "radius", "execution_error", "risk"}
            and name in report, code)
    subject = claim["claim"]
    require(report == display(subject, budget), code)
    if name == "risk":
        return {"kind": "number", "value": report[name]}

    reference_type = output_type(subject["procedure"]["base"]["family"])
    require(evidence.get("output_type") == reference_type, code)
    point = reference_type["kind"] == "point" and name in {"center", "lower", "upper"}
    return _report_quantity(report[name], reference_type, budget, point=point)


def _resolved_fem_report_input(ancestor, name, budget):
    code = "NATIVE_GRAPH_RECORD_FEM_REPORT_FIELD"
    prepared = ancestor["native_result"].get("resolved_context_binding")
    require(type(prepared) is dict and name in {"lower", "upper"}, code)
    report = prepared.get("realized_report")
    require(type(report) is dict and report["status"] == "EXACT_FINITE_RECORD_CHECKED"
            and report["scope"] == prepared["scope_identity"]
            and report["source"] == ancestor["attachment_sha256"].get(resolved_context_graph.REPORT_ROLE), code)
    scope = prepared["scope"]
    reference = report["reference_interval"] if "unit_reading" in scope else report["interval"]
    lineage = {
        "report": report["source"],
        "scope_identity": prepared["scope_identity"],
        "context": scope["context"],
        "ingress": scope["ingress"],
        "model_target": scope["model_target"],
        "qoi_source": scope["qoi_source"],
        "qoi_request": scope["qoi_request"],
        "declaration_authority": scope["authority"],
        "assumptions": scope["assumptions"],
        "validation_assumptions": scope["validation_assumptions"],
        "reference_problem": prepared["bridge_inputs"]["reference_problem_identity"],
        "reference_frame": scope["reference_frame"],
        "numerical_target": scope["reference_integral_target"],
        "reference_target": scope["reference_root_target"],
        "proof_source": scope["source"],
        "proof_request": scope["request"],
        "proof_root": scope["root"],
        "coverage": scope["coverage"],
        "context_obligations": prepared["context_obligations"],
        "model_and_output_correspondence_established": prepared["model_and_output_correspondence_established"],
        "acquisition_law_conformance_established": report["acquisition_law_conformance_established"],
        "realized_target_membership_established": report["realized_target_membership_established"],
    }
    if "unit_reading" in scope:
        lineage["unit_reading_target"] = scope["unit_reading"]["target"]
        lineage["reference_interval_scope"] = report["reference_interval_scope"]
    return _report_quantity(reference[name], scope["output_type"], budget), report, scope, lineage


def _record_execution(node, source, claim, attachments, prior, installation, budget):
    from ..language.v1.ast import LanguageError
    from ..language.v1.compiler_native import CERTIFICATE_FORMAT, certify_native, prepare_native
    from ..language.v1.compiler_record_inputs import PROFILE as COMPILER_PROFILE
    from ..language.v1.runtime import Limits as RuntimeLimits

    declared = _attachment_digests(node)
    require(set(declared) == {"input_request"}, "NATIVE_GRAPH_RECORD_REQUEST_REQUIRED")
    request_pin = declared["input_request"]
    request = attachments[request_pin]
    require(len(request) <= min(MAX_NODE_BYTES, budget.limits.bytes), "NATIVE_GRAPH_NODE_BYTE_LIMIT")
    claim = _fields(ingress(claim, budget.limits),
                    {"format", "input_request_sha256", "value", "dependency_inputs"},
                    "NATIVE_GRAPH_RECORD_CLAIM_FIELDS")
    require(claim["format"] == RECORD_EXECUTION_CLAIM and claim["input_request_sha256"] == request_pin,
            "NATIVE_GRAPH_RECORD_REQUEST_BINDING")
    dependencies = {edge["dependency_id"]: edge for edge in node["dependencies"]}
    bindings = claim["dependency_inputs"]
    require(type(bindings) is dict and all(type(value) is str for value in bindings.values()) and
            set(bindings.values()) == set(dependencies), "NATIVE_GRAPH_RECORD_DEPENDENCY_BINDINGS")
    for edge in dependencies.values():
        profile = PROOF_PROGRAM_PROFILE if edge.get("relation") in _REPORT_INPUT_RELATIONS else RECORD_EXECUTION_PROFILE
        require(prior[edge["node_id"]]["profile"] == profile, "NATIVE_GRAPH_RECORD_DEPENDENCY_PROFILE")

    defaults = RuntimeLimits()
    limits = replace(defaults,
                     max_steps=min(defaults.max_steps, budget.limits.steps - budget.steps),
                     max_bits=min(defaults.max_bits, budget.limits.arithmetic_bits, budget.limits.input_integer_bits),
                     max_depth=min(defaults.max_depth, budget.limits.depth),
                     max_elements=min(defaults.max_elements, budget.limits.nodes))
    try:
        prepared = prepare_native(source, input_request=request, limits=limits)
    except LanguageError as error:
        raise VerificationError(error.code, error.message, node["node_id"]) from error
    require(prepared["profile"] == COMPILER_PROFILE and prepared["input_request_bytes_sha256"] == request_pin,
            "NATIVE_GRAPH_RECORD_REQUEST_BINDING")
    checks = []
    report_assumptions = set()
    report_validation_assumptions = set()
    fem_reports = {}
    inherits_report = False
    for name, dependency in sorted(bindings.items()):
        edge = dependencies[dependency]
        ancestor = prior[edge["node_id"]]
        consumed = prepared["inputs"].get(name)
        check = {"dependency_id": dependency, "node_id": edge["node_id"], "input_name": name}
        relation = edge.get("relation")
        if relation in _REPORT_INPUT_RELATIONS:
            if relation == FEM_REPORT_VALUE_RELATION:
                proved, report, premise_scope, lineage = _resolved_fem_report_input(ancestor, name, budget)
                lineage.update(reference_node=edge["node_id"],
                               original_root_proof=ancestor["native_result"]["original_root_proof"])
                check.update(report_scope=report["status"], report_scope_identity=report["scope"],
                             report_source_sha256=report["source"])
                lineages = (lineage,)
                if "reference_interval_scope" in report:
                    check["reference_interval_scope"] = report["reference_interval_scope"]
            else:
                proved = _proved_mean_report_input(ancestor, name, budget)
                premise_scope = ancestor["native_result"]
                lineages = ()
            report_assumptions.update(premise_scope["assumptions"])
            report_validation_assumptions.update(premise_scope["validation_assumptions"])
            inherits_report = True
            check["report_field"] = name
        else:
            proved = ancestor["native_result"]["value"]
            lineages = ancestor.get("upstream_resolved_fem_reports", ())
            if "upstream_report_assumptions" in ancestor:
                report_assumptions.update(ancestor["upstream_report_assumptions"])
                report_validation_assumptions.update(ancestor["upstream_report_validation_assumptions"])
                inherits_report = True
        fem_reports.update(((lineage["report"], lineage["reference_node"]), lineage) for lineage in lineages)
        require(consumed is not None and canonical(consumed, budget.limits) == canonical(proved, budget.limits),
                "NATIVE_GRAPH_RECORD_DEPENDENCY_VALUE", name)
        checks.append(check)
    execution = prepared["execution"]
    require(execution["status"] == "SUCCESS" and
            canonical(execution["value"], budget.limits) == canonical(claim["value"], budget.limits),
            "NATIVE_GRAPH_CLAIM_BINDING")
    budget.tick(execution["steps"])
    try:
        with TemporaryDirectory(prefix="scicert-native-record-graph-") as folder:
            receipt = certify_native(source, input_request=request, compilation=prepared["compilation"],
                                     limits=limits, proof_backend=installation,
                                     proof_source=Path(folder) / "Record.lean", budget=budget)
    except LanguageError as error:
        raise VerificationError(error.code, error.message, node["node_id"]) from error
    proof = receipt["verification"]
    require(receipt["format"] == CERTIFICATE_FORMAT and receipt["evidence"] == prepared and
            receipt["authority"].get("original_input_json_bytes_kernel_checked") is True and
            proof.get("accepted") is True and proof.get("kernel_checked") is True and
            proof.get("per_input_kernel_proof") is True and proof.get("proof_environment", {}).get("manifest_sha256") ==
            node["backend"]["environment_sha256"], "NATIVE_GRAPH_NATIVE_EVIDENCE_REQUIRED")
    row = _node_result(node, claim, receipt)
    row.update(native_profile=COMPILER_PROFILE, typed_dependency_inputs=checks,
               dependency_composition_established=bool(checks))
    if inherits_report:
        row["upstream_report_assumptions"] = sorted(report_assumptions)
        row["upstream_report_validation_assumptions"] = sorted(report_validation_assumptions)
    if fem_reports:
        row["upstream_resolved_fem_reports"] = [fem_reports[pin] for pin in sorted(fem_reports)]
    return row


def _graph_original_pins(graph_sha256, nodes, checkpoints):
    pins = {graph_sha256, *checkpoints.values()}
    for node in nodes:
        pins.update((node["source_sha256"], node["claim_sha256"], node["backend"]["environment_sha256"]))
        pins.update(_attachment_digests(node).values())
    return pins


def _graph_proof_pins(row):
    """Read checked proof identities at the owned receipt boundaries."""
    receipt = row["native_receipt"]
    if row["profile"] == signed.PROFILE:
        reports = [receipt["native_validation"]["proof"]["native"]]
    else:
        reports = [receipt, receipt.get("verification")]
        outcome = receipt.get("outcome")
        if type(outcome) is dict:
            reports.append(outcome.get("kernel_evidence"))
    pins = set()
    for report in reports:
        if type(report) is dict and report.get("kernel_checked") is True:
            for field in ("proof_source_sha256", "proof_object_sha256", "checker_build", "registry"):
                identity = report.get(field)
                if _is_digest(identity):
                    pins.add(identity)
            if type(report.get("input_command")) is dict:
                compiler = report["input_command"].get("compiler_sha256")
                if _is_digest(compiler):
                    pins.add(compiler)
    return pins


def _graph_assumptions(row):
    result = row["native_result"]
    scope = result.get("resolved_context_binding", {}).get("scope", result)
    return {
        "node_id": row["node_id"],
        "proof_assumptions": scope.get("assumptions", []),
        "validation_assumptions": scope.get("validation_assumptions", []),
        "conditional_on": result.get("conditional_on", []),
        "inherited_report_assumptions": row.get("upstream_report_assumptions", []),
        "inherited_report_validation_assumptions": row.get("upstream_report_validation_assumptions", []),
    }


def _observe_completed_node(observer, node_id, result):
    # Immutable observation bytes keep the consumer outside the live replay state.
    raw = json.dumps(result, sort_keys=True, ensure_ascii=True, allow_nan=False, separators=(",", ":")).encode("ascii")
    observer(node_id, raw)


@dataclass(frozen=True)
class _ReviewedGraphPrefix:
    graph_sha256: str
    current_trust_sha256: str
    node_id: str
    result: dict[str, Any]
    receipt: dict[str, Any]


def _continuable_graph_node(nodes, order):
    """Allow only scoped chains whose first node has no extra replay state."""
    code = "NATIVE_GRAPH_CONTINUATION_SCOPE"
    require(len(order) in (2, 3), code)
    family = _FAMILIES.get(nodes[order[0]]["profile"])
    require(family is not None, code)
    profiles, relations = family.continuation(nodes, order, code)
    require(len(order) <= len(profiles) and len(relations) == len(profiles) - 1, code)
    for position, node_id in enumerate(order):
        node = nodes[node_id]
        dependencies = node["dependencies"]
        require(node["profile"] == profiles[position] and node["selected"] is (position == len(order) - 1), code)
        if position == 0:
            require(not dependencies, code)
        else:
            require(len(dependencies) == 1 and dependencies[0].get("relation") == relations[position - 1]
                    and dependencies[0]["node_id"] == order[position - 1], code)
    return order[0]


def verify_native_graph(packet: bytes, *, attachments: Any = None,
                        proof_backend: Any = None,
                        budget: Budget | None = None, requested_claim=None,
                        trust_snapshot=None, now=None, max_age=0, fem_intended_uses=None,
                        _completed_node_observer=None, _reviewed_graph_prefix=None) -> dict[str, Any]:
    """Check every required node, including any independently admitted graph prefix."""
    budget = budget or Budget()
    document, reviewed, order = _inventory(packet, budget)
    signed_nodes = {node_id for node_id, node in reviewed.items() if node["profile"] == signed.PROFILE}
    checkpoints = signed.recorder_pins(packet, signed_nodes, requested_claim, trust_snapshot, now, max_age, budget)
    graph_sha256 = raw_digest(packet)
    retained_node = None
    if _reviewed_graph_prefix is not None:
        retained_node = _continuable_graph_node(reviewed, order)
        require(type(_reviewed_graph_prefix) is _ReviewedGraphPrefix
                and _reviewed_graph_prefix.node_id == retained_node and not fem_intended_uses
                and _reviewed_graph_prefix.graph_sha256 == graph_sha256
                and type(trust_snapshot) is TrustSnapshot
                and _reviewed_graph_prefix.current_trust_sha256 == trust_snapshot.identity(),
                "NATIVE_GRAPH_CONTINUATION_SCOPE")
    fem_uses = resolved_context_graph.intended_use_selections(fem_intended_uses, graph_sha256, reviewed)
    require(not fem_uses or trust_snapshot is not None, "NATIVE_GRAPH_FEM_USE_CURRENT_TRUST")
    if any(resolved_context_graph.SOLVER_SELECTION_ROLE in _attachment_digests(node) for node in reviewed.values()):
        require(trust_snapshot is not None, "NATIVE_GRAPH_FEM_SOLVER_CURRENT_TRUST")
    if any(node["profile"] == scientific_replay.CONDITIONAL_TARGET_PROFILE for node in reviewed.values()):
        require(type(trust_snapshot) is TrustSnapshot and trust_snapshot.fresh(now, max_age),
                "SCIENTIFIC_REPLAY_CURRENT_TRUST")
        require(graph_sha256 not in trust_snapshot.withdrawn | trust_snapshot.advisories,
                "SCIENTIFIC_REPLAY_WITHDRAWN")
    original_pins = _graph_original_pins(graph_sha256, reviewed.values(), checkpoints)
    excluded = frozenset()
    if trust_snapshot is not None:
        require(isinstance(trust_snapshot, TrustSnapshot) and trust_snapshot.fresh(now, max_age),
                "NATIVE_GRAPH_TRUST_STALE")
        excluded = trust_snapshot.withdrawn | trust_snapshot.advisories
        require(not original_pins.intersection(excluded), "NATIVE_GRAPH_ORIGINAL_WITHDRAWN_OR_ADVISED")
    applications = native_registration.Session(_FAMILIES, native_families.authorize, graph_sha256, reviewed)
    private = any(node["profile"] in _FAMILIES for node in reviewed.values())
    if private:
        require(applications.selection not in excluded, "NATIVE_GRAPH_SELECTION_WITHDRAWN")
        backends = _backends(proof_backend, reviewed)
    if isinstance(attachments, StoredAttachments):
        attachments = _stored_evidence(attachments, reviewed, budget)
    evidence = _fields(attachments, _EVIDENCE_FIELDS, "NATIVE_GRAPH_EVIDENCE_REQUIRED")
    sources = _byte_inputs(evidence["sources"], reviewed, budget, "source")
    claims = _byte_inputs(evidence["claims"], reviewed, budget, "claim")
    node_attachments = _node_attachments(evidence["node_attachments"], reviewed)
    if not private:
        backends = _backends(proof_backend, reviewed)
    applications.prepare(sources, claims, node_attachments, budget)
    for node in reviewed.values():
        for dependency in node["dependencies"]:
            if dependency.get("relation") == JOINT_FORECAST_RELATION:
                coupled_posterior_graph.joint_forecast_requests(
                    node, reviewed[dependency["node_id"]], node_attachments, budget)

    results = {}
    fit_links = []
    shared_windows = []
    passage_links = []
    observation_links = []
    joint_forecast_links = []
    resolved_contexts = {}
    resolved_context_pins: set[str] = set()
    resolved_fem_links = []
    resolved_fem_publications = {}
    resolved_fem_scope_pins: set[str] = set()
    fem_use_contexts = {}
    for node_id in order:
        node = reviewed[node_id]
        budget.tick()
        installation = backends[node["backend"]["identity"]]
        if node["profile"] == RECORD_EXECUTION_PROFILE:
            results[node_id] = _record_execution(
                node, sources[node_id], claims[node_id], node_attachments[node_id], results, installation, budget)
            if _completed_node_observer is not None:
                _observe_completed_node(_completed_node_observer, node_id, results[node_id])
            continue
        if node_id == retained_node:
            result, receipt = _reviewed_graph_prefix.result, _reviewed_graph_prefix.receipt
        elif node["profile"] == resolved_context_graph.PROFILE:
            from .scientific_context import resolved_fem_context_pins

            context, result, receipt, original_records = resolved_context_graph.replay_context(
                node, sources[node_id], claims[node_id], node_attachments[node_id], installation, budget,
                restricted=excluded,
            )
            context_pins = resolved_fem_context_pins(receipt)
            require(not context_pins.intersection(excluded), "NATIVE_GRAPH_CONTEXT_WITHDRAWN_OR_ADVISED")
            resolved_context_pins.update(context_pins)
            resolved_contexts[node_id] = context, result, original_records
        elif node_id in signed_nodes:
            result, receipt = signed.replay(
                node, sources[node_id], claims[node_id], node_attachments[node_id], installation, budget,
                results=results, checkpoint=checkpoints[node_id], trust=trust_snapshot, now=now, max_age=max_age)
            if result["fit_node"] is not None:
                fit_links.append({"validation_node": node_id, "fitted_posterior_node": result["fit_node"],
                                  "registered_fit": result["registered_fit"]})
        elif node["profile"] in _FAMILIES:
            result, receipt = applications.replay(node, sources, claims, node_attachments,
                                                  installation, budget, results)
        elif node["profile"] == scientific_replay.CONDITIONAL_TARGET_PROFILE:
            result, receipt = scientific_replay.replay_conditional_target_node(
                node, sources[node_id], claims[node_id], node_attachments[node_id], installation, budget,
                trust_snapshot=trust_snapshot, now=now, max_age=max_age,
            )
        else:
            context_edges = [edge for edge in node["dependencies"]
                             if edge.get("relation") == resolved_context_graph.FEM_RELATION]
            replay_node = node
            replay_attachments = node_attachments[node_id]
            if context_edges:
                edge, = context_edges
                context_id = edge["node_id"]
                context, selected, original_records = resolved_contexts[context_id]
                replay_node, replay_attachments, scoped = resolved_context_graph.prepare_fem_dependency(
                    context, selected, node, sources[node_id], claims[node_id], replay_attachments, budget,
                )
                pins = resolved_context_graph.prepared_scope_pins(scoped)
                require(not pins.intersection(excluded), "NATIVE_GRAPH_FEM_SCOPE_WITHDRAWN_OR_ADVISED", node_id)
                resolved_fem_scope_pins.update(pins)
                resolved_fem_publications[node_id] = resolved_context_graph.fem_original_publication(
                    scoped, original_records, graph_sha256=graph_sha256,
                    context_node=reviewed[context_id], reference_node=node,
                    context_source=sources[context_id], context_request=claims[context_id],
                    proof_source=sources[node_id], proof_request=claims[node_id],
                    attachments=node_attachments[node_id], budget=budget,
                )
                publication_pin = resolved_fem_publications[node_id]["publication_sha256"]
                require(publication_pin not in excluded, "NATIVE_GRAPH_FEM_SCOPE_WITHDRAWN_OR_ADVISED", node_id)
                resolved_fem_scope_pins.add(publication_pin)
                solver = resolved_fem_publications[node_id].get("coefficient_solver")
                if solver is not None:
                    projection_pin = solver["projection"]["sha256"]
                    require(projection_pin not in excluded, "NATIVE_GRAPH_FEM_SCOPE_WITHDRAWN_OR_ADVISED", node_id)
                    resolved_fem_scope_pins.add(projection_pin)
            result, receipt = _replay_node(replay_node, sources[node_id], claims[node_id], replay_attachments,
                                           installation, budget)
            if context_edges:
                from .scientific_context import require_resolved_fem_scope

                require_resolved_fem_scope(receipt, scoped["scope"], "NATIVE_GRAPH_FEM_CONTEXT_BINDING")
                result["resolved_context_binding"] = scoped
                if node_id in fem_uses:
                    fem_use_contexts[node_id] = context
                resolved_fem_links.append({
                    "from_node_id": node_id, "to_node_id": edge["node_id"],
                    "dependency_id": edge["dependency_id"], "scope_identity": scoped["scope_identity"],
                })
        results[node_id] = _node_result(node, result, receipt)
        if node["profile"] in _FAMILIES:
            results[node_id]["dependency_composition_established"] = applications.checked(node, receipt)
        for dependency in node["dependencies"]:
            if dependency.get("relation") == OBSERVATION_RELATION:
                observation_links.append(coupled_fitted_graph.observation_dependency(
                    results[node_id], results[dependency["node_id"]], dependency["dependency_id"]))
            elif dependency.get("relation") == PASSAGE_RELATION:
                passage_links.append(coupled_fitted_graph.passage_dependency(
                    results[node_id], results[dependency["node_id"]], dependency["dependency_id"]))
            elif dependency.get("relation") == JOINT_FORECAST_RELATION:
                joint_forecast_links.append(coupled_posterior_graph.joint_forecast_dependency(
                    results[node_id], results[dependency["node_id"]], dependency["dependency_id"], budget))
            elif dependency.get("relation") == FITTED_WINDOW_RELATION:
                shared_windows.append(coupled_fitted_graph.shared_window(
                    results[node_id], results[dependency["node_id"]], dependency["dependency_id"]))
        if _completed_node_observer is not None:
            _observe_completed_node(_completed_node_observer, node_id, results[node_id])
    budget.tick()
    proof_pins = set().union(*(_graph_proof_pins(row) for row in results.values()))
    require(not proof_pins.intersection(excluded), "NATIVE_GRAPH_PROOF_WITHDRAWN_OR_ADVISED")
    assumptions = [_graph_assumptions(row) for row in results.values()]
    assumption_pins = {
        identity for row in assumptions
        for name in ("proof_assumptions", "validation_assumptions", "inherited_report_assumptions",
                     "inherited_report_validation_assumptions")
        if type(row[name]) is list
        for identity in row[name]
        if _is_digest(identity)
    }
    require(not assumption_pins.intersection(excluded), "NATIVE_GRAPH_ASSUMPTION_WITHDRAWN_OR_ADVISED")
    fem_use_decisions = {}
    for node_id, context in fem_use_contexts.items():
        row = results[node_id]
        assessment = resolved_context_graph.assess_intended_use(
            row["native_result"]["resolved_context_binding"], row["native_receipt"], context, fem_uses[node_id],
            originals=original_pins | proof_pins | assumption_pins | resolved_fem_scope_pins,
            trust=trust_snapshot, budget=budget,
        )
        row["intended_use_decision"] = assessment
        fem_use_decisions[node_id] = assessment
    dependencies = [{
        "from_node_id": node["node_id"], **dependency,
    } for node in document["nodes"] for dependency in node["dependencies"]]
    fit_profiles = {reviewed[link["fitted_posterior_node"]]["profile"] for link in fit_links}
    if COUPLED_POSTERIOR_PROFILE in fit_profiles:
        for link in fit_links:
            link["fitted_profile"] = reviewed[link["fitted_posterior_node"]]["profile"]
        dependency_scope = ("BYTE_IDENTITY_AND_PREREGISTERED_COUPLED_AND_STRATIGRAPHIC_FIT_LINKS"
                            if STRATIGRAPHIC_PROFILE in fit_profiles else "BYTE_IDENTITY_AND_PREREGISTERED_COUPLED_FIT_LINKS")
    else:
        dependency_scope = ("BYTE_IDENTITY_AND_PREREGISTERED_STRATIGRAPHIC_FIT_LINKS" if fit_links
                            else "BYTE_IDENTITY_AND_REPLAY_ORDER_ONLY")
    application_links = applications.finish()
    if shared_windows or passage_links or observation_links or joint_forecast_links or resolved_fem_links or application_links:
        dependency_scope = "NAMED_ORIGINAL_CONTEXT_LINKS_AND_PER_NODE_REPLAY"
    typed_links = [{"record_node": row["node_id"], **link} for row in results.values()
                   for link in row.get("typed_dependency_inputs", ())]
    mixed_links = typed_links and dependency_scope != "BYTE_IDENTITY_AND_REPLAY_ORDER_ONLY"
    if typed_links and not mixed_links:
        dependency_scope = "BYTE_IDENTITY_REPLAY_ORDER_AND_TYPED_VALUE_BINDING"
    selected_conditional_targets = [
        {"node_id": row["node_id"], **row["native_result"]} for row in results.values()
        if row["selected"] and row["profile"] == scientific_replay.CONDITIONAL_TARGET_PROFILE
    ]
    # Reverse replay order visits every selected dependent before its inputs.
    selected_dependents: dict[str, set[str]] = {node_id: set() for node_id in order}
    for node_id in reversed(order):
        node = reviewed[node_id]
        dependents = selected_dependents[node_id]
        if node["selected"]:
            dependents.add(node_id)
        for dependency in node["dependencies"]:
            selected_dependents[dependency["node_id"]].update(dependents)
    conditional_target_dependencies = [
        {"node_id": node_id, **row["native_result"],
         "dependent_selected_node_ids": sorted(selected_dependents[node_id])}
        for node_id, row in results.items()
        if (not row["selected"] and row["profile"] == scientific_replay.CONDITIONAL_TARGET_PROFILE
            and selected_dependents[node_id])
    ]
    return {
        "status": "CONDITIONAL",
        "resolution": "NATIVE_REPLAY_CHECKED" if retained_node is None else "NATIVE_REPLAY_CONTINUED",
        "graph_id": document["graph_id"],
        "graph_sha256": graph_sha256,
        **({"application_selection_sha256": applications.selection} if private else {}),
        "native_profile": PROFILE,
        "kernel_checked": True,
        "kernel_checked_scope": "INDEPENDENT_PER_NODE_ORIGINAL_BYTE_NATIVE_REPLAY",
        "source_to_parameter_binding": (
            "PROFILE_SCOPED_ORIGINAL_INPUT_REPLAY"
            if signed_nodes or resolved_contexts or any(node["profile"] in _SOURCE_ATTACHMENT_LIMITS for node in reviewed.values())
            else "KERNEL_ORIGINAL_BYTE_DECODING_PER_NODE"
        ),
        "graph_inventory_and_raw_sha256_in_host_tcb": True,
        "required_nodes_replayed": len(results) - (retained_node is not None),
        "unselected_required_nodes_replayed": sum(not node["selected"] and node_id != retained_node
                                                   for node_id, node in reviewed.items()),
        "all_required_nodes_replayed": retained_node is None,
        **({"retained_node_ids": [retained_node], "replayed_node_ids": order[1:],
            "all_required_nodes_checked": True} if retained_node is not None else {}),
        "selected_node_ids": [node["node_id"] for node in document["nodes"] if node["selected"]],
        "replay_order": order,
        "node_results": list(results.values()),
        "source_claim_dependency_digests": dependencies,
        "dependency_scope": dependency_scope,
        "trust_scope": {
            "snapshot": None if trust_snapshot is None else trust_snapshot.identity(),
            "status": "NOT_PROVIDED" if trust_snapshot is None else "CURRENT",
            "declared_original_pins": sorted(original_pins),
            "reported_proof_pins": sorted(proof_pins),
            "reported_assumption_pins": sorted(assumption_pins),
            **({"resolved_context_original_and_proof_pins": sorted(resolved_context_pins)}
               if resolved_context_pins else {}),
            **({"resolved_fem_scope_pins": sorted(resolved_fem_scope_pins)}
               if resolved_fem_scope_pins else {}),
        },
        "node_assumptions": assumptions,
        **({"selected_conditional_targets": selected_conditional_targets} if selected_conditional_targets else {}),
        **({"conditional_target_dependencies": conditional_target_dependencies} if conditional_target_dependencies else {}),
        **({"typed_record_dependencies": typed_links} if mixed_links else {}),
        **({"resolved_fem_context_dependencies": resolved_fem_links,
            "resolved_fem_original_publications": resolved_fem_publications} if resolved_fem_links else {}),
        **({"resolved_fem_intended_use": fem_use_decisions} if fem_use_decisions else {}),
        **({"signed_fit_dependencies": fit_links} if fit_links else {}),
        **({"shared_fitted_windows": shared_windows} if shared_windows else {}),
        **({"guarded_passage_dependencies": passage_links} if passage_links else {}),
        **({"guarded_observation_dependencies": observation_links} if observation_links else {}),
        **({"joint_chronology_forecast_dependencies": joint_forecast_links} if joint_forecast_links else {}),
        **application_links,
        "host_fallback_used": False,
        "host_only_verification": "NOT_DEFINED",
        "cross_profile_mathematical_composition_established": False,
        "cross_profile_empirical_composition_established": False,
        "actual_study_sampling_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
        "not_established": [
            "cross-profile mathematical composition",
            "cross-profile empirical composition",
            "actual study sampling and empirical validation",
            "physical or production qualification",
        ],
    }
