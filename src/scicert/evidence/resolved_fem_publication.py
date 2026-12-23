"""Publish the selected resolved FEM original correspondence inputs."""

import argparse
from io import BytesIO
from pathlib import Path
import sys

from ..core import native_resolved_context_graph as context_graph
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import VerificationError, require
from ..core.general_verifier import RESULT_FORMAT
from ..core.identity import build_identity, registry_identity
from ..core.lean_audit import ALLOWED
from ..core.native_evidence_graph import MAX_GRAPH_BYTES, PROFILE, PROOF_PROGRAM_PROFILE, _inventory
from ..core.proof_program_kernel import original_root_proof, require_original_evidence
from ..core.scientific_context import require_resolved_fem_scope, resolved_fem_context_pins, resolved_fem_scope_pins
from ..core.store import ContentStore
from ..language.v1.ast import LanguageError
from ..policy.trust_snapshot import TrustSnapshot, read_trust_snapshot
from .retained_json import _host_json
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, fields, original_reader
from .host_originals import HostOriginals
from .native_graph_originals import publish_originals_directory
from .workload_measurement import _digest


FORMAT = "scicert-resolved-fem-original-package/1"
PROOF_OUTPUT_FORMAT = "scicert-resolved-fem-original-package/2"
MARKER = "resolved-fem-originals.json"
_CODE = "RESOLVED_FEM_ORIGINAL_PUBLICATION"


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def _accepted_scope(packet, result, *, reference_node, expected_publication, budget):
    _, nodes, _ = _inventory(packet, budget)
    node = nodes.get(reference_node)
    code = _CODE + "_GRAPH"
    require(node is not None and node["profile"] == PROOF_PROGRAM_PROFILE, code)
    edges = [row for row in node["dependencies"] if row.get("relation") == context_graph.FEM_RELATION]
    require(len(edges) == 1, code)
    context = nodes[edges[0]["node_id"]]
    require(context["profile"] == context_graph.PROFILE and not context["attachments"] and not context["dependencies"], code)

    outcome = result.get("outcome")
    graph_pin = raw_digest(packet)
    require(result.get("format") == RESULT_FORMAT and result.get("profile") == PROFILE
            and result.get("authority") == "DEVELOPMENT_CONTRACT_ONLY"
            and result.get("source_digest") == graph_pin and result.get("kernel_checked") is True
            and result.get("diagnostics") == [] and type(outcome) is dict
            and outcome.get("graph_sha256") == graph_pin and outcome.get("native_profile") == PROFILE
            and outcome.get("resolution") == "NATIVE_REPLAY_CHECKED"
            and outcome.get("all_required_nodes_replayed") is True, code)
    rows = outcome["node_results"]
    require(type(rows) is list and len(rows) == len(nodes) and all(type(row) is dict for row in rows), code)
    receipts = {row["node_id"]: row for row in rows}
    require(receipts.keys() == nodes.keys(), code)
    for item in (context, node):
        row = receipts[item["node_id"]]
        require(all(row.get(key) == item[key] for key in ("profile", "backend", "source_sha256", "claim_sha256", "selected"))
                and row.get("attachment_sha256") == {entry["kind"]: entry["digest"] for entry in item["attachments"]}
                and row.get("kernel_checked") is True and row.get("host_fallback_used") is False, code)

    publication = outcome["resolved_fem_original_publications"][reference_node]
    native = receipts[reference_node]
    native_result = native["native_result"]
    scoped = native_result["resolved_context_binding"]
    scope = scoped["scope"]
    require(digest(scope, budget.limits) == scoped["scope_identity"]
            and publication.get("publication_sha256") == expected_publication
            and any(link["from_node_id"] == reference_node and link["to_node_id"] == context["node_id"]
                    and link["dependency_id"] == edges[0]["dependency_id"]
                    and link["scope_identity"] == scoped["scope_identity"]
                    for link in outcome["resolved_fem_context_dependencies"]), code)

    environment = node["backend"]["environment_sha256"]
    proof = native["native_receipt"]
    require_original_evidence(proof, code=_CODE + "_PROOF")
    require_resolved_fem_scope(proof, scope, _CODE + "_PROOF")
    prepared_root = original_root_proof(proof)
    require(native_result["original_root_proof"] == prepared_root
            and prepared_root["root"]["digest"] == scope["root"], _CODE + "_PROOF")
    checker = proof["checker_build"], proof["registry"]
    require(checker == (build_identity(), registry_identity()) and proof.get("kernel_checked") is True
            and proof.get("source_sha256") == node["source_sha256"] and proof.get("request_sha256") == node["claim_sha256"]
            and proof["proof_environment"]["manifest_sha256"] == environment, _CODE + "_CHECKER")
    context_receipt = receipts[context["node_id"]]["native_receipt"]
    require(context_receipt["identity"] == scope["ingress"]
            and context_receipt["context"] == scope["context"], _CODE + "_CONTEXT")
    context_compilers = set()
    for declaration in context_receipt["declarations"].values():
        checked = declaration["kernel_evidence"]
        require((checked["checker_build"], checked["registry"]) == checker
                and checked["proof_environment"]["manifest_sha256"] == context["backend"]["environment_sha256"],
                _CODE + "_CHECKER")
        context_compilers.add(checked["input_command"]["compiler_sha256"])
    pins = resolved_fem_scope_pins(scoped) | resolved_fem_context_pins(context_receipt) | {
        expected_publication, *checker, environment, context["backend"]["environment_sha256"],
        *context_compilers, *scoped["scope"]["assumptions"], *scoped["scope"]["validation_assumptions"],
        proof["proof_source_sha256"], proof["proof_object_sha256"], proof["input_command"]["compiler_sha256"],
    }
    require(all(map(_digest, pins)), _CODE + "_RECEIPT_IDENTITIES")
    return node, context, scoped, publication, pins, proof, context_receipt


def _proof_output_selection(proof, inputs, *, binding, blocked, budget):
    code = _CODE + "_PROOF_OUTPUT"
    for flag in ("accepted", "kernel_checked", "per_input_kernel_proof"):
        require(proof.get(flag) is True, code)
    command, audits = proof["input_command"], proof["input_audits"]
    require(type(command["returncode"]) is int and command["returncode"] == 0
            and type(audits) is dict and audits, code)
    require(all(row.get("printed") is True and row.get("passed") is True
                and type(row.get("axioms")) is list
                and all(type(axiom) is str and axiom in ALLOWED for axiom in row["axioms"])
                for row in audits.values()), code)
    selected = {
        **inputs, **binding,
        "compiler_sha256": command["compiler_sha256"],
        "environment_sha256": proof["proof_environment"]["manifest_sha256"],
        "input_audits_sha256": raw_digest(canonical(audits, budget.limits)),
        "proof_source": proof["proof_source_sha256"],
        "proof_object": proof["proof_object_sha256"],
    }
    require(all(map(_digest, selected.values())) and selected["proof_source"] != selected["proof_object"], code)
    require(blocked.isdisjoint(selected.values()), _CODE + "_RESTRICTED")
    return selected


def _proof_output_closure(publication, reference_proof, context_receipt, *, read, retain, blocked, budget):
    code = _CODE + "_PROOF_OUTPUT"
    bindings = publication["originals"]
    reference = _proof_output_selection(
        reference_proof, {"source_sha256": bindings["proof_program"]["sha256"],
                          "request_sha256": bindings["proof_request"]["sha256"]},
        binding={"root_sha256": reference_proof["root"]["digest"]}, blocked=blocked, budget=budget,
    )
    declarations = {}
    for name, original in bindings["declarations"].items():
        budget.tick()
        require(name in context_receipt["declarations"], code, name)
        row = context_receipt["declarations"][name]
        correspondence, evidence = row["correspondence"], row["kernel_evidence"]
        expected = {role: original[role]["sha256"] for role in ("source", "request")}
        require(all(correspondence[role] == pin for role, pin in expected.items()), code, name)
        expected["conclusion"] = correspondence["conclusion"]
        checked = correspondence["kernel_receipt"]
        require(evidence.get("declaration_binding") == expected
                and all(checked[role] == pin for role, pin in expected.items())
                and checked["accepted"] is True
                and checked["environment"] == evidence["proof_environment"]["manifest_sha256"], code, name)
        declarations[name] = _proof_output_selection(
            evidence, {"source_sha256": expected["source"], "request_sha256": expected["request"]},
            binding={"conclusion_sha256": expected["conclusion"]}, blocked=blocked, budget=budget,
        )

    def reopen(selection):
        budget.tick()
        return {**selection, **{role: retain(read(selection[role], budget.limits.bytes))
                               for role in ("proof_source", "proof_object")}}

    return {
        "scope_identity": publication["scope_identity"],
        "reference_node": publication["reference_node"], "context_node": publication["context_node"],
        "reference": reopen(reference),
        "declarations": {name: reopen(selection) for name, selection in declarations.items()},
    }


def prepare_resolved_fem_publication(
    packet, receipt_raw, *, expected_graph, expected_receipt, expected_publication, reference_node, original,
    trust, evaluation_time, max_age, proof_output=None, limits=None, budget=None,
):
    """Reconcile a reviewed installed receipt with retained inputs and optional proof outputs."""
    budget = budget or Budget(limits or Limits())
    require(type(trust) is TrustSnapshot and trust.fresh(evaluation_time, max_age)
            and callable(original) and (proof_output is None or callable(proof_output))
            and type(reference_node) is str and reference_node, _CODE + "_SELECTION")
    require(all(map(_digest, (expected_graph, expected_receipt, expected_publication)))
            and type(packet) is bytes and 0 < len(packet) <= min(budget.limits.bytes, MAX_GRAPH_BYTES)
            and raw_digest(packet) == expected_graph and type(receipt_raw) is bytes
            and 0 < len(receipt_raw) <= budget.limits.bytes and raw_digest(receipt_raw) == expected_receipt,
            _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    require({expected_graph, expected_receipt, expected_publication, trust.identity()}.isdisjoint(blocked),
            _CODE + "_RESTRICTED")
    result = _host_json(receipt_raw)
    node, context, scoped, publication, pins, reference_proof, context_receipt = _accepted_scope(
        packet, result, reference_node=reference_node, expected_publication=expected_publication, budget=budget,
    )
    require(pins.isdisjoint(blocked), _CODE + "_RESTRICTED")
    # Check each selected node's original roster before opening any optional report.
    graph_pins = {item[key] for item in (node, context) for key in ("source_sha256", "claim_sha256")}
    graph_pins.update(entry["digest"] for entry in node["attachments"])
    require(graph_pins.isdisjoint(blocked), _CODE + "_RESTRICTED")

    read = original_reader(original, blocked, prefix=_CODE)
    retained = {expected_graph: packet, expected_receipt: receipt_raw}

    def retain(raw):
        pin = raw_digest(raw)
        require(pin not in blocked, _CODE + "_RESTRICTED")
        retained[pin] = raw
        return _index(raw)

    context_source = read(context["source_sha256"])
    archive = fields(decode(context_source, budget.limits), ("format", "records"), _CODE + "_CONTEXT")
    require(archive["format"] == context_graph.SOURCE_FORMAT and type(archive["records"]) is list, _CODE + "_CONTEXT")
    selected = {(row["source"], row["request"]) for row in scoped["bridge_inputs"]["selected_declarations"].values()}
    declarations = {}
    for row in archive["records"]:
        budget.tick()
        fields(row, ("source_hex", "request_hex"), _CODE + "_CONTEXT")
        inputs = {role: context_graph._original_bytes(row[role + "_hex"]) for role in ("source", "request")}
        key = tuple(raw_digest(inputs[role]) for role in ("source", "request"))
        require(blocked.isdisjoint(key), _CODE + "_RESTRICTED")
        if key in selected:
            require(key not in declarations, _CODE + "_CONTEXT")
            declarations[key] = {role: retain(raw) for role, raw in inputs.items()}
    require(declarations.keys() == selected, _CODE + "_CONTEXT")

    context_request = read(context["claim_sha256"])
    source, request = read(node["source_sha256"]), read(node["claim_sha256"])
    attachments = {entry["digest"]: read(entry["digest"]) for entry in node["attachments"]}
    require(context_graph.fem_original_publication(
        scoped, declarations, graph_sha256=expected_graph, context_node=context, reference_node=node,
        context_source=context_source, context_request=context_request, proof_source=source, proof_request=request,
        attachments=attachments, budget=budget,
    ) == publication, _CODE + "_PUBLICATION")
    for raw in (context_source, context_request, source, request, *attachments.values()):
        retain(raw)
    if "coefficient_solver" in publication:
        solver_raw = canonical(scoped["coefficient_solver"], budget.limits)
        require(retain(solver_raw) == publication["coefficient_solver"]["projection"],
                _CODE + "_SOLVER_PROJECTION")

    publication_raw = canonical(publication, budget.limits)
    manifest = {
        "format": FORMAT, "status": "PREPARED_PENDING_FORMAL_INTAKE",
        "graph": _index(packet), "graph_receipt": _index(receipt_raw), "publication": retain(publication_raw),
        "selected_publication_sha256": expected_publication, "reference_node": reference_node,
        "checker_build": reference_proof["checker_build"], "registry": reference_proof["registry"],
        "current_trust_snapshot": trust.identity(),
        "native_replay_performed_by_publisher": False, "scientific_qualification_established": False,
    }
    if proof_output is not None:
        read_proof = original_reader(proof_output, blocked, prefix=_CODE + "_PROOF_OUTPUT")
        manifest["proof_output_closure"] = _proof_output_closure(
            publication, reference_proof, context_receipt, read=read_proof, retain=retain,
            blocked=blocked, budget=budget,
        )
        manifest["format"] = PROOF_OUTPUT_FORMAT
    return manifest, retained


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("graph", "graph-receipt", "trust"):
        parser.add_argument("--" + role, required=True, type=Path)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--reference-node", required=True)
    parser.add_argument("--original-store", required=True, type=Path)
    parser.add_argument("--proof-store", type=Path, help="Retain the selected installed compiler proof outputs")
    parser.add_argument("--evaluation-time", required=True, type=int)
    parser.add_argument("--max-age", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)

    def selected(path, pin, limit):
        reader = HostOriginals(path.parent, diagnostic_prefix=_CODE, total_limit=limit)
        return reader.read({"path": path.name, "sha256": pin}, limit=limit)

    try:
        trust = read_trust_snapshot(BytesIO(selected(args.trust, args.trust_sha256, LIMITS.bytes)), error_code=_CODE)
        require(args.trust_sha256 not in trust.advisories | trust.withdrawn, _CODE + "_RESTRICTED")
        require(args.original_store.is_dir() and not args.original_store.is_symlink(), _CODE + "_STORE")
        store = ContentStore(args.original_store)
        read_proof = None
        if args.proof_store is not None:
            require(args.proof_store.is_dir() and not args.proof_store.is_symlink(), _CODE + "_PROOF_STORE")
            proof_store = ContentStore(args.proof_store)

            def read_proof(pin):
                return proof_store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES)

        manifest, originals = prepare_resolved_fem_publication(
            selected(args.graph, args.graph_sha256, MAX_GRAPH_BYTES),
            selected(args.graph_receipt, args.graph_receipt_sha256, MAX_ORIGINAL_BYTES),
            expected_graph=args.graph_sha256, expected_receipt=args.graph_receipt_sha256,
            expected_publication=args.publication_sha256, reference_node=args.reference_node,
            original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
            trust=trust, evaluation_time=args.evaluation_time, max_age=args.max_age, proof_output=read_proof,
        )
        marker = canonical(manifest)
        publish_originals_directory(args.output, MARKER, marker, originals)
    except (OSError, VerificationError, LanguageError, ValueError, KeyError, TypeError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    print(raw_digest(marker))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
