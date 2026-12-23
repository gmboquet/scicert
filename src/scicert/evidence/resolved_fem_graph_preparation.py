"""Prepare the original graph and input store for an independently selected FEM review."""
import argparse
from io import BytesIO
from pathlib import Path
import sys

from ..core import native_evidence_graph as graph, native_resolved_context_graph as context
from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..policy.trust_snapshot import read_trust_snapshot
from .geolean_handoff_common import LIMITS, fields
from .host_originals import HostOriginals
from .native_graph_originals import publish_native_graph_originals
from .workload_measurement import _digest


FORMAT = "scicert-resolved-fem-graph-selection/1"
SOLVER_FORMAT = "scicert-resolved-fem-graph-selection/2"
_CODE = "RESOLVED_FEM_GRAPH_PREPARATION"


def _pin(ref):
    fields(ref, ("path", "sha256"), _CODE + "_REFERENCE")
    require(_digest(ref["sha256"]), _CODE + "_REFERENCE")
    return ref["sha256"]


def _node(node_id, profile, backend, source, claim, attachments, dependencies, *, selected):
    return {
        "node_id": node_id, "profile": profile, "backend": backend, "required": True, "selected": selected,
        "source_sha256": raw_digest(source), "claim_sha256": raw_digest(claim),
        "attachments": [{"kind": role, "digest": pin} for role, pin in attachments.items()],
        "dependencies": dependencies,
    }


def _edge(edge_id, relation, predecessor, budget):
    return {
        "dependency_id": edge_id, "relation": relation, "node_id": predecessor["node_id"],
        "source_sha256": predecessor["source_sha256"], "claim_sha256": predecessor["claim_sha256"],
        "attachments_sha256": graph._attachments_identity(predecessor, budget),
    }


def prepare_resolved_fem_graph(selection_raw, *, expected_selection, input_archive, trust, evaluation_time, max_age):
    """Bind exact input roles and prepare a normal native graph without running it."""
    budget = Budget()
    require(raw_digest(selection_raw) == expected_selection and trust.fresh(evaluation_time, max_age),
            _CODE + "_SELECTION")
    selection = decode(selection_raw, budget.limits)
    require(type(selection) is dict and selection.get("format") in (FORMAT, SOLVER_FORMAT),
            _CODE + "_SELECTION")
    selected_solver = selection["format"] == SOLVER_FORMAT
    fields(selection, (
        "format", "graph_id", "environment_sha256", "declarations", "context_request", "proof_program",
        "proof_request", "proof_attachments", "realized_report", "readout", *(("solver",) if selected_solver else ()),
    ), _CODE + "_SELECTION")
    require(type(selection["graph_id"]) is str and selection["graph_id"]
            and _digest(selection["environment_sha256"]), _CODE + "_SELECTION")
    declarations = selection["declarations"]
    require(type(declarations) is list and declarations, _CODE + "_DECLARATIONS")
    declaration_pins = []
    for row in declarations:
        fields(row, ("source", "request"), _CODE + "_DECLARATIONS")
        declaration_pins.append((_pin(row["source"]), _pin(row["request"])))
    require(len(set(declaration_pins)) == len(declaration_pins), _CODE + "_DECLARATIONS")

    attachments = selection["proof_attachments"]
    report, readout = selection["realized_report"], selection["readout"]
    require(type(attachments) is dict and len(attachments) + (report is not None) <= graph.MAX_ATTACHMENTS_PER_NODE
            and all(_pin(ref) == pin for pin, ref in attachments.items()), _CODE + "_ATTACHMENTS")
    if report is not None:
        require(_pin(report) not in attachments, _CODE + "_REPORT_ROLE")
    solver_material = {}
    if selected_solver:
        solver = fields(selection["solver"], ("selection", "originals"), _CODE + "_SOLVER")
        solver_pin = _pin(solver["selection"])
        solver_material = solver["originals"]
        require(type(solver_material) is dict and 0 < len(solver_material)
                and 1 + len(solver_material) + len(attachments) + (report is not None) + (readout is not None)
                <= graph.MAX_TOTAL_ATTACHMENTS
                and all(_pin(ref) == pin for pin, ref in solver_material.items()), _CODE + "_SOLVER")
        require(solver_pin not in solver_material and {solver_pin, *solver_material}.isdisjoint(attachments)
                and (report is None or report["sha256"] not in {solver_pin, *solver_material}), _CODE + "_SOLVER")
        solver_material = {solver_pin: solver["selection"], **solver_material}
    if readout is not None:
        require(report is not None, _CODE + "_REPORT_REQUIRED")
        fields(readout, ("source", "claim", "input_request"), _CODE + "_READOUT")

    blocked = trust.advisories | trust.withdrawn
    pins = {
        expected_selection, trust.identity(), selection["environment_sha256"], *attachments, *solver_material,
        *(_pin(selection[role]) for role in ("context_request", "proof_program", "proof_request")),
        *(pin for pair in declaration_pins for pin in pair),
    }
    if report is not None:
        pins.add(report["sha256"])
    if readout is not None:
        pins.update(_pin(ref) for ref in readout.values())
    require(pins.isdisjoint(blocked), _CODE + "_RESTRICTED")

    reader = HostOriginals(input_archive, diagnostic_prefix=_CODE, unavailable=blocked,
                           total_limit=graph.MAX_GRAPH_BYTES + 5 * graph.MAX_NODE_BYTES
                           + graph.MAX_TOTAL_ATTACHMENT_BYTES)
    context_request = reader.read(selection["context_request"], limit=graph.MAX_NODE_BYTES)
    claim = context.read_context_claim(context_request, budget.limits, code=_CODE + "_CONTEXT")
    context_pins = {claim["ingress"], claim["target"]}
    context_pins.update(claim[key] for key in ("context", "checker_build") if key in claim)
    require(context_pins.isdisjoint(blocked), _CODE + "_RESTRICTED")
    context_source = canonical({
        "format": context.SOURCE_FORMAT,
        "records": [
            {role + "_hex": reader.read(row[role], limit=budget.limits.string_chars // 2).hex()
             for role in ("source", "request")}
            for row in declarations
        ],
    }, budget.limits)
    require(len(context_source) <= graph.MAX_GRAPH_BYTES
            and raw_digest(context_source) not in blocked, _CODE + "_CONTEXT")

    sources = {"context": context_source, "reference": reader.read(selection["proof_program"], limit=graph.MAX_NODE_BYTES)}
    claims = {"context": context_request, "reference": reader.read(selection["proof_request"], limit=graph.MAX_NODE_BYTES)}
    originals = {"context": {}, "reference": reader.material(attachments, limit=graph.MAX_ATTACHMENT_BYTES)}
    roles = {"proof:" + pin: pin for pin in sorted(attachments)}
    if selected_solver:
        originals["reference"].update(reader.material(solver_material, limit=graph.MAX_ATTACHMENT_BYTES))
        roles[context.SOLVER_SELECTION_ROLE] = solver_pin
        roles.update({context.SOLVER_ORIGINAL_PREFIX + pin: pin for pin in sorted(solver_material) if pin != solver_pin})
    if report is not None:
        roles[context.REPORT_ROLE] = report["sha256"]
    backend = {"identity": graph.BACKEND, "environment_sha256": selection["environment_sha256"]}
    context_node = _node("context", context.PROFILE, backend, context_source, context_request, {}, [], selected=False)
    reference = _node("reference", graph.PROOF_PROGRAM_PROFILE, backend, sources["reference"], claims["reference"],
                      roles, [_edge("resolved-reference", context.FEM_RELATION, context_node, budget)],
                      selected=readout is None)
    nodes = [reference, context_node]

    if readout is not None:
        source = reader.read(readout["source"], limit=graph.MAX_NODE_BYTES)
        claim_raw = reader.read(readout["claim"], limit=graph.MAX_NODE_BYTES)
        request_pin = readout["input_request"]["sha256"]
        claim = fields(decode(claim_raw, budget.limits),
                       ("format", "input_request_sha256", "value", "dependency_inputs"), _CODE + "_READOUT")
        bindings = claim["dependency_inputs"]
        require(claim["format"] == graph.RECORD_EXECUTION_CLAIM and claim["input_request_sha256"] == request_pin
                and type(bindings) is dict and bindings and bindings.keys() <= {"lower", "upper"}
                and all(edge == "report-endpoint" for edge in bindings.values()), _CODE + "_READOUT")
        sources["readout"], claims["readout"] = source, claim_raw
        originals["readout"] = {request_pin: reader.read(readout["input_request"], limit=graph.MAX_NODE_BYTES)}
        nodes.append(_node("readout", graph.RECORD_EXECUTION_PROFILE, backend, source, claim_raw,
                           {"input_request": request_pin},
                           [_edge("report-endpoint", graph.FEM_REPORT_VALUE_RELATION, reference, budget)], selected=True))

    packet = canonical({"format": graph.FORMAT, "graph_id": selection["graph_id"], "nodes": nodes}, budget.limits)
    require(raw_digest(packet) not in blocked, _CODE + "_RESTRICTED")
    if report is not None:
        originals["reference"][report["sha256"]] = reader.read(report, limit=graph.MAX_ATTACHMENT_BYTES)
    return packet, {"sources": sources, "claims": claims, "node_attachments": originals}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("selection", "trust"):
        parser.add_argument("--" + role, required=True, type=Path)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--input-archive", required=True, type=Path)
    parser.add_argument("--evaluation-time", required=True, type=int)
    parser.add_argument("--max-age", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)

    def selected(path, pin, *, limit, unavailable=()):
        reader = HostOriginals(path.parent, diagnostic_prefix=_CODE, total_limit=limit, unavailable=unavailable)
        return reader.read({"path": path.name, "sha256": pin}, limit=limit)

    try:
        trust = read_trust_snapshot(BytesIO(selected(args.trust, args.trust_sha256, limit=LIMITS.bytes)),
                                    error_code=_CODE + "_TRUST")
        blocked = trust.advisories | trust.withdrawn
        require(args.trust_sha256 not in blocked and trust.fresh(args.evaluation_time, args.max_age), _CODE + "_TRUST")
        packet, evidence = prepare_resolved_fem_graph(
            selected(args.selection, args.selection_sha256, limit=graph.MAX_GRAPH_BYTES, unavailable=blocked),
            expected_selection=args.selection_sha256, input_archive=args.input_archive, trust=trust,
            evaluation_time=args.evaluation_time, max_age=args.max_age,
        )
        publish_native_graph_originals(args.output, packet, evidence)
    except (OSError, VerificationError, LanguageError, ValueError, TypeError) as error:
        print(str(error), file=sys.stderr)
        return 2
    print(raw_digest(packet))
    return 0
