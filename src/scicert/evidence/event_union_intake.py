"""Bind the declared and active event-union proof premises to the original packet."""

from ..api import verify
from ..core.budget import Budget
from ..core.codec import decode, digest, raw_digest
from ..core.errors import require
from ..core.graph import ObjectGraph
from ..core.risk import union
from ..core.schema import validate_bundle
from ..core.statements import object_arg, quantity_arg, statement
from ..numerics.rational import format_q, probability
from .geolean_handoff_common import fields
from ..core.codec import decode_proof_report


REQUEST = "scicert-event-union-selection/1"
FORMAL_REPORT = "geolean-w13-event-risk-handoff/1"
FORMAL_TASK = "GL-W13-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-W13"


def _source_claim(bundle, root, budget):
    require(root in bundle["roots"] and root["kind"] == "certificate", "EVENT_UNION_ROOT")
    graph = ObjectGraph(bundle, budget)
    graph.order(root)
    certificate = graph.resolve(root)
    require(certificate["rule"] == "event-union/v1", "EVENT_UNION_ROOT")
    atoms, original_atoms, declared = [], [], {}
    for atom_ref in certificate["witness"]["atoms"]:
        atom = graph.resolve(atom_ref)
        event_ref, proof_ref = atom["event"], atom["bound_certificate"]
        event, proof = graph.resolve(event_ref), graph.resolve(proof_ref)
        delta = probability(atom["failure_upper"])
        expected = statement("event_failure_upper/v1", object_arg(event_ref), quantity_arg(delta))
        require(graph.resolve(proof["conclusion"]) == expected, "EVENT_UNION_ATOM")
        scope = {key: event[key] for key in ("experiment", "conditioning", "parameter_scope")}
        original_atoms.append({"ref": atom_ref, **atom})
        declared[proof_ref["digest"]] = proof_ref
        atoms.append({"event": event_ref["digest"], "event_ref": event_ref, "delta": delta,
                      "certificate": proof_ref["digest"], "conditioning": scope["conditioning"],
                      "experiment": scope["experiment"]["digest"],
                      "parameter_scope": scope["parameter_scope"]["digest"]})
    upper, selected = union(atoms, budget=budget)
    roster = [atom["event_ref"] for atom in selected]
    active = sorted({atom["certificate"] for atom in selected})
    active_refs = [declared[key] for key in active]
    declared_refs = [declared[key] for key in sorted(declared)]
    require(certificate["premises"] == declared_refs, "EVENT_UNION_DECLARED")
    expected = statement("joint_event_failure_upper/v1", *(object_arg(ref) for ref in roster), quantity_arg(upper))
    require(graph.resolve(certificate["conclusion"]) == expected, "EVENT_UNION_STATEMENT")
    first_event = graph.resolve(roster[0])
    active_objects = set()
    for ref in active_refs:
        active_objects.update(graph.order(ref))
    return {
        "root": root, "environment": certificate["environment"], "statement_ref": certificate["conclusion"],
        "event_roster": roster, "scope": {key: first_event[key] for key in ("experiment", "conditioning", "parameter_scope")},
        "statement": expected, "original_risk_atoms": original_atoms, "active_premises": active_refs,
        "declared_premises": declared_refs, "failure_upper": format_q(upper),
    }, {key for key in active_objects if graph.objects[key]["kind"] == "assumption"}


def _case_assumptions(formal, request, expected, reachable_assumptions):
    code = "EVENT_UNION_FORMAL"
    require(type(formal) is dict and formal.get("format") == FORMAL_REPORT
            and formal.get("task") == FORMAL_TASK and formal.get("consumer_task") == INTAKE_TASK, code)
    outcome = formal.get("actual_replay_outcome")
    require(type(outcome) is dict and type(outcome.get("typed_method_replay")) is dict, code)
    cases = outcome["typed_method_replay"].get("positive_cases")
    name = request["formal_case"]
    require(type(cases) is dict and type(name) is str and name in cases, code)
    case = cases[name]
    require(type(case) is dict and case.get("accepted") is True and case.get("mode") == "proof"
            and case.get("hashes_confirmed") is True and case.get("packet_sha256") == request["bundle_sha256"], code)
    require(all(case.get(key) == value for key, value in expected.items() if key != "failure_upper"), code)

    reported = case.get("remaining_assumptions")
    require(type(reported) is list, code)
    digests = []
    for reference in reported:
        ref = fields(reference, ("digest", "kind", "schema_version"), code)
        key = ref["digest"]
        require(type(key) is str and key in reachable_assumptions and ref["kind"] == "assumption"
                and ref["schema_version"] == "0.2", code)
        digests.append(key)
    require(len(set(digests)) == len(digests), code)
    return sorted(digests)


def prepare_original_event_union(request_raw, bundle_raw, formal_raw, *, adopted_digest, budget=None):
    """Prepare a same-packet comparison of the exact risk statement and selected closure."""
    budget = budget or Budget()
    limits = budget.limits
    originals = (request_raw, bundle_raw, formal_raw)
    require(all(type(raw) is bytes for raw in originals), "EVENT_UNION_BYTES")
    require(sum(map(len, originals)) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "EVENT_UNION_SELECTION")
    request = fields(decode(request_raw, limits),
                     ("format", "bundle_sha256", "formal_sha256", "root", "formal_case"), "EVENT_UNION_SELECTION")
    require(request["format"] == REQUEST and request["bundle_sha256"] == raw_digest(bundle_raw)
            and request["formal_sha256"] == raw_digest(formal_raw), "EVENT_UNION_ORIGINALS")
    bundle = validate_bundle(decode(bundle_raw, limits))
    selected, references = _source_claim(bundle, request["root"], budget)
    # The original producer report includes Unicode Lean signatures and diagnostics.
    assumptions = _case_assumptions(decode_proof_report(formal_raw, limits), request, selected, references)
    return {**selected, "bundle_digest": digest(bundle, limits), "bundle_sha256": request["bundle_sha256"],
            "request_sha256": adopted_digest, "formal_sha256": request["formal_sha256"],
            "formal_case": request["formal_case"], "reported_assumptions": assumptions, "formal_intake": INTAKE_TASK}


def verify_original_event_union(request_raw, bundle_raw, formal_raw, *, adopted_digest, proof_backend, budget=None):
    """Compare the strict public receipt's exact risk, scope and inherited assumptions."""
    budget = budget or Budget()
    selected = prepare_original_event_union(request_raw, bundle_raw, formal_raw,
                                            adopted_digest=adopted_digest, budget=budget)
    receipt = verify(bundle_raw, backend="strict-lean", proof_backend=proof_backend, limits=budget.limits)
    code = "EVENT_UNION_PUBLIC_RECEIPT"
    require(receipt.get("backend") == "strict-lean" and receipt.get("bundle_digest") == selected["bundle_digest"], code)
    matches = [row for row in receipt.get("roots", []) if row["root"] == selected["root"]]
    require(len(matches) == 1, code)
    match = matches[0]
    require(match["status"] == "ACCEPTED" and match["kernel_checked"] is True
            and match["authority"] == "mathematical"
            and match["conclusion"] == selected["statement_ref"]["digest"]
            and match["assumptions"] == selected["reported_assumptions"]
            and match["experiment_scopes"] == [selected["scope"]["experiment"]["digest"]]
            and match["details"].get("delta") == selected["failure_upper"], code)
    return {**selected, "public_receipt": receipt}
