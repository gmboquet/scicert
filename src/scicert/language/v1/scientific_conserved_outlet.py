"""Scoped observation of an authenticated conserved outlet."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import require_independent_reviewer

from .modules import _expression_path
from .scientific_support import need

METHOD = "conserved_outlet"
ORIGINAL = "scicert-conserved-outlet-correspondence/1"


def lower_outlet(node, rows, producer, port, measured):
    path = _expression_path(node)
    item = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(item.get("category") == "dataset" and item.get("data_role") == "issue" and "source_contract" in item
         and port is not None and port["role"] == "output", "OUTLET_CORRESPONDENCE",
         "select an issue-side configuration and a declared outward flux", node)
    source = Source.from_wire(item["source_contract"])
    need(source.kind == "configuration" and source.role == "issue", "OUTLET_CORRESPONDENCE",
         "the independently reviewed correspondence must be an issue-side configuration", node)
    terms = [(law, term) for law in producer.get("model", {}).get("conservation", ()) for term in law["terms"]
             if term.get("port") == port["contract_identity"]]
    need(len(terms) == 1 and terms[0][1]["kind"] == "loss" and terms[0][1]["coefficient"] == -1,
         "OUTLET_CORRESPONDENCE", "observe one exterior rate leaving the modeled inventory", node)
    subject = {"format": ORIGINAL, "model": producer["identity"], "port": port["contract_identity"],
               "balance": terms[0][0]["identity"], "quantity": terms[0][0]["quantity"],
               "modeled_support": port["support"], "measured_support": measured["support"],
               "unit": measured["unit"], "sampling": measured["sampling"]}
    return {"subject": subject, "identity": digest(subject),
            "binding": {"node": item["identity"], "original": source.original, "source": source.identity,
                        "provider": source.provider, "consumer": source.consumer}}


def outlet_warrant_statement(subject, applicability):
    """The source producer warrants one modeled outlet and its gauge support."""
    require(type(subject) is dict and subject.get("format") == ORIGINAL
            and type(applicability) in (list, tuple) and 1 <= len(applicability) <= 64
            and all(map(is_pin, applicability)) and list(applicability) == sorted(set(applicability)),
            "SCI_RSI_OUTLET_APPLICABILITY")
    return {"format": ORIGINAL, "subject": digest(subject), "applicability_originals": list(applicability),
            "response": "SAME_EXTERNAL_CONSERVED_RATE"}


def verify_outlet_original(scope, source, applicability):
    """Recover the reviewed configuration's exact content pin without opening it."""
    warrant = outlet_warrant_statement(scope["subject"], applicability)
    require(scope["identity"] == warrant["subject"] and source.identity == scope["binding"]["source"]
            and source.original == scope["binding"]["original"] == raw_digest(canonical(warrant))
            and set(warrant["applicability_originals"]) <= set(source.ancestors),
            "SCI_RSI_OUTLET_WARRANT")
    return warrant


def verify_outlet_reviewer(plan, trust, *parties):
    selected = plan["measurement"]["outlet_map"]["binding"]
    reviewer = selected["provider"]
    issuers = trust.issuers
    require(reviewer in issuers and "review" in issuers[reviewer]["purposes"],
            "SCI_RSI_OUTLET_REVIEWER")
    producers = {selected["consumer"], *parties}
    for slab in plan["slabs"]:
        for item in (slab["forcing"], slab["review"]):
            producers.update((item["provider"], item["consumer"]))
    require_independent_reviewer(issuers, reviewer, *producers)
    return reviewer


def open_outlet(reader, plan, nodes, custody, *, read_original):
    scope = plan["measurement"]["outlet_map"]
    selected = scope["binding"]
    trust = custody["access"]["trust"]
    inventory = custody["inventory"]
    present = {slab[role]["node"] for slab in plan["slabs"] for role in ("forcing", "review")}
    producers = {inventory.statement(custody["slots"][node])["asset"]["producer"] for node in present}
    reviewer = verify_outlet_reviewer(plan, trust, custody["author"], *(name for name in producers if name is not None))
    original, read = read_original(reader, selected, nodes, plan["cutoff_utc_s"])
    basis = original.get("applicability_originals")
    source = Source.from_wire(nodes[selected["node"]]["source_contract"])
    require(original == verify_outlet_original(scope, source, basis), "SCI_RSI_OUTLET_WARRANT")
    _, _, withdrawn = custody["access"]["journal"].snapshot()
    require(source.lineage.isdisjoint(trust.withdrawn | trust.advisories | withdrawn), "SCI_RSI_OUTLET_WITHDRAWN")
    return {"correspondence": scope["identity"], "status": "CONDITIONAL_SAME_EXTERNAL_RATE",
            "original": read, "reviewer": reviewer, "applicability_originals": basis}
