"""Verify exposed historical compartment replays under a modern independent freeze."""

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import HELD, ClockWindow, Source, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.policy.trust_snapshot import TrustSnapshot

from .scientific_compartment_projection import (
    _check_policy, _checked_rollout, _epoch, _pins, _principal, _review, _select,
)
from .scientific_conserved_outlet import verify_outlet_reviewer
from .scientific_regional_inverse_review import _selected_plan

FREEZE = "scicert-retrospective-compartment-freeze/1"
WITNESS = "scicert-retrospective-compartment-witness/1"
PROJECTION = "scicert-checked-retrospective-compartment-projection/1"
SCOPE = "exposed_historical_causal_replay"
_CODE = "SCI_RSI_RETROSPECTIVE_COMPARTMENT"
_ROLES = frozenset({"training", "calibration", "selection", "issue"})


def _inventory(selected, policy, inventory):
    require(type(inventory) is list and bool(inventory), _CODE + "_INVENTORY")
    indexed = {}
    for row in inventory:
        require(type(row) is dict and row.keys() == {"original", "role", "ready", "chronology_evidence"}
                and is_pin(row["original"]) and row["original"] not in indexed
                and type(row["role"]) is str and row["role"] in _ROLES, _CODE + "_INVENTORY_ROW")
        proofs = row["chronology_evidence"]
        require(type(proofs) is list and bool(proofs) and all(map(is_pin, proofs))
                and proofs == sorted(set(proofs)), _CODE + "_INVENTORY_EVIDENCE")
        ready = ClockWindow.from_wire(row["ready"])
        require(ready.latest <= policy["cutoff_utc_s"], _CODE + "_INVENTORY_CLOCK")
        indexed[row["original"]] = row["role"], ready
    require(list(indexed) == sorted(indexed), _CODE + "_INVENTORY_ORDER")
    sources = selected[3].values()
    required = {pin for source in sources for pin in (source.original, *source.ancestors)}
    require(required == indexed.keys(), _CODE + "_SOURCE_ROSTER")
    for source in sources:
        require(not source.missing(), _CODE + "_SOURCE_ROSTER")
        role, ready = indexed[source.original]
        available = max(source.publication.latest, source.version_available.latest)
        if source.kind == "observation":
            available = max(available, source.event.latest)
        require(role == source.role and available <= ready.earliest
                and all(indexed[pin][1].latest <= ready.latest for pin in source.ancestors),
                _CODE + "_SOURCE_CHRONOLOGY")
    return indexed


def _lineage(selected):
    compiled, experiment, _, sources = selected
    from .scientific_access import _closure

    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    predictive = {key for key in _closure(nodes, experiment["identity"]) if nodes[key]["category"] == "dataset"}
    held = set()
    for row in nodes.values():
        if row.get("data_role") in HELD:
            require("source_contract" in row, _CODE + "_HELD_SOURCE")
            held.update(Source.from_wire(row["source_contract"]).lineage)
    require(predictive == sources.keys(), _CODE + "_UNTYPED_SOURCE")
    return frozenset().union(*(source.lineage for source in sources.values())), held


def _freeze(selected, policy, evaluation, inventory, forbidden_lineage, custody_anchor):
    require(is_pin(evaluation) and is_pin(custody_anchor)
            and type(forbidden_lineage) is frozenset and all(map(is_pin, forbidden_lineage)),
            _CODE + "_EVALUATION")
    indexed = _inventory(selected, policy, inventory)
    lineage, held = _lineage(selected)
    require((lineage | _pins(inventory)).isdisjoint(forbidden_lineage | held), _CODE + "_FORBIDDEN_ROLE")
    return {"format": FREEZE, "scope": SCOPE, "evaluation": evaluation, "custody_anchor": custody_anchor,
            "policy": digest(policy), "compilation": policy["compilation"], "source": policy["source"],
            "historical_cutoff_utc_s": policy["cutoff_utc_s"], "historical_issue_utc_s": policy["issue_utc_s"],
            "historical_deadline_utc_s": policy["deadline_utc_s"],
            "as_of_inventory": digest(inventory), "forbidden_lineage": digest(sorted(forbidden_lineage)),
            "predictive_sources": digest({key: source.identity for key, source in selected[3].items()}),
            "claim": "FROZEN_MODEL_PROCEDURE_AND_COMPLETE_AUTHENTIC_HISTORICAL_INPUT_ROSTER"}, indexed, lineage


def freeze_statement(source, artifact, policy, *, evaluation, inventory, forbidden_lineage, custody_anchor,
                     dependencies=()):
    """Construct the modern independent review subject before execution or replay scoring."""
    selected = _select(source, artifact, dependencies)
    _check_policy(selected, policy)
    freeze, _, _ = _freeze(selected, policy, evaluation, inventory, forbidden_lineage, custody_anchor)
    return freeze


def _statement(selected, policy, original, freeze, execution_head, started_utc_s, completed_utc_s, budget):
    require(type(freeze) is dict and freeze.get("format") == FREEZE and freeze.get("policy") == digest(policy)
            and is_pin(execution_head) and _epoch(started_utc_s) and _epoch(completed_utc_s)
            and policy["deadline_utc_s"] < started_utc_s <= completed_utc_s, _CODE + "_EXECUTION_SCOPE")
    report, rollout, affine, comparison, readouts = _checked_rollout(selected, policy, original, budget)
    projection = {"format": PROJECTION, "scope": SCOPE, "freeze": digest(freeze), "policy": digest(policy),
                  "scenario": policy["scenario"], "observable": policy["observable"], "semantics": policy["semantics"],
                  "readouts": readouts, "continuous_comparison": comparison}
    statement = {"format": WITNESS, "scope": SCOPE, "freeze": projection["freeze"], "policy": projection["policy"],
                 "execution_head": execution_head, "started_utc_s": started_utc_s, "completed_utc_s": completed_utc_s,
                 "normal_original": raw_digest(original), "normal_receipt": report["receipt_sha256"],
                 "rollout": rollout, "affine_check": affine, "ordered_projection": digest(projection),
                 "claim": "OBSERVED_MODERN_EXECUTION_WITH_ONLY_FROZEN_AS_OF_ORIGINALS_AND_EXACT_CORRESPONDENCE"}
    return statement, projection, report


def witness_statement(source, artifact, policy, original, *, freeze, execution_head, started_utc_s,
                      completed_utc_s, dependencies=(), budget=None):
    """Construct the subject signed by an independent observer of the modern run."""
    selected = _select(source, artifact, dependencies)
    _check_policy(selected, policy)
    statement, _, _ = _statement(selected, policy, original, freeze, execution_head, started_utc_s,
                                 completed_utc_s, budget or Budget())
    return statement


def _frozen_read(indexed, source, ready, cutoff):
    require(source.original in indexed, _CODE + "_UNFROZEN_READ")
    role, frozen_ready = indexed[source.original]
    require(role == source.role and ClockWindow.from_wire(ready).latest <= frozen_ready.latest <= cutoff
            and all(indexed[pin][1].latest <= cutoff for pin in source.ancestors),
            _CODE + "_READ_CHRONOLOGY", source.original)


def _check_reads(selected, policy, report, indexed, started_utc_s, completed_utc_s):
    compiled, _, plan, sources = selected
    cutoff = policy["cutoff_utc_s"]
    consumed, receipts = set(), []
    for row, slab in zip(report["slab_evidence"], plan["slabs"], strict=True):
        for key in ("forcing", "review"):
            source = sources[slab[key]["node"]]
            _frozen_read(indexed, source, row[key]["ready"], cutoff)
            consumed.add(source.original)
    optional = [(report.get("threshold_evidence"), plan.get("threshold"))]
    outlet, continuous = report.get("outlet_evidence"), report.get("continuous_evidence")
    if type(outlet) is dict and outlet.get("status") == "CONDITIONAL_SAME_EXTERNAL_RATE":
        optional.append((outlet["original"], plan["measurement"]["outlet_map"]["binding"]))
    if type(continuous) is dict and continuous.get("status") == "ADOPTED_CONDITIONAL_WARRANT":
        optional.append((continuous["read"], plan["continuous_warrant"]))
    for read, binding in optional:
        if read is not None:
            source = sources[binding["node"]]
            require(read.get("original") == source.original and read.get("source_contract_sha256") == source.identity,
                    _CODE + "_SOURCE_READ")
            _frozen_read(indexed, source, read["ready"], cutoff)
            consumed.add(source.original)
    family = report["family"]
    regional = family["regional"]
    _, _, _, regional_plan = _selected_plan(compiled)
    fit_cutoff = regional_plan["request"]["fit_cutoff_utc_s"]
    target = regional["review"]["target_readiness"]
    target_node = regional_plan["bindings"]["target"]["descriptor"]["dataset"]
    require(type(family["fit_cutoff_utc_s"]) is int and family["fit_cutoff_utc_s"] == fit_cutoff
            and _epoch(regional["review"]["reviewed_at_utc_s"])
            and regional["review"]["reviewed_at_utc_s"] <= fit_cutoff
            and target["node"] == target_node and target["source"] == sources[target_node].identity
            and _epoch(target["signed_by_utc_s"]) and target["signed_by_utc_s"] <= cutoff,
            _CODE + "_REGIONAL_SCOPE")
    _frozen_read(indexed, sources[target_node], target["readiness"]["latest_required_availability"], cutoff)
    fit = regional["fit_reads"]
    require({read["original"]: read["node"] for read in fit} == regional_plan["fit_datasets"]
            and len(fit) == len(regional_plan["fit_datasets"]), _CODE + "_FIT_ROSTER")
    for use, reads in ((fit_cutoff, fit), (cutoff, (family.get("antecedent") or {}).get("reads", ()))):
        for read in reads:
            source = sources[read["node"]]
            readiness = read["forecast_readiness"]
            require(read["phase"] == "predict" and read["compilation"] == compiled["identity"]
                    and read["original"] == source.original and readiness["roles"] == [source.role]
                    and readiness["source"] == source.identity and not readiness["reasons"]
                    and _epoch(read["at"]) and _epoch(read["checked_at"])
                    and started_utc_s <= read["at"] <= read["checked_at"] <= completed_utc_s,
                    _CODE + "_SOURCE_READ")
            _frozen_read(indexed, source, readiness["latest_required_availability"], use)
            consumed.add(source.original)
            receipts.append(read)
    return consumed, receipts


def _match_execution_reads(consumed, receipts, accessed):
    reopened = {original for row in accessed.values() for original in row["released_originals"]}
    require(consumed <= reopened, _CODE + "_MISSING_EXECUTION_READ")
    for read in receipts:
        event = accessed.get(read["access_head"])
        require(event is not None and event["selection"] == read["selection"] and event["at"] == read["at"]
                and event["released_originals"] == [read["original"]]
                and sorted(pin for pin in event["basis"] if is_pin(pin)) == read["basis"],
                _CODE + "_EXECUTION_READ_RECEIPT", read["original"])


def check_retrospective_projection(source, artifact, policy, original, *, freeze, adoption, witness, adopter,
                                   evaluation, inventory, forbidden_lineage, custody_anchor, execution_head,
                                   custody_head, reopen, started_utc_s, completed_utc_s, trust, now, max_age, journal,
                                   dependencies=(), budget=None):
    """Check a released original roster, modern freeze and separately witnessed historical replay."""
    selected = _select(source, artifact, dependencies)
    _check_policy(selected, policy)
    expected, indexed, lineage = _freeze(selected, policy, evaluation, inventory, forbidden_lineage, custody_anchor)
    require(canonical(freeze) == canonical(expected) and type(trust) is TrustSnapshot and trust.fresh(now, max_age)
            and type(journal) is CustodyJournal and callable(reopen) and _principal(adopter), _CODE + "_AUTHORITY")
    issuers, reviewer = trust.issuers, policy["reviewer"]
    require(adopter in issuers and reviewer in issuers, _CODE + "_SIGNER")
    parties = {policy["author"], policy["producer"],
               *(who for item in selected[3].values() for who in (item.provider, item.consumer))}
    for signer in (adopter, reviewer):
        require_independent_reviewer(issuers, signer, *parties)
    if "outlet_map" in selected[2]["measurement"]:
        verify_outlet_reviewer(selected[2], trust, policy["author"], policy["producer"])
    adopted = _review(expected, adoption, adopter, trust, now, max_age)
    require(_epoch(started_utc_s) and policy["deadline_utc_s"] < adopted < started_utc_s,
            _CODE + "_FREEZE_CLOCK")
    def snapshot():
        return journal.reviewed_forecast_reads(
            anchor=custody_anchor, execution_head=execution_head, current_head=custody_head,
            started_at=started_utc_s, completed_at=completed_utc_s, allowed_originals=frozenset(indexed),
        )

    held, revoked, accessed = snapshot()
    selected_pins = lineage | _pins(inventory)
    require(selected_pins.isdisjoint(held | forbidden_lineage | trust.withdrawn | trust.advisories | revoked),
            _CODE + "_RESTRICTED")
    work = budget or Budget()
    statement, projection, report = _statement(selected, policy, original, expected, execution_head,
                                                started_utc_s, completed_utc_s, work)
    reviewed = _review(statement, witness, reviewer, trust, now, max_age)
    require(completed_utc_s <= reviewed <= now, _CODE + "_WITNESS_CLOCK")
    consumed, receipts = _check_reads(selected, policy, report, indexed, started_utc_s, completed_utc_s)
    _match_execution_reads(consumed, receipts, accessed)

    envelopes = adoption[0], witness[0]
    signatures = tuple(raw_digest(canonical(item)) for item in envelopes)
    basis = _pins(report) | _pins(policy) | _pins(expected) | _pins(statement) | _pins(inventory) | set(signatures) | parties
    basis.update({custody_head, trust.identity(), *accessed})
    for item, signer in zip(envelopes, (adopter, reviewer), strict=True):
        basis.update(attestation_dependencies(item, issuers[signer]))
    for party in parties & issuers.keys():
        key = issuers[party]["public_key"]
        basis.update({f"issuer:{party}", key, f"issuer-key:{key}"})
    for node, material in selected[3].items():
        basis.update({node, material.identity, *material.lineage})
    require(basis.isdisjoint(trust.withdrawn | trust.advisories | revoked), _CODE + "_RESTRICTED")
    originals = set(indexed) | {pin for row in inventory for pin in row["chronology_evidence"]}
    for pin in sorted(originals):
        work.tick()
        raw = reopen(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, _CODE + "_ORIGINAL_BYTES", pin)
    held, revoked, final_accessed = snapshot()
    require(final_accessed == accessed and (lineage | originals).isdisjoint(held)
            and basis.isdisjoint(revoked), _CODE + "_RESTRICTED")
    result = {**projection, "adoption": signatures[0], "replay_witness": signatures[1],
              "replay_receipt": statement["normal_receipt"], "rollout": statement["rollout"],
              "affine_check": statement["affine_check"], "reviewed_utc_s": reviewed,
              "custody_head": custody_head, "authority": digest(sorted(basis)), "delivered_forecast_established": False,
              "validation_established": False}
    return {**result, "identity": digest(result)}
