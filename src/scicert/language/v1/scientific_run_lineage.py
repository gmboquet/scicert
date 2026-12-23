"""Durable lineage for the ordinary scientific study entry under host authority."""

from dataclasses import asdict, dataclass
from time import process_time_ns
from types import SimpleNamespace

from ...campaign.input_custody import InputInventory
from ...campaign.resources import Resources, address, identity, natural
from ...core.codec import canonical, raw_digest
from ...core.errors import VerificationError, require
from ...policy.trust_snapshot import TrustSnapshot
from .ast import LanguageError, export
from .campaigns import Attempt, CampaignCheckpointStore, CampaignLedger, ExecutionIdentity, Feedback, Observation
from .compiler import compile_source, implementation_identity
from .research_record import note_result
from .scientific_record_contract import ATTEMPT, BUDGET, CONTACT, TERMINAL, scientific_request
from .source_review import diff_sources

_ROLES = {"issue": "EXPLORATORY", "selection": "EXPLORATORY", "calibration": "CALIBRATION", "training": "FIT",
          "validation": "VALIDATION", "confirmation": "CONFIRMATION"}


def _compiled(source, dependencies):
    from .scientific_proposals import study_model_source

    artifact = compile_source(study_model_source(source), dependencies)
    require("scientific" in artifact, "SCIENTIFIC_LINEAGE_PROFILE")
    return artifact


def _runtime():
    return raw_digest(canonical(dict(implementation_identity())))


def scientific_execution(source, dependencies=()):
    """Give the host the original baseline identity for an adopted campaign."""
    return ExecutionIdentity(raw_digest(source), _compiled(source, dependencies)["identity"], _runtime())


@dataclass(frozen=True)
class ScientificRun:
    store: CampaignCheckpointStore
    head: str | None
    slot: str
    before: bytes
    before_dependencies: tuple
    parent: str | None
    evidence: tuple
    seeds: tuple
    risk_scope: str
    reservation: Resources
    clock: object
    retry_of: str | None = None

    def __post_init__(self):
        require(isinstance(self.store, CampaignCheckpointStore) and (self.head is None or address(self.head))
                and address(self.slot) and type(self.before) is bytes and type(self.before_dependencies) is tuple
                and (self.parent is None or address(self.parent)) and (self.retry_of is None or address(self.retry_of))
                and type(self.evidence) is tuple and len(self.evidence) <= 256
                and all(type(key) is str for key in self.evidence) and len(set(self.evidence)) == len(self.evidence)
                and type(self.seeds) is tuple and len(self.seeds) <= 64 and all(map(natural, self.seeds))
                and address(self.risk_scope) and type(self.reservation) is Resources and callable(self.clock),
                "SCIENTIFIC_LINEAGE_HOST")


def _source(source, dependencies, artifact):
    return {"source": raw_digest(source), "imports": [raw_digest(raw) for raw in dependencies],
            "compilation": None if artifact is None else artifact["identity"]}


def _nodes(artifact):
    return {f'{row["category"]}:{row["name"]}': row["identity"] for row in artifact["scientific"]["nodes"]}


def _impact(options, before, source, dependencies, after, failure):
    if failure is not None:
        return {"source_review": "UNRESOLVED", "diagnostic": failure, "old_nodes": _nodes(before),
                "invalidated": sorted(_nodes(before))}
    try:
        typed = diff_sources(options.before, source, before_dependencies=options.before_dependencies,
                             after_dependencies=dependencies, preview=True)
    except LanguageError as error:
        typed = {"status": "UNRESOLVED", "code": error.code, "span": export(error.span)}
    old, new = _nodes(before), _nodes(after)
    return {"source_review": typed, "old_nodes": old, "new_nodes": new,
            "invalidated": sorted(name for name in old if old[name] != new.get(name)),
            "new": sorted(new.keys() - old.keys())}


def _scope(custodies):
    roster, maps = {}, {}
    for name, custody in custodies.items():
        if custody is None:
            continue
        require(type(custody) is dict and type(custody.get("inventory")) is InputInventory
                and type(custody.get("slots")) is dict and type(custody.get("access")) is dict,
                "SCIENTIFIC_LINEAGE_CUSTODY")
        inventory = custody["inventory"]
        contacts = {}
        for node, slot in custody["slots"].items():
            statement = inventory.statement(slot)
            material = statement["asset"]
            place = material["location"]
            if place is None:
                continue
            require(address(node) and address(place) and place not in contacts, "SCIENTIFIC_LINEAGE_CUSTODY")
            chosen = inventory.selection(slot)
            role = statement["requirement"]["role"]
            contacts[place] = node, chosen, role, material
        maps[name] = contacts
        access = custody["access"]
        trust = access.get("trust")
        require(type(trust) is TrustSnapshot, "SCIENTIFIC_LINEAGE_CUSTODY")
        adoption = custody.get("adoption")
        commitment = custody.get("commitment")
        proofs = custody.get("forecast_receipts") or {}
        vintage = custody.get("vintage_snapshot")
        additional_authority = {} if vintage is None else {"vintage_snapshot": vintage["envelope"]}
        regional = custody.get("regional_review")
        if regional is not None:
            require(type(regional) is dict and type(regional.get("envelope")) is dict,
                    "SCIENTIFIC_LINEAGE_CUSTODY")
            additional_authority["regional_review"] = regional["envelope"]
        exposure = custody.get("decision_exposure")
        if exposure is not None:
            from .scientific_forecast_exposure import authority_fingerprint

            additional_authority["decision_exposure"] = authority_fingerprint(exposure)
        authority = identity({"trust": trust.identity(), "cutoff": access.get("cutoff"), "max_age": access.get("max_age"),
                              "exposed": sorted(set(access.get("exposed", ()))), "permission": access.get("signatures"),
                              "adoption": None if adoption is None else adoption[0],
                              "commitment": None if commitment is None else commitment.get("envelope"),
                              "forecast_proofs": {key: {name: proof.get(name) for name in ("origin", "receipt", "observer")}
                                                  for key, proof in proofs.items()}, **additional_authority})
        roster[name] = {"plan": inventory.identity, "head": access.get("expected_head"), "authority": authority,
                        "selections": {node: inventory.selection(slot) for node, slot in custody["slots"].items()}}
    return roster, maps


def _diagnostic(error):
    return getattr(error, "code", type(error).__name__)


def _failure(error):
    if isinstance(error, VerificationError) and (error.status == "RESOURCE_LIMIT" or "RESOURCE" in error.code):
        return "RESOURCE_LIMIT"
    if isinstance(error, KeyboardInterrupt):
        return "CANCELLED"
    return "FAILED"


class _Scope:
    def __init__(self, options, ledger, attempt, contacts, started):
        self.options = options
        self.ledger = ledger
        self.attempt = attempt
        self.contacts = contacts
        self.started = started
        self.recorded = []

    def append(self, item, originals=()):
        previous = self.ledger.head
        self.ledger.record_observation(item)
        self.options.store.advance(self.ledger.checkpoint(), expected_head=previous, next_head=self.ledger.head,
                                   originals=originals)

    def custody(self, name, custody):
        if custody is None:
            return None
        reading = custody["access"].get("read")
        require(callable(reading), "SCIENTIFIC_LINEAGE_CUSTODY")

        def read(place):
            require(place in self.contacts[name], "SCIENTIFIC_LINEAGE_CUSTODY")
            node, selection, role, material = self.contacts[name][place]
            subject = material["original"]
            used = tuple(dict.fromkeys(pin for pin in (subject, material["normalized"], material["group"]) if address(pin)))
            record_id = identity({"attempt": self.attempt.identity, "contact": len(self.recorded), "selection": selection})
            item = Observation(record_id, self.attempt.attempt_id, kind="INPUT_CONTACT", role=_ROLES[role],
                               subject_identity=subject, observed_at=self.options.clock(), inputs=used,
                               payload={"format": CONTACT, "stage": name, "dataset": node, "selection": selection,
                                        "source_role": role, "ancestors": sorted(set(material["ancestors"])),
                                        "scope": "pre-read-contact-only"})
            self.append(item)
            self.recorded.append(item)
            return reading(place)

        return {**custody, "access": {**custody["access"], "read": read}}

    def finish(self, result, outcome, diagnostic):
        elapsed = (process_time_ns() - self.started + 999_999) // 1_000_000 if self.started is not None else 0
        scope = "local_process" if self.started is not None else "interrupted_reservation_retained"
        usage = Resources(cpu_ms=elapsed, evidence_reads=len(self.recorded))
        exceeded = usage.excess(self.options.reservation)
        if exceeded:
            outcome, diagnostic = "RESOURCE_LIMIT", "SCIENTIFIC_LINEAGE_RESOURCE_LIMIT"
        raw = None if result is None else canonical(result)
        pin = None if raw is None else raw_digest(raw)
        record_id = identity({"attempt": self.attempt.identity, "terminal": True})
        item = Observation(record_id, self.attempt.attempt_id, kind="TERMINAL", role="EXPLORATORY",
                           subject_identity=pin or self.attempt.identity, output_identity=pin,
                           observed_at=self.options.clock(), inputs=tuple(dict.fromkeys(r.subject_identity for r in self.recorded)),
                           outcome=outcome, payload={"format": TERMINAL, "attempt": self.attempt.identity,
                           "contacts": [item.observation_id for item in self.recorded], "result": pin,
                           "diagnostic": diagnostic, "usage": asdict(usage), "usage_scope": scope,
                           "retained_sha256": [] if pin is None else [pin]})
        self.append(item, () if raw is None else (raw,))
        return {"format": "scicert-scientific-attempt-receipt/1", "attempt_id": self.attempt.attempt_id,
                "attempt_sha256": self.attempt.identity, "terminal_id": item.observation_id, "result_sha256": pin,
                "head": self.ledger.head, "outcome": outcome, "status": "HOST_RECORDED", "promotion_authorized": False}


def record_study(source, dependencies, options, *, custodies, operation):
    """Commit the scientific attempt, attributable contacts, and terminal in the campaign."""
    require(type(options) is ScientificRun and callable(operation), "SCIENTIFIC_LINEAGE_HOST")
    started = process_time_ns()
    dependencies = tuple(dependencies)
    require(type(source) is bytes and all(type(raw) is bytes for raw in (*dependencies, *options.before_dependencies)),
            "SCIENTIFIC_LINEAGE_SOURCE")
    head, checkpoint = options.store.snapshot()
    require(head == options.head, "CHECKPOINT_HEAD_MISMATCH")
    ledger = CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=options.store.campaign_identity)
    require(ledger.campaign.execution.runtime == _runtime(), "STALE_RUNTIME")
    before = _compiled(options.before, options.before_dependencies)
    failure = None
    try:
        after = _compiled(source, dependencies)
    except (LanguageError, VerificationError) as error:
        after, failure = None, error
    roster, contacts = _scope(custodies)
    mode = "score" if "score" in roster else "predict" if roster else "inspect"
    require(mode != "score" or set(roster) == {"score"}, "SCIENTIFIC_LINEAGE_PHASE")
    edits = canonical(_impact(options, before, source, dependencies, after, None if failure is None else _diagnostic(failure)))
    graph = None if after is None else canonical(after["scientific"])
    originals = (options.before, *options.before_dependencies, source, *dependencies, edits, *(() if graph is None else (graph,)))
    evidence = {name: ledger.get(name).identity for name in options.evidence}
    document = {"format": ATTEMPT, "mode": mode, "slot": options.slot, "parent": options.parent,
                "before": _source(options.before, options.before_dependencies, before),
                "after": _source(source, dependencies, after), "source_impact": raw_digest(edits),
                "scientific_graph": None if graph is None else raw_digest(graph),
                "evidence": evidence, "seeds": list(options.seeds), "risk_scope": options.risk_scope,
                "reservation": asdict(options.reservation), "roster": roster,
                "retained_sha256": sorted({raw_digest(raw) for raw in originals})}
    logical = identity({"campaign": ledger.campaign.identity, "slot": options.slot})
    parent = None if options.retry_of is None else ledger.get(options.retry_of)
    require(parent is None or type(parent) is Attempt, "RETRY_PARENT_REQUIRED")
    retry = 0 if parent is None else parent.retry_index + 1
    attempt_id = identity({"operation": logical, "retry": retry})
    require(not any(item.attempt_id == attempt_id for item in ledger._attempts.values()), "SCIENTIFIC_LINEAGE_ALREADY_ATTEMPTED")
    attempt = Attempt(attempt_id, attempt_id, logical, ledger.campaign.campaign_id, ledger.campaign.execution,
                      options.clock(), document, retry_of=options.retry_of, retry_index=retry)
    try:
        ledger.record_attempt(attempt)
    except VerificationError as error:
        if error.code != "SCIENTIFIC_LINEAGE_RESOURCE_LIMIT":
            raise
        payload = {"format": BUDGET, "slot": options.slot, "proposal": attempt.identity,
                   "reservation": asdict(options.reservation)}
        feedback = Feedback(identity({"admission": payload, "previous": head}), ledger.campaign.identity,
                            kind="ANNOTATION", recorded_at=options.clock(), reason=error.code, payload=payload)
        ledger.record_feedback(feedback)
        options.store.advance(ledger.checkpoint(), expected_head=head, next_head=ledger.head)
        raise
    options.store.advance(ledger.checkpoint(), expected_head=head, next_head=ledger.head, originals=originals)
    scope = _Scope(options, ledger, attempt, contacts, started)
    try:
        if failure is not None:
            raise failure
        result = operation({name: scope.custody(name, custody) for name, custody in custodies.items()})
    except BaseException as error:
        scope.finish(None, _failure(error), _diagnostic(error))
        raise
    result_fields = {"archive": "archive_read", "score": "score_archive_read", "geometry": "geometry_read",
                     "mesh": "mesh_transfer_read", "causal": "causal_read", "shape": "shape_read",
                     "layered_shape": "layered_shape_read"}
    receipts = [result.get(result_fields[stage], {}) for stage in roster]
    outcome = ("SUCCESS" if receipts and scope.recorded and all(item and not item.get("status", "OPEN").startswith("OPEN")
                                                                 for item in receipts) else "UNRESOLVED")
    record = scope.finish(result, outcome, None)
    note_result(record, "scientific-lineage")
    if record["outcome"] == "RESOURCE_LIMIT":
        raise VerificationError("SCIENTIFIC_LINEAGE_RESOURCE_LIMIT")
    return {**result, "scientific_lineage": record}


def _selected_attempt(store, expected_head, attempt_id):
    require(isinstance(store, CampaignCheckpointStore) and address(expected_head) and address(attempt_id),
            "SCIENTIFIC_LINEAGE_HOST")
    head, raw = store.snapshot(expected_head=expected_head)
    ledger = CampaignLedger.resume(raw, expected_head=head, expected_campaign=store.campaign_identity)
    attempt = ledger.get(attempt_id)
    require(type(attempt) is Attempt and scientific_request(attempt.request), "SCIENTIFIC_LINEAGE_ATTEMPT")
    return ledger, attempt


def close_interrupted(store, *, expected_head, attempt_id, clock):
    """Record an externally stopped worker without issuing a retry or refund."""
    require(callable(clock), "SCIENTIFIC_LINEAGE_HOST")
    ledger, attempt = _selected_attempt(store, expected_head, attempt_id)
    require(attempt_id not in ledger._terminal, "ATTEMPT_ALREADY_TERMINAL")
    host = SimpleNamespace(store=store, clock=clock, reservation=Resources(**attempt.request["reservation"]))
    scope = _Scope(host, ledger, attempt, {}, None)
    scope.recorded.extend(ledger._scientific_contacts.get(attempt_id, ()))
    return scope.finish(None, "CANCELLED", "SCIENTIFIC_LINEAGE_INTERRUPTED")


def audit_attempt(store, *, expected_head, attempt_id):
    """Read the private typed information set and the existing invalidation closure."""
    ledger, attempt = _selected_attempt(store, expected_head, attempt_id)
    terminal = ledger._terminal.get(attempt_id)
    dependencies = ledger._record_closure(attempt_id)
    corrections = [item.to_dict() for item in ledger._feedback.values()
                   if item.kind != "ANNOTATION" and item.target_id in dependencies]
    return {"format": "scicert-scientific-attempt-audit/1", "head": ledger.head, "attempt": attempt.to_dict(),
            "contacts": [item.to_dict() for item in ledger._scientific_contacts.get(attempt_id, ())],
            "dependencies": {key: ledger._ids[key].identity for key in sorted(dependencies)},
            "terminal": None if terminal is None else terminal.to_dict(), "corrections": corrections,
            "campaign_spend": asdict(ledger._scientific_spend),
            "status": "STALE" if corrections else "PENDING" if terminal is None else "RECORDED",
            "promotion_authorized": False}
