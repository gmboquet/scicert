"""Dispatch one pending typed interaction under a selected apparatus authorization."""

from contextlib import contextmanager
import fcntl
from hmac import compare_digest
from pathlib import Path
import sqlite3
from time import time

from ..campaign.database import Database
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from .geolean_handoff_common import LIMITS, authenticate, fields
from .physical_interaction import OUTCOME, review_physical_interaction
from .statistical_decision_review import _host_context, _reserve, _signers


SELECTION = "scicert-physical-dispatch-selection/1"
AUTHORIZATION = "scicert-physical-dispatch-authorization/1"
OPERATOR_STATEMENT = "scicert-physical-dispatch-operator/1"
REVIEWER_STATEMENT = "scicert-physical-dispatch-review/1"
INTENT = "scicert-physical-dispatch-intent/1"
PREPARE_RESOLUTION = "scicert-physical-dispatch-resolution-preparation-selection/1"
PREPARED_RESOLUTION = "scicert-physical-dispatch-resolution-preparation/1"
RESOLUTION_SELECTION = "scicert-physical-dispatch-resolution-selection/1"
RESOLUTION = "scicert-physical-dispatch-resolution/1"
OUTCOME_STATEMENT = "scicert-physical-dispatch-outcome-origin/1"
OUTCOME_REVIEW = "scicert-physical-dispatch-outcome-review/1"
RESOLVED_INTENT = "scicert-physical-dispatch-resolved-intent/1"
_CODE = "PHYSICAL_DISPATCH"
_ROOTS = ("interaction_selection_sha256", "apparatus_sha256", "lease_sha256", "request_sha256")
_SCOPE = (*_ROOTS, "operator", "reviewer", "limits")
_EVIDENCE = ("authorization_sha256", "operator_attestation_sha256", "review_attestation_sha256")
_RESOLUTION_PINS = ("apparatus_sha256", "intent_sha256", "resolution_sha256", *_EVIDENCE[1:])
_PREPARATION_PINS = ("apparatus_sha256", "intent_sha256", "outcome_sha256", "operator_attestation_sha256")


class _SelectedOriginals(dict):
    def __init__(self, read):
        self.read = read

    def __missing__(self, pin):
        return self.read(pin)


def _current_time():
    return int(time())


def _journal(path):
    require(isinstance(path, (str, Path)) and bool(str(path)) and str(path) != ":memory:", _CODE + "_HOST")
    return Database(Path(path).resolve())


@contextmanager
def _apparatus_lock(database, apparatus):
    """Serialize host dispatch and reconciliation even outside SQLite transactions."""
    journal = Path(database.path)
    lock = journal.with_name(f"{journal.name}.{apparatus[7:]}.lock")
    with lock.open("ab+") as lease:
        try:
            fcntl.flock(lease.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            require(False, _CODE + "_UNRESOLVED_INTENT")
        yield


def _tables(writer):
    writer.execute("""CREATE TABLE IF NOT EXISTS physical_dispatch_intents (
        apparatus TEXT PRIMARY KEY, intent BLOB NOT NULL, driver_result BLOB)""")
    writer.execute("""CREATE TABLE IF NOT EXISTS physical_dispatch_history (
        sequence INTEGER PRIMARY KEY, apparatus TEXT NOT NULL, intent_sha256 TEXT NOT NULL UNIQUE,
        intent BLOB NOT NULL, driver_result BLOB, receipt BLOB NOT NULL, trace BLOB NOT NULL,
        closed_selection BLOB NOT NULL)""")
    writer.execute("""CREATE INDEX IF NOT EXISTS physical_dispatch_history_apparatus
        ON physical_dispatch_history (apparatus, sequence DESC)""")


def _check_successor(writer, intent, trace_raw, trust):
    previous = writer.execute("""SELECT receipt, trace FROM physical_dispatch_history
        WHERE apparatus=? ORDER BY sequence DESC LIMIT 1""", (intent["apparatus_sha256"],)).fetchone()
    if previous is None:
        return []
    receipt, closed = decode(previous[0], LIMITS), decode(previous[1], LIMITS)
    require(raw_digest(previous[1]) == receipt["closed_trace_sha256"], _CODE + "_JOURNAL_CHANGED")
    require((trust.withdrawn | trust.advisories).isdisjoint(receipt["authorities"]), _CODE + "_RESTRICTED")
    trace = decode(trace_raw, LIMITS)
    require(intent["lease_sha256"] == receipt["lease_sha256"]
            and (trace["format"], trace["contract_sha256"]) == (closed["format"], closed["contract_sha256"])
            and trace["events"] == [*closed["events"], {"kind": "start", "request_sha256": intent["request_sha256"]}],
            _CODE + "_STALE_HISTORY")
    return receipt["authorities"]


def _verify_authority(selected, trust, read, occupied, now, max_age):
    pins = [selected[name] for name in (*_ROOTS, *_EVIDENCE)]
    _reserve(pins, occupied, _CODE)
    require((trust.withdrawn | trust.advisories).isdisjoint(pins), _CODE + "_RESTRICTED")
    operator, reviewer = selected["operator"], selected["reviewer"]
    _signers(trust, [operator], [reviewer], _CODE)
    authorization = selected["authorization_sha256"]
    body = fields(decode(read(authorization, LIMITS.bytes), LIMITS),
                  ("format", "scope", "not_before", "expires_at"), _CODE + "_AUTHORIZATION")
    require(body["format"] == AUTHORIZATION and body["scope"] == {
        key: selected[key] for key in ("candidate", *_SCOPE)
    }, _CODE + "_AUTHORIZATION")
    start, end = body["not_before"], body["expires_at"]
    require(type(start) is int and type(end) is int and 0 <= start <= now <= end, _CODE + "_WINDOW")
    origin = selected["operator_attestation_sha256"]
    observed, _ = authenticate(
        origin, {"format": OPERATOR_STATEMENT, "authorization_sha256": authorization},
        signer=operator, purpose="origin", subject=authorization, trust=trust, now=now, max_age=max_age,
        read=read, occupied=occupied, prefix=_CODE,
    )
    approved, _ = authenticate(
        selected["review_attestation_sha256"], {"format": REVIEWER_STATEMENT, "authorization_sha256": authorization,
                                                "operator_attestation_sha256": origin},
        signer=reviewer, purpose="review", subject=authorization, trust=trust, now=now, max_age=max_age,
        read=read, occupied=occupied, prefix=_CODE,
    )
    require(observed <= approved <= start, _CODE + "_APPROVAL_ORDER")
    return min(end, trust.expires_at, trust.as_of + max_age, observed + max_age, approved + max_age,
               trust.issuers[operator]["valid_until"], trust.issuers[reviewer]["valid_until"])


def _pending_interaction(selected, trust, read, now, max_age):
    require(type(selected["limits"]) is dict, _CODE + "_LIMITS")
    pin = selected["interaction_selection_sha256"]
    result = review_physical_interaction(
        read(pin, LIMITS.bytes), adopted_sha256=pin, attachments=_SelectedOriginals(read),
        trust=trust, now=now, max_age=max_age, compiled_limits=selected["limits"],
    )
    request = selected["request_sha256"]
    runtime = result["compiled_replay"]
    require(result["status"] == "OPEN" and result["unreconciled_request_sha256"] == request
            and result["attempts"][-1]["status"] == "PENDING"
            and result.get("source_prefix_correspondence_established") is True
            and runtime["status"] == "OPEN_PENDING_OUTCOME", _CODE + "_PENDING_SOURCE")
    contract = decode(read(result["contract_sha256"], LIMITS.bytes), LIMITS)
    require(contract["apparatus_sha256"] == selected["apparatus_sha256"]
            and result["lease_sha256"] == selected["lease_sha256"], _CODE + "_LEASE")
    return result, read(request, LIMITS.bytes)


def dispatch_pending_interaction(selection_raw, *, adopted_digest, trust_raw, trust_sha256, max_age, original,
                                 journal, driver, clock=_current_time):
    """Reserve one unresolved apparatus intent before calling a host-owned driver.

    The caller supplies the same persistent journal for all dispatches to its
    apparatus and a local driver for the authorized operator. The driver receives
    the exact request, durable intent identity and latest permitted dispatch time.
    A crash or driver error leaves the reservation intact for reconciliation.
    """
    require(callable(driver), _CODE + "_HOST")
    database = _journal(journal)
    now = clock()
    selected, trust, read, occupied = _host_context(
        selection_raw, SELECTION, (*_SCOPE, *_EVIDENCE), adopted_digest=adopted_digest, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    expires = _verify_authority(selected, trust, read, occupied, now, max_age)
    reviewed, request = _pending_interaction(selected, trust, read, now, max_age)
    trace = read(reviewed["trace_sha256"], LIMITS.bytes)
    intent = {
        "format": INTENT, "selection_sha256": adopted_digest, "trust_sha256": trust_sha256,
        "candidate": selected["candidate"], **{key: selected[key] for key in (*_SCOPE, *_EVIDENCE)},
        "trace_sha256": reviewed["trace_sha256"], "source_sha256": reviewed["source_sha256"],
        "compiled_prefix_sha256": raw_digest(canonical(reviewed["compiled_replay"], LIMITS)),
    }
    apparatus = selected["apparatus_sha256"]
    with _apparatus_lock(database, apparatus):
        return _dispatch(database, intent, trace, trust, request, driver, expires, now, clock)


def _dispatch(database, intent, trace, trust, request, driver, expires, now, clock):
    apparatus = intent["apparatus_sha256"]
    with database.transaction() as writer:
        _tables(writer)
        intent["prior_authorities"] = _check_successor(writer, intent, trace, trust)
        reserved_at = clock()
        require(type(reserved_at) is int and now <= reserved_at <= expires, _CODE + "_WINDOW")
        intent["reserved_at"] = reserved_at
        intent_raw = canonical(intent, LIMITS)
        recorded = writer.execute("INSERT OR IGNORE INTO physical_dispatch_intents VALUES (?, ?, NULL)",
                                  (apparatus, intent_raw))
        require(recorded.rowcount == 1, _CODE + "_UNRESOLVED_INTENT")

    launch_at = clock()
    require(type(launch_at) is int and reserved_at <= launch_at <= expires, _CODE + "_WINDOW")
    intent_pin = raw_digest(intent_raw)
    outcome = driver(request, intent_pin, expires)
    require(type(outcome) is bytes and 0 < len(outcome) <= LIMITS.bytes, _CODE + "_DRIVER_RESULT")
    with database.transaction() as writer:
        observed = writer.execute("SELECT intent, driver_result FROM physical_dispatch_intents WHERE apparatus=?",
                                  (apparatus,)).fetchone()
        require(observed is not None and compare_digest(observed[0], intent_raw) and observed[1] is None,
                _CODE + "_JOURNAL_CHANGED")
        writer.execute("UPDATE physical_dispatch_intents SET driver_result=? WHERE apparatus=?", (outcome, apparatus))
    return {"status": "DRIVER_RETURNED_AWAITING_REVIEW", "intent_sha256": intent_pin,
            "result_sha256": raw_digest(outcome), "physical_validation_established": False}


def _resolve_authority(selected, intent, returned, trust, read, occupied, now, max_age):
    operator, reviewer = intent["operator"], intent["reviewer"]
    _signers(trust, [operator], [reviewer], _CODE)
    resolution = selected["resolution_sha256"]
    document = fields(decode(read(resolution, LIMITS.bytes), LIMITS), (
        "format", "intent_sha256", "lease_sha256", "driver_result_sha256", "outcome_sha256",
    ), _CODE + "_RESOLUTION")
    expected_return = None if returned is None else raw_digest(returned)
    require(document["format"] == RESOLUTION and document["intent_sha256"] == selected["intent_sha256"]
            and document["lease_sha256"] == intent["lease_sha256"]
            and document["driver_result_sha256"] == expected_return, _CODE + "_RESOLUTION")
    _reserve([document["outcome_sha256"]], occupied, _CODE)
    origin = selected["operator_attestation_sha256"]
    observed, origin_refs = authenticate(
        origin, {"format": OUTCOME_STATEMENT, "resolution_sha256": resolution},
        signer=operator, purpose="origin", subject=resolution, trust=trust, now=now, max_age=max_age,
        read=read, occupied=occupied, prefix=_CODE,
    )
    approved, review_refs = authenticate(
        selected["review_attestation_sha256"], {"format": OUTCOME_REVIEW, "resolution_sha256": resolution,
                                               "operator_attestation_sha256": origin},
        signer=reviewer, purpose="review", subject=resolution, trust=trust, now=now, max_age=max_age,
        read=read, occupied=occupied, prefix=_CODE,
    )
    require(intent["reserved_at"] <= observed <= approved, _CODE + "_APPROVAL_ORDER")
    authorities = {selected[key] for key in _RESOLUTION_PINS}
    authorities.update(_intent_authorities(intent))
    authorities.update((operator, reviewer, *origin_refs.values(), *review_refs.values()))
    issuers = trust.issuers
    for signer in (operator, reviewer):
        key = issuers[signer]["public_key"]
        authorities.update(("issuer:" + signer, key, "issuer-key:" + key, raw_digest(bytes.fromhex(key))))
    if expected_return is not None:
        authorities.add(expected_return)
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint(authorities | {document["outcome_sha256"]}), _CODE + "_RESTRICTED")
    expires = min(trust.expires_at, trust.as_of + max_age, observed + max_age, approved + max_age,
                  issuers[operator]["valid_until"], issuers[reviewer]["valid_until"])
    return document["outcome_sha256"], authorities, expires


def _intent_authorities(intent):
    roots = (*_ROOTS, *_EVIDENCE, "selection_sha256", "trust_sha256", "source_sha256", "trace_sha256",
             "compiled_prefix_sha256")
    return {*(intent[name] for name in roots), *intent.get("prior_authorities", ())}


def _pending_row(reader, apparatus):
    return reader.execute("SELECT intent, driver_result FROM physical_dispatch_intents WHERE apparatus=?",
                          (apparatus,)).fetchone()


def _current_intent(raw, selected):
    intent = decode(raw, LIMITS)
    require(intent["format"] == INTENT and intent["apparatus_sha256"] == selected["apparatus_sha256"]
            and intent["candidate"] == selected["candidate"], _CODE + "_JOURNAL_CHANGED")
    return intent


def prepare_dispatch_resolution(selection_raw, *, adopted_digest, trust_raw, trust_sha256, max_age, original,
                                journal, clock=_current_time):
    """Find an unresolved intent or assemble the exact detached signing statements."""
    now = clock()
    selected, trust, read, occupied = _host_context(
        selection_raw, PREPARE_RESOLUTION, _PREPARATION_PINS, adopted_digest=adopted_digest, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    apparatus, expected, outcome, operator_attestation = (selected[name] for name in _PREPARATION_PINS)
    pins = [apparatus, *(pin for pin in (expected, outcome, operator_attestation) if pin is not None)]
    _reserve(pins, occupied, _CODE)
    require((outcome is None and operator_attestation is None) or (outcome is not None and expected is not None),
            _CODE + "_PREPARATION")
    database = _journal(journal)
    require(Path(database.path).is_file(), _CODE + "_JOURNAL")
    with Database(database.path, read_only=True).read_transaction() as reader:
        row = _pending_row(reader, apparatus)
    require(row is not None, _CODE + "_JOURNAL_CHANGED")
    intent_raw, returned = row
    intent_pin = raw_digest(intent_raw)
    require(expected is None or intent_pin == expected, _CODE + "_JOURNAL_CHANGED")
    intent = _current_intent(intent_raw, selected)
    _signers(trust, [intent["operator"]], [intent["reviewer"]], _CODE)
    retained = None if returned is None else raw_digest(returned)
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint(_intent_authorities(intent) | set(pins) | {intent_pin, retained}), _CODE + "_RESTRICTED")
    prepared = {"format": PREPARED_RESOLUTION, "status": "PENDING_INTENT_SELECTED",
                "selection_sha256": adopted_digest, "trust_sha256": trust_sha256,
                "intent_sha256": intent_pin, "intent": intent,
                "driver_result_sha256": retained, "physical_validation_established": False}
    if outcome is None:
        return prepared

    observation = fields(decode(read(outcome, LIMITS.bytes), LIMITS), (
        "format", "request_sha256", "status", "consumed", "measurement_sha256", "apparatus_record_sha256",
    ), _CODE + "_OUTCOME")
    require(observation["format"] == OUTCOME and observation["request_sha256"] == intent["request_sha256"]
            and observation["status"] in ("SUCCESS", "FAILED"), _CODE + "_UNRESOLVED_OUTCOME")
    resolution = {"format": RESOLUTION, "intent_sha256": intent_pin, "lease_sha256": intent["lease_sha256"],
                  "outcome_sha256": outcome, "driver_result_sha256": retained}
    resolution_pin = raw_digest(canonical(resolution, LIMITS))
    _reserve([resolution_pin], occupied, _CODE)
    statement = {"format": OUTCOME_STATEMENT, "resolution_sha256": resolution_pin}
    prepared.update(status="OPERATOR_STATEMENT_PREPARED", resolution=resolution, resolution_sha256=resolution_pin,
                    operator_statement=statement)
    if operator_attestation is not None:
        issued, _ = authenticate(
            operator_attestation, statement, signer=intent["operator"], purpose="origin", subject=resolution_pin,
            trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE,
        )
        require(issued >= intent["reserved_at"], _CODE + "_APPROVAL_ORDER")
        prepared.update(status="REVIEWER_STATEMENT_PREPARED", reviewer_statement={
            "format": OUTCOME_REVIEW, "resolution_sha256": resolution_pin,
            "operator_attestation_sha256": operator_attestation,
        })
    return prepared


def _close_trace(intent, outcome, trust, read, now, max_age):
    pending_pin = intent["interaction_selection_sha256"]
    pending = decode(read(pending_pin, LIMITS.bytes), LIMITS)
    require(pending["source_sha256"] == intent["source_sha256"] and pending["trace_sha256"] == intent["trace_sha256"],
            _CODE + "_JOURNAL_CHANGED")
    trace = decode(read(intent["trace_sha256"], LIMITS.bytes), LIMITS)
    request = intent["request_sha256"]
    require(trace["events"][-1] == {"kind": "start", "request_sha256": request}, _CODE + "_JOURNAL_CHANGED")
    closed = {**trace, "events": [*trace["events"], {"kind": "finish", "request_sha256": request,
                                                  "outcome_sha256": outcome}]}
    closed_raw = canonical(closed, LIMITS)
    selection = {**pending, "trace_sha256": raw_digest(closed_raw)}
    selection_raw = canonical(selection, LIMITS)
    attachments = _SelectedOriginals(read)
    attachments[selection["trace_sha256"]] = closed_raw
    checked = review_physical_interaction(
        selection_raw, adopted_sha256=raw_digest(selection_raw),
        attachments=attachments,
        unavailable=trust.withdrawn | trust.advisories, trust=trust, now=now, max_age=max_age,
        compiled_limits=intent["limits"],
    )
    terminal = checked["attempts"][-1]
    require(checked["status"] == "RETAINED_INTERACTION_TRACE_BOUND" and checked["lease_sha256"] == intent["lease_sha256"]
            and terminal["status"] in ("SUCCESS", "FAILED") and terminal["outcome_sha256"] == outcome,
            _CODE + "_UNRESOLVED_OUTCOME")
    return selection, closed, terminal["status"]


def _archived_resolution(writer, apparatus, intent_pin, adopted, trust_sha256, trust):
    stored = writer.execute("""SELECT receipt, trace, closed_selection FROM physical_dispatch_history
        WHERE apparatus=? AND intent_sha256=?""", (apparatus, intent_pin)).fetchone()
    require(stored is not None, _CODE + "_JOURNAL_CHANGED")
    receipt = decode(stored[0], LIMITS)
    require(receipt["selection_sha256"] == adopted and receipt["trust_sha256"] == trust_sha256
            and receipt["intent_sha256"] == intent_pin and receipt["closed_trace_sha256"] == raw_digest(stored[1])
            and receipt["closed_selection_sha256"] == raw_digest(stored[2]), _CODE + "_JOURNAL_CHANGED")
    require((trust.withdrawn | trust.advisories).isdisjoint(receipt["authorities"]), _CODE + "_RESTRICTED")
    return {**receipt, "closed_trace": decode(stored[1], LIMITS), "closed_selection": decode(stored[2], LIMITS)}


def reconcile_dispatch_intent(selection_raw, *, adopted_digest, trust_raw, trust_sha256, max_age, original,
                              journal, clock=_current_time):
    """Archive an independently reviewed terminal result and only then release the apparatus."""
    database = _journal(journal)
    now = clock()
    selected, trust, read, occupied = _host_context(
        selection_raw, RESOLUTION_SELECTION, _RESOLUTION_PINS, adopted_digest=adopted_digest,
        trust_raw=trust_raw, trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    _reserve([selected[name] for name in _RESOLUTION_PINS], occupied, _CODE)
    apparatus, intent_pin = selected["apparatus_sha256"], selected["intent_sha256"]
    require(Path(database.path).is_file(), _CODE + "_JOURNAL")
    with _apparatus_lock(database, apparatus):
        with database.transaction() as writer:
            _tables(writer)
            row = _pending_row(writer, apparatus)
            if row is None or raw_digest(row[0]) != intent_pin:
                return _archived_resolution(writer, apparatus, intent_pin, adopted_digest, trust_sha256, trust)
            intent_raw, returned = row
        intent = _current_intent(intent_raw, selected)
        outcome, authorities, expires = _resolve_authority(selected, intent, returned, trust, read, occupied, now, max_age)
        closed_selection, trace, status = _close_trace(intent, outcome, trust, read, now, max_age)
        selection_bytes = canonical(closed_selection, LIMITS)
        closed_selection_pin = raw_digest(selection_bytes)
        authorities.update((adopted_digest, outcome, intent["lease_sha256"], intent["request_sha256"],
                            closed_selection["trace_sha256"], closed_selection_pin))
        receipt = {
            "format": RESOLVED_INTENT, "status": "INTENT_RESOLVED", "intent_sha256": intent_pin,
            "selection_sha256": adopted_digest, "trust_sha256": trust_sha256, "authorities": sorted(authorities),
            "terminal_status": status, "lease_sha256": intent["lease_sha256"], "outcome_sha256": outcome,
            "closed_trace_sha256": closed_selection["trace_sha256"],
            "closed_selection_sha256": closed_selection_pin,
            "physical_validation_established": False,
        }
        with database.transaction() as writer:
            resolved_at = clock()
            require(type(resolved_at) is int and now <= resolved_at <= expires, _CODE + "_WINDOW")
            receipt["resolved_at"] = resolved_at
            removed = writer.execute("DELETE FROM physical_dispatch_intents WHERE apparatus=? AND intent=?",
                                     (apparatus, intent_raw))
            require(removed.rowcount == 1, _CODE + "_JOURNAL_CHANGED")
            writer.execute("""INSERT INTO physical_dispatch_history
                (apparatus, intent_sha256, intent, driver_result, receipt, trace, closed_selection)
                VALUES (?, ?, ?, ?, ?, ?, ?)""", (apparatus, intent_pin, intent_raw, returned,
                    canonical(receipt, LIMITS), canonical(trace, LIMITS), selection_bytes))
    return {**receipt, "closed_selection": closed_selection, "closed_trace": trace}


def review_dispatch_from_installed_paths(args):
    """Open the independently pinned host inputs for an installed resolution command."""
    from .host_originals import HostOriginals

    def selected(path, pin):
        host = HostOriginals(path.parent, diagnostic_prefix=_CODE)
        return host.read({"path": path.name, "sha256": pin}, limit=LIMITS.bytes)

    store = HostOriginals(args.store, diagnostic_prefix=_CODE)

    def original(pin):
        return store.read({"path": f"attachment/{pin[7:9]}/{pin[9:]}", "sha256": pin}, limit=LIMITS.bytes)

    method = (prepare_dispatch_resolution if args.command == "prepare-physical-dispatch-resolution"
              else reconcile_dispatch_intent)
    try:
        return method(selected(args.selection, args.selection_sha256), adopted_digest=args.selection_sha256,
                      trust_raw=selected(args.trust, args.trust_sha256), trust_sha256=args.trust_sha256,
                      max_age=args.max_age, original=original, journal=args.journal)
    except sqlite3.Error as error:
        raise VerificationError(_CODE + "_JOURNAL", str(error)) from error
