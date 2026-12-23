"""Independent pre-opening attestations for witnessed finite-panel draws."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from . import promotion_panel
from .database import append_event, audit_chain

EVENT = "promotion-panel-draw-witnessed"
SCHEMA = """CREATE TABLE IF NOT EXISTS promotion_draw_witnesses (
    protocol TEXT PRIMARY KEY REFERENCES promotion_freezes(id), witness BLOB NOT NULL,
    registered_at INTEGER NOT NULL, event TEXT NOT NULL UNIQUE)"""


def config(p):
    return p.get("frame_proof", {}).get("draw_recorder")


def _id(value):
    return raw_digest(canonical(value))


def role_authorities(p, trust):
    """Pin the recorder, its independent signing key and the registered entropy source."""
    recorder = config(p)
    if recorder is None:
        return set()
    issuers = trust.issuers
    name = recorder["issuer"]
    actors = [p[k] for k in ("producer", "adopter", "evaluator", "reviewer")]
    require(name in issuers and "origin" in issuers[name]["purposes"], "DRAW_WITNESS_AUTHORITY")
    require(all(actor in issuers for actor in actors), "DRAW_WITNESS_AUTHORITY")
    key = bytes.fromhex(issuers[name]["public_key"])
    require(name not in actors and all(bytes.fromhex(issuers[a]["public_key"]) != key for a in actors),
            "DRAW_WITNESS_ROLE_SEPARATION")
    fingerprint = raw_digest(key)
    return {name, fingerprint, recorder["source"], _id(["draw_recorder", name, fingerprint])}


def statement(p, freeze):
    """Canonical body to sign after observing the exact frozen draw and before any opening."""
    recorder = config(p)
    require(recorder is not None, "DRAW_WITNESS_NOT_REGISTERED")
    protocol = _id(p)
    require(freeze["protocol"] == protocol and freeze["candidate"] == p["candidate"], "DRAW_WITNESS_BINDING")
    draw = freeze["panel_draw"]
    require(canonical(promotion_panel.replay_draw(p, protocol, draw)) == canonical(draw) and "entropy" in draw,
            "DRAW_WITNESS_BINDING")
    return {"format": "scicert-witnessed-panel-draw/1", "protocol": protocol, "candidate": p["candidate"],
            "recorder": recorder["issuer"], "source": recorder["source"], "entropy": draw["entropy"],
            "draw": _id(draw), "adopted_at": freeze["adopted_at"]}


def _frozen(con, p, freeze, trust):
    from . import decision_study
    expected = statement(p, freeze)
    key = expected["protocol"]
    stored = con.execute("SELECT protocol,receipt FROM promotion_freezes WHERE id=?", (key,)).fetchone()
    require(stored is not None and canonical(decode(stored[0])) == canonical(p) and stored[1] == canonical(freeze),
            "DRAW_WITNESS_BINDING")
    require(canonical(freeze.get("draw_witness_request")) == canonical(expected), "DRAW_WITNESS_BINDING")
    study = freeze.get("decision_training_update", {}).get("prospective_study")
    require(study is not None and role_authorities(p, trust) <= decision_study.training_authorities(con, study),
            "DRAW_WITNESS_AUTHORITY")
    promotion_panel.frozen(con, p, key, freeze)
    return expected


def _authenticate(p, expected, envelope, attachments, trust, now, max_age):
    from .promotion import _authority_dependencies
    recorder = expected["recorder"]
    require(isinstance(envelope, dict) and envelope.get("signer_id") == recorder, "DRAW_WITNESS_SIGNER")
    subject = _id(expected)
    pins = role_authorities(p, trust) | {subject, _id(envelope), expected["draw"], expected["protocol"], expected["candidate"]}
    unavailable = trust.withdrawn | trust.advisories
    require(pins.isdisjoint(unavailable), "DRAW_WITNESS_WITHDRAWN")
    body = verify_attestation(envelope, attachments, trust.issuers, subject=subject, purpose="origin",
                              evaluation_time=now, max_age=max_age, withdrawn=unavailable)
    require(canonical(body) == canonical(expected), "DRAW_WITNESS_BINDING")
    require(expected["adopted_at"] <= envelope["issued_at"], "DRAW_WITNESS_ORDER")
    signed = {"envelope": envelope, "payload": attachments[envelope["payload"]["sha256"]].hex(),
              "signature": attachments[envelope["signature"]["sha256"]].hex()}
    pins.update(_authority_dependencies(signed))
    require(pins.isdisjoint(unavailable), "DRAW_WITNESS_WITHDRAWN")
    return signed, pins


def _accesses(con, p, freeze):
    """Reconcile the custody index with opened sources in the append-only exposure ledger."""
    holdouts = [c["holdout"] for c in p["confirmation"]["cases"]]
    protected = {source for c in freeze["evidence_scope"]["case_custody"] for source in (c["family"], *c["family_sources"])}
    return con.execute("""WITH RECURSIVE held(id) AS (SELECT value FROM json_each(?)),
        events(id,source,parents) AS MATERIALIZED (
          SELECT json_extract(CAST(payload AS TEXT),'$.exposure'), json_extract(CAST(payload AS TEXT),'$.source'),
                 json_extract(CAST(payload AS TEXT),'$.parents') FROM audit WHERE kind='training-exposure-recorded'),
        affected(source) AS (
          SELECT value FROM json_each(?) UNION SELECT events.source FROM events
          JOIN json_each(events.parents) parent JOIN affected ON parent.value=affected.source),
        opened(id) AS (
          SELECT a.exposure FROM lineage_holdout_access a JOIN held ON a.holdout=held.id
          UNION SELECT id FROM events JOIN affected ON events.source=affected.source
          UNION SELECT exposure FROM lineage_exposures WHERE json_extract(CAST(declaration AS TEXT),'$.holdout') IN held)
        SELECT opened.id,e.declaration FROM opened LEFT JOIN lineage_exposures e ON e.exposure=opened.id""",
        (canonical(holdouts).decode("ascii"), canonical(sorted(protected)).decode("ascii")))


def _event_payload(expected, signed, at, pins):
    return {"protocol": expected["protocol"], "statement": _id(expected), "witness": _id(signed),
            "registered_at": at, "authorities": sorted(pins)}


def record(con, p, freeze, envelope, attachments, trust, now, max_age):
    """Register an independent witness in the caller's locked transaction."""
    require(con.in_transaction, "DRAW_WITNESS_TRANSACTION")
    require(trust.fresh(now, max_age), "DRAW_WITNESS_STALE_TRUST")
    expected = _frozen(con, p, freeze, trust)
    key = expected["protocol"]
    audit_chain(con)
    prior = con.execute("SELECT witness FROM promotion_draw_witnesses WHERE protocol=?", (key,)).fetchone()
    signed, pins = _authenticate(p, expected, envelope, attachments, trust, now, None if prior else max_age)
    if prior is not None:
        require(prior[0] == canonical(signed), "DRAW_WITNESS_CONFLICT")
        return current(con, p, freeze, trust, now)
    require(not _accesses(con, p, freeze).fetchone() and not con.execute("SELECT 1 FROM promotion_results WHERE id=?",
            (key,)).fetchone(), "DRAW_WITNESS_ORDER")
    require(not con.execute("SELECT 1 FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.protocol')=?",
                            (EVENT, key)).fetchone(), "DRAW_WITNESS_HISTORY")
    event = append_event(con, EVENT, _event_payload(expected, signed, now, pins))
    con.execute("INSERT INTO promotion_draw_witnesses VALUES (?,?,?,?)", (key, canonical(signed), now, event))
    return current(con, p, freeze, trust, now)


def export(con, key):
    """Export the recorder's exact signed originals and their registration event."""
    row = con.execute("SELECT witness,registered_at,event FROM promotion_draw_witnesses WHERE protocol=?", (key,)).fetchone()
    if row is None:
        return None
    original, at, event = row
    signed = decode(original)
    require(type(signed) is dict and signed.keys() == {"envelope", "payload", "signature"} and
            type(signed["envelope"]) is dict and canonical(signed) == original, "DRAW_WITNESS_HISTORY")
    return {**signed, "registered_at": at, "event": event}


def current(con, p, freeze, trust, now):
    """Reopen retained originals and check live trust and ledger order for every recorded opening."""
    from .promotion import _restore
    if config(p) is None:
        return None
    require(trust.as_of <= now <= trust.expires_at, "DRAW_WITNESS_STALE_TRUST")
    expected = _frozen(con, p, freeze, trust)
    key = expected["protocol"]
    audit_chain(con)
    signed = export(con, key)
    require(signed is not None, "DRAW_WITNESS_REQUIRED")
    at, event = signed.pop("registered_at"), signed.pop("event")
    try:
        envelope, attachments = _restore(signed)
    except (KeyError, TypeError, ValueError) as exc:
        raise VerificationError("DRAW_WITNESS_HISTORY") from exc
    reopened, pins = _authenticate(p, expected, envelope, attachments, trust, now, None)
    require(canonical(reopened) == canonical(signed) and type(at) is int and envelope["issued_at"] <= at <= now,
            "DRAW_WITNESS_HISTORY")
    events = con.execute("SELECT seq,digest,payload FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.protocol')=?",
                         (EVENT, key)).fetchall()
    require(len(events) == 1 and events[0][1] == event and events[0][2] == canonical(_event_payload(expected, signed, at, pins)),
            "DRAW_WITNESS_HISTORY")
    seq = events[0][0]
    openings = dict(_accesses(con, p, freeze))
    if openings:
        for exposure, raw in openings.items():
            require(raw is not None and raw_digest(raw) == exposure and decode(raw)["exposed_at"] >= at, "DRAW_WITNESS_ORDER")
        after = con.execute("""SELECT json_extract(CAST(payload AS TEXT),'$.exposure'), seq FROM audit
            WHERE kind='training-exposure-recorded' AND json_extract(CAST(payload AS TEXT),'$.exposure')
                IN (SELECT value FROM json_each(?))""", (canonical(sorted(openings)).decode("ascii"),)).fetchall()
        require(len(after) == len(openings) and openings.keys() == {key for key, _ in after}
                and all(seq < access for _, access in after), "DRAW_WITNESS_ORDER")
    result = con.execute("SELECT receipt FROM promotion_results WHERE id=?", (key,)).fetchone()
    require(result is None or decode(result[0])["decided_at"] >= at, "DRAW_WITNESS_ORDER")
    pins.update((event, _id(signed)))
    require(pins.isdisjoint(trust.withdrawn | trust.advisories), "DRAW_WITNESS_WITHDRAWN")
    return {"format": "scicert-panel-draw-witness-receipt/1", "protocol": key, "statement": _id(expected),
            "issuer": expected["recorder"], "source": expected["source"], "issued_at": envelope["issued_at"],
            "registered_at": at, "event": event, "authority_dependencies": sorted(pins)}
