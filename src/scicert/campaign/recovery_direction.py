"""Prospective signed withdrawal and instruction to perform one specified clean refit."""
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..evidence.attestations import verify_attestation
from . import interval_step
from .trainer_updates import TrainerUpdates, _attest, _digest, _draft, _fields, _fresh, _terminal


FORMAT = "scicert-source-withdrawal-and-refit/1"


def statement(raw):
    return {"format":"scicert-withdrawal-action/1","direction":raw_digest(raw),"action":"WITHDRAW_SOURCE_AND_REFIT"}


def _signed(raw, envelope, files, authority, trust, now, max_age):
    doc = decode(raw)
    _fields(doc, ("format","authority","withdrawn_source","original_attempt","original_receipt",
                  "replacement_attempt","replacement_study","reason"), "RECOVERY_DIRECTION_FIELDS")
    require(doc["format"] == FORMAT and type(doc["reason"]) is str
            and 0 < len(doc["reason"].strip()) <= 1024 and doc["reason"] == doc["reason"].strip(), "RECOVERY_DIRECTION_SCOPE")
    for k in ("withdrawn_source","original_attempt","original_receipt","replacement_attempt","replacement_study"):
        _digest(doc[k])
    issuers = trust.issuers
    require(type(authority) is str and doc["authority"] == authority and authority in issuers and type(envelope) is dict and
            envelope.get("signer_id") == authority and issuers[authority]["valid_from"] <= now <= issuers[authority]["valid_until"],
            "RECOVERY_WITHDRAWAL_AUTHORITY")
    require(all(type(envelope.get(k)) is dict and type(envelope[k].get("sha256")) is str for k in ("payload","signature")),
            "RECOVERY_DIRECTION_SIGNATURE")
    body = verify_attestation(envelope,files,issuers,subject=raw_digest(raw),purpose="withdrawal",
                              evaluation_time=now,max_age=max_age,withdrawn=trust.withdrawn)
    require(body == statement(raw), "RECOVERY_DIRECTION_SIGNATURE")
    key = raw_digest(bytes.fromhex(issuers[authority]["public_key"]))
    dependencies = {raw_digest(raw), raw_digest(canonical(envelope)),
                    digest({"kind":"attestation","schema_version":"0.2","payload":envelope}), envelope["payload"]["sha256"],
                    envelope["signature"]["sha256"], authority, key}
    require(dependencies.isdisjoint(trust.withdrawn | trust.advisories), "RECOVERY_DIRECTION_WITHDRAWN")
    return doc, dependencies


def register(updates, raw, envelope, attachments, *, replacement_request, expected_authority, trust, now, max_age):
    """Quarantine the source and record the proposed replacement before its trainer reservation."""
    from .withdrawn_interval_recovery import _fit_rows
    require(type(updates) is TrainerUpdates and type(raw) is bytes, "RECOVERY_TRAINER_RESOLVER")
    _fresh(trust, now, max_age)
    doc, _ = _signed(raw, envelope, attachments, expected_authority, trust, now, max_age)
    require(type(replacement_request) is bytes and raw_digest(replacement_request) == doc["replacement_attempt"],
            "RECOVERY_DIRECTION_PLANNED_REFIT")
    planned = _draft(replacement_request)
    require(planned.get("scientific_protocol") == doc["replacement_study"] and
            planned.get("fit_replay") == interval_step.PROFILE and planned["generation"] == 1
            and planned["previous_update"] is None, "RECOVERY_DIRECTION_PLANNED_REFIT")
    notice = raw_digest(raw)
    witness = (raw, canonical(envelope), attachments[envelope["payload"]["sha256"]], attachments[envelope["signature"]["sha256"]])
    store, source = updates.store, doc["withdrawn_source"]
    with store._lineage_transaction():
        con = store.connection
        con.execute("""CREATE TABLE IF NOT EXISTS training_recovery_directions (
            id TEXT PRIMARY KEY, source TEXT NOT NULL, original_attempt TEXT NOT NULL, replacement_attempt TEXT NOT NULL,
            directive BLOB NOT NULL, envelope BLOB NOT NULL, payload BLOB NOT NULL, signature BLOB NOT NULL,
            recorded_at INTEGER NOT NULL, last_attempt INTEGER NOT NULL,
            UNIQUE(source,original_attempt,replacement_attempt))""")
        prior = con.execute("""SELECT id,directive,envelope,payload,signature,recorded_at,last_attempt
            FROM training_recovery_directions WHERE source=? AND original_attempt=? AND replacement_attempt=?""",
            (source,doc["original_attempt"],doc["replacement_attempt"])).fetchone()
        if prior:
            require(prior[:5] == (notice,*witness) and prior[5] <= now, "RECOVERY_DIRECTION_CONFLICT")
            require(con.execute("SELECT 1 FROM training_withdrawals WHERE kind='source' AND identity=? AND reason=?",
                                (source,doc["reason"])).fetchone(), "RECOVERY_DIRECTION_HISTORY")
            return notice
        require(not con.execute("SELECT 1 FROM trainer_attempts WHERE id=?", (doc["replacement_attempt"],)).fetchone(),
                "RECOVERY_REPLACEMENT_ALREADY_RESERVED")
        original = con.execute("SELECT request,receipt,trace,envelope,payload,signature FROM trainer_attempts WHERE id=?",
                               (doc["original_attempt"],)).fetchone()
        require(original and original[1] is not None and raw_digest(original[0]) == doc["original_attempt"]
                and raw_digest(original[1]) == doc["original_receipt"], "RECOVERY_DIRECTION_ORIGINAL")
        job, old_env = _draft(original[0]), decode(original[3])
        terminal = _terminal(original[1],original[2],doc["original_attempt"])
        require(job["pre"] == planned["pre"] and job["campaign"] != planned["campaign"] and
                job.get("scientific_protocol") != doc["replacement_study"] and job["generation"] == 1
                and job["previous_update"] is None, "RECOVERY_DIRECTION_PLANNED_REFIT")
        require(terminal["status"] == "completed" and terminal["pre"] == job["pre"] and job.get("fit_replay") == interval_step.PROFILE and
                old_env["issued_at"] <= envelope["issued_at"], "RECOVERY_DIRECTION_ORDER")
        _attest(original[1],old_env,{old_env["payload"]["sha256"]:original[4],old_env["signature"]["sha256"]:original[5]},
                job["trainer"],trust,now)
        rows = _fit_rows(store,job["datasets"],trust.withdrawn | trust.advisories)
        require(any(source in row.sources for row in rows.values()) and any(
                w["kind"] == "source" and w["identity"] == source for w in
                store.current_training_use("checkpoint",terminal["post"],withdrawn=[source])["withdrawals"]),
                "RECOVERY_SOURCE_NOT_IN_ORIGINAL_FIT")
        cursor = con.execute("SELECT MAX(rowid) FROM trainer_attempts").fetchone()[0]
        con.execute("INSERT OR IGNORE INTO training_withdrawals VALUES ('source',?,?)", (source,doc["reason"]))
        con.execute("INSERT INTO training_recovery_directions VALUES (?,?,?,?,?,?,?,?,?,?)",
                    (notice,source,doc["original_attempt"],doc["replacement_attempt"],*witness,now,cursor))
        return notice


def checked(con, notice, authority, old, new, source, trust, now):
    """Read the signed direction and local order in the same snapshot as the verified refit."""
    _digest(notice)
    require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='training_recovery_directions'").fetchone(),
            "RECOVERY_DIRECTION_MISSING")
    row = con.execute("""SELECT directive,envelope,payload,signature,recorded_at,last_attempt
        FROM training_recovery_directions WHERE id=? AND source=? AND original_attempt=? AND replacement_attempt=?""",
        (notice,source,old["attempt"],new["attempt"])).fetchone()
    require(row and raw_digest(row[0]) == notice, "RECOVERY_DIRECTION_MISSING")
    raw, signed, payload, sig, recorded, cutoff = row
    envelope = decode(signed)
    require(type(envelope) is dict and all(type(envelope.get(k)) is dict and
            type(envelope[k].get("sha256")) is str for k in ("payload","signature")), "RECOVERY_DIRECTION_SIGNATURE")
    doc, deps = _signed(raw,envelope,{envelope["payload"]["sha256"]:payload,envelope["signature"]["sha256"]:sig},
                        authority,trust,now,None)
    require(doc["original_attempt"] == old["attempt"] and doc["original_receipt"] == old["receipt"] and
            doc["withdrawn_source"] == source and doc["replacement_attempt"] == new["attempt"] and
            doc["replacement_study"] == new["authority"]["scientific_protocol"], "RECOVERY_DIRECTION_SCOPE")
    order = con.execute("""SELECT a.rowid,b.rowid FROM trainer_attempts a JOIN trainer_attempts b ON b.id=?
        WHERE a.id=?""",(new["attempt"],old["attempt"])).fetchone()
    require(order and type(cutoff) is int and type(recorded) is int and order[0] <= cutoff < order[1]
            and old["completed_at"] <= envelope["issued_at"] <= recorded
            <= new["opened_at"] <= now and con.execute("SELECT 1 FROM training_withdrawals WHERE kind='source' AND identity=? AND reason=?",
            (source,doc["reason"])).fetchone(), "RECOVERY_DIRECTION_ORDER")
    return {"direction":notice,"issuer":authority,"signed_at":envelope["issued_at"],"locally_recorded_at":recorded,
            "source":source,"reason":doc["reason"],"replacement_study":doc["replacement_study"],
            "authority_dependencies":sorted(deps),"withdrawal_recorded_before_replacement_reservation":True,
            "external_clock_independently_verified":False}
