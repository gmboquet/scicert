"""Signed issue and first-release custody for original-source acquisition studies."""
from collections import ChainMap
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Callable

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..packages.evidence import original_bytes
from . import forecast_register as register
from .database import append_event, audit_chain
from .planned_reading_custody import referenced_pins, released_identities
from .sealed_observations import json_identity


def _inspection(issue, release):
    return raw_digest(canonical({"format": "scicert-retained-source-observations-inspected/1",
                                 "issue": issue, "release": release}))


def _resolved_result(result):
    return result["result_kind"] != "unresolved"


@dataclass(frozen=True)
class Study:
    # Profile names also identify the tables and events of persisted receipts.
    name: str
    read_issue: Callable
    prepare: Callable
    adoption_statement: Callable
    release_format: str
    result_format: str
    result_field: str
    evaluate: Callable
    release_limits: Limits | None = None
    native_request: Callable | None = None
    certify: Callable | None = None
    closed_inventory: bool = False
    checkable: Callable = _resolved_result

    def error(self, suffix):
        return self.name.upper() + "_" + suffix

    def original(self, files, pin):
        return original_bytes(files, pin, error_code=self.error("ISSUE_ORIGINAL"), nonempty=True)

    def schema(self, con):
        con.execute(f"""CREATE TABLE IF NOT EXISTS {self.name}_issue_materials(
            issue_id TEXT NOT NULL REFERENCES forecast_issues(issue_id), pin TEXT NOT NULL, data BLOB NOT NULL,
            PRIMARY KEY(issue_id, pin))""")
        con.execute(f"""CREATE TABLE IF NOT EXISTS {self.name}_issue_keys(
            issue_id TEXT PRIMARY KEY REFERENCES forecast_issues(issue_id), keys BLOB NOT NULL)""")

    def save(self, con, issue, pin, original):
        require(raw_digest(original) == pin, self.error("STORED_IDENTITY"))
        con.execute(f"INSERT OR IGNORE INTO {self.name}_issue_materials VALUES (?,?,?)", (issue, pin, original))

    def get(self, con, issue, pin):
        row = con.execute(f"SELECT data FROM {self.name}_issue_materials WHERE issue_id=? AND pin=?",
                          (issue, pin)).fetchone()
        require(row and raw_digest(row[0]) == pin, self.error("STORED_IDENTITY"))
        return row[0]

    def check_keys(self, con, key, issue, trust):
        row = con.execute(f"SELECT keys FROM {self.name}_issue_keys WHERE issue_id=?", (key,)).fetchone()
        require(row == (role_keys(issue, trust),), self.error("ISSUE_CUSTODY"))

    def authority(self, issue, adoption, forecast, trust, now, max_age):
        return register._reviewed_source_authority(issue, self.adoption_statement(issue), adoption, forecast,
                                                  trust, now, max_age, self.error("ISSUE_CUSTODY"))

    def release(self, raw, key):
        release = decode(raw, self.release_limits)
        require(type(release) is dict and release.keys() == {"format", "issue", "native_acquisition", "upstream"}
                and release["format"] == self.release_format and release["issue"] == key and canonical(release) == raw
                and register._pin(release["native_acquisition"]) and type(release["upstream"]) is list
                and len(release["upstream"]) <= 32 and all(register._pin(pin) for pin in release["upstream"])
                and len({release["native_acquisition"], *release["upstream"]}) == 1 + len(release["upstream"]),
                self.error("RELEASE"))
        return release

    def disclosure_ids(self, con, key, issue, release_pin):
        receipt = decode(self.get(con, key, issue["prediction"]))
        release = self.release(self.get(con, key, release_pin), key)
        pins = {release["native_acquisition"], *release["upstream"]}
        known = {release_pin, *receipt["target_identities"], *pins}
        for pin in pins:
            row = con.execute(f"SELECT data FROM {self.name}_issue_materials WHERE issue_id=? AND pin=?",
                              (key, pin)).fetchone()
            if row:
                require(raw_digest(row[0]) == pin, self.error("STORED_IDENTITY"))
                known.update(released_identities(pin, row[0]))
        return known | {_inspection(key, release_pin)}


def role_keys(issue, trust):
    return canonical({role: trust.issuers[issue[role]]["public_key"] for role in register.ROLES})


def identities(materials):
    aliases = {json_identity(raw) for raw in materials.values()}
    return set(materials) | (aliases - {None})


def _source_disclosures(con, actor, public_key, *, update, issue_order=None, issue_time=None):
    """Extend only this forecaster's represented source releases, using retained material.

    Existing checkpoints never acquire a new identity during read-only replay.
    Original formats with a different custody mechanism keep their own scope.
    """
    from . import planned_reading_validation as planned, proxy_validation, stratigraphic_validation as dates

    profiles = {planned.FORMAT: planned._PROFILE, proxy_validation.FORMAT: proxy_validation._PROFILE,
                proxy_validation.ACCURACY_FORMAT: proxy_validation._PROFILE, **dates._PROFILES}
    rows = con.execute("""
        SELECT d.issue_id,i.declaration,d.actor,d.public_key,d.seq,d.original_ids,r.request,r.envelope
        FROM forecast_disclosures d JOIN forecast_issues i USING(issue_id) JOIN forecast_releases r USING(issue_id)
        WHERE d.actor=? OR d.public_key=? OR d.public_key IS NULL
    """, (actor, public_key)).fetchall()
    for key, raw, owner, owner_key, seq, indexed, release, envelope in rows:
        if issue_order is not None and seq >= issue_order and decode(envelope)["issued_at"] > issue_time:
            continue
        issue = decode(raw)
        profile = profiles.get(issue["format"])
        if profile is None or _inspection(key, release) in decode(indexed):
            continue
        require(update, "FORECAST_REPLAY_OBSERVATION_DISCLOSURE_SCOPE")
        # No new input is demanded from an old issuer. Explicitly missing deliveries
        # remain represented by their signed pins in disclosure_ids.
        ids = profile.disclosure_ids(con, key, issue, release)
        register._remember(con, key, owner, owner_key, seq, ids)


def check_workflow(source, binding, request, originals, operator, finding, execution_error, binding_error, *,
                   dependencies=()):
    from ..language.v1.api import run_workflow

    execution = run_workflow(source, dependencies=dependencies, requests={binding: request}, attachments=originals)
    layers = execution["layers"]
    require(layers["verify"]["status"] == "VERIFICATION_COMPLETED" and layers["replay"]["status"] == "REPLAYED",
            execution_error)
    results = execution["evidence"]["verification"]["results"]
    require(results.keys() == {binding} and results[binding].get(operator) == finding, binding_error)


def freeze(profile, db, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age,
           history_materials=None):
    require(history_materials is None or isinstance(history_materials, Mapping), "FORECAST_PRIOR_RELEASE_ORIGINAL_REQUIRED")
    issue, plan = profile.read_issue(raw)
    require(issue["issue_time"] == now, "FORECAST_ISSUE_CLOCK")
    signatures = profile.authority(issue, (adoption_envelope, materials), (forecast_envelope, materials), trust, now, max_age)
    receipt = profile.prepare(plan, materials)
    prediction = canonical(receipt)
    require(raw_digest(prediction) == issue["prediction"], profile.error("FIT_CHANGED"))
    if profile.closed_inventory:
        evidence = {env[k]["sha256"] for env in (adoption_envelope, forecast_envelope) for k in ("payload","signature")}
        require(set(materials) == set(receipt["originals"]) | evidence, profile.error("ISSUE_INVENTORY"))
    known = set(receipt["source_identities"]) | set(receipt["target_identities"])
    register._current(known, trust)
    key = raw_digest(raw)
    record = (key, issue["study"], raw, now, *signatures)
    with db.transaction() as con:
        profile.schema(con)
        old = con.execute("SELECT * FROM forecast_issues WHERE study=?", (issue["study"],)).fetchone()
        if old is not None:
            require(old == record, "FORECAST_STUDY_ALREADY_ISSUED")
            profile.check_keys(con, key, issue, trust)
        else:
            # A database predating the disclosure index may need old signed
            # studies' manifests. The verifier can supply them independently
            # of the original set adopted for the current forecast.
            history = materials if history_materials is None else ChainMap(materials, history_materials)
            register._recover_history(con, history, trust)
            actor = issue["forecaster"]
            if profile.name == "planned_reading":
                _source_disclosures(con, actor, trust.issuers[actor]["public_key"], update=True)
            require(not register._prior_exposure(con, actor, trust.issuers[actor]["public_key"], known),
                    "FORECAST_TARGET_ALREADY_DISCLOSED")
            con.execute("INSERT INTO forecast_issues VALUES (?,?,?,?,?,?,?,?,?,?)", record)
            con.execute(f"INSERT INTO {profile.name}_issue_keys VALUES (?,?)", (key, role_keys(issue, trust)))
            profile.save(con, key, issue["prediction"], prediction)
            for pin in receipt["originals"]:
                profile.save(con, key, pin, profile.original(materials, pin))
            append_event(con, "forecast_issue", {"study": issue["study"], "issue": key, "at": now})
    return key


def _outcome(profile, issue, key, receipt, result, release, acquisition, release_time, recorded):
    return {"format": profile.result_format, "issue": key, "registered_fit": receipt["fit"],
            "registered_prediction": issue["prediction"], "release": release, "acquisition": acquisition,
            "issue_time": issue["issue_time"], "attested_release_time": release_time, "recorded_release_time": recorded,
            profile.result_field: result, "unrecorded_access_excluded": False, "promotion_authorized": False}


def _response(outcome, pin, trust, proof):
    response = {**outcome, "validation_receipt": pin, "trust_snapshot": trust.identity()}
    if proof is not None:
        response["native_validation"] = {
            "release": outcome["release"], "acquisition": outcome["acquisition"],
            "registered_fit": outcome["registered_fit"], "validation_receipt": pin, "proof": proof,
        }
    return response


def validate(profile, db, key, request, release_envelope, materials, *, trust, now, max_age,
             installation=None, proof_path=None):
    require((installation is None) == (proof_path is None) and (installation is None or profile.certify is not None),
            profile.error("NATIVE_OPTIONS"))
    require(register._pin(key), "FORECAST_ISSUE_PIN")
    with db.transaction() as con:
        record = con.execute("SELECT * FROM forecast_issues WHERE issue_id=?", (key,)).fetchone()
        require(record and raw_digest(record[2]) == key, "FORECAST_ISSUE_UNKNOWN")
        issue, plan = profile.read_issue(record[2])
        require((issue["study"], issue["issue_time"]) == (record[1], record[3]), "FORECAST_ISSUE_RECORD")
        register._access(trust, now, max_age, issue)
        profile.check_keys(con, key, issue, trust)
        prediction = profile.get(con, key, issue["prediction"])
        receipt = decode(prediction)
        frozen = {pin: profile.get(con, key, pin) for pin in receipt["originals"]}
        if installation is not None and profile.native_request is not None:
            profile.native_request(frozen[plan["request"]])
    released = profile.release(request, key)
    selected, native = raw_digest(request), released["native_acquisition"]
    envelope = register._signed(register.statement(issue, "outcomes", request=selected, measurement=native),
                                release_envelope, materials, issue["measurement_custodian"], "origin", now, trust)
    release_time = release_envelope["issued_at"]
    require(issue["issue_time"] < release_time <= now, "FORECAST_RELEASE_ORDER")
    actor = issue["forecaster"]
    actor_key = trust.issuers[actor]["public_key"]
    source_pins = {native, *released["upstream"]}
    disclosed = {selected, *receipt["target_identities"], *source_pins}
    with db.transaction() as con:
        register._recover_history(con, materials, trust)
        old = con.execute("SELECT request,envelope,body,signature,recorded_at FROM forecast_releases WHERE issue_id=?",
                          (key,)).fetchone()
        recorded = now if old is None else old[4]
        if old is None:
            con.execute("INSERT INTO forecast_releases VALUES (?,?,?,?,?,?)", (key, selected, *envelope, now))
            profile.save(con, key, selected, request)
            append_event(con, "forecast_release", {"issue": key, "request": selected, "at": now})
        else:
            require(old[:4] == (selected, *envelope) and recorded <= now, "FORECAST_RELEASE_CONFLICT")
        order = register._event_sequence(con, "forecast_issue", key)
        release_order = register._event_sequence(con, "forecast_release", key)
        register._remember(con, key, actor, actor_key, release_order, disclosed)
    # The signed first choice survives a missing attachment or invalid reading.
    if profile.closed_inventory:
        # A caller can resupply originals on retry. An attached substitute
        # must not silently override the material retained at issuance.
        require(all(materials[k] == frozen[k] for k in frozen.keys() & materials.keys()),
                profile.error("FROZEN_ORIGINAL_CHANGED"))
    delivery_error = None
    originals, source_ids = {}, set()
    with db.transaction() as con:
        for pin in sorted(source_pins):
            try:
                data = profile.original(materials, pin) if pin in materials else profile.get(con, key, pin)
                source_ids.update(released_identities(pin, data))
                profile.save(con, key, pin, data)
                originals[pin] = data
            except VerificationError as error:
                delivery_error = error
        disclosed.update(source_ids)
        checked = disclosed | {_inspection(key, selected)} if delivery_error is None else disclosed
        register._remember(con, key, actor, actor_key, release_order, checked)
    if delivery_error is not None:
        raise delivery_error
    profile.authority(issue, register._unpack(record[4:7]), register._unpack(record[7:]), trust, now, max_age)
    issued_ids = set(receipt["source_identities"]) | set(receipt["target_identities"])
    register._current(disclosed | issued_ids, trust)
    require(issued_ids.isdisjoint(source_ids), profile.error("OUTCOME_IN_ISSUE"))
    require(canonical(profile.prepare(plan, frozen)) == prediction, profile.error("FIT_CHANGED"))
    identities_to_check = disclosed | issued_ids

    def independent(con):
        if profile.name == "planned_reading":
            _source_disclosures(con, actor, actor_key, update=True, issue_order=order, issue_time=issue["issue_time"])
        require(not register._prior_exposure(con, actor, actor_key, identities_to_check,
                                             issue_order=order, issue_time=issue["issue_time"]),
                "FORECAST_TARGET_ALREADY_DISCLOSED")

    with db.transaction() as con:
        independent(con)
    result = profile.evaluate(plan, receipt, frozen, native, originals[native])
    proof = None
    if installation is not None and profile.checkable(result):
        proof = profile.certify(plan, receipt, frozen, native, originals[native], result, installation, proof_path)
    outcome = _outcome(profile, issue, key, receipt, result, selected, native, release_time, recorded)
    with db.transaction() as con:
        independent(con)
        register._current(identities_to_check, trust)
        encoded = canonical(outcome)
        pin = raw_digest(encoded)
        event = profile.name + "_validation"
        prior = con.execute("SELECT payload FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.issue')=?",
                            (event, key)).fetchone()
        if prior:
            require(decode(prior[0])["result"] == pin and profile.get(con, key, pin) == encoded,
                    profile.error("VALIDATION_CONFLICT"))
        else:
            profile.save(con, key, pin, encoded)
            append_event(con, event, {"issue": key, "result": pin})
    return _response(outcome, pin, trust, proof)


def _recorded_event(con, kind, key, expected):
    rows = con.execute(
        "SELECT seq,payload FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.issue')=? LIMIT 2",
        (kind, key)).fetchall()
    require(len(rows) == 1 and rows[0][1] == canonical(expected), "FORECAST_REPLAY_AUDIT_EVENT")
    return rows[0][0]


def _check_disclosure_index(con):
    missing = con.execute("""
        SELECT 1 FROM audit a
        LEFT JOIN forecast_releases r ON r.issue_id=json_extract(CAST(a.payload AS TEXT),'$.issue')
        LEFT JOIN forecast_disclosures d ON d.issue_id=r.issue_id
        LEFT JOIN forecast_issues i ON i.issue_id=r.issue_id
        WHERE a.kind='forecast_release' AND (
            d.issue_id IS NULL OR d.seq<>a.seq
            OR d.actor IS NOT json_extract(CAST(i.declaration AS TEXT),'$.forecaster')
            OR r.request IS NOT json_extract(CAST(a.payload AS TEXT),'$.request')
            OR r.recorded_at IS NOT json_extract(CAST(a.payload AS TEXT),'$.at'))
        LIMIT 1
    """).fetchone()
    unrecorded = con.execute("""
        SELECT 1 FROM forecast_releases r
        LEFT JOIN forecast_disclosures d USING(issue_id)
        LEFT JOIN audit a ON a.seq=d.seq AND a.kind='forecast_release'
            AND json_extract(CAST(a.payload AS TEXT),'$.issue')=r.issue_id
        WHERE a.seq IS NULL LIMIT 1
    """).fetchone()
    require(missing is None and unrecorded is None, "FORECAST_REPLAY_DISCLOSURE_INDEX")


def replay(profile, db, key, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
           installation=None, proof_path=None, exact_snapshot=False, budget=None):
    """Verify a retained first-release result from a read-only recorder snapshot."""
    require((installation is None) == (proof_path is None) and (installation is None or profile.certify is not None),
            profile.error("NATIVE_OPTIONS"))
    require(register._pin(key) and register._pin(validation_receipt)
            and (register._pin(expected_audit_head) or (expected_audit_head is None and not exact_snapshot)),
            "FORECAST_REPLAY_IDENTITY")
    with db.read_transaction() as con:
        record = con.execute("SELECT * FROM forecast_issues WHERE issue_id=?", (key,)).fetchone()
        require(record and raw_digest(record[2]) == key, "FORECAST_ISSUE_UNKNOWN")
        issue, plan = profile.read_issue(record[2])
        require((issue["study"], issue["issue_time"]) == (record[1], record[3]), "FORECAST_ISSUE_RECORD")
        signature_record = profile.authority(issue, register._unpack(record[4:7]), register._unpack(record[7:]),
                                             trust, now, max_age)
        require(signature_record == record[4:], profile.error("ISSUE_CUSTODY"))
        profile.check_keys(con, key, issue, trust)
        prediction = profile.get(con, key, issue["prediction"])
        receipt = decode(prediction)
        frozen = {pin: profile.get(con, key, pin) for pin in receipt["originals"]}
        if installation is not None and profile.native_request is not None:
            profile.native_request(frozen[plan["request"]])

        release = con.execute(
            "SELECT request,envelope,body,signature,recorded_at FROM forecast_releases WHERE issue_id=?",
            (key,)).fetchone()
        require(release is not None, "FORECAST_REPLAY_RELEASE_NOT_RECORDED")
        selected, recorded = release[0], release[4]
        released = profile.release(profile.get(con, key, selected), key)
        native = released["native_acquisition"]
        envelope, signed_materials = register._unpack(release[1:4])
        signed = register._signed(register.statement(issue, "outcomes", request=selected, measurement=native),
                                  envelope, signed_materials, issue["measurement_custodian"], "origin", now, trust)
        release_time = envelope["issued_at"]
        require(signed == release[1:4] and issue["issue_time"] < release_time <= recorded <= now,
                "FORECAST_REPLAY_RELEASE_ORDER")

        snapshot = audit_chain(con)
        if exact_snapshot:
            require(snapshot["head"] == expected_audit_head, "FORECAST_REPLAY_AUDIT_ANCHOR")
        issue_order = _recorded_event(
            con, "forecast_issue", key, {"study": issue["study"], "issue": key, "at": issue["issue_time"]})
        release_order = _recorded_event(
            con, "forecast_release", key, {"issue": key, "request": selected, "at": recorded})
        validated = _recorded_event(
            con, profile.name + "_validation", key, {"issue": key, "result": validation_receipt})
        require(issue_order < release_order < validated, "FORECAST_REPLAY_AUDIT_ORDER")
        anchor = None
        if expected_audit_head is not None:
            anchor = con.execute("SELECT seq FROM audit WHERE digest=?", (expected_audit_head,)).fetchone()
            require(anchor is not None and validated <= anchor[0], "FORECAST_REPLAY_AUDIT_ANCHOR")
            register._current({expected_audit_head}, trust)
        retained = profile.get(con, key, validation_receipt)
        sources = {pin: profile.get(con, key, pin) for pin in {native, *released["upstream"]}}
        entry = con.execute("SELECT actor,public_key,seq,original_ids FROM forecast_disclosures WHERE issue_id=?",
                            (key,)).fetchone()
        inspected = bool(entry and _inspection(key, selected) in decode(entry[3]))
        source_ids = (set().union(*(released_identities(pin, data) for pin, data in sources.items()))
                      if inspected else identities(sources))
        issued_ids = set(receipt["source_identities"]) | set(receipt["target_identities"])
        disclosed = {selected, *receipt["target_identities"], *source_ids}
        require(issued_ids.isdisjoint(source_ids), profile.error("OUTCOME_IN_ISSUE"))
        register._current(disclosed | issued_ids | {validation_receipt, snapshot["head"]}, trust)
        _check_disclosure_index(con)
        disclosures = register._audit_disclosures(con, anchor[0] if anchor is not None else None)
        if exact_snapshot:
            require(disclosures["legacy"] == 0 and disclosures["audit_bound"] == disclosures["checkpoint_bound"],
                    "FORECAST_REPLAY_CHECKPOINT_DISCLOSURES")
        actor = issue["forecaster"]
        actor_key = trust.issuers[actor]["public_key"]
        require(entry and entry[:3] == (actor, actor_key, release_order) and disclosed <= set(decode(entry[3])),
                "FORECAST_REPLAY_DISCLOSURE_RECORD")
        if inspected and profile.name == "planned_reading":
            _source_disclosures(con, actor, actor_key, update=False, issue_order=issue_order, issue_time=issue["issue_time"])
            if disclosures["legacy"] == 0 and (anchor is None or disclosures["checkpoint_bound"] == disclosures["audit_bound"]):
                disclosures["prior_observation_scope"] = "RETAINED_RECOGNIZED_DOCUMENTS_IN_SOURCE_VALIDATION_RELEASES"
        require(not register._prior_exposure(con, actor, actor_key, disclosed | issued_ids,
                                             issue_order=issue_order, issue_time=issue["issue_time"]),
                "FORECAST_TARGET_ALREADY_DISCLOSED")

    require(canonical(profile.prepare(plan, frozen)) == prediction, profile.error("FIT_CHANGED"))
    result = profile.evaluate(plan, receipt, frozen, native, sources[native])
    outcome = _outcome(profile, issue, key, receipt, result, selected, native, release_time, recorded)
    require(canonical(outcome) == retained, profile.error("VALIDATION_CONFLICT"))
    proof = None
    if installation is not None:
        require(profile.checkable(result), profile.error("NATIVE_REPLAY_UNRESOLVED"))
        proof = profile.certify(plan, receipt, frozen, native, sources[native], result, installation, proof_path,
                                budget=budget)
    return {**_response(outcome, validation_receipt, trust, proof), "recorder_replay": {
        **snapshot, "issue_event": issue_order, "release_event": release_order, "validation_event": validated,
        "expected_audit_head": expected_audit_head, "disclosures": disclosures,
    }}
