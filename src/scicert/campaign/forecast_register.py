"""Prospective issuance and separately attested outcome release for source forecasts.

All times here refer to host recording and publication, independently of the
physical time coordinates of the measurements. The store and its clock belong
to the verifier. The current trust snapshot is supplied again on every use.
"""
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence import block_conformal as bc, executed_block_conformal as model
from scicert.evidence.attestations import attachment_bytes, verify_attestation
from scicert.policy.trust_snapshot import TrustSnapshot

from .database import Database, append_event

FORMAT = "scicert-forecast-issue/1"
PINS = ("protocol_digest", "forecasts_digest", "features_digest", "model_digest", "configuration_digest")
ROLES = ("feature_custodian", "forecaster", "measurement_custodian")


def statement(issue, phase, *, request=None, measurement=None):
    """Return the exact payload for the existing origin or commitment signature."""
    if phase == "features":
        return {"format":"scicert-feature-publication/1", "study":issue["study"],
                "features":issue["features_digest"], "configuration":issue["configuration_digest"]}
    pin = raw_digest(canonical(issue))
    if phase == "forecast":
        return {"format":"scicert-forecast-commitment/1", "issue":pin}
    require(phase == "outcomes" and _pin(request) and _pin(measurement), "FORECAST_RELEASE_FIELDS")
    return {"format":"scicert-first-outcome-release-to-forecaster/1", "issue":pin,
            "measurement_manifest":measurement, "validation_request":request}


def _pin(value):
    return type(value) is str and bc.DIGEST.fullmatch(value) is not None


def _issue(raw):
    issue = decode(raw)
    require(type(issue) is dict and set(issue) == {"format","study","issue_time",*ROLES,*PINS}
            and issue["format"] == FORMAT and canonical(issue) == raw, "FORECAST_ISSUE_FIELDS")
    require(_pin(issue["study"]) and all(_pin(issue[k]) for k in PINS)
            and type(issue["issue_time"]) is int and issue["issue_time"] >= 0
            and all(type(issue[k]) is str and issue[k].strip() == issue[k] and issue[k] for k in ROLES),
            "FORECAST_ISSUE_FIELDS")
    return issue


def _access(trust, now, max_age, issue):
    require(isinstance(trust,TrustSnapshot) and trust.fresh(now,max_age), "FORECAST_TRUST_STALE")
    issuers = trust.issuers
    require(all(issue[k] in issuers for k in ROLES), "FORECAST_ISSUERS")
    key = issuers[issue["forecaster"]]["public_key"]
    require(all(issuers[issue[k]]["public_key"] != key for k in ("feature_custodian","measurement_custodian")),
            "FORECAST_CUSTODY_SEPARATION")


def _current(ids, trust):
    require(set(ids).isdisjoint(trust.withdrawn | trust.advisories), "FORECAST_AUTHORITY_WITHDRAWN")


def _signed(statement_, envelope, attachments, signer, purpose, now, trust):
    subject = raw_digest(canonical(statement_))
    require(type(envelope) is dict and envelope.get("signer_id") == signer, "FORECAST_SIGNER")
    require(all(type(envelope.get(role)) is dict and _pin(envelope[role].get("sha256"))
                for role in ("payload","signature")), "FORECAST_SIGNATURE_FIELDS")
    body = verify_attestation(envelope,attachments,trust.issuers,subject=subject,purpose=purpose,
                              evaluation_time=now,withdrawn=trust.withdrawn | trust.advisories)
    require(body == statement_, "FORECAST_SIGNED_STATEMENT")
    _current((raw_digest(canonical(envelope)),),trust)
    return canonical(envelope), attachment_bytes(envelope["payload"],attachments), attachment_bytes(envelope["signature"],attachments)


def _unpack(record):
    envelope = decode(record[0])
    return envelope, {envelope["payload"]["sha256"]:record[1],envelope["signature"]["sha256"]:record[2]}


def _reviewed_source_authority(issue, adopted_statement, adoption, forecast, trust, now, max_age, custody_error):
    _access(trust, now, max_age, issue)
    require(len({trust.issuers[issue[k]]["public_key"] for k in ROLES}) == 3, custody_error)
    first = _signed(adopted_statement, *adoption, issue["feature_custodian"], "review", now, trust)
    second = _signed(statement(issue, "forecast"), *forecast, issue["forecaster"], "protocol-commitment", now, trust)
    require(adoption[0]["issued_at"] <= issue["issue_time"] == forecast[0]["issued_at"], "FORECAST_ISSUE_ORDER")
    _current([issue["study"], issue["prediction"], raw_digest(canonical(issue))], trust)
    return first + second


def _inventory(issue, materials):
    """Read the full forecast-side closure at issue, without an outcome locator."""
    def original(pin):
        require(_pin(pin) and type(materials.get(pin)) is bytes and raw_digest(materials[pin]) == pin,
                "FORECAST_ISSUE_ORIGINAL")
        return materials[pin]
    protocol, forecasts, config = (decode(original(issue[k]),bc.LIMITS) for k in
                                  ("protocol_digest","forecasts_digest","configuration_digest"))
    require(all(type(doc) is dict for doc in (protocol,forecasts,config))
            and protocol.get("format") == bc.PROTOCOL and forecasts.get("format") == bc.FORECASTS
            and config.get("format") == model.CONFIGURATION and forecasts.get("protocol_digest") == issue["protocol_digest"]
            and all(doc.get(k) == issue[k + "_digest"] for doc in (protocol,forecasts) for k in ("model","configuration"))
            and config.get("features_digest") == issue["features_digest"]
            and config.get("model") == issue["model_digest"] and config.get("target") == protocol.get("target"), "FORECAST_ISSUE_BINDING")
    require(type(config.get("imports")) is list and type(protocol.get("fit_inputs")) is list, "FORECAST_ISSUE_BINDING")
    pins = {issue[k] for k in PINS}
    for pin in [forecasts.get("table"), *config["imports"], *(row.get("source") if type(row) is dict else None for row in protocol["fit_inputs"])]:
        original(pin)
        pins.add(pin)
    for pin in pins:
        original(pin)
    require(type(protocol.get("blocks")) is list, "FORECAST_ISSUE_BINDING")
    _, families = bc._roster(protocol)
    return pins, families


def _event_sequence(con, event, issue):
    row = con.execute("SELECT seq FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.issue')=?",
                      (event, issue)).fetchone()
    require(row is not None, "FORECAST_EVENT_MISSING")
    return row[0]


_DISCLOSURE_EVENT = "forecast_disclosure"
_DISCLOSURE_ERROR = "FORECAST_REPLAY_DISCLOSURE_INDEX"


def _release_signature_pin(blobs):
    require(blobs is not None and len(blobs) == 3 and all(type(blob) is bytes for blob in blobs), _DISCLOSURE_ERROR)
    return raw_digest(canonical([raw_digest(blob) for blob in blobs]))


def _disclosure_payload(issue_id, actor, public_key, seq, ids, signature):
    return {"issue": issue_id, "actor": actor, "public_key": public_key, "release_event": seq,
            "original_ids": sorted(ids), "signed_release": signature}


def _read_disclosure(raw):
    state = decode(raw)
    require(type(state) is dict and set(state) == {"issue", "actor", "public_key", "release_event",
                                                   "original_ids", "signed_release"}, _DISCLOSURE_ERROR)
    ids = state["original_ids"]
    require(_pin(state["issue"]) and type(state["release_event"]) is int and type(ids) is list
            and all(type(item) is str for item in ids) and ids == sorted(set(ids)), _DISCLOSURE_ERROR)
    return state


def _disclosure_state(con, issue_id):
    row = con.execute("""
        SELECT payload FROM audit WHERE kind=? AND json_extract(CAST(payload AS TEXT),'$.issue')=?
        ORDER BY seq DESC LIMIT 1
    """, (_DISCLOSURE_EVENT, issue_id)).fetchone()
    return _read_disclosure(row[0]) if row else None


def _remember(con, issue_id, actor, public_key, seq, identities, *, track_new=True):
    # A retry may supply a measurement manifest missing on the first attempt.
    old = con.execute("SELECT actor,public_key,seq,original_ids FROM forecast_disclosures WHERE issue_id=?",
                      (issue_id,)).fetchone()
    previous = _disclosure_state(con, issue_id)
    if old:
        actor, public_key, seq, old_ids = old
        identities = set(identities) | set(decode(old_ids))
    if previous is not None or (track_new and old is None):
        release = con.execute("SELECT envelope,body,signature FROM forecast_releases WHERE issue_id=?",
                              (issue_id,)).fetchone()
        signature = _release_signature_pin(release)
        if previous is not None:
            expected = _disclosure_payload(issue_id, actor, public_key, seq, previous["original_ids"], signature)
            require(expected == previous and (old is None or canonical(previous["original_ids"]) == old_ids),
                    _DISCLOSURE_ERROR)
            identities = set(identities) | set(previous["original_ids"])
        payload = _disclosure_payload(issue_id, actor, public_key, seq, identities, signature)
        if payload != previous:
            append_event(con, _DISCLOSURE_EVENT, payload)
    con.execute("""INSERT INTO forecast_disclosures VALUES (?,?,?,?,?)
                   ON CONFLICT(issue_id) DO UPDATE SET original_ids=excluded.original_ids""",
                (issue_id, actor, public_key, seq, canonical(sorted(identities))))


def _audit_disclosures(con, checkpoint):
    rows = con.execute("""
        SELECT a.seq,a.payload,r.issue_id,d.actor,d.public_key,d.seq,d.original_ids,r.envelope,r.body,r.signature
        FROM audit a
        LEFT JOIN forecast_releases r ON r.issue_id=json_extract(CAST(a.payload AS TEXT),'$.issue')
        LEFT JOIN forecast_disclosures d ON d.issue_id=r.issue_id
        WHERE a.kind=? ORDER BY a.seq
    """, (_DISCLOSURE_EVENT,))
    states = {}
    for seq, raw, key, actor, public_key, release, indexed, *signed in rows:
        state = _read_disclosure(raw)
        ids = state["original_ids"]
        require(key == state["issue"] and release is not None and release < seq
                and state == _disclosure_payload(key, actor, public_key, release, ids, _release_signature_pin(signed)),
                _DISCLOSURE_ERROR)
        prior = states.get(key)
        identities = set(ids)
        require(prior is None or prior[1] < identities, _DISCLOSURE_ERROR)
        states[key] = (seq, identities, indexed)
    for _, ids, indexed in states.values():
        require(indexed == canonical(sorted(ids)), _DISCLOSURE_ERROR)
    count = con.execute("SELECT COUNT(*) FROM forecast_releases").fetchone()[0]
    return {"audit_bound": len(states), "legacy": count - len(states),
            "checkpoint_bound": sum(checkpoint is not None and seq <= checkpoint for seq, _, _ in states.values())}


def _recover_history(con, materials, trust):
    # Earlier databases kept the signed release body and protocol pin. Rebuild
    # the index from the original manifests when first using cross-study checks.
    for key, issue_raw, signed, envelope, payload, signature in con.execute("""
        SELECT i.issue_id,i.declaration,r.body,i.forecast_envelope,i.forecast_body,i.forecast_signature FROM forecast_releases r
        JOIN forecast_issues i USING(issue_id) LEFT JOIN forecast_disclosures d USING(issue_id)
        WHERE d.issue_id IS NULL""").fetchall():
        previous = _disclosure_state(con, key)
        if previous is not None:
            _remember(con, key, previous["actor"], previous["public_key"], previous["release_event"],
                      previous["original_ids"])
            continue
        from . import basin_forecast, planned_reading_validation, proxy_validation, stratigraphic_validation
        release = decode(signed)
        kind = decode(issue_raw).get("format")
        profiles = {p.FORMAT: p for p in (basin_forecast, planned_reading_validation, proxy_validation)}
        profiles[proxy_validation.ACCURACY_FORMAT] = proxy_validation
        profiles.update(dict.fromkeys(stratigraphic_validation._PROFILES, stratigraphic_validation))
        if kind in profiles:
            profile = profiles[kind]
            issue, _ = profile._issue(issue_raw)
            identities = profile.disclosure_ids(con, key, issue, release["validation_request"])
        else:
            issue = _issue(issue_raw)
            manifest = release["measurement_manifest"]
            docs = []
            for pin in (issue["protocol_digest"], manifest):
                raw = materials.get(pin)
                require(type(raw) is bytes and raw_digest(raw) == pin, "FORECAST_PRIOR_RELEASE_ORIGINAL_REQUIRED")
                docs.append(decode(raw,bc.LIMITS))
            _, families = bc._roster(docs[0])
            require(type(docs[1]) is dict and _pin(docs[1].get("table")), "FORECAST_OUTCOME_ORIGINAL")
            identities = families | {manifest,docs[1]["table"]}
        signer, materials_ = _unpack((envelope,payload,signature))
        public_key = None
        try:
            body = statement(issue,"forecast")
            verified = verify_attestation(signer,materials_,trust.issuers,subject=raw_digest(canonical(body)),
                                          purpose="protocol-commitment",evaluation_time=issue["issue_time"])
            if verified == body and signer["signer_id"] == issue["forecaster"]:
                public_key = trust.issuers[issue["forecaster"]]["public_key"]
        except VerificationError:
            # Key rotation can remove the old verification key. This exposure
            # still occurred, so an unidentified historic key matches all actors.
            pass
        _remember(con, key, issue["forecaster"], public_key, _event_sequence(con, "forecast_release", key),
                  identities, track_new=False)


def _prior_exposure(con, actor, public_key, identities, *, issue_order=None, issue_time=None):
    rows = con.execute("""SELECT d.seq,d.original_ids,r.envelope FROM forecast_disclosures d
                          JOIN forecast_releases r USING(issue_id)
                          WHERE actor=? OR public_key=? OR public_key IS NULL""",(actor,public_key))
    return any((issue_order is None or order < issue_order or
                issue_time is not None and decode(envelope)["issued_at"] <= issue_time)
               and not identities.isdisjoint(decode(raw)) for order,raw,envelope in rows)


class ForecastRegister(Database):
    """Record one immutable issue per externally selected study in this database."""

    def freeze_planned_reading(self, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age,
                               history_materials=None):
        """Record a signed coupled forecast and its planned sampling slots."""
        from . import planned_reading_validation as planned, source_validation
        return source_validation.freeze(planned._PROFILE, self, raw, adoption_envelope, forecast_envelope, materials,
                                        trust=trust, now=now, max_age=max_age, history_materials=history_materials)

    def validate_planned_reading(self, issue_digest, request, release_envelope, materials, *, trust, now, max_age,
                                 installation=None, proof_path=None):
        """Score the first signed acquisition against the frozen reading intervals."""
        from . import planned_reading_validation as planned, source_validation
        return source_validation.validate(planned._PROFILE, self, issue_digest, request, release_envelope, materials,
                                          trust=trust, now=now, max_age=max_age, installation=installation,
                                          proof_path=proof_path)

    def replay_planned_reading(self, issue_digest, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
                               installation=None, proof_path=None, exact_snapshot=False, budget=None):
        """Reconstruct the recorded issue, release, outcome and signed score from their originals."""
        from . import planned_reading_validation as planned, source_validation
        return source_validation.replay(planned._PROFILE, self, issue_digest, validation_receipt, trust=trust,
                                        now=now, max_age=max_age, expected_audit_head=expected_audit_head,
                                        installation=installation, proof_path=proof_path,
                                        exact_snapshot=exact_snapshot, budget=budget)

    def freeze_proxy(self, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age,
                     history_materials=None):
        """Record the original fitted model and predicted reading support before acquisition."""
        from . import proxy_validation
        return proxy_validation.freeze(self, raw, adoption_envelope, forecast_envelope, materials,
                                       trust=trust, now=now, max_age=max_age, history_materials=history_materials)

    def validate_proxy(self, issue_digest, request, release_envelope, materials, *, trust, now, max_age,
                       installation=None, proof_path=None):
        """Condition the frozen history on its first separately signed proxy reading."""
        from . import proxy_validation
        return proxy_validation.validate(self, issue_digest, request, release_envelope, materials,
                                         trust=trust, now=now, max_age=max_age, installation=installation,
                                         proof_path=proof_path)

    def replay_proxy(self, issue_digest, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
                     installation=None, proof_path=None, exact_snapshot=False, budget=None):
        """Revalidate an existing proxy result and optionally rebuild its original-input proof."""
        from . import proxy_validation
        return proxy_validation.replay(
            self, issue_digest, validation_receipt, trust=trust, now=now, max_age=max_age,
            expected_audit_head=expected_audit_head, installation=installation, proof_path=proof_path,
            exact_snapshot=exact_snapshot, budget=budget)

    def freeze_basin(self, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age):
        """Register a source-computed forecast and its independently approved basin inputs."""
        from . import basin_forecast
        return basin_forecast.freeze(self,raw,adoption_envelope,forecast_envelope,materials,trust=trust,now=now,max_age=max_age)

    def score_basin(self, issue_digest, request, release_envelope, materials, *, trust, now, max_age):
        """Reopen the frozen basin source and score its first attested whole-trap measurement."""
        from . import basin_forecast
        return basin_forecast.score(self,issue_digest,request,release_envelope,materials,trust=trust,now=now,max_age=max_age)

    def freeze_stratigraphy(self, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age,
                            history_materials=None):
        """Freeze the original fitted study and a preselected date or proxy acquisition."""
        from . import stratigraphic_validation
        return stratigraphic_validation.freeze(
            self, raw, adoption_envelope, forecast_envelope, materials, trust=trust, now=now, max_age=max_age,
            history_materials=history_materials)

    def validate_stratigraphy(self, issue_digest, request, release_envelope, materials, *, trust, now, max_age,
                             installation=None, proof_path=None):
        """Validate the first attested date or proxy reading with optional GeoLean replay."""
        from . import stratigraphic_validation
        return stratigraphic_validation.validate(
            self, issue_digest, request, release_envelope, materials, trust=trust, now=now, max_age=max_age,
            installation=installation, proof_path=proof_path)

    def replay_stratigraphy(self, issue_digest, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
                            installation=None, proof_path=None, exact_snapshot=False, budget=None):
        """Revalidate a recorded signed date or reading result from its retained originals."""
        from . import stratigraphic_validation
        return stratigraphic_validation.replay(
            self, issue_digest, validation_receipt, trust=trust, now=now, max_age=max_age,
            expected_audit_head=expected_audit_head, installation=installation, proof_path=proof_path,
            exact_snapshot=exact_snapshot, budget=budget)

    def __init__(self, path, *, read_only=False):
        super().__init__(path, read_only=read_only)
        if read_only:
            return
        with self.transaction() as con:
            con.execute("""CREATE TABLE IF NOT EXISTS forecast_issues(
                issue_id TEXT PRIMARY KEY, study TEXT NOT NULL UNIQUE, declaration BLOB NOT NULL, issued_at INTEGER NOT NULL,
                feature_envelope BLOB NOT NULL, feature_body BLOB NOT NULL, feature_signature BLOB NOT NULL,
                forecast_envelope BLOB NOT NULL, forecast_body BLOB NOT NULL, forecast_signature BLOB NOT NULL)""")
            con.execute("""CREATE TABLE IF NOT EXISTS forecast_releases(
                issue_id TEXT PRIMARY KEY REFERENCES forecast_issues(issue_id), request TEXT NOT NULL,
                envelope BLOB NOT NULL, body BLOB NOT NULL, signature BLOB NOT NULL, recorded_at INTEGER NOT NULL)""")
            con.execute("""CREATE TABLE IF NOT EXISTS forecast_disclosures(
                issue_id TEXT PRIMARY KEY REFERENCES forecast_releases(issue_id), actor TEXT NOT NULL,
                public_key TEXT, seq INTEGER NOT NULL, original_ids BLOB NOT NULL)""")
            con.execute("""CREATE TABLE IF NOT EXISTS flood_forecast_custody(
                issue_id TEXT PRIMARY KEY REFERENCES forecast_issues(issue_id), keys BLOB NOT NULL,
                pins BLOB NOT NULL)""")

    def _issue_authority(self, issue, feature, forecast, trust, now, max_age):
        _access(trust,now,max_age,issue)
        _current([issue["study"],raw_digest(canonical(issue)),*(issue[k] for k in PINS)],trust)
        feature_e, files = feature
        forecast_e, forecast_files = forecast
        first = _signed(statement(issue,"features"),feature_e,files,issue["feature_custodian"],"origin",now,trust)
        second = _signed(statement(issue,"forecast"),forecast_e,forecast_files,issue["forecaster"],"protocol-commitment",now,trust)
        require(feature_e["issued_at"] <= issue["issue_time"] == forecast_e["issued_at"], "FORECAST_ISSUE_ORDER")
        return first + second

    def freeze(self, raw, feature_envelope, forecast_envelope, materials, *, trust, now, max_age):
        issue = _issue(raw)
        require(now == issue["issue_time"], "FORECAST_ISSUE_CLOCK")
        signatures = self._issue_authority(issue,(feature_envelope,materials),(forecast_envelope,materials),trust,now,max_age)
        pins, families = _inventory(issue,materials)
        _current(pins | families,trust)
        key = raw_digest(raw)
        record = (key,issue["study"],raw,now,*signatures)
        with self.transaction() as con:
            old = con.execute("SELECT * FROM forecast_issues WHERE study=?", (issue["study"],)).fetchone()
            if old is None:
                _recover_history(con,materials,trust)
                public_key = trust.issuers[issue["forecaster"]]["public_key"]
                require(not _prior_exposure(con,issue["forecaster"],public_key,families), "FORECAST_TARGET_ALREADY_DISCLOSED")
                con.execute("INSERT INTO forecast_issues VALUES (?,?,?,?,?,?,?,?,?,?)",record)
                append_event(con,"forecast_issue",{"study":issue["study"],"issue":key,"at":now})
            else:
                require(old == record, "FORECAST_STUDY_ALREADY_ISSUED")
        return key

    def score(self, issue_digest, request, release_envelope, materials, *, trust, now, max_age):
        require(_pin(issue_digest), "FORECAST_ISSUE_PIN")
        with self.transaction() as con:
            record = con.execute("SELECT * FROM forecast_issues WHERE issue_id=?", (issue_digest,)).fetchone()
        require(record is not None and raw_digest(record[2]) == issue_digest, "FORECAST_ISSUE_UNKNOWN")
        issue = _issue(record[2])
        require((issue["study"],issue["issue_time"]) == (record[1],record[3]), "FORECAST_ISSUE_RECORD")
        self._issue_authority(issue,_unpack(record[4:7]),_unpack(record[7:]),trust,now,max_age)
        pins, families = _inventory(issue,materials)
        validation = decode(request,bc.LIMITS)
        require(type(validation) is dict and validation.get("format") == model.REQUEST
                and all(validation.get(k) == issue[k] for k in PINS), "FORECAST_CHANGED_AFTER_ISSUE")
        selected, measured = raw_digest(request), validation.get("measurements_digest")
        release = _signed(statement(issue,"outcomes",request=selected,measurement=measured),release_envelope,
                          materials,issue["measurement_custodian"],"origin",now,trust)
        release_time = release_envelope["issued_at"]
        require(issue["issue_time"] < release_time <= now, "FORECAST_RELEASE_ORDER")
        _current((*pins,*families,selected,measured,validation.get("calibration_request")),trust)
        actor = issue["forecaster"]
        actor_key = trust.issuers[actor]["public_key"]
        # Record the first signed disclosure before opening the outcome data.
        # Invalid files or a poor result cannot free this study for a different release.
        with self.transaction() as con:
            _recover_history(con,materials,trust)
            old = con.execute("SELECT request,envelope,body,signature,recorded_at FROM forecast_releases WHERE issue_id=?",
                              (issue_digest,)).fetchone()
            if old is None:
                recorded = now
                con.execute("INSERT INTO forecast_releases VALUES (?,?,?,?,?,?)",(issue_digest,selected,*release,recorded))
                append_event(con,"forecast_release",{"issue":issue_digest,"request":selected,"at":recorded})
            else:
                require(old[:4] == (selected,*release) and old[4] <= now, "FORECAST_RELEASE_CONFLICT")
                recorded = old[4]
            release_order = _event_sequence(con,"forecast_release",issue_digest)
            known = families | {measured}
            manifest_error = None
            try:
                raw = materials.get(measured)
                require(type(raw) is bytes and raw_digest(raw) == measured, "FORECAST_OUTCOME_ORIGINAL")
                measure_doc = decode(raw,bc.LIMITS)
                require(type(measure_doc) is dict and _pin(measure_doc.get("table")), "FORECAST_OUTCOME_ORIGINAL")
                known.add(measure_doc["table"])
            except VerificationError as error:
                manifest_error = error
            issue_order = _event_sequence(con,"forecast_issue",issue_digest)
            exposed = _prior_exposure(con,actor,actor_key,known,issue_order=issue_order,issue_time=issue["issue_time"])
            _remember(con,issue_digest,actor,actor_key,release_order,known)
        if manifest_error is not None:
            raise manifest_error
        require(not exposed, "FORECAST_TARGET_ALREADY_DISCLOSED")
        _current([measure_doc["table"]],trust)
        require(pins.isdisjoint({measured,measure_doc["table"]}), "FORECAST_OUTCOME_IN_ISSUE")
        fields = {k:validation.get(k) for k in model.KEYS}
        assessment = model.evaluate(fields,materials,request)
        with self.transaction() as con:
            require(not _prior_exposure(con,actor,actor_key,known,issue_order=issue_order,issue_time=issue["issue_time"]),
                    "FORECAST_TARGET_ALREADY_DISCLOSED")
        return {"issue":issue_digest,"study":issue["study"],"issue_time":issue["issue_time"],
                "feature_publication":decode(record[4])["issued_at"],"attested_first_outcome_release":release_time,
                "recorded_release":recorded,"trust_snapshot":trust.identity(),"source_validation":assessment,
                "forecast_and_features_registered_before_attested_release":True,
                "unrecorded_access_excluded":False,"physical_independence_established":False}
