"""Prospective validation of one frozen, source-computed whole-trap mass forecast."""
from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import calibrated_basin_charge as basin, joint_chronology as dates, reservoir_charge, tectonic_basin_charge as tectonic
from ..language.v1.api import run_workflow
from . import forecast_register as register
from .database import append_event

FORMAT = "scicert-prospective-tectonic-basin-issue/1"
SUPPORT = "scicert-prospective-trap-inventory-support/1"
READING = "scicert-native-whole-trap-inventory/1"
RELEASE = "scicert-trap-inventory-release/1"
QUANTITY = "whole-trap-retained-petroleum-mass-at-stage-end"
KG = {"g": Fraction(1,1000), "kg": Fraction(1), "t": Fraction(1000)}
SCOPE = ("quantity","receiver","formation","trap","checkpoint","chronology","measurement_method","collection","sample","family","unit")
PLAN = {"format","study","source","request","binding","support","maximum_brier_loss","issue_time",*register.ROLES}


def _raw(materials, key):
    require(register._pin(key), "BASIN_FORECAST_ORIGINAL")
    raw = materials.get(key)
    require(type(raw) is bytes and raw_digest(raw) == key, "BASIN_FORECAST_ORIGINAL")
    return raw


def _plan(plan):
    require(type(plan) is dict and plan.keys() == PLAN and plan["format"] == FORMAT and
            all(register._pin(plan[k]) for k in ("study","source","request","support")) and
            type(plan["issue_time"]) is int and plan["issue_time"] >= 0 and
            all(type(plan[k]) is str and plan[k] and plan[k] == plan[k].strip() for k in register.ROLES),
            "BASIN_FORECAST_PLAN")
    dates._id(plan["binding"])
    require(0 <= dates._number(plan["maximum_brier_loss"]) <= 1, "BASIN_FORECAST_SCORE_RULE")


def _issue(raw):
    issue = decode(raw)
    require(type(issue) is dict and register._pin(issue.get("prediction")) and canonical(issue) == raw, "BASIN_FORECAST_ISSUE")
    plan = {k:v for k,v in issue.items() if k != "prediction"}
    _plan(plan)
    return issue, plan


def adoption_statement(issue):
    """The independent reviewer adopts these source, model, data and scoring choices before release."""
    return {"format":"scicert-basin-input-release-and-adoption/1","issue":raw_digest(canonical(issue)),
            "scope":"original prior, reconstruction, chronology, fossil calibration, thermal and transport releases, target and score"}


def _family_ids(report, doc):
    # Include held-aside and unused families from those original scientific studies as well.
    request = doc(report["thermal_request"])
    chronology = doc(request["chronology"])
    study = doc(doc(report["basin_law"])["proxy_request"])
    calibration = doc(doc(report["calibrated_history"])["calibration_plan"])
    routing = report["tectonic_conditioning"]
    rows = (request["observations"] + chronology["events"] + study["observations"] + calibration["trials"] +
            routing["marker_observations"] + list(routing["tracer_calibration"].values()))
    return {r["family"] for r in rows} | {doc(r["source"])["location"]["family"] for r in chronology["controls"]}


def prepare(plan, materials):
    """Compute the exact receipt to sign. freeze_basin independently repeats this operation."""
    _plan(plan)
    def doc(key):
        return decode(_raw(materials,key), dates.LIMITS)

    request = _raw(materials,plan["request"])
    selection = doc(plan["request"])
    require(type(selection) is dict and selection.get("format") == tectonic.REQUEST, "BASIN_FORECAST_REQUEST")
    inner = doc(selection.get("basin_request"))
    require(type(inner) is dict and "heldout_observation" in inner and inner["heldout_observation"] is None,
            "BASIN_FORECAST_OUTCOME_IN_ISSUE")
    # Discover the science closure without exposing unrelated caller attachments to the source interpreter.
    original = tectonic.evaluate(request,adopted_digest=plan["request"],attachments=materials)
    inventory = original["originals"]
    files = {key:_raw(materials,key) for key in inventory}
    binding = plan["binding"]
    execution = run_workflow(_raw(materials,plan["source"]), requests={binding:request}, attachments=files)
    layers = execution["layers"]
    require(layers["verify"]["status"] == "VERIFICATION_COMPLETED" and layers["replay"]["status"] == "REPLAYED",
            "BASIN_FORECAST_SOURCE_EXECUTION")
    results = execution["evidence"]["verification"]["results"]
    require(results.keys() == {binding} and results[binding].get("tectonic_basin_charge") == original,
            "BASIN_FORECAST_SELECTED_BINDING")
    support = doc(plan["support"])
    require(type(support) is dict and support.keys() == {"format",*SCOPE} and support["format"] == SUPPORT and
            support["quantity"] == QUANTITY and type(support["unit"]) is str and support["unit"] in KG and
            all(support[k] == original[k] for k in ("receiver","formation","trap","checkpoint")) and
            support["chronology"] == original["shared_chronology"] and
            support["measurement_method"] == doc(original["receiver"])["measurement_method"], "BASIN_FORECAST_SUPPORT")
    dates._id(support["sample"])
    family = dates._id(support["family"])
    source_families = _family_ids(original,doc)
    require(family not in source_families and support["collection"] not in set(files) | {plan["source"],plan["support"],plan["request"]},
            "BASIN_FORECAST_FAMILY_REUSE")
    _raw(materials,support["collection"])
    location = original["receiver_location"]
    physical = {k:location[k] for k in ("frame","latitude_deg","longitude_deg")}
    physical.update({k:support[k] for k in ("quantity","formation","trap","checkpoint")})
    identities = {plan["support"],support["collection"],family,raw_digest(canonical(physical))}
    require(plan["source"] not in files and plan["support"] not in files, "BASIN_FORECAST_ROLE_REUSE")
    parents = sorted({*inventory,plan["source"],plan["request"],plan["support"],support["collection"]})
    return {"format":"scicert-source-tectonic-basin-prediction/1","study":plan["study"],"binding":binding,
            "source":plan["source"],"request":plan["request"],"support":plan["support"],"originals":parents,
            "workflow":raw_digest(canonical(execution)),"scientific_result":raw_digest(canonical(original)),
            "target_identities":sorted(identities),"source_families":sorted(source_families),
            "threshold_kg":original["threshold_kg"],"calibration_risk":original["risk"],
            "forecast_status":original["status"],"posterior_outer":original["posterior_outer"]}


def _authority(issue, adoption, forecast, trust, now, max_age):
    return register._reviewed_source_authority(issue, adoption_statement(issue), adoption, forecast,
                                                trust, now, max_age, "BASIN_FORECAST_CUSTODY")


def _schema(con):
    con.execute("""CREATE TABLE IF NOT EXISTS basin_forecast_bytes(
                issue_id TEXT NOT NULL REFERENCES forecast_issues(issue_id), pin TEXT NOT NULL, data BLOB NOT NULL,
                PRIMARY KEY(issue_id,pin))""")
    con.execute("""CREATE TABLE IF NOT EXISTS basin_forecast_custody(
                issue_id TEXT PRIMARY KEY REFERENCES forecast_issues(issue_id), keys BLOB NOT NULL)""")


def _save(con, key, pin, raw):
    require(raw_digest(raw) == pin, "BASIN_FORECAST_STORED_IDENTITY")
    con.execute("INSERT OR IGNORE INTO basin_forecast_bytes VALUES (?,?,?)",(key,pin,raw))


def _get(con, key, pin):
    row = con.execute("SELECT data FROM basin_forecast_bytes WHERE issue_id=? AND pin=?", (key,pin)).fetchone()
    require(row is not None and type(row[0]) is bytes and raw_digest(row[0]) == pin, "BASIN_FORECAST_STORED_IDENTITY")
    return row[0]


def freeze(db, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age):
    issue, plan = _issue(raw)
    require(now == issue["issue_time"], "FORECAST_ISSUE_CLOCK")
    sigs = _authority(issue,(adoption_envelope,materials),(forecast_envelope,materials),trust,now,max_age)
    receipt = prepare(plan,materials)
    prediction = canonical(receipt)
    require(raw_digest(prediction) == issue["prediction"], "BASIN_FORECAST_PREDICTION_CHANGED")
    known = set(receipt["originals"]) | set(receipt["target_identities"]) | set(receipt["source_families"])
    register._current(known,trust)
    key = raw_digest(raw)
    record = (key,issue["study"],raw,now,*sigs)
    custody_keys = canonical({k:trust.issuers[issue[k]]["public_key"] for k in register.ROLES})
    with db.transaction() as con:
        _schema(con)
        old = con.execute("SELECT * FROM forecast_issues WHERE study=?", (issue["study"],)).fetchone()
        if old is not None:
            require(old == record, "FORECAST_STUDY_ALREADY_ISSUED")
            require(con.execute("SELECT keys FROM basin_forecast_custody WHERE issue_id=?",(key,)).fetchone() == (custody_keys,),
                    "BASIN_FORECAST_CUSTODY")
            return key
        register._recover_history(con,materials,trust)
        require(not register._prior_exposure(con,issue["forecaster"],trust.issuers[issue["forecaster"]]["public_key"],known),
                "FORECAST_TARGET_ALREADY_DISCLOSED")
        con.execute("INSERT INTO forecast_issues VALUES (?,?,?,?,?,?,?,?,?,?)",record)
        con.execute("INSERT INTO basin_forecast_custody VALUES (?,?)",(key,custody_keys))
        _save(con,key,issue["prediction"],prediction)
        for pin in receipt["originals"]:
            _save(con,key,pin,_raw(materials,pin))
        append_event(con,"forecast_issue",{"study":issue["study"],"issue":key,"at":now})
    return key


def _release(raw, key):
    doc = decode(raw,dates.LIMITS)
    require(type(doc) is dict and doc.keys() == {"format","issue","native_acquisition","upstream"} and
            doc["format"] == RELEASE and doc["issue"] == key and canonical(doc) == raw and
            register._pin(doc["native_acquisition"]) and type(doc["upstream"]) is list and len(doc["upstream"]) <= 32 and
            all(register._pin(p) for p in doc["upstream"]) and
            len(set(doc["upstream"]) | {doc["native_acquisition"]}) == 1+len(doc["upstream"]), "BASIN_FORECAST_RELEASE")
    return doc


def disclosure_ids(con, key, issue, release_pin):
    """Reconstruct an exposure index from stored bytes, including unsuccessful releases."""
    receipt = decode(_get(con,key,issue["prediction"]))
    released = _release(_get(con,key,release_pin),key)
    return set(receipt["target_identities"]) | {release_pin, released["native_acquisition"], *released["upstream"]}


def _score_native(raw, support, support_pin, receipt, ceiling):
    reading = decode(raw,dates.LIMITS)
    require(type(reading) is dict and reading.keys() == {"format","support","partition","state","mass_interval",*SCOPE}
            and reading["format"] == READING and reading["partition"] == "heldout" and reading["support"] == support_pin
            and all(reading[k] == support[k] for k in SCOPE), "BASIN_FORECAST_MEASUREMENT_SUPPORT")
    state = reading["state"]
    score = {"decision":"OUTCOME_UNAVAILABLE","possible_binary_outcomes":[],"brier_loss_outer":None}
    normalized = None
    if state == "missing":
        require(reading["mass_interval"] is None, "BASIN_FORECAST_MISSING_MEASUREMENT")
    else:
        require(state == "bounded", "BASIN_FORECAST_MEASUREMENT_STATE")
        interval = reservoir_charge._bounded(reading["mass_interval"])
        normalized = dates._wire([v*KG[support["unit"]] for v in interval])
        threshold_native = dates._number(receipt["threshold_kg"])/KG[support["unit"]]
        scored = basin._score({**reading,"interval":reading["mass_interval"]},threshold_native,receipt["posterior_outer"])
        score.update(scored)
        decision = "FORECAST_UNRESOLVED"
        if scored["brier_loss_outer"]:
            lo,hi = map(Fraction,scored["brier_loss_outer"])
            decision = "WITHIN_REGISTERED_LOSS" if hi <= ceiling else "EXCEEDS_REGISTERED_LOSS" if lo > ceiling else "LOSS_UNRESOLVED"
        score["decision"] = decision
    return {**score,"original_mass_interval":reading["mass_interval"],"unit":support["unit"],"mass_interval_kg":normalized}


def score(db, issue_digest, request, release_envelope, materials, *, trust, now, max_age):
    require(register._pin(issue_digest), "FORECAST_ISSUE_PIN")
    with db.transaction() as con:
        record = con.execute("SELECT * FROM forecast_issues WHERE issue_id=?", (issue_digest,)).fetchone()
        require(record and raw_digest(record[2]) == issue_digest, "FORECAST_ISSUE_UNKNOWN")
        issue, plan = _issue(record[2])
        require((issue["study"],issue["issue_time"]) == (record[1],record[3]), "FORECAST_ISSUE_RECORD")
        register._access(trust,now,max_age,issue)
        keys = con.execute("SELECT keys FROM basin_forecast_custody WHERE issue_id=?",(issue_digest,)).fetchone()
        require(keys and decode(keys[0]) == {k:trust.issuers[issue[k]]["public_key"] for k in register.ROLES}, "BASIN_FORECAST_CUSTODY")
        prediction = _get(con,issue_digest,issue["prediction"])
        receipt = decode(prediction)
        frozen = {pin:_get(con,issue_digest,pin) for pin in receipt["originals"]}
    selected = raw_digest(request)
    release = _release(request,issue_digest)
    native = release["native_acquisition"]
    envelope = register._signed(register.statement(issue,"outcomes",request=selected,measurement=native),release_envelope,
                                materials,issue["measurement_custodian"],"origin",now,trust)
    require(issue["issue_time"] < release_envelope["issued_at"] <= now, "FORECAST_RELEASE_ORDER")
    source_ids = {native,*release["upstream"]}
    actor = issue["forecaster"]
    actor_key = trust.issuers[actor]["public_key"]
    with db.transaction() as con:
        register._recover_history(con,materials,trust)
        old = con.execute("SELECT request,envelope,body,signature,recorded_at FROM forecast_releases WHERE issue_id=?",
                          (issue_digest,)).fetchone()
        recorded = now if old is None else old[4]
        if old is None:
            con.execute("INSERT INTO forecast_releases VALUES (?,?,?,?,?,?)",(issue_digest,selected,*envelope,now))
            _save(con,issue_digest,selected,request)
            append_event(con,"forecast_release",{"issue":issue_digest,"request":selected,"at":now})
        else:
            require(old[:4] == (selected,*envelope) and recorded <= now, "FORECAST_RELEASE_CONFLICT")
        identities = disclosure_ids(con,issue_digest,issue,selected)
        order = register._event_sequence(con,"forecast_issue",issue_digest)
        exposure_ids = identities | set(frozen) | set(receipt["source_families"])
        exposed = register._prior_exposure(con,actor,actor_key,exposure_ids,issue_order=order,issue_time=issue["issue_time"])
        register._remember(con,issue_digest,actor,actor_key,register._event_sequence(con,"forecast_release",issue_digest),identities)
    # A bad, missing, withdrawn, or previously used release consumes the registered target, too.
    _authority(issue,register._unpack(record[4:7]),register._unpack(record[7:]),trust,now,max_age)
    register._current(set(frozen) | set(receipt["target_identities"]) | set(receipt["source_families"]),trust)
    register._current(identities,trust)
    require(not exposed, "FORECAST_TARGET_ALREADY_DISCLOSED")
    require(source_ids.isdisjoint(frozen), "BASIN_FORECAST_OUTCOME_IN_ISSUE")
    require(canonical(prepare(plan,frozen)) == prediction, "BASIN_FORECAST_PREDICTION_CHANGED")
    # Archive every available authentic byte even when a companion source is
    # missing or the signed acquisition subsequently fails scientific checks.
    missing = None
    with db.transaction() as con:
        for pin in sorted(source_ids):
            try:
                data = _raw(materials,pin) if pin in materials else _get(con,issue_digest,pin)
                _save(con,issue_digest,pin,data)
            except VerificationError as error:
                missing = error
    if missing:
        raise missing
    with db.transaction() as con:
        # Source replay can overlap a custodian recording an earlier signed disclosure.
        # Recheck inside the transaction that publishes the score.
        require(not register._prior_exposure(con,actor,actor_key,exposure_ids,issue_order=order,
                                             issue_time=issue["issue_time"]), "FORECAST_TARGET_ALREADY_DISCLOSED")
        support = decode(frozen[plan["support"]],dates.LIMITS)
        validation = _score_native(_get(con,issue_digest,native),support,plan["support"],receipt,dates._number(plan["maximum_brier_loss"]))
        outcome = {"format":"scicert-prospective-trap-validation/1","issue":issue_digest,"registered_prediction":issue["prediction"],
                   "study":issue["study"],"support":support,"release":selected,"native_acquisition":native,
                   "input_adoption_time":decode(record[4])["issued_at"],"forecast_issue_time":issue["issue_time"],
                   "attested_first_outcome_release":release_envelope["issued_at"],"recorded_release":recorded,
                   "forecast_status":receipt["forecast_status"],"posterior_outer":receipt["posterior_outer"],"threshold_kg":receipt["threshold_kg"],
                   "maximum_brier_loss":plan["maximum_brier_loss"],"calibration_risk":receipt["calibration_risk"],**validation,
                   "scope":"one preselected whole-trap threshold and bounded mass acquisition, conditional on registered measurement and model premises",
                   "unrecorded_access_excluded":False,"cross_study_selection_risk_controlled":False,
                   "reservoir_presence_established":False,"promotion_authorized":False}
        encoded = canonical(outcome)
        pin = raw_digest(encoded)
        prior = con.execute("SELECT payload FROM audit WHERE kind='basin_forecast_score' AND json_extract(CAST(payload AS TEXT),'$.issue')=?",
                            (issue_digest,)).fetchone()
        if prior:
            require(decode(prior[0])["score"] == pin and _get(con,issue_digest,pin) == encoded, "BASIN_FORECAST_SCORE_CONFLICT")
        else:
            _save(con,issue_digest,pin,encoded)
            append_event(con,"basin_forecast_score",{"issue":issue_digest,"score":pin})
    return {**outcome,"score_receipt":pin,"trust_snapshot":trust.identity()}
