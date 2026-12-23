"""Reserve a signed fit and its sealed decision comparison before local training starts."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from . import decision_dataset, decision_fit, identification_promotion, owner_criterion, routed_interval_fit, sealed_observations, source_decision_study
from .database import append_event

FORMAT = "scicert-prospective-decision-study/1"
ADOPTION = "decision-study-adopted"
RESERVATION = "decision-study-fit-reserved"


def _exists(con, name):
    return con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (name,)).fetchone() is not None


def registered(con, campaign, baseline):
    if not _exists(con, "decision_studies"):
        return None
    row = con.execute("SELECT id FROM decision_studies WHERE campaign=? AND baseline=?", (campaign, baseline)).fetchone()
    return row[0] if row else None


def harness_spec(con, draft):
    """Return the two executable harness identities and thresholds from the exact fit's signed declaration."""
    key = draft.get("decision_study")
    require(registered(con, draft["campaign"], draft["pre"]) == key, "DECISION_STUDY_REQUIRED")
    if key is None:
        return None
    row = con.execute("SELECT declaration FROM decision_studies WHERE id=?", (key,)).fetchone()
    require(row is not None and raw_digest(row[0]) == key, "DECISION_STUDY_BINDING")
    doc = decode(row[0])
    require(doc["fit"] == {k: v for k, v in draft.items() if k not in ("attempt_id", "decision_study")}, "DECISION_STUDY_FIT_BINDING")
    return doc["evaluation"].get("decision_harnesses")


def check_holdout_reservation(con, p, holdout):
    owner = None
    if _exists(con, "decision_study_holdouts"):
        row = con.execute("SELECT study FROM decision_study_holdouts WHERE holdout=?", (holdout,)).fetchone()
        owner = row[0] if row else None
    if "decision_transfer" in p:
        require(owner is not None and owner == registered(con, p["campaign"], p["baseline"]), "DECISION_STUDY_HOLDOUT_RESERVATION")
    else:
        require(owner is None, "DECISION_STUDY_HOLDOUT_RESERVATION")


def _match_evaluation(con, key, p):
    row = con.execute("SELECT declaration FROM decision_studies WHERE id=?", (key,)).fetchone()
    require(row is not None and raw_digest(row[0]) == key and
            canonical(decode(row[0])["evaluation"]) == canonical({**p, "candidate": None}), "DECISION_STUDY_PROMOTION_BINDING")


def check_risk_enrollment(con, p):
    """A first-protocol risk allocation must leave the signed study executable."""
    key = registered(con, p["campaign"], p["baseline"])
    if key is not None:
        _match_evaluation(con, key, p)


def _available_roster(con, p):
    # Earlier finite risk allocations irrevocably bound their first evaluation,
    # even when no individual promotion protocol has been frozen yet.
    roster = {case["holdout"] for case in p["confirmation"]["cases"]}
    for (raw,) in con.execute("SELECT first_protocol FROM promotion_risk_members"):
        previous = decode(raw)
        require((previous["campaign"], previous["baseline"]) != (p["campaign"], p["baseline"]) and
                roster.isdisjoint(case["holdout"] for case in previous.get("confirmation", {}).get("cases", ())),
                "DECISION_STUDY_RISK_RESERVATION")
    if _exists(con, "science_future_families"):
        families = [case["family"] for case in p["decision_scoring"]["cases"]]
        require(not con.execute("SELECT 1 FROM science_future_families WHERE family IN (SELECT value FROM json_each(?)) LIMIT 1",
                                (canonical(families).decode("ascii"),)).fetchone(), "DECISION_STUDY_HOLDOUT_RESERVATION")


def _declaration(raw):
    # A version 2 envelope retains the original modules in printable hex chunks.
    from ..language.v1.modules import MAX_TOTAL_BYTES
    require(type(raw) is bytes and len(raw) <= 3 * MAX_TOTAL_BYTES + 524288, "DECISION_STUDY_BYTES")
    doc = decode(raw)
    require(type(doc) is dict and canonical(doc) == raw, "DECISION_STUDY_DECLARATION")
    if doc.get("format") == source_decision_study.FORMAT:
        require(set(doc) == {"format", "fit", "evaluation", "source_frame"}, "DECISION_STUDY_DECLARATION")
        source_decision_study.verify(doc)
    else:
        require(len(raw) <= 524288, "DECISION_STUDY_BYTES")
        require(doc.get("format") == FORMAT and set(doc) == {"format", "fit", "evaluation"}, "DECISION_STUDY_DECLARATION")
        require(type(doc["evaluation"]) is dict and "decision_frame_source" not in doc["evaluation"],
                "SOURCE_DECISION_PROTOCOL_BINDING")
    _fit_evaluation(doc)
    return doc


def _fit_evaluation(doc):
    from .promotion import _protocol
    from .trainer_updates import _draft
    fit = doc["fit"]
    require(type(fit) is dict and not {"decision_study", "attempt_id"}.intersection(fit)
            and fit.get("fit_replay") == decision_fit.PROFILE, "DECISION_STUDY_FIT")
    _draft(canonical({**fit, "attempt_id": "prospective"}))
    p = _protocol(canonical(doc["evaluation"]), prospective=True)
    require("decision_transfer" in p and p["decision_scoring"]["rule"] == identification_promotion.TREE
            and (p["campaign"], p["baseline"], p["producer"], p["harness_digest"]) ==
                (fit["campaign"], fit["pre"], fit["trainer"], fit["reference_harness"]), "DECISION_STUDY_BINDING")
    if "decision_harnesses" in p:
        harnesses = p["decision_harnesses"]
        require((harnesses["reference"], harnesses["alternate"]) == (fit["reference_harness"], fit["alternate_harness"]),
                "DECISION_STUDY_HARNESS_BINDING")


def role_authorities(p, trust):
    """Bind each named role to its public key, including if two keys change owners."""
    issuers = trust.issuers
    pins = set()
    for role in ("adopter", "producer", "evaluator", "reviewer"):
        actor = p[role]
        require(actor in issuers, "DECISION_STUDY_AUTHORITY")
        key = raw_digest(bytes.fromhex(issuers[actor]["public_key"]))
        pins.update((actor, key, raw_digest(canonical([role, actor, key]))))
    from . import draw_witness
    return pins | draw_witness.role_authorities(p, trust)


def _signed_authorities(doc, witness, trust):
    from .promotion import _authority_dependencies
    return _authority_dependencies(witness) | role_authorities(doc["evaluation"], trust) | source_decision_study.pins(doc)


def _check_evidence(gate, doc, trust, *, sealed, cutoff):
    """Inspect the signed inventories and training ancestry without opening confirmation data."""
    con = gate.store.connection
    require(gate.lineage is not None, "DECISION_STUDY_LINEAGE_REQUIRED")
    gate.lineage._promotion_transaction(con, trust)
    fit, p = doc["fit"], doc["evaluation"]
    plan, confirmation = p["decision_scoring"], p["confirmation"]
    protected = set()
    unavailable = trust.withdrawn | trust.advisories
    issuers = trust.issuers
    proofs = []
    for hold, case in zip(confirmation["cases"], plan["cases"], strict=True):
        proof = gate.lineage._promotion_commitment(con, hold["holdout"], trust, checkpoint=p["baseline"],
            generation=confirmation["generation"], suite_digest=p["suite_digest"], source=hold["source"],
            evaluator=p["evaluator"], agent=p["producer"], cutoff=cutoff)
        proofs.append(proof)
        require(set(proof["family_sources"]) == case["protected_json"].keys(), "DECISION_STUDY_HOLDOUT_INVENTORY")
        material = {proof["family"], *case["protected_json"], *case["protected_json"].values()}
        require(protected.isdisjoint(material), "DECISION_STUDY_REUSED_MATERIAL")
        protected.update(material)
        authorities = set(proof["authority_dependencies"])
        authorities.update(raw_digest(bytes.fromhex(issuers[name]["public_key"])) for name in authorities & issuers.keys())
        require(unavailable.isdisjoint(authorities), "DECISION_STUDY_AUTHORITY_WITHDRAWN")
        if sealed:
            require(not con.execute("SELECT 1 FROM lineage_holdout_access WHERE holdout=?", (hold["holdout"],)).fetchone()
                    and not con.execute("SELECT 1 FROM lineage_sources WHERE source=?", (proof["family"],)).fetchone(),
                    "DECISION_STUDY_EARLY_EXPOSURE")
    identification_promotion.check_custody(con, p, proofs)
    # A legacy public writer may have committed material since the last live check.
    # Authorized case openings are held in promotion evidence, outside these training stores.
    sealed_observations.check_decision_materials(con, protected)
    # Holdout commitments include the baseline. Only the protected originals, aliases and families
    # belong in the cross-contamination check, not every identity in the commitment's signature.
    material = {fit[k] for k in ("pre", "config", "trainer_artifact", "reference_harness", "alternate_harness", "environment")}
    material.update(source_decision_study.current_pins(con, doc))
    blocked = unavailable | protected
    require(material.isdisjoint(blocked) and unavailable.isdisjoint({p["suite_digest"], *identification_promotion.dependencies(p)}),
            "DECISION_STUDY_INPUT_WITHDRAWN_OR_PROTECTED")
    require(gate.store.current_training_use("checkpoint", fit["pre"], withdrawn=blocked)["usable"], "DECISION_STUDY_BASELINE_WITHDRAWN_OR_PROTECTED")
    for dataset in fit["datasets"]:
        state = gate.store.current_training_use("dataset", dataset, withdrawn=blocked)
        require(state["usable"], "DECISION_STUDY_DATASET_WITHDRAWN_OR_PROTECTED")
        m = state["manifest"]
        require(m.get("format") == decision_dataset.FORMAT and raw_digest(canonical(m)) == dataset and
                (m["trainer"], m["generation"], m["features"], m["choices"]) ==
                (fit["trainer"], confirmation["generation"], plan["features"], plan["choices"]), "DECISION_STUDY_DATASET")


def _event(con, kind, payload):
    rows = con.execute("SELECT seq FROM audit WHERE kind=? AND payload=? LIMIT 2", (kind, canonical(payload))).fetchall()
    require(len(rows) == 1, "DECISION_STUDY_ORDER")
    return rows[0][0]


def _load(gate, key, trust, now, *, sealed, cutoff):
    from .promotion import _restore, _roles, _signed
    con = gate.store.connection
    row = con.execute("SELECT declaration,witness,authority,adopted_at FROM decision_studies WHERE id=?", (key,)).fetchone()
    require(row is not None and raw_digest(row[0]) == key, "DECISION_STUDY_BINDING")
    raw, stored, authority, at = row
    doc = _declaration(raw)
    p = doc["evaluation"]
    require(registered(con, p["campaign"], p["baseline"]) == key and at <= cutoff <= now, "DECISION_STUDY_ORDER")
    witness = decode(stored)
    env, attachments = _restore(witness)
    _roles(p, trust)
    rebuilt = _signed(key, p["adopter"], "protocol-commitment", "ADOPT-DECISION-STUDY", env, attachments, trust, at, None)
    pins = _signed_authorities(doc, rebuilt, trust)
    require(canonical(rebuilt) == stored and canonical(sorted(pins)) == authority, "DECISION_STUDY_AUTHORITY")
    require(pins.isdisjoint(trust.withdrawn | trust.advisories), "DECISION_STUDY_AUTHORITY_WITHDRAWN")
    _check_evidence(gate, doc, trust, sealed=sealed, cutoff=env["issued_at"])
    reserved = {r[0] for r in con.execute("SELECT holdout FROM decision_study_holdouts WHERE study=?", (key,))}
    require(reserved == {c["holdout"] for c in p["confirmation"]["cases"]}, "DECISION_STUDY_HOLDOUT_RESERVATION")
    _event(con, ADOPTION, {"study": key, "at": at, "witness": raw_digest(stored), "authority": raw_digest(authority)})
    return doc, at


def adopt(gate, raw, envelope, attachments, *, trust, now, max_age):
    """Freeze the fit and evaluation plan while the baseline's signed families remain sealed."""
    from .promotion import _roles, _signed
    gate._fresh(trust, now, max_age)
    doc = _declaration(raw)
    fit, p = doc["fit"], doc["evaluation"]
    key = raw_digest(raw)
    _roles(p, trust)
    with gate._transaction() as con:
        con.execute("CREATE TABLE IF NOT EXISTS decision_studies(campaign TEXT NOT NULL, baseline TEXT NOT NULL, "
                    "id TEXT UNIQUE NOT NULL, declaration BLOB NOT NULL, witness BLOB NOT NULL, authority BLOB NOT NULL, "
                    "adopted_at INTEGER NOT NULL, PRIMARY KEY(campaign,baseline))")
        con.execute("CREATE TABLE IF NOT EXISTS decision_study_holdouts(holdout TEXT PRIMARY KEY, "
                    "study TEXT NOT NULL REFERENCES decision_studies(id))")
        prior = registered(con, p["campaign"], p["baseline"])
        require(prior is None or prior == key, "DECISION_STUDY_CONFLICT")
        witness = _signed(key, p["adopter"], "protocol-commitment", "ADOPT-DECISION-STUDY", envelope, attachments,
                          trust, now, max_age if prior is None else None)
        stored = canonical(witness)
        if prior is not None:
            _, at = _load(gate, key, trust, now, sealed=False, cutoff=now)
            require(con.execute("SELECT witness FROM decision_studies WHERE id=?", (key,)).fetchone() == (stored,), "DECISION_STUDY_CONFLICT")
        else:
            params = (p["campaign"], p["baseline"])
            require(not _exists(con, "trainer_attempts") or not con.execute("SELECT 1 FROM trainer_attempts WHERE campaign=? AND "
                    "json_extract(CAST(request AS TEXT),'$.pre')=?", params).fetchone(), "DECISION_STUDY_ALREADY_STARTED")
            require(not con.execute("SELECT 1 FROM promotion_freezes WHERE campaign=? AND "
                    "json_extract(CAST(protocol AS TEXT),'$.baseline')=?", params).fetchone(), "DECISION_STUDY_ALREADY_STARTED")
            require(owner_criterion.learning_study(con, *params) is None and routed_interval_fit.required_study(con, *params) is None,
                    "DECISION_STUDY_CONFLICT")
            _available_roster(con, p)
            _check_evidence(gate, doc, trust, sealed=True, cutoff=envelope["issued_at"])
            pins = _signed_authorities(doc, witness, trust)
            require(pins.isdisjoint(trust.withdrawn | trust.advisories), "DECISION_STUDY_AUTHORITY_WITHDRAWN")
            authority = canonical(sorted(pins))
            at = now
            con.execute("INSERT INTO decision_studies VALUES (?,?,?,?,?,?,?)", (*params, key, raw, stored, authority, at))
            for case in p["confirmation"]["cases"]:
                hold = case["holdout"]
                require(not con.execute("SELECT 1 FROM decision_study_holdouts WHERE holdout=? UNION ALL "
                        "SELECT 1 FROM promotion_confirmation_reservations WHERE holdout=?", (hold, hold)).fetchone(),
                        "DECISION_STUDY_HOLDOUT_RESERVATION")
                con.execute("INSERT INTO decision_study_holdouts VALUES (?,?)", (hold, key))
            append_event(con, ADOPTION, {"study": key, "at": at, "witness": raw_digest(stored), "authority": raw_digest(authority)})
    return {**source_decision_study.binding_receipt(doc), "study": key, "adopted_at": at, "adopter": p["adopter"], "signature": envelope["signature"]["sha256"],
            "campaign": p["campaign"], "baseline": p["baseline"], "generation": fit["generation"], "cases": len(p["cases"]),
            "cells": len(p["decision_transfer"]["cells"]), "scope": "signed fit and sealed local decision roster at adoption"}


def for_fit(gate, d, trust, now, max_age, *, sealed, cutoff=None):
    key = registered(gate.store.connection, d["campaign"], d["pre"])
    require(key == d.get("decision_study"), "DECISION_STUDY_REQUIRED")
    if key is not None:
        gate._fresh(trust, now, max_age)
        doc, _ = _load(gate, key, trust, now, sealed=sealed, cutoff=now if cutoff is None else cutoff)
        actual = {k: v for k, v in d.items() if k not in ("attempt_id", "decision_study")}
        require(canonical(doc["fit"]) == canonical(actual), "DECISION_STUDY_FIT_BINDING")
    return key


def reserve_fit(con, study, attempt, opened):
    if study is not None:
        append_event(con, RESERVATION, {"study": study, "attempt": attempt, "opened": opened})


def check_order(con, study, attempt, opened):
    if study is None:
        return
    row = con.execute("SELECT adopted_at,witness,authority FROM decision_studies WHERE id=?", (study,)).fetchone()
    require(row is not None and row[0] <= opened, "DECISION_STUDY_ORDER")
    adoption = _event(con, ADOPTION, {"study": study, "at": row[0], "witness": raw_digest(row[1]), "authority": raw_digest(row[2])})
    reservation = _event(con, RESERVATION, {"study": study, "attempt": attempt, "opened": opened})
    require(adoption < reservation, "DECISION_STUDY_ORDER")


def source_binding(con, study):
    """Read the source identities of a study that has passed signature and semantic replay."""
    if study is None:
        return {}
    row = con.execute("SELECT declaration FROM decision_studies WHERE id=?", (study,)).fetchone()
    require(row is not None and raw_digest(row[0]) == study, "DECISION_STUDY_BINDING")
    return source_decision_study.binding_receipt(decode(row[0]))


def training_authorities(con, study):
    if study is None:
        return set()
    row = con.execute("SELECT authority FROM decision_studies WHERE id=?", (study,)).fetchone()
    require(row is not None, "DECISION_STUDY_REQUIRED")
    return set(decode(row[0]))


def bind_promotion(gate, p, draft, opened, trust, now, max_age):
    key = for_fit(gate, draft, trust, now, max_age, sealed=False, cutoff=opened)
    require((key is not None) == ("decision_transfer" in p), "DECISION_STUDY_PROMOTION_BINDING")
    if key is not None:
        _match_evaluation(gate.store.connection, key, p)
    return key
