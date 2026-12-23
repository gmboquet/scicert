"""Admit and reopen evaluator-reviewed decision cases with authenticated training exposure."""
from contextlib import nullcontext

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import verify_attestation
from ..numerics.rational import rational
from ..policy import identification_reward as reward
from . import identification_promotion as scoring
from .lineage import _attestation_identities
from .sealed_observations import check_decision_public, check_simulation_public

FORMAT = "scicert-identification-training-dataset/1"
RECORD = "scicert-identification-training-case/1"
REVIEW = "scicert-identification-training-release/1"


def _manifest(raw):
    p = decode(raw, reward.LIMITS)
    code = "DECISION_DATASET_MANIFEST"
    require(type(p) is dict and set(p) == {"format", "trainer", "evaluator", "generation", "features", "choices",
            "records", "exposures"} and p["format"] == FORMAT and canonical(p) == raw and reward._text(p["trainer"])
            and reward._text(p["evaluator"]) and scoring._labels(p["features"]) and scoring._labels(p["choices"])
            and len(p["choices"]) >= 2, code)
    for key in ("records", "exposures"):
        require(type(p[key]) is list and 0 < len(p[key]) <= 128, code)
        for digest in p[key]:
            reward._digest(digest)
        require(len(set(p[key])) == len(p[key]), code)
    require(len(p["records"]) == len(p["exposures"]), code)
    reward._digest(p["generation"])
    return p


def _read_case(record, p, read):
    from ..policy import guarded_epoch_decisions as epoch

    doc = decode(read(record), reward.LIMITS)
    require(type(doc) is dict and set(doc) - {"simulation_originals"} == {"format", "case", "input", "task", "reference", "measurements"}
            and doc["format"] == RECORD and reward._text(doc["case"]) and type(doc["measurements"]) is list
            and 1 <= len(doc["measurements"]) <= 128, "DECISION_DATASET_RECORD")
    simulations = scoring.simulation_pins(doc)
    reward._digest(doc["reference"])
    reward._digest(doc["task"])
    reference = read(doc["reference"])
    raw_task = read(doc["task"])
    task_doc = decode(raw_task, reward.LIMITS)
    is_epoch = type(task_doc) is dict and task_doc.get("format") == epoch.TASK
    require(is_epoch or len(doc["measurements"]) <= 64, "DECISION_DATASET_RECORD")

    def document(pin):
        return decode(read(pin), reward.LIMITS)

    calibration_material = scoring._calibration_originals(decode(reference, reward.LIMITS), document)
    if is_epoch:
        epoch.request(task_doc)
        specs = epoch.observation_roles(task_doc, document)
        calibration_material.update({task_doc["observations_digest"], *(s["calibration"] for s in specs.values())})
    materials = [doc["task"], doc["input"], doc["reference"], *doc["measurements"], *calibration_material, *simulations]
    for key in materials:
        reward._digest(key)
    require(len(set(materials)) == len(materials) and doc["measurements"] == sorted(doc["measurements"]),
            "DECISION_DATASET_RECORD")
    source = {doc["reference"]: reference, doc["task"]: raw_task}
    source.update({key: read(key) for key in materials if key not in source})
    scoring._check_aliases(simulations, source)
    refs = {k: source[k] for k in (doc["reference"], *doc["measurements"], *calibration_material, *simulations)}
    task = reward.prepare(source[doc["task"]], refs)
    require(task.task["reference_digest"] == doc["reference"], "DECISION_DATASET_REFERENCE")
    scoring._original_roles(task, simulations, set(doc["measurements"]) | calibration_material)
    require(doc["measurements"] == sorted(task.fact["measurement_digests"]), "DECISION_ORIGINAL_ROLES")
    features, answers = scoring._input(source[doc["input"]], doc, p)
    scale = max(task.rewards.values())
    require(scale > 0, "DECISION_DATASET_ZERO_UTILITY")
    payoffs, success = [], []
    for choice in p["choices"]:
        answer = canonical({"format": reward.ANSWER, "task_digest": doc["task"], "answer": answers[choice]})
        scored = scoring.assessed_score(answer, task)
        payoffs.append(rational(scored["utility"]) / scale)
        success.append(int(scored["criterion_satisfied"]))
    ids = {record, *materials, *scoring.source_dependencies(task, refs)}
    for blob in (read(record), *source.values()):
        ids.add(raw_digest(canonical(decode(blob, reward.LIMITS))))
    public = set()
    if simulations:
        def opened(key):
            return decode(refs[key], reward.LIMITS)
        public = scoring.simulation_dependencies(opened(doc["reference"]), simulations, opened)
        if calibration_material:
            protected = {doc["reference"], doc["input"], *calibration_material, *doc["measurements"]}
            aliases = {raw_digest(canonical(decode(source[key], reward.LIMITS))) for key in protected}
            require(public.isdisjoint(protected | aliases), "DECISION_SIMULATION_SEALED_MATERIAL")
        ids.update(public)
        if not calibration_material:
            public = ids
    return (features, payoffs, success), ids, doc["case"], public


def _checked(store, ledger, manifest, envelope, attachments, read, trust, now, max_age, *, registering):
    p = _manifest(manifest)
    con = store.connection
    ledger._promotion_transaction(con, trust)
    key = raw_digest(manifest)
    generation, reviewed = ledger._generation(con, p["generation"], trust)
    require(generation["evaluator"] == p["evaluator"] == envelope.get("signer_id")
            and p["trainer"] in trust.issuers and trust.issuers[p["trainer"]]["public_key"] !=
                trust.issuers[p["evaluator"]]["public_key"], "DECISION_DATASET_REVIEWER")
    body = verify_attestation(envelope, attachments, trust.issuers, subject=key, purpose="review", evaluation_time=now,
                              max_age=max_age if registering else None, withdrawn=trust.withdrawn)
    require(body == {"format": REVIEW, "dataset": key, "decision": "ADMIT_FOR_FIT"}, "DECISION_DATASET_REVIEW")
    dependencies = _attestation_identities(envelope) | {key, p["generation"]}
    dependencies.update(raw_digest(bytes.fromhex(trust.issuers[person]["public_key"])) for person in
                        (p["trainer"], p["evaluator"], reviewed["signer_id"]))
    rows, names = [], set()
    for record, exposure in zip(p["records"], p["exposures"], strict=True):
        event, origin = ledger._exposure(con, exposure, trust)
        require(event["source"] == record and event["generation"] == p["generation"] and event["agent"] == p["trainer"]
                and max(reviewed["issued_at"], origin["issued_at"]) <= envelope["issued_at"], "DECISION_DATASET_EXPOSURE")
        row, ids, name, public = _read_case(record, p, read)
        if public:
            check_simulation_public(con, ids, remember=registering and public == ids)
            if registering and public != ids:
                check_simulation_public(con, public, remember=True)
        require(name not in names, "DECISION_DATASET_DUPLICATE_CASE")
        names.add(name)
        closure, authority = ledger.register_fit_inputs(exposure, ids, trust, now=now, max_age=max_age,
            return_authority=True, reserved_connection=con, record_in_transaction=registering)
        dependencies.update(closure, authority)
        rows.append(row)
    require(dependencies.isdisjoint(trust.withdrawn | trust.advisories), "DECISION_DATASET_WITHDRAWN")
    edges = {("source", k) for k in dependencies}
    edges.update(("exposure", k) for k in p["exposures"])
    edges.update((("generation", p["generation"]), ("evaluator", p["evaluator"]), ("trainer", p["trainer"]),
                  ("review", raw_digest(canonical(envelope))), ("task_policy", generation["task_policy"]),
                  ("reward_policy", generation["reward_policy"])))
    return p, rows, edges


def admit(store, ledger, manifest, *, envelope, attachments, originals, trust, now, max_age):
    """Admit all original records, signatures and fit-source reservations in one transaction."""
    require(trust.fresh(now, max_age) and type(envelope) is dict and type(attachments) is dict, "DECISION_DATASET_REVIEW")
    require(type(originals) is dict and all(type(raw) is bytes and 0 < len(raw) <= 524288 for raw in originals.values())
            and sum(map(len, originals.values())) <= 8_000_000, "DECISION_DATASET_ORIGINALS")
    opened = set()
    def read(key):
        raw = originals.get(key)
        require(type(raw) is bytes and raw_digest(raw) == key, "DECISION_DATASET_ORIGINALS")
        opened.add(key)
        return raw
    with store._lineage_transaction():
        con = store.connection
        p, rows, deps = _checked(store, ledger, manifest, envelope, attachments, read, trust, now, max_age, registering=True)
        require(originals.keys() == opened, "DECISION_DATASET_ORIGINALS")
        key = raw_digest(manifest)
        con.execute("CREATE TABLE IF NOT EXISTS decision_dataset_reviews(dataset TEXT PRIMARY KEY, envelope BLOB NOT NULL)")
        con.execute("CREATE TABLE IF NOT EXISTS decision_dataset_originals(id TEXT PRIMARY KEY, original BLOB NOT NULL)")
        con.execute("INSERT OR IGNORE INTO decision_dataset_reviews VALUES (?,?)", (key, canonical(envelope)))
        require(con.execute("SELECT envelope FROM decision_dataset_reviews WHERE dataset=?", (key,)).fetchone()
                == (canonical(envelope),), "DECISION_DATASET_CONFLICT")
        # Signatures have validated lengths and digests; unrelated attachments are not retained.
        evidence = {envelope[k]["sha256"]: attachments[envelope[k]["sha256"]] for k in ("payload", "signature")}
        for digest, raw in (originals | evidence).items():
            check_decision_public(con, digest, raw)
            con.execute("INSERT OR IGNORE INTO decision_dataset_originals VALUES (?,?)", (digest, raw))
            require(con.execute("SELECT original FROM decision_dataset_originals WHERE id=?", (digest,)).fetchone()
                    == (raw,), "DECISION_DATASET_ORIGINALS")
        store._register_artifact("dataset", key, p, deps)
        require(store.current_training_use("dataset", key, withdrawn=trust.withdrawn | trust.advisories)["usable"],
                "DECISION_DATASET_WITHDRAWN")
        return {"dataset": key, "cases": len(rows), "evaluator": p["evaluator"], "generation": p["generation"]}


def reopen(store, ledger, key, trainer, trust, now, max_age):
    """Recheck the fit release and its custody in one transaction."""
    transaction = nullcontext() if store.connection.in_transaction else store._lineage_transaction()
    with transaction:
        state = store.current_training_use("dataset", key, withdrawn=trust.withdrawn | trust.advisories)
        p = state["manifest"]
        require(p.get("format") == FORMAT and raw_digest(canonical(p)) == key and p.get("trainer") == trainer,
                "DECISION_FIT_DATASET")
        require(state["usable"], "DECISION_DATASET_WITHDRAWN")
        con = store.connection
        saved = con.execute("SELECT envelope FROM decision_dataset_reviews WHERE dataset=?", (key,)).fetchone()
        require(saved is not None, "DECISION_DATASET_REVIEW")
        envelope = decode(saved[0])
        def read(digest):
            row = con.execute("SELECT original FROM decision_dataset_originals WHERE id=?", (digest,)).fetchone()
            require(row and raw_digest(row[0]) == digest, "DECISION_DATASET_ORIGINALS")
            return row[0]
        evidence = {envelope[k]["sha256"]: read(envelope[k]["sha256"]) for k in ("payload", "signature")}
        _, rows, deps = _checked(store, ledger, canonical(p), envelope, evidence, read, trust, now, max_age, registering=False)
        saved = set(con.execute("SELECT parent_kind,parent FROM training_dependencies WHERE kind='dataset' AND identity=?", (key,)))
        require(deps <= saved, "DECISION_DATASET_ANCESTRY")
        return p, rows
