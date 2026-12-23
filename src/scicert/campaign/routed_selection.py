"""Admission of a new fit from a previously selected scientific checkpoint."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from . import decision_fit, interval_step
from .lineage import _digest


def applies(job):
    return job.get("fit_replay") == interval_step.PROFILE and job["generation"] > 1


def required(con, job):
    if job["generation"] <= 1:
        return False
    if applies(job) or job.get("fit_replay") == decision_fit.PROFILE:
        return True
    from .owner_criterion import learning_study
    return learning_study(con, job["campaign"], job["pre"]) is not None


def initialize(con):
    con.execute("""CREATE TABLE IF NOT EXISTS trainer_routed_selections (
        attempt TEXT PRIMARY KEY REFERENCES trainer_attempts(id), selection BLOB NOT NULL)""")
    con.execute("""CREATE TABLE IF NOT EXISTS trainer_routed_selection_migration (
        singleton INTEGER PRIMARY KEY CHECK(singleton=1), historical_through INTEGER NOT NULL)""")
    con.execute("""INSERT OR IGNORE INTO trainer_routed_selection_migration
        SELECT 1, COALESCE(MAX(rowid),0) FROM trainer_attempts""")

    # Existing measured continuations predate selection capture even on databases
    # which already supported captures for interval training.
    con.execute("""CREATE TABLE IF NOT EXISTS trainer_measured_selection_migration (
        singleton INTEGER PRIMARY KEY CHECK(singleton=1), historical_through INTEGER NOT NULL)""")
    con.execute("""INSERT OR IGNORE INTO trainer_measured_selection_migration
        SELECT 1, COALESCE(MAX(rowid),0) FROM trainer_attempts""")


def historical_without_reservation(con, attempt, job):
    migration = "trainer_routed_selection_migration" if applies(job) else "trainer_measured_selection_migration"
    return con.execute(f"""SELECT 1 FROM trainer_attempts a CROSS JOIN {migration} m
        WHERE a.id=? AND a.rowid<=m.historical_through AND NOT EXISTS
        (SELECT 1 FROM trainer_routed_selections WHERE attempt=a.id)""", (attempt,)).fetchone() is not None


def bind(con, attempt, selection, *, first):
    raw = canonical(selection)
    if first:
        con.execute("INSERT INTO trainer_routed_selections VALUES (?,?)", (attempt, raw))
    else:
        saved = con.execute("SELECT selection FROM trainer_routed_selections WHERE attempt=?", (attempt,)).fetchone()
        require(saved == (raw,), "TRAINER_SELECTION_RESERVATION")


def read(con, attempt):
    row = con.execute("SELECT selection FROM trainer_routed_selections WHERE attempt=?", (attempt,)).fetchone()
    require(row is not None, "TRAINER_SELECTION_RESERVATION")
    selection = decode(row[0])
    code = "TRAINER_SELECTION_RESERVATION"
    require(type(selection) is dict and set(selection) ==
            {"protocol", "decision", "review_keys", "selected_revision", "rollback_authority"}
            and type(selection["selected_revision"]) is int and selection["selected_revision"] > 0, code)
    for key in ("review_keys", "rollback_authority"):
        values = selection[key]
        require(type(values) is list and all(type(value) is str for value in values)
                and values == sorted(set(values)), code)
    require(len(selection["review_keys"]) == 4, code)
    for digest in (selection["protocol"], selection["decision"], *selection["review_keys"], *selection["rollback_authority"]):
        _digest(digest, code)
    return selection


def parents(con, job, attempt):
    """Reopen the decision captured before training. Only opened prior evidence becomes ancestry."""
    if not required(con, job):
        return set()
    require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='trainer_routed_selections'").fetchone(),
            "TRAINER_SELECTION_RESERVATION")
    row = con.execute("SELECT request,opened FROM trainer_attempts WHERE id=?", (attempt,)).fetchone()
    require(row and raw_digest(row[0]) == attempt and decode(row[0]) == job, "TRAINER_SELECTION_RESERVATION")
    selection = read(con, attempt)
    result = con.execute("SELECT receipt FROM promotion_results WHERE id=?", (selection["protocol"],)).fetchone()
    require(result and raw_digest(result[0]) == selection["decision"], "TRAINER_SELECTION_RESERVATION")
    decision = decode(result[0])
    require(decision["campaign"] == job["campaign"] and decision["head"] == decision["candidate"] == job["pre"]
            and decision["status"] == "PROMOTED" and decision["review_action"] == "APPROVE"
            and decision["protocol"] == selection["protocol"] and decision["decided_at"] <= row[1], "TRAINER_SELECTION_RESERVATION")
    if job.get("fit_replay") == decision_fit.PROFILE:
        update = decision.get("decision_training_update", {})
        accepted = update.get("parameter_transition_verified") is True and all(decision["checks"].values())
    elif applies(job):
        update = decision.get("routed_training_update", {})
        accepted = decision["checks"].get("routed_owner_maximum_absolute_error") is True
    else:
        update = decision.get("owner_accuracy_requirement", {})
        accepted = "verified_learning" in update and decision.get("owner_absolute_accuracy", {}).get("status") == "MET"
    require(accepted and update.get("trainer_receipt") == job["previous_update"], "TRAINER_SELECTION_RESERVATION")
    return {selection["decision"], selection["protocol"], *selection["review_keys"],
            *selection["rollback_authority"], *decision["authority_dependencies"]}


def measured_dependencies(con, job, attempt, checkpoint, *, bind=False):
    """The review that admitted this fit becomes an actual parent of its output."""
    expected = parents(con, job, attempt)
    require(expected, "TRAINER_SELECTION_ANCESTRY")
    # Bind the complete capture as well as its individual revocable dependencies.
    expected.add(raw_digest(canonical(read(con, attempt))))
    if bind:
        con.executemany("INSERT OR IGNORE INTO training_dependencies VALUES ('checkpoint',?,'measured_selection',?)",
                        ((checkpoint, item) for item in sorted(expected)))
    actual = {row[0] for row in con.execute("SELECT parent FROM training_dependencies WHERE kind='checkpoint' "
                  "AND identity=? AND parent_kind='measured_selection'", (checkpoint,))}
    require(expected <= actual, "TRAINER_SELECTION_ANCESTRY")
    return expected


def check_measured_decision(con, decision):
    """Current use of a promoted continuation requires its original training-time selection."""
    binding = decision["owner_accuracy_requirement"]
    attempt = binding["trainer_attempt"]
    row = con.execute("SELECT request,receipt FROM trainer_attempts WHERE id=?", (attempt,)).fetchone()
    require(row and raw_digest(row[0]) == attempt and row[1] is not None
            and raw_digest(row[1]) == binding["trainer_receipt"], "TRAINER_SELECTION_ANCESTRY")
    job = decode(row[0])
    require(job["campaign"] == decision["campaign"] and job["pre"] == decision["baseline"] and
            decode(row[1])["post"] == decision["candidate"], "TRAINER_SELECTION_ANCESTRY")
    from . import calibrated_fit
    if job.get("fit_replay") == calibrated_fit.PROFILE:
        calibrated_fit.check_selected_materials(con, job, decision)
    if job["generation"] > 1:
        sources = measured_dependencies(con, job, attempt, decision["candidate"])
        require(sources <= set(decision["authority_dependencies"]), "TRAINER_SELECTION_ANCESTRY")
