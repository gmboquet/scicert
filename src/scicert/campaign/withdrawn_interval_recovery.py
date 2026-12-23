"""Verify a separately adopted routed-interval refit after a source withdrawal.

Both signed updates must start from the same registered host baseline. The old
admission is historical evidence only. The replacement reopens every retained
or newly introduced scientific input through the current admission resolver.
"""
from dataclasses import dataclass

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy import routed_interval_training as routed
from ..policy.training_import import validate_training_record
from . import interval_step, routed_interval_fit, scientific_training_protocol as science
from .measured_fit import _material
from .trainer_updates import TrainerUpdates, _attest, _digest, _draft, _fresh, _terminal


@dataclass(frozen=True)
class _FitRow:
    record: dict
    state: dict
    sources: frozenset


def _parents(con, kind, identity):
    return set(con.execute("SELECT parent_kind,parent FROM training_dependencies WHERE kind=? AND identity=?",
                           (kind, identity)))


def _fit_rows(store, releases, excluded):
    """Read ordered archived bytes and verify the graph used for impact and current-use checks."""
    con = store.connection
    rows = {}
    for release in releases:
        manifest = store.current_training_use("dataset", release)["manifest"]
        require(raw_digest(canonical(manifest)) == release and manifest["format"] == "scicert-training-release/1" and
                _parents(con, "dataset", release) == {("record", key) for key in manifest["records"]},
                "RECOVERY_RELEASE_ANCESTRY")
        for key in manifest["records"]:
            require(key not in rows, "RECOVERY_DUPLICATE_RECORD")
            stored = con.execute("SELECT record,admission FROM training_admitted_records WHERE identity=?", (key,)).fetchone()
            require(stored is not None, "RECOVERY_RECORD")
            record = validate_training_record(decode(stored[0]))
            receipt = decode(stored[1])
            require(record["record_digest"] == receipt.get("record_digest") == key and
                    raw_digest(stored[0]) == receipt.get("record_bytes_digest") and
                    raw_digest(canonical({k:v for k,v in receipt.items() if k != "admission_digest"})) == receipt.get("admission_digest")
                    and receipt.get("verified_profile") == routed.PROFILE and receipt["target"] == record["target"]
                    and receipt["supervision"]["interval"] == record["target"]["identified_target_enclosure"], "RECOVERY_RECORD")
            state = store.current_training_use("record", key, withdrawn=excluded)
            # Reconstruct all immutable admission dependency edges, including source
            # aliases for custody roots. Renewals may add further valid ancestry.
            expected = {(role, item) for role, values in receipt["dependencies"].items()
                        for item in (values if isinstance(values, list) else [values])}
            expected.update({("source", item) for role, item in expected if role == "custody_source"})
            expected.update(("source", record["source"][name]) for name in ("source_digest","root_digest"))
            source_closure = {item for role, item in expected if role == "source"}
            expected.update(tuple(parent) for parent in state["manifest"]["dependencies"])
            require(expected <= _parents(con, "record", key), "RECOVERY_RECORD_ANCESTRY")
            rows[key] = _FitRow(record, state, frozenset(source_closure))
    return rows


def _study(updates, draft, opened, trust, now, max_age):
    con = updates.store.connection
    study_id = draft["scientific_protocol"]
    saved = con.execute("SELECT original,adopted_at FROM science_protocols WHERE id=?", (study_id,)).fetchone()
    require(saved and raw_digest(saved[0]) == study_id and type(saved[1]) is int and saved[1] <= opened,
            "RECOVERY_ADOPTED_STUDY")
    study = science._parse(saved[0])
    require(study["data_origin"] == "synthetic" and study["checkpoint"] == draft["pre"] and
            all(study[k] == draft[k] for k in ("campaign","datasets","trainer","trainer_artifact","reference_harness"))
            and routed_interval_fit.required_study(con, draft["campaign"], draft["pre"]) == study_id,
            "RECOVERY_ADOPTED_STUDY")
    for family in study["fit_families"].values():
        for source in family:
            material = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (source,)).fetchone()
            require(material and raw_digest(material[0]) == source, "RECOVERY_SCIENTIFIC_SOURCE")
    # Check all three stored Ed25519 decisions, their issue times and signer
    # separation, even when the old study can no longer release a withdrawn row.
    owners, blockers, authority = updates.protocols._decisions(con, study_id, trust, now, max_age, {}, {})
    issuers = trust.issuers
    trainer_key = issuers[draft["trainer"]]["public_key"]
    keys = {issuers[decision["owner"]]["public_key"] for decision in owners}
    require(not blockers and trainer_key not in keys, "RECOVERY_OWNER_AUTHORITY")
    for (raw,) in con.execute("SELECT attestation FROM science_owner_decisions WHERE protocol=?", (study_id,)):
        require(decode(raw)["issued_at"] <= saved[1], "RECOVERY_ADOPTION_TIME")
    authority.update(raw_digest(bytes.fromhex(key)) for key in keys)
    return study, {"scientific_protocol":study_id, "adopted_at":saved[1], "owner_decisions":owners,
                   "owner_authority_dependencies":sorted(authority)}


def _historical_fit(con, draft, study, config, rows, baseline, checkpoint, terminal):
    descriptor = decode(_material(con, draft["trainer_artifact"], None))
    require(descriptor == {"format":interval_step.TRAINER, "config":draft["config"]}, "RECOVERY_HISTORICAL_TRAINER")
    optimizer = decode(config)
    batch = []
    for row in rows.values():
        record = row.record
        target, source = record["target"], record["source"]
        require(record["generation"]["generation_id"] == study["generation"] and
                target["target_id"] == study["target"] == optimizer["target"]["target_id"] and
                source.get("features") == [f["name"] for f in optimizer["features"]] and
                all(source["numerical_target"].get(k) == value for k,value in optimizer["target"].items() if k != "scale_si"),
                "RECOVERY_HISTORICAL_COORDINATES")
        bounds = target["identified_target_enclosure"]
        features = [rational(value, 1024) for value in target["features"]]
        batch.append((features, [rational(bounds[key], 1024) for key in ("lower", "upper")]))
    expected, before, after = interval_step.transition(baseline, config, batch)
    require(expected == checkpoint and terminal["totals"]["optimizer_steps"] == 1 and
            terminal["totals"]["examples_seen"] == len(rows), "RECOVERY_HISTORICAL_REPLAY")
    return {"objective_before":format_q(before), "objective_after":format_q(after)}


def _recorded(updates, attempt, baseline, checkpoint, trust, now, max_age, *, current):
    store, con = updates.store, updates.store.connection
    row = con.execute("SELECT campaign,request,opened,receipt,trace,envelope,payload,signature FROM trainer_attempts WHERE id=?",
                      (attempt,)).fetchone()
    require(row and row[3] is not None and raw_digest(row[1]) == attempt, "RECOVERY_COMPLETED_UPDATE")
    campaign, request, opened, raw, trace, envelope, payload, signature = row
    draft = _draft(request)
    require(draft["campaign"] == campaign and draft["generation"] == 1 and draft["previous_update"] is None and
            draft.get("fit_replay") == interval_step.PROFILE and draft["pre"] == raw_digest(baseline), "RECOVERY_COMMON_BASELINE")
    terminal = _terminal(raw, trace, attempt)
    require(terminal["status"] == "completed" and terminal["pre"] == draft["pre"] and
            terminal["post"] == raw_digest(checkpoint), "RECOVERY_COMPLETED_UPDATE")
    envelope = decode(envelope)
    blobs = {envelope["payload"]["sha256"]:payload, envelope["signature"]["sha256"]:signature}
    _attest(raw, envelope, blobs, draft["trainer"], trust, now)
    require(opened < envelope["issued_at"] <= now, "RECOVERY_ATTEMPT_TIME")
    for artifact in updates._files(draft):
        _material(con, artifact, None)
    excluded = trust.withdrawn | trust.advisories
    base = updates._inputs(draft, trust)
    require(base["manifest"]["byte_length"] == len(baseline) and
            store.current_training_use("checkpoint", draft["pre"], withdrawn=excluded)["usable"], "RECOVERY_BASELINE_WITHDRAWN")
    updates._check_post(draft, terminal, trust)
    expected_inputs = {("dataset", release) for release in draft["datasets"]}
    expected_inputs.add(("checkpoint", draft["pre"]))
    require(expected_inputs <= _parents(con, "checkpoint", terminal["post"]),
            "RECOVERY_CHECKPOINT_ANCESTRY")
    state = store.current_training_use("checkpoint", terminal["post"], withdrawn=excluded)
    require(state["manifest"]["byte_length"] == len(checkpoint), "RECOVERY_CHECKPOINT_ANCESTRY")
    study, authority = _study(updates, draft, opened, trust, now, max_age)
    routed_interval_fit.check_checkpoint(store, draft, authority, terminal, envelope, raw, trust)
    config = _material(con, draft["config"], None)
    rows = _fit_rows(store, draft["datasets"], excluded)
    require({row.record["source"]["source_digest"] for row in rows.values()} ==
            {src for members in study["fit_families"].values() for src in members}, "RECOVERY_FIT_ROSTER")
    if current:
        require(state["usable"] and all(row.state["usable"] for row in rows.values()),
                "RECOVERY_REPLACEMENT_WITHDRAWN")
        authority = {**authority, **updates._protocol_authority(draft, trust, now, max_age, before_outcomes=False)}
        fit = updates._fit_replay(draft, authority, baseline, trust, now, max_age, post=checkpoint, terminal=terminal)
        require(fit["parameter_transition_verified"] and fit["ordered_records"] == raw_digest(canonical(list(rows))),
                "RECOVERY_REPLACEMENT_REPLAY")
    else:
        fit = _historical_fit(con, draft, study, config, rows, baseline, checkpoint, terminal)
    evidence = {"attempt":attempt, "campaign":campaign, "opened_at":opened, "completed_at":envelope["issued_at"],
                "receipt":raw_digest(raw), "trace":terminal["trace"], "signed_origin":raw_digest(canonical(envelope)),
                "trainer":draft["trainer"], "checkpoint":terminal["post"], "authority":authority,
                "datasets":draft["datasets"], "ordered_fit_records":list(rows), "withdrawals":state["withdrawals"],
                "costs":terminal["totals"], "optimizer":decode(config), "objective_before":fit["objective_before"],
                "objective_after":fit["objective_after"], "admission_rechecked_for_current_fit":current}
    return draft, study, rows, evidence


def _changes(before, after):
    return {k:{"original":before.get(k), "replacement":after.get(k)} for k in sorted(before.keys() | after.keys())
            if before.get(k) != after.get(k)}


def assess(updates, *, original_attempt, replacement_attempt, withdrawn_source, baseline, original_checkpoint,
           replacement_checkpoint, trust, now, max_age, direction=None, expected_authority=None):
    """Verify the affected run and exact clean replacement in one training-store snapshot.

    The named source must be withdrawn by the host or current trust, with a
    source-typed path through an actual original fit record. A host-declared
    baseline is a trust premise. Replacement study adoption must postdate the
    signed original completion. An optional signed direction verifies that the
    host recorded the withdrawal and the exact planned refit before reservation.
    Protected evaluation and promotion require separate evidence.
    """
    require(type(updates) is TrainerUpdates and updates.protocols is not None, "RECOVERY_TRAINER_RESOLVER")
    for item in (original_attempt, replacement_attempt, withdrawn_source):
        _digest(item)
    require(all(type(item) is bytes and item for item in (baseline, original_checkpoint, replacement_checkpoint)),
            "RECOVERY_CHECKPOINT_BYTES")
    require(original_attempt != replacement_attempt and original_checkpoint != replacement_checkpoint,
            "RECOVERY_DISTINCT_UPDATE")
    require((direction is None) == (expected_authority is None), "RECOVERY_DIRECTION_AUTHORITY_REQUIRED")
    _fresh(trust, now, max_age)
    store = updates.store
    with store._lineage_transaction():
        updates.protocols.lineage._promotion_transaction(store.connection, trust)
        durable = store.connection.execute("SELECT reason FROM training_withdrawals WHERE kind='source' AND identity=? ORDER BY reason",
                                          (withdrawn_source,)).fetchall()
        require(durable or withdrawn_source in trust.withdrawn, "RECOVERY_SOURCE_NOT_WITHDRAWN")
        old_job, old_study, old_rows, old = _recorded(updates, original_attempt, baseline, original_checkpoint,
                                                     trust, now, max_age, current=False)

        def affected(withdrawals):
            return any(w["kind"] == "source" and w["identity"] == withdrawn_source for w in withdrawals)

        impacted = [key for key, row in old_rows.items()
                    if withdrawn_source in row.sources and affected(row.state["withdrawals"])]
        require(impacted and affected(old["withdrawals"]), "RECOVERY_SOURCE_NOT_IN_ORIGINAL_FIT")
        job, study, rows, new = _recorded(updates, replacement_attempt, baseline, replacement_checkpoint,
                                         trust, now, max_age, current=True)
        require(job["campaign"] != old_job["campaign"] and job["scientific_protocol"] != old_job["scientific_protocol"] and
                old["completed_at"] < new["authority"]["adopted_at"], "RECOVERY_SEPARATE_RETRAINING")
        affected_set = set(impacted)
        require(affected_set.isdisjoint(rows) and all(withdrawn_source not in row.sources for row in rows.values()),
                "RECOVERY_REPLACEMENT_WITHDRAWN")
        removed = [key for key in old_rows if key not in rows]
        added = [key for key in rows if key not in old_rows]
        retained = [key for key in rows if key in old_rows]
        direction_result = None
        if direction is not None:
            from . import recovery_direction
            direction_result = recovery_direction.checked(store.connection, direction, expected_authority,
                                                         old, new, withdrawn_source, trust, now)
        return {"format":"scicert-withdrawn-interval-retraining/1", "status":"VERIFIED_SEPARATE_REFIT",
                "fit_profile":interval_step.PROFILE, "common_host_baseline":raw_digest(baseline),
                "as_of":now, "trust_snapshot":trust.identity(), "withdrawn_source":withdrawn_source,
                "host_withdrawal_reasons":[r[0] for r in durable], "source_withdrawn_in_trust":withdrawn_source in trust.withdrawn,
                "original":old, "replacement":new, "affected_original_records":impacted,
                "removed_records":removed, "added_records":added, "retained_records_in_replacement_order":retained,
                "only_affected_rows_removed_in_original_order":list(rows) == [k for k in old_rows if k not in affected_set],
                "optimizer_changes":_changes(old["optimizer"], new["optimizer"]),
                "attempt_changes":_changes(old_job, job), "scientific_study_changes":_changes(old_study, study),
                "replacement_parameters_recomputed":True, "original_checkpoint_remains_withdrawn":True,
                "prospective_direction":direction_result,
                "withdrawal_recorded_before_replacement_reservation":direction_result is not None,
                "information_erasure_established":False, "unregistered_training_inputs_excluded":False, "withdrawal_time_verified":False,
                "external_execution_independently_observed":False, "protected_evaluation_required":True,
                "independent_generalization_established":False, "promotion_authorized":False}
