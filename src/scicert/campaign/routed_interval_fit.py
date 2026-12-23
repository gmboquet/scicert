"""Replay a signed one-step robust fit from strict routed-inventory training releases."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy import routed_interval_training as routed
from ..policy.training_admission import TrainingAdmission, validated_admission
from . import interval_step
from .fit_update_lineage import bind_checkpoint, check_checkpoint
from .measured_fit import _material, canonical_doc


def required_study(con, campaign, baseline):
    if con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='science_interval_learning'").fetchone():
        row = con.execute("SELECT protocol FROM science_interval_learning WHERE campaign=? AND baseline=?",
                          (campaign, baseline)).fetchone()
        if row:
            return row[0]
    return None


def _record(con, key, admission, protocol, config, trust, now, max_age):
    saved = con.execute("SELECT record,admission FROM training_admitted_records WHERE identity=?", (key,)).fetchone()
    require(saved is not None, "INTERVAL_FIT_RECORD")
    row, old = map(decode, saved)
    require(old.get("record_digest") == key and old.get("record_bytes_digest") == raw_digest(saved[0]) and
            old.get("admission_digest") == raw_digest(canonical({k: v for k, v in old.items() if k != "admission_digest"})),
            "INTERVAL_FIT_RECORD")
    token = TrainingAdmission.reread_interval(admission, row, con=con, trust=trust, now=now, max_age=max_age)
    fresh = validated_admission(token, key)
    static = set(old["dependencies"]) | set(fresh["dependencies"])
    require(all(old["dependencies"].get(k) == fresh["dependencies"].get(k) for k in static - {"custody", "trust_snapshot"}),
            "INTERVAL_FIT_ADMISSION_CHANGED")
    supervision = fresh["supervision"]
    require(fresh["verified_profile"] == routed.PROFILE and fresh["decision_scope"] == routed.CREDIT_SCOPE
            and fresh["custody"]["authenticated_training_exposure"] and fresh["custody"]["partition"] == "fit"
            and fresh["generation_lock"]["authenticated_reward_policy"] and fresh["generation_lock"]["generation_id"] == protocol["generation"]
            and supervision["kind"] == "model-conditional-numerical-interval" and supervision["point_identified"] is False
            and supervision["empirical_ground_truth"] is False and fresh["target"]["value"] is None, "INTERVAL_FIT_ADMISSION")
    require(supervision["feature_names"] == [f["name"] for f in config["features"]] and
            all(supervision["target_scope"].get(k) == v for k, v in config["target"].items() if k != "scale_si"),
            "INTERVAL_FIT_COORDINATES")
    require(fresh["target"]["identified_target_enclosure"] == supervision["interval"], "INTERVAL_FIT_ENCLOSURE")
    return ([rational(x, 1024) for x in fresh["target"]["features"]],
            [rational(supervision["interval"][k], 1024) for k in ("lower", "upper")])


def replay(store, draft, protocol, pre, *, admission, trust, now, max_age, provided=None, post=None, terminal=None):
    con = store.connection
    require(con.in_transaction and type(admission) is TrainingAdmission, "INTERVAL_FIT_STRICT_ADMISSION")
    require(type(protocol) is dict and protocol["scientific_protocol"] == draft["scientific_protocol"] and
            protocol.get("routed_interval_learning") == interval_step.PROFILE and protocol["data_origin"] == "synthetic",
            "INTERVAL_FIT_ADOPTED_STUDY")
    trainer = canonical_doc(_material(con, draft["trainer_artifact"], provided), ("config",), interval_step.TRAINER)
    require(trainer["config"] == draft["config"], "INTERVAL_FIT_ADOPTED_OBJECTIVE")
    original = _material(con, draft["config"], provided)
    config = canonical_doc(original, ("features", "target", "learning_rate", "tie_rule", "objective"), interval_step.CONFIG)
    interval_step.validate_coordinates(config["features"], config["target"])
    require(config["target"]["target_id"] == protocol["target"] and
            config["target"]["quantity"]["dimension"] == protocol["criteria"]["unit"], "INTERVAL_FIT_COORDINATES")
    require(type(pre) is bytes and raw_digest(pre) == draft["pre"], "TRAINER_CHECKPOINT_BYTES")
    excluded = trust.withdrawn | trust.advisories
    trainer_inputs = {draft[k] for k in ("trainer", "trainer_artifact", "config", "reference_harness",
                                         "alternate_harness", "environment")}
    require(not excluded.intersection(trainer_inputs | set(protocol["authority_dependencies"])), "TRAINER_INPUT_WITHDRAWN")
    require(store.current_training_use("checkpoint", draft["pre"], withdrawn=excluded)["usable"], "TRAINER_INPUT_WITHDRAWN")
    records, batch = [], []
    for dataset in draft["datasets"]:
        state = store.current_training_use("dataset", dataset, withdrawn=excluded)
        require(state["usable"], "TRAINER_INPUT_WITHDRAWN")
        require(raw_digest(canonical(state["manifest"])) == dataset, "INTERVAL_FIT_DATASET")
        records.extend(state["manifest"]["records"])
    require(records and len(set(records)) == len(records), "INTERVAL_FIT_DATASET")
    for record in records:
        batch.append(_record(con, record, admission, protocol, config, trust, now, max_age))
    expected, before, after = interval_step.transition(pre, original, batch)
    checked = terminal is not None and terminal["status"] == "completed"
    if checked:
        totals = terminal["totals"]
        require(totals["optimizer_steps"] == 1 and totals["examples_seen"] == len(records), "INTERVAL_FIT_COUNTERS")
        require(totals["wall_ms"] <= 1000 * rational(protocol["compute"]["maximum_seconds"]), "INTERVAL_FIT_COMPUTE")
        require(post == expected and raw_digest(expected) == terminal["post"], "INTERVAL_FIT_POST_MISMATCH")
    else:
        require(post is None, "INTERVAL_FIT_POST_MISMATCH")
    return {
        "profile": interval_step.PROFILE, "objective": interval_step.OBJECTIVE, "tie_rule": interval_step.TIE_RULE,
        "features": config["features"], "target": config["target"], "learning_rate": config["learning_rate"],
        "scientific_protocol": draft["scientific_protocol"], "config": draft["config"], "trainer_artifact": draft["trainer_artifact"],
        "pre": draft["pre"], "expected_post": raw_digest(expected), "rows": len(batch), "ordered_records": raw_digest(canonical(records)),
        "objective_before": format_q(before), "objective_after": format_q(after), "objective_dimension": [0] * 7,
        "aggregation": "equal-mean-of-rowwise-worst-losses", "joint_uncertainty_scope": "cartesian-product-enclosure",
        "joint_endpoint_attainability_established": False, "statistical_independence_established": False,
        "supervision": "model-conditional-numerical-interval", "parameter_transition_verified": checked,
        "peak_memory_verified": False, "external_execution_independently_observed": False, "empirical_ground_truth": False,
        "generalization_established": False, "promotion_authorized": False,
    }
