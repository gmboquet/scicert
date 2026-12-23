"""Exact model replay under the measured study, shared by the train and review gates."""
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy.observed_training import symbol_scale, validate_target_chart


WIRE_LIMITS = Limits(bytes=65536, depth=12, nodes=4096, string_chars=2048)


def canonical_doc(raw, fields, fmt):
    value = decode(raw, WIRE_LIMITS)
    require(type(value) is dict and set(value) == {"format", *fields} and
            value["format"] == fmt and canonical(value, WIRE_LIMITS) == raw, "LINEAR_FIT_FORMAT")
    return value


def check_coordinates(d, expected_features, expected_target):
    features, target = d["features"], d["target"]
    require(type(features) is list and 1 <= len(features) <= 128 and
            all(type(f) is dict and set(f) == {"column", "unit"} for f in features)
            and type(target) is dict and set(target) in ({"column", "unit", "target_id"},
                                                         {"column", "unit", "target_id", "chart"})
            and type(target["target_id"]) is str and target["target_id"].strip(), "LINEAR_FIT_COORDINATES")
    columns = [f["column"] for f in [*features, target]]
    require(all(type(c) is str and c.strip() for c in columns) and len(set(columns)) == len(columns),
            "LINEAR_FIT_COORDINATES")
    for field in [*features, target]:
        symbol_scale(field["unit"])
    if "chart" in target:
        validate_target_chart(target)
    require((expected_features is None or features == expected_features) and
            (expected_target is None or target == expected_target), "LINEAR_FIT_COORDINATES")


def bounded(q):
    require(max(abs(q.numerator).bit_length(), q.denominator.bit_length()) <= 3072, "LINEAR_FIT_PRECISION")
    return q


def dot(weights, bias, xs):
    require(len(xs) == len(weights), "LINEAR_FIT_DIMENSION")
    total = bias
    for w, x in zip(weights, xs, strict=True):
        total = bounded(total + bounded(w * x))
    return total


def _material(con, key, provided):
    if provided is None:
        row = con.execute("SELECT contents FROM trainer_update_files WHERE id=?", (key,)).fetchone()
        raw = row[0] if row else None
    else:
        raw = provided.get(key)
    require(type(raw) is bytes and raw_digest(raw) == key, "TRAINER_ARTIFACT_BINDING")
    return raw


def replay(store, d, protocol, pre, *, provided=None, post=None, terminal=None):
    """Called inside the trainer transaction after the owner protocol revalidated the originals."""
    from . import calibrated_fit, linear_fit, relu_fit

    con = store.connection
    require(con.in_transaction and type(protocol) is dict and protocol.get("scientific_protocol") == d["scientific_protocol"]
            and protocol.get("owner_attested_measured_study_adopted") is True, "LINEAR_FIT_MEASURED_STUDY")
    measured = protocol["measured_study"]
    profile = d.get("fit_replay")
    models = {linear_fit.PROFILE: linear_fit, relu_fit.PROFILE: relu_fit, calibrated_fit.PROFILE: calibrated_fit}
    require(profile in models, "TRAINER_FIT_REPLAY_PROFILE")
    model = models[profile]
    rule = measured.get("verified_learning")
    if rule is not None:
        require(rule["fit_replay"] == profile, "TRAINER_OWNER_VERIFIED_UPDATE_REQUIRED")
    executable = canonical_doc(_material(con, d["trainer_artifact"], provided), ("config",), model.TRAINER)
    require(executable["config"] == d["config"], "LINEAR_FIT_ADOPTED_OBJECTIVE")
    config = _material(con, d["config"], provided)
    require(type(pre) is bytes and raw_digest(pre) == d["pre"], "TRAINER_CHECKPOINT_BYTES")
    target_schema = {**measured["target"], "target_id": protocol["target"]}
    records, rows = [], []
    for dataset in d["datasets"]:
        state = store.current_training_use("dataset", dataset)
        require(state["usable"] and raw_digest(canonical(state["manifest"])) == dataset, "LINEAR_FIT_DATASET")
        for record in state["manifest"]["records"]:
            row = con.execute("SELECT record FROM training_admitted_records WHERE identity=?", (record,)).fetchone()
            require(row is not None, "LINEAR_FIT_DATASET")
            value = decode(row[0])
            require(value["record_digest"] == record and value["target"]["target_id"] == protocol["target"],
                    "LINEAR_FIT_DATASET")
            records.append(record)
            xs = [rational(x, 1024) for x in value["target"]["features"]]
            rows.append((xs, rational(value["target"]["value"], 1024)))
    signed_records = [s["record"] for s in measured["tasks"]]
    require(0 < len(rows) == len(signed_records) <= 128 and len(set(records)) == len(rows)
            and set(records) == set(signed_records), "LINEAR_FIT_DATASET")
    details = {}
    objective_name = "half-mean-squared-coordinate-error"
    if model is calibrated_fit:
        require(rule is not None and "fit_calibration" in measured, "CALIBRATED_FIT_DESIGN")
        expected, objective, details = model.transition(pre, measured["features"], target_schema, config,
                                                       rows, records, measured["fit_calibration"])
        objective_name, steps = model.OBJECTIVE, 1
    else:
        expected, objective, steps = model.transition(pre, measured["features"], target_schema, config, rows)
    checked = terminal is not None and terminal["status"] == "completed"
    if checked:
        require(terminal["totals"]["optimizer_steps"] == steps and terminal["totals"]["examples_seen"] == steps * len(rows),
                "LINEAR_FIT_COUNTERS")
        require(post == expected and raw_digest(expected) == terminal["post"], "LINEAR_FIT_POST_MISMATCH")
    else:
        require(post is None, "LINEAR_FIT_POST_MISMATCH")
    return {"profile": profile, "objective": objective_name, **details,
            "scientific_protocol": d["scientific_protocol"], "config": d["config"], "trainer_artifact": d["trainer_artifact"],
            "pre": d["pre"], "expected_post": raw_digest(expected), "rows": len(rows),
            **({"replayed_optimizer_steps": steps, "replayed_row_visits": steps * len(rows)}
               if profile == relu_fit.PROFILE else {}),
            "ordered_records": raw_digest(canonical(records)), "objective_before": format_q(objective),
            "parameter_transition_verified": checked, "external_execution_independently_observed": False,
            "generalization_established": False, "promotion_authorized": False}
