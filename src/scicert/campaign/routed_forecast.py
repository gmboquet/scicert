"""Protected point forecasts from a governed linear fit to routed inventory intervals.

Both originals must identify the same endpoint support. Feature coordinates are
in SI, before the model's numerical normalization. Prediction offsets are a
separate prospective forecasting choice. The training enclosures describe a
numerical endpoint and do not determine any observational coverage probability.
"""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics.rational import format_q, rational
from ..policy.observed_training import symbol_scale, validate_target_chart
from . import interval_step, routed_interval_fit
from .scientific_transfer import check_governing, check_plan
from .measured_fit import _material, canonical_doc

RULE = "exact-linear-routed-interval-with-fixed-offsets/v1"
SUPPORT_COLUMN = "routed_support"
CASE_FORMAT = "scicert-routed-heldout-forecast-case/1"


def enabled(plan):
    return plan.get("checkpoint_execution", {}).get("rule") == RULE


def support(target, case, window, site):
    """Content identity for the adopted inventory at the end of this case's window."""
    return raw_digest(canonical({"format": "scicert-routed-inventory-measurement-support/1",
        "case": case, "site": site, "endpoint": "window-end", "window_seconds": window,
        **{k: target[k] for k in ("target_id", "field", "quantity", "claim", "intended_use", "time_datum", "frame")}}))


def case_commitment(plan, row):
    """Pre-training originals and physical scoring rule. Neither checkpoint output is needed."""
    design = {k: plan[k] for k in ("format", "target", "semantics", "error_unit", "error_scale",
                     "minimum_weighted_mae_gain", "maximum_case_error_increase", "interval_scoring", "checkpoint_execution")}
    case = {k: row[k] for k in ("case", "weight", "routed_site", "routed_window", "support", "observation",
                                 "observation_unit", "observation_chart", "locator", "predictor_source", "predictor_locator")}
    if "measurement_calibration" in plan:
        design["measurement_calibration"] = plan["measurement_calibration"]
        case["instrument_group"] = row["instrument_group"]
    return canonical({"format":CASE_FORMAT,"plan":design,"case":case})


def validate(plan):
    execution = plan["checkpoint_execution"]
    require(set(execution) == {"rule", "features", "target", "output_unit", "interval_offsets", "maximum_absolute_error_si"}
            and plan["semantics"] == "linear-difference", "ROUTED_FORECAST_RULE")
    require(rational(execution["maximum_absolute_error_si"], 128) >= 0, "ROUTED_FORECAST_ACCURACY")
    target = execution["target"]
    interval_step.validate_coordinates(execution["features"], target)
    axes, _ = symbol_scale(execution["output_unit"], difference=True)
    require(target["target_id"] == plan["target"] and tuple(target["quantity"]["dimension"]) == axes,
            "ROUTED_FORECAST_TARGET")
    names = {f["name"] for f in execution["features"]}
    require(target["target_id"] not in names | {SUPPORT_COLUMN}, "ROUTED_FORECAST_COLUMNS")


def validate_row(plan, row):
    execution = plan["checkpoint_execution"]
    target = execution["target"]
    window = row["routed_window"]
    site = row["routed_site"]
    require(type(site) is str and 0 < len(site) <= 128 and site.strip() == site, "ROUTED_FORECAST_SITE")
    require(type(window) is list and len(window) == 2 and rational(window[0], 1024) < rational(window[1], 1024)
            and support(target, row["case"], window, site) == row["support"], "ROUTED_FORECAST_SUPPORT")
    validate_target_chart({"unit": row["observation_unit"], "chart": row["observation_chart"]})
    (kind, axes, _), _, _ = unit(row["observation_chart"])
    require(kind == "difference" and axes == tuple(target["quantity"]["dimension"]), "ROUTED_FORECAST_TARGET_CHART")
    names = {f["name"] for f in execution["features"]} | {target["target_id"], SUPPORT_COLUMN}
    require(row["locator"]["measurement_column"] == target["target_id"] and row["predictor_locator"]["column"] not in names
            and row["locator"]["column"] not in names and
            row["predictor_locator"]["value"] == row["locator"]["value"] == row["case"], "ROUTED_FORECAST_LOCATOR")


def verify_inputs(execution, row, cells, observed_support):
    require(observed_support == row["support"], "ROUTED_FORECAST_SUPPORT")
    start, end = (rational(q, 1024) for q in row["routed_window"])
    time_features = {"window_start_seconds": start, "window_end_seconds": end, "duration_seconds": end - start}
    values = {f["name"]: rational(c, 1024) for f, c in zip(execution["features"], cells, strict=True)}
    require(all(values[k] == time_features[k] for k in values.keys() & time_features.keys()), "ROUTED_FORECAST_WINDOW")
    if {"initial_inventory_lower_si", "initial_inventory_upper_si"} <= values.keys():
        require(values["initial_inventory_lower_si"] <= values["initial_inventory_upper_si"], "ROUTED_FORECAST_INITIAL")


def predict(execution, checkpoint, features):
    value = interval_step.predict(checkpoint, features, expected_features=execution["features"], expected_target=execution["target"])
    symbol = execution["output_unit"]
    _, factor = symbol_scale(symbol, difference=True)
    return rational(value, 3072) / factor, symbol


def _check_documentary_route(con, study):
    """Honor a signed pretraining routed comparison even if a later proposal omits its rule."""
    if study is None:
        return
    selected = con.execute("SELECT original FROM science_protocols WHERE id=?", (study,)).fetchone()
    require(selected and raw_digest(selected[0]) == study, "ROUTED_FORECAST_STUDY_BINDING")
    declaration = decode(selected[0])
    require("transfer_design" not in declaration, "ROUTED_FORECAST_RULE_REQUIRED")
    for case in declaration.get("promotion_roster", []):
        require(not any(_case_documents(con, case)), "ROUTED_FORECAST_RULE_REQUIRED")


def _case_documents(con, case):
    for member in case["members"]:
        if member == case["source"]:
            continue
        row = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (member,)).fetchone()
        require(row and raw_digest(row[0]) == member, "ROUTED_FORECAST_CASE_COMMITMENT")
        if not row[0].startswith(b'{"case":'):
            continue
        try:
            item = decode(row[0])
        except VerificationError:
            continue
        if type(item) is dict and item.get("format") == CASE_FORMAT:
            yield member, item


def _metrology_design(con, plan, study):
    if "certificates" in plan.get("measurement_calibration",{}):
        from .metrology_authority import check_design_time
        adopted = con.execute("SELECT adopted_at FROM science_protocols WHERE id=?", (study,)).fetchone()
        require(adopted is not None, "METROLOGY_SIGNATURE_ORDER")
        check_design_time(plan,adopted[0])


def check_successor_roster(con, scope, baseline):
    """Check the successor's independently frozen measurement design before another fit."""
    from .observed_promotion import validate_prospective_scoring
    roster = scope["promotion_roster"]
    require(roster, "TRAINER_SUCCESSOR_ROSTER_REQUIRED")
    plan, cases = None, []
    for entry in roster:
        documents = list(_case_documents(con, entry))
        require(len(documents) == 1, "TRAINER_SUCCESSOR_CASE_COMMITMENT")
        pin, document = documents[0]
        require(set(document) == {"format","plan","case"} and raw_digest(canonical(document)) == pin and
                type(document["plan"]) is dict and type(document["case"]) is dict, "TRAINER_SUCCESSOR_CASE_COMMITMENT")
        case = document["case"]
        require(type(case.get("predictor_source")) is str and case.get("observation") == entry["source"] and
                set(entry["members"]) == {pin, entry["source"], case.get("predictor_source")}
                and "family" not in case and "cases" not in document["plan"], "TRAINER_SUCCESSOR_CASE_COMMITMENT")
        require(plan is None or plan == document["plan"], "TRAINER_SUCCESSOR_SCORING_RULE")
        plan = document["plan"]
        cases.append({**case, "family":entry["family"]})
    require(type(plan.get("checkpoint_execution")) is dict and enabled(plan), "TRAINER_SUCCESSOR_SCORING_RULE")
    validate_prospective_scoring({**plan, "cases":cases}, roster, baseline)
    if "transfer_design" in scope:
        check_plan(scope["transfer_design"], {**plan, "cases":cases})
    _metrology_design(con,plan,scope["scientific_protocol"])
    execution = plan["checkpoint_execution"]
    header = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (baseline,)).fetchone()
    require(header and raw_digest(header[0]) == baseline, "TRAINER_SUCCESSOR_SCORING_RULE")
    model = decode(header[0])
    require(type(model) is dict and execution["features"] == model.get("features") and execution["target"] == model.get("target")
            and plan["target"] == scope["target"] and execution["maximum_absolute_error_si"] == scope["criteria"]["threshold"],
            "TRAINER_SUCCESSOR_SCORING_RULE")


def accuracy(plan, cases, calibrated=None):
    _, scale = symbol_scale(plan["error_unit"], difference=True)
    maximum = (rational(calibrated["maximum_candidate_absolute_error_upper"],2048) if calibrated is not None else
               max(rational(case["candidate_absolute_error"], 2048) for case in cases)) * scale
    return maximum, maximum <= rational(plan["checkpoint_execution"]["maximum_absolute_error_si"], 128)


def assess_accuracy(scope, p, comparison, *, current, roster_matched):
    from .owner_criterion import unresolved_accuracy
    if not current or not roster_matched:
        return unresolved_accuracy("routed-forecast-evidence-or-roster-ineligible")
    plan = p["observed_scoring"]
    maximum, met = accuracy(plan, comparison["cases"], comparison.get("calibrated_comparison"))
    return {"status": "MET" if met else "EXCEEDED", "candidate_meets_threshold": met,
            "metric": "maximum-absolute-error", "scope": "protected-routed-inventory-measurements-on-adopted-suite",
            "target": scope["target"], "criteria_digest": scope["criteria_digest"],
            "threshold_si": scope["criteria"]["threshold"], "dimension": scope["criteria"]["unit"],
            "candidate_maximum_absolute_error_si": format_q(maximum), "case_count": len(comparison["cases"]),
            "checkpoint_inference_independently_executed": True, "scientific_qualification_established": False}


def check_update(gate, p, trust, now, max_age, *, cutoff, checkpoints=None, custody=None):
    """Resolve the actual signed training reservation. Recompute before authorizing protected use."""
    from .trainer_updates import _attest, _draft, _terminal
    plan = p.get("observed_scoring", {})
    con = gate.store.connection
    study = routed_interval_fit.required_study(con, p["campaign"], p["baseline"])
    if not enabled(plan):
        _check_documentary_route(con, study)
        return None, set()
    require(study is not None and gate.scientific_protocols is not None and gate.interval_admission is not None,
            "ROUTED_FORECAST_TRAINING_REQUIRED")
    require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='trainer_attempts'").fetchone(),
            "ROUTED_FORECAST_TRAINING_REQUIRED")
    rows = con.execute("SELECT id,request,opened,receipt,trace,envelope,payload,signature FROM trainer_attempts "
                       "WHERE campaign=? AND json_extract(CAST(receipt AS TEXT),'$.post')=?",
                       (p["campaign"], p["candidate"])).fetchmany(2)
    require(len(rows) == 1, "ROUTED_FORECAST_TRAINING_REQUIRED")
    attempt, request, opened, raw, trace, signed, payload, signature = rows[0]
    job = _draft(request)
    terminal = _terminal(raw, trace, attempt)
    env = decode(signed)
    _attest(raw, env, {env["payload"]["sha256"]:payload, env["signature"]["sha256"]:signature}, job["trainer"], trust, now)
    require(raw_digest(request) == attempt and job.get("fit_replay") == interval_step.PROFILE and job.get("scientific_protocol") == study
            and job["campaign"] == p["campaign"] and job["trainer"] == p["producer"] and job["reference_harness"] == p["harness_digest"]
            and job["pre"] == terminal["pre"] == p["baseline"] and terminal["post"] == p["candidate"]
            and terminal["status"] == "completed" and opened < env["issued_at"] <= cutoff, "ROUTED_FORECAST_TRAINER_BINDING")
    scope = gate.scientific_protocols.require_for_training(study, con=con, checkpoint=job["pre"], datasets=job["datasets"],
        trainer=job["trainer"], trainer_artifact=job["trainer_artifact"], reference_harness=job["reference_harness"],
        trust=trust, now=now, max_age=max_age, before_outcomes=False)
    require(scope["criteria"]["threshold"] == plan["checkpoint_execution"]["maximum_absolute_error_si"],
            "ROUTED_FORECAST_ACCURACY")
    check_governing(scope, p)
    require(scope["suite_digest"] == p["suite_digest"] and scope["generation"] == p["confirmation"]["generation"]
            and scope["target"] == plan["target"], "ROUTED_FORECAST_STUDY_BINDING")
    manifest = gate.store.current_training_use("checkpoint", p["candidate"])["manifest"]
    require(manifest["parents"] == [p["baseline"]] and manifest["datasets"] == job["datasets"] and
            manifest["host_supplied_baseline"] is False and
            routed_interval_fit.check_checkpoint(gate.store, job, scope, terminal, env, raw, trust), "ROUTED_FORECAST_ANCESTRY")
    config = canonical_doc(_material(con, job["config"], None), ("features", "target", "objective", "tie_rule", "learning_rate"),
                           interval_step.CONFIG)
    execution = plan["checkpoint_execution"]
    require(all(canonical(execution[k]) == canonical(config[k]) for k in ("features","target")), "ROUTED_FORECAST_COORDINATES")
    _metrology_design(con,plan,study)
    roster = scope["promotion_roster"]
    require(roster and [(r["case_id"], r["source"], r["family"]) for r in roster] ==
            [(r["case"], r["observation"], r["family"]) for r in plan["cases"]], "ROUTED_FORECAST_ROSTER")
    for expected, case in zip(roster, plan["cases"], strict=True):
        document = case_commitment(plan, case)
        pin = raw_digest(document)
        require(len(expected["members"]) == 3 and {pin, case["predictor_source"], case["observation"]} == set(expected["members"]) and
                con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (pin,)).fetchone() == (document,),
                "ROUTED_FORECAST_CASE_COMMITMENT")
    if custody is not None:
        declared = {r["family"]:r["members"] for r in roster}
        require(all(c["family_sources"] == declared.get(c["family"]) for c in custody["case_custody"]),
                "ROUTED_FORECAST_ROSTER")
    if checkpoints is None:
        row = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (job["pre"],)).fetchone()
        require(row is not None, "ROUTED_FORECAST_TRAINING_REQUIRED")
        fit = routed_interval_fit.replay(gate.store, job, scope, row[0], admission=gate.interval_admission,
                                        trust=trust, now=now, max_age=max_age)
    else:
        require(type(checkpoints) is dict and all(type(checkpoints.get(p[k])) is bytes
                and 0 < len(checkpoints[p[k]]) <= 524288 and raw_digest(checkpoints[p[k]]) == p[k] for k in ("baseline", "candidate")),
                "PROMOTION_OBSERVED_ORIGINAL_BINDING")
        fit = routed_interval_fit.replay(gate.store, job, scope, checkpoints[p["baseline"]], post=checkpoints[p["candidate"]],
                                        terminal=terminal, admission=gate.interval_admission, trust=trust, now=now, max_age=max_age)
    require(fit["expected_post"] == p["candidate"], "ROUTED_FORECAST_ANCESTRY")
    binding = {"trainer_attempt": attempt, "trainer_receipt": raw_digest(raw), "scientific_protocol": study,
               "fit_replay": interval_step.PROFILE, "config": job["config"]}
    return binding, ({attempt, raw_digest(raw), raw_digest(signed), raw_digest(trace), study, job["config"],
                      job["trainer_artifact"], *scope["authority_dependencies"]} |
                     {raw_digest(signature), raw_digest(payload)})
