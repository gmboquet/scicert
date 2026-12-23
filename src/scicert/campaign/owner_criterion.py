"""Compare protected observations with the accuracy criterion the scientific owners adopted."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import unit as measure_unit
from ..numerics.rational import format_q, rational
from ..policy.observed_training import symbol_scale, validate_target_chart
from . import calibrated_fit, checkpoint_forecast, measured_fit


INTAKE = "scicert-training-measurement-intake/4"
VERIFIED_INTAKE = "scicert-training-measurement-intake/5"
_FIELDS = {"case", "observation", "locator", "observation_unit", "semantics", "chart", "spatial_support", "temporal_support"}
_SCOPE = "maximum-absolute-error-against-reported-values-on-the-declared-protected-cases"


def measurement_support(target, row):
    """Digest for both forecast originals' support field. No forecast or observed value is an input."""
    return raw_digest(canonical({"format": "scicert-protected-measurement-coordinate/1", "target": target, "coordinate": row}))


def _label(value, limit):
    return type(value) is str and 0 < len(value) <= limit and value.strip() == value


def validate_promotion_measurements(basis, roster):
    """Check a complete prospective map from sealed case originals to the common measured target."""
    code = "SCIENTIFIC_PROTOCOL_PROMOTION_COORDINATES"
    rows = basis["promotion_measurements"]
    require(type(rows) is list and len(rows) == len(roster) > 0, code)
    fit_type, _, _ = measure_unit(basis["target"]["chart"])
    for declared, row in zip(roster, rows, strict=True):
        require(type(row) is dict and set(row) == _FIELDS and
                (row["case"], row["observation"]) == (declared["case_id"], declared["source"]), code)
        locator = row["locator"]
        require(type(locator) is dict and set(locator) == {"column", "value", "measurement_column"} and
                all(_label(v, 128) for v in locator.values()) and locator["column"] != locator["measurement_column"] and
                all(_label(row[k], 512) for k in ("spatial_support", "temporal_support")), code)
        validate_target_chart({"unit": row["observation_unit"], "chart": row["chart"]})
        heldout_type, _, _ = measure_unit(row["chart"])
        require(heldout_type == fit_type, code)
        # The current observed forecast scorer implements vector differences and temperature points.
        # A nominal datum must accompany each point. Its physical realization remains an owner declaration.
        if fit_type[0] == "point":
            require(row["semantics"] == "absolute-temperature" and row["observation_unit"] in ("K", "degC", "degF"), code)
        else:
            require(row["semantics"] == "linear-difference", code)


def unresolved_accuracy(reason):
    return {"status": "UNRESOLVED", "reason": reason, "candidate_meets_threshold": None, "scope": _SCOPE}


def validate_learning_plan(basis, declaration):
    """Bind every prospective predictor cell and both linear evaluation charts before training."""
    from .lineage import _digest
    rule = basis["verified_learning"]
    fields = {"fit_replay", "checkpoint_execution", "predictors"}
    if type(rule) is dict and rule.get("fit_replay") == calibrated_fit.PROFILE:
        fields.add("fit_calibration")
    require(type(rule) is dict and set(rule) in (fields,fields | {"measurement_calibration"}) and
            type(rule["fit_replay"]) is str and rule["fit_replay"] in checkpoint_forecast.RULES_BY_FIT, "SCIENTIFIC_PROTOCOL_VERIFIED_LEARNING")
    coords = basis["promotion_measurements"]
    plan = {"checkpoint_execution":rule["checkpoint_execution"], "target":declaration["target"],
            "semantics":coords[0]["semantics"], "cases":[]}
    checkpoint_forecast.validate(plan)
    require(rule["checkpoint_execution"]["rule"] == checkpoint_forecast.RULES_BY_FIT[rule["fit_replay"]],
            "SCIENTIFIC_PROTOCOL_LEARNING_SCHEMA")
    require(rule["checkpoint_execution"]["features"] == basis["features"] and
            rule["checkpoint_execution"]["target"] == {**basis["target"], "target_id":declaration["target"]},
            "SCIENTIFIC_PROTOCOL_LEARNING_SCHEMA")
    predictors = rule["predictors"]
    require(type(predictors) is list and len(predictors) == len(coords), "SCIENTIFIC_PROTOCOL_PREDICTORS")
    for predictor, coord in zip(predictors, coords, strict=True):
        keys = {"case","predictor_source","predictor_locator"}
        if "measurement_calibration" in rule:
            keys.add("instrument_group")
        require(type(predictor) is dict and set(predictor) == keys and
                predictor["case"] == coord["case"], "SCIENTIFIC_PROTOCOL_PREDICTORS")
        _digest(predictor["predictor_source"], "SCIENTIFIC_PROTOCOL_PREDICTORS")
        row = {**predictor, "observation_chart":coord["chart"], "observation_unit":coord["observation_unit"],
               "locator":coord["locator"]}
        checkpoint_forecast.validate_row(plan, row)
        plan["cases"].append(row)
    sources = set(checkpoint_forecast.selections(plan))
    if "measurement_calibration" in rule:
        from . import calibrated_promotion
        from .observed_promotion import _chart
        dimension, _ = symbol_scale(basis["criterion_unit"], difference=True)
        plan["measurement_calibration"] = rule["measurement_calibration"]
        calibrated_promotion.validate(plan,plan["cases"],sources | {c["observation"] for c in coords} |
                                      {declaration["checkpoint"]},_chart,dimension)
        sources.update(calibrated_promotion.pins(plan))
    return sources


def learning_study(con, campaign, baseline):
    if not con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='science_verified_learning'").fetchone():
        return None
    row = con.execute("SELECT protocol FROM science_verified_learning WHERE campaign=? AND baseline=?",
                      (campaign, baseline)).fetchone()
    return row[0] if row else None


def require_executed_plan(governing, p):
    from .promotion import EXECUTED_FORMAT
    from .scientific_transfer import check_governing
    check_governing(governing, p)
    study = governing["measured_study"]
    rule = study["verified_learning"]
    require(p["format"] == EXECUTED_FORMAT, "PROMOTION_OWNER_EXECUTED_FORECAST_REQUIRED")
    plan = p["observed_scoring"]
    require(plan["checkpoint_execution"] == rule["checkpoint_execution"] and
            plan.get("measurement_calibration") == rule.get("measurement_calibration") and
            p["suite_digest"] == governing["suite_digest"] and p["confirmation"]["generation"] == governing["generation"] and
            len(plan["cases"]) == len(rule["predictors"]), "PROMOTION_OWNER_EXECUTION_PLAN")
    for case, coord, predictor, roster in zip(plan["cases"], study["promotion_measurements"], rule["predictors"],
                                              governing["promotion_roster"], strict=True):
        require(all(case.get(k) == predictor[k] for k in predictor) and
                all(case[k] == coord[k] for k in ("case","observation","observation_unit","locator")) and
                case["observation_chart"] == coord["chart"] and case["family"] == roster["family"] and
                case["support"] == measurement_support(governing["target"], coord), "PROMOTION_OWNER_EXECUTION_CASE")


def roster_matches(governing, protocol, scope):
    if not governing or not scope["protected_confirmation_checked"] or len(protocol["cases"]) != len(scope["case_custody"]):
        return False
    actual = [{"case_id": case, "family": proof["family"], "members": proof["family_sources"], "source": proof["source"]}
              for case, proof in zip(protocol["cases"], scope["case_custody"], strict=True)]
    return (governing["generation"] == scope["generation"] and governing["suite_digest"] == protocol["suite_digest"]
            and governing.get("promotion_roster") == actual)


def promotion_study(con, protocol, resolver, *, candidate_manifest, trust, now, max_age, cutoff, store=None, report=None):
    """Resolve a campaign's /4 reservation from host records; a caller cannot omit the link.

    The completed checkpoint identifies the job. An unfinished job on the same baseline prevents
    an early freeze or decision from racing the registration of its result.
    """
    from .scientific_training_protocol import MEASURED_FORMAT
    from .trainer_updates import _attest, _draft, _terminal

    required = learning_study(con, protocol["campaign"], protocol["baseline"])
    if con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='trainer_attempts'").fetchone() is None:
        require(required is None, "PROMOTION_OWNER_VERIFIED_UPDATE_REQUIRED")
        return None, None, set()
    # Indexed campaign lookup. Do not load traces or signature attachments from unrelated jobs.
    rows = con.execute("SELECT id,request,opened,receipt FROM trainer_attempts WHERE campaign=? "
                       "AND (receipt IS NULL OR json_extract(CAST(receipt AS TEXT),'$.post')=?) ORDER BY rowid",
                       (protocol["campaign"], protocol["candidate"]))
    match = None
    for attempt, request, opened, terminal in rows:
        require(raw_digest(request) == attempt, "PROMOTION_TRAINER_RESERVATION")
        job = _draft(request)
        require(job["campaign"] == protocol["campaign"], "PROMOTION_TRAINER_RESERVATION")
        science = job.get("scientific_protocol")
        if science is None:
            continue
        if terminal is None and job["pre"] != protocol["baseline"]:
            continue
        adopted = con.execute("SELECT original,adopted_at FROM science_protocols WHERE id=?", (science,)).fetchone()
        require(adopted and raw_digest(adopted[0]) == science and adopted[1] is not None and adopted[1] <= opened,
                "PROMOTION_SCIENTIFIC_RESERVATION")
        declaration = decode(adopted[0])
        if declaration["format"] != MEASURED_FORMAT:
            continue
        basis_id = declaration["science_basis"]
        basis = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (basis_id,)).fetchone()
        require(basis and raw_digest(basis[0]) == basis_id, "PROMOTION_SCIENTIFIC_RESERVATION")
        if decode(basis[0])["format"] not in (INTAKE, VERIFIED_INTAKE):
            continue
        require(terminal is not None, "PROMOTION_SCIENTIFIC_TRAINER_PENDING")
        require(match is None, "PROMOTION_AMBIGUOUS_SCIENTIFIC_RESERVATION")
        trace, raw_envelope, payload, signature = con.execute(
            "SELECT trace,envelope,payload,signature FROM trainer_attempts WHERE id=?", (attempt,)).fetchone()
        r = _terminal(terminal, trace, attempt)
        env = decode(raw_envelope)
        attachments = {env["payload"]["sha256"]: payload, env["signature"]["sha256"]: signature}
        _attest(terminal, env, attachments, job["trainer"], trust, now)
        require(r["status"] == "completed" and r["pre"] == job["pre"] == protocol["baseline"] and
                r["post"] == protocol["candidate"] and job["trainer"] == protocol["producer"] and
                job["reference_harness"] == protocol["harness_digest"] and opened < env["issued_at"] <= cutoff and
                candidate_manifest["parents"] == [job["pre"]] and candidate_manifest["datasets"] == job["datasets"] and
                candidate_manifest["host_supplied_baseline"] is False,
                "PROMOTION_SCIENTIFIC_TRAINER_BINDING")
        require(resolver is not None, "PROMOTION_SCIENTIFIC_RESOLVER_REQUIRED")
        scope = resolver.require_for_training(science, con=con, checkpoint=job["pre"], datasets=job["datasets"],
            trainer=job["trainer"], trainer_artifact=job["trainer_artifact"], reference_harness=job["reference_harness"],
            trust=trust, now=now, max_age=max_age, before_outcomes=False)
        require(scope["campaign"] == protocol["campaign"] and scope["measured_study"].get("promotion_measurements"),
                "PROMOTION_SCIENTIFIC_RESERVATION")
        binding = {"trainer_attempt": attempt, "trainer_receipt": raw_digest(terminal), "scientific_protocol": science,
                   "criteria_digest": scope["criteria_digest"]}
        rule = scope["measured_study"].get("verified_learning")
        selection_dependencies = set()
        if rule:
            if job["generation"] > 1:
                from .routed_selection import measured_dependencies
                selection_dependencies = measured_dependencies(con, job, attempt, r["post"])
                require(not selection_dependencies.intersection(trust.withdrawn | trust.advisories),
                        "TRAINER_PREVIOUS_SELECTION_WITHDRAWN")
            require(required == science and job.get("fit_replay") == rule["fit_replay"], "PROMOTION_OWNER_VERIFIED_UPDATE_REQUIRED")
            if rule["fit_replay"] == calibrated_fit.PROFILE:
                from .fit_update_lineage import check_checkpoint
                require(store is not None and store.connection is con and
                        check_checkpoint(store, job, scope, r, env, terminal, trust), "CALIBRATED_FIT_ANCESTRY")
            require_executed_plan(scope, protocol)
            from .metrology_authority import check_design_time
            check_design_time(protocol["observed_scoring"],adopted[1])
            binding["verified_learning"] = raw_digest(canonical(rule))
            if report is not None:
                from .promotion import _unpack_observed
                ids = [protocol["baseline"], protocol["candidate"]]
                checkpoints = _unpack_observed({i:report["observed_originals"][i] for i in ids})
                require(store is not None and store.connection is con, "PROMOTION_OWNER_FIT_TRANSACTION")
                fit = measured_fit.replay(store, job, scope, checkpoints[ids[0]], post=checkpoints[ids[1]], terminal=r)
                require(fit["parameter_transition_verified"], "PROMOTION_OWNER_VERIFIED_UPDATE_REQUIRED")
        dependencies = {raw_digest(trace), raw_digest(raw_envelope), env["payload"]["sha256"], env["signature"]["sha256"],
                        job["config"], job["environment"], job["alternate_harness"], *binding.values(), *scope["authority_dependencies"], *selection_dependencies}
        match = binding, scope, dependencies
    require(required is None or match is not None and match[0]["scientific_protocol"] == required,
            "PROMOTION_OWNER_VERIFIED_UPDATE_REQUIRED")
    return match if match is not None else (None, None, set())


def evaluate_owner_accuracy(governing, protocol, scores, *, roster_matched, evidence_current):
    """Use inputs freshly validated in TrainerUpdates.assess, including scores replayed from original bytes."""
    study = (governing or {}).get("measured_study", {})
    coordinates = study.get("promotion_measurements")
    if not coordinates:
        return unresolved_accuracy("no-owner-adopted-protected-measurement-coordinates")
    if not roster_matched:
        return unresolved_accuracy("protected-roster-or-generation-mismatch")
    plan = protocol.get("observed_scoring")
    comparison = scores.get("observed_comparison")
    if not plan or not comparison:
        return unresolved_accuracy("no-original-observed-comparison")
    if "verified_learning" in study:
        require_executed_plan(governing, protocol)
        require(comparison["checkpoint_inference_independently_executed"], "PROMOTION_OWNER_EXECUTED_FORECAST_REQUIRED")
    if not evidence_current:
        return unresolved_accuracy("evidence-or-checkpoint-ineligible")
    criteria = governing["criteria"]
    if (criteria["metric"], criteria["direction"], criteria["target"]) != (
            "maximum-absolute-error", "at-most", plan["target"]) or plan["target"] != governing["target"]:
        return unresolved_accuracy("target-or-criterion-mismatch")
    dimension, source_scale = symbol_scale(comparison["error_unit"], difference=True)
    criterion_dimension, criterion_scale = symbol_scale(study["criterion_unit"], difference=True)
    if dimension != criterion_dimension or list(dimension) != criteria["unit"]:
        return unresolved_accuracy("error-unit-dimension-mismatch")
    if len(coordinates) != len(plan["cases"]) or len(coordinates) != len(comparison["cases"]):
        return unresolved_accuracy("incomplete-observed-comparison")
    errors = []
    calibrated = comparison.get("calibrated_comparison") if "measurement_calibration" in study.get("verified_learning",{}) else None
    if "measurement_calibration" in study.get("verified_learning",{}) and not calibrated:
        return unresolved_accuracy("missing-adopted-instrument-calibration")
    maxima = {"baseline": 0, "candidate": 0}
    for coord, request, observed in zip(coordinates, plan["cases"], comparison["cases"], strict=True):
        if "checkpoint_execution" in plan and coord["chart"] != request["observation_chart"]:
            return unresolved_accuracy("protected-measurement-chart-mismatch")
        if not (all(coord[key] == request[key] for key in ("case", "observation", "locator", "observation_unit")) and
                coord["semantics"] == plan["semantics"] and
                measurement_support(governing["target"], coord) == request["support"]):
            return unresolved_accuracy("protected-measurement-coordinate-mismatch")
        # _scores already bound both forecast files to this exact support, case, model, and harness.
        result = {"case": coord["case"], "support": request["support"], "observation": coord["observation"]}
        for arm in maxima:
            value = (calibrated["cases"][coord["case"]][arm+"_error_upper"] if calibrated is not None else
                     observed[arm+"_absolute_error"])
            error = rational(value,2048) * source_scale / criterion_scale
            result[arm] = format_q(error)
            maxima[arm] = max(maxima[arm], error)
        errors.append(result)
    met = maxima["candidate"] <= rational(criteria["threshold"])
    return {"status": "MET" if met else "EXCEEDED", "candidate_meets_threshold": met,
            "scope":"uniform-over-shared-instrument-corrections-on-protected-cases" if calibrated is not None else _SCOPE,
            "criteria_digest": governing["criteria_digest"], "target": criteria["target"], "metric": criteria["metric"],
            "threshold": criteria["threshold"], "error_unit": study["criterion_unit"], "case_count": len(errors),
            "case_absolute_errors": errors, "baseline_maximum_absolute_error": format_q(maxima["baseline"]),
            "candidate_maximum_absolute_error": format_q(maxima["candidate"]),
            "candidate_worst_cases": [row["case"] for row in errors if row["candidate"] == format_q(maxima["candidate"])],
            "physical_measurement_accuracy_established": False,
            "checkpoint_inference_independently_executed": comparison["checkpoint_inference_independently_executed"],
            "population_generalization_established": False}
