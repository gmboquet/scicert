"""Compare protected scientific decision outcomes over verified checkpoint updates."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence import calibrated_proxy_history, calibration_mixture_posterior as mixture, finite_world_measurements
from ..numerics.rational import format_q, rational
from ..policy import identification_reward
from . import calibration_probability_cases, decision_fit, decision_transfer, promotion_panel, promotion_risk


def _statistical_conditions(test, tasks, coordinates):
    blocks = {}
    for case, task in tasks.items():
        member = raw_digest(canonical([task, coordinates[case]])) if coordinates else task
        blocks.setdefault(test["case_blocks"][case], []).append(member)
    groups = {k: sorted(v) for k, v in blocks.items()}
    conditions = {**test, "case_blocks": sorted(groups.values())}
    if not coordinates:
        return conditions
    # Match block membership across fresh family identifiers using a census or
    # the scientific condition commitments signed before the sample was drawn.
    if "campaign_risk" in test:
        promotion_risk.validate(test)
        # The spending law fixes the level for each ordinal in the gate's signed history.
        # The applied level and ordinal remain in that comparison's promotion receipt.
        del conditions["alpha"]
        conditions["campaign_risk"] = {k: v for k, v in test["campaign_risk"].items() if k != "index"}
    panel = test.get("finite_panel")
    if panel and panel["rule"] == promotion_panel.STRATIFIED:
        conditions["finite_panel"] = {**panel, "strata": sorted((
            {**s, "blocks": sorted(groups[k] for k in s["blocks"])} for s in panel["strata"]), key=canonical)}
    if "sequential_rule" in test:
        rule = test["sequential_rule"]
        conditions["sequential_rule"] = {**rule, "block_order": [groups[k] for k in rule["block_order"]]}
    return conditions


def validate_case_conditions(p):
    from . import decision_sampling

    pins = p["decision_transfer"]["case_conditions"]
    require(decision_sampling.partial(p) and type(pins) is dict and pins.keys() == set(p["cases"]),
            "DECISION_FRAME_CONDITIONS")
    for key in pins.values():
        identification_reward._digest(key)


def _forward_condition(ref, document, calibrations=None, family=None):
    # Compare the same scientific law on fresh physical supports. Number sites by first
    # occurrence in a fixed traversal; this preserves equalities across target, channels
    # and every dynamics state, including those which are not probed directly.
    sites = {}
    def site(name):
        # Named geometry/footprint artifacts carry their own immutable physical meaning.
        return name if identification_reward._RE.fullmatch(name) else sites.setdefault(name, len(sites))

    def probe(p):
        return {**p, "support": site(p["support"])}

    probes = ref["probes"]
    probes = {"target": probe(probes["target"]),
              "channels": {k: probe(p) for k, p in sorted(probes["channels"].items())}}
    laws, worlds = {}, {}
    for name, world in sorted(ref["worlds"].items()):
        pin = world["dynamics"]
        if pin not in laws:
            law = document(pin)
            supports = {state: site(support) for state, support in sorted(law["supports"].items())}
            laws[pin] = raw_digest(canonical({**law, "supports": supports}, identification_reward.LIMITS))
        worlds[name] = {"dynamics": laws[pin]}
    physical = {**ref, "probes": probes, "worlds": worlds}
    def curves(group):
        return {name: probe(document(pin)) for name, pin in sorted(group.items())}

    if family is not None:
        return {"format": mixture.PROTOCOL, "physical_model": physical,
                "calibrations": {label: curves(group) for label, group in sorted(family.items())}}
    if calibrations is None:
        return physical
    # Fresh originals may name fresh sites. Keep each sensor's function,
    # discrepancy, units, datum and footprint tied to its physical probe.
    return {"format": calibrated_proxy_history.MODEL, "physical_model": physical, "calibrations": curves(calibrations)}


def _case_condition(row, document, *, prospective):
    task, ref = document(row["task"]), document(row["reference"])
    question = {k: v for k, v in task.items() if k not in ("task_id", "reference_digest")}
    calibrations = family = None
    if ref.get("format") == mixture.PROTOCOL:
        require(task.get("format") == identification_reward.PROBABILITY_RANGE_TASK and
                task.get("reference_digest") == row["reference"] and type(task.get("posterior_request")) is dict
                and task["posterior_request"].get("protocol_digest") == row["reference"], "DECISION_FRAME_ORIGINAL")
        family = calibration_probability_cases.wrappers(ref, document)
        ref = document(ref["physical_model"])
        question["posterior_request"] = {k: v for k, v in task["posterior_request"].items() if k != "protocol_digest"}
    elif ref.get("format") == calibrated_proxy_history.MODEL:
        calibrations = ref["calibrations"]
        ref = document(ref["physical_model"])
    if ref.get("format") in finite_world_measurements.FORMATS:
        channels = {}
        supports = {}
        planned_channels = ref.get("forecast_channels", ())
        for name, spec in ref["channels"].items():
            channels[name] = {k: v for k, v in spec.items() if k not in ("source", "support")}
            if ref["format"] == finite_world_measurements.AFFINE_FORMAT:
                supports.setdefault(spec["support"], []).append(name)
            if prospective:
                observation = document(spec["source"])
                error_role = "planned_error_in_reference_units" if name in planned_channels else "observed_error_in_reference_units"
                channels[name][error_role] = format_q(
                    rational(observation["absolute_error"], 256) * rational(observation["unit"]["scale"], 256))
                if ref["format"] in finite_world_measurements.DATED_FORMATS:
                    channels[name]["registered_age_bounds_seconds"] = observation["age"]
        ref = {**ref, "channels": channels}
        if supports:
            # Fresh site identifiers may differ while the physical grouping of channels must agree.
            ref["shared_channel_supports"] = sorted(sorted(group) for group in supports.values())
        del ref["model_id"]
        if ref["format"] in finite_world_measurements.TRAJECTORY_FORMATS:
            ref = _forward_condition(ref, document, calibrations, family)
    elif prospective:
        ref = {k: v for k, v in ref.items() if k != "claim"}
        ref["discriminating_observations"] = [
            {k: v for k, v in obs.items() if k not in ("observed_value", "source_digest")}
            for obs in ref["discriminating_observations"]]
    return raw_digest(canonical([question, ref, document(row["input"])["choices"]]))


def case_condition(row, originals):
    """Compute one custodian's prospective task commitment from its original documents."""
    def document(key):
        raw = originals.get(key)
        require(type(raw) is bytes and raw_digest(raw) == key, "DECISION_FRAME_ORIGINAL")
        return decode(raw, identification_reward.LIMITS)
    return _case_condition(row, document, prospective=True)


def frame_conditions(protocol, originals):
    """Build a prospective frame privately. Return only the scientific condition pins."""
    from . import decision_sampling, identification_promotion
    from .promotion import _protocol

    p = _protocol(protocol, prospective=True)
    require("decision_transfer" in p and decision_sampling.partial(p), "DECISION_FRAME_CONDITIONS")
    plan, design = p["decision_scoring"], p["decision_transfer"]
    needed = {key for row in plan["cases"] for key in (row["task"], *row["protected_json"], *identification_promotion.simulation_pins(row))}
    require(type(originals) is dict and originals.keys() == needed and
            all(type(raw) is bytes and raw_digest(raw) == pin for pin, raw in originals.items()), "DECISION_FRAME_ORIGINAL")
    levels = {case: cell["levels"] for cell in design["cells"] for case in cell["cases"]}
    bins = decision_transfer.physical_bins(design)
    pins = {}
    reserved = identification_promotion.private_identities(plan["cases"])
    for row in plan["cases"]:
        prep, refs = identification_promotion.opened_case(row, originals, reserved=reserved)
        identification_promotion._input(originals[row["input"]], row, plan)
        decision_transfer.measured_site(design, row["case"], levels[row["case"]],
                                       identification_promotion.transfer_measurements(prep, refs), refs, bins=bins)
        pins[row["case"]] = case_condition(row, originals)
    require(pins == design.get("case_conditions", pins), "DECISION_FRAME_CONDITION_MISMATCH")
    return pins


def check_opened_conditions(p, files):
    pins = p["decision_transfer"]["case_conditions"]
    for row in p["decision_scoring"]["cases"]:
        require(case_condition(row, files) == pins[row["case"]], "DECISION_FRAME_CONDITION_MISMATCH")


def comparison_conditions(protocol, report, job):
    plan = protocol["decision_scoring"]
    originals = report["observed_originals"]
    def document(pin):
        return decode(bytes.fromhex("".join(originals[pin])))
    sampled = {r["case"] for r in report["rows"]}
    design = protocol.get("decision_transfer")
    cases = {row["case"]: _case_condition(row, document, prospective=bool(design))
             for row in plan["cases"] if row["case"] in sampled}
    partial = len(sampled) != len(plan["cases"])
    if design and partial:
        # The unopened originals stay with the custodian. Their scientific
        # conditions are either prospective declarations or explicitly unknown.
        pins = design.get("case_conditions", {})
        require(all(cases[k] == pins[k] for k in sampled if pins), "DECISION_FRAME_CONDITION_MISMATCH")
        for k in protocol["cases"]:
            if k not in cases:
                cases[k] = pins.get(k, "unverified")
    coordinates = {case: [cell["levels"], design["sites"][case]["channel"]]
                   for cell in design["cells"] for case in cell["cases"]} if design else {}
    statistical_plan = (_statistical_conditions(protocol["paired_skill_test"], cases, coordinates)
                        if "paired_skill_test" in protocol else None)
    stratification = {name: protocol[name] for name in ("frame_proof", "forward_proof") if name in protocol}
    if design:
        conditions = decision_transfer.conditions(design)
        if partial:
            conditions["frame_condition_basis"] = ("predeclared-frame-with-sampled-originals-checked"
                                                   if "case_conditions" in design else "sampled-originals-only")
        # Keep the scientific question and answer menu assigned to each cell, allowing
        # fresh sites and new independent original measurements across generations.
        conditions["tasks_by_cell"] = sorted(({"levels": cell["levels"], "tasks": sorted(
            ({"task": cases[c], "site_channel": design["sites"][c]["channel"]} for c in cell["cases"]), key=canonical)}
            for cell in design["cells"]), key=canonical)
        stratification["decision_transfer"] = conditions
    if "decision_harnesses" in protocol:
        stratification["decision_harnesses"] = protocol["decision_harnesses"]
    return {**stratification, "scientific_tasks": sorted(cases.values()), "paired_skill_test": statistical_plan, "features": plan["features"], "choices": plan["choices"],
            "minimum_informative_success_fraction": plan["minimum_informative_success_fraction"],
            "suite": protocol["suite_digest"], "harness": protocol["harness_digest"], "alternate_harness": job["alternate_harness"],
            "environment": job["environment"], "config": job["config"], "trainer_artifact": job["trainer_artifact"],
            **{k: protocol[k] for k in ("inference_budget", "tool_budget", "minimum_mean_utility_gain",
                 "maximum_case_utility_drop", "maximum_mean_uncertainty_loss_increase")}}


def _cell_results(transfer, attempt, reasons):
    cells = []
    for cell in transfer["cells"]:
        fields = ("levels", "informative_opportunities", "informative_successes", "met")
        if "population_mean_block_gain_range" in cell:
            fields += ("population_blocks", "sample_blocks", "population_mean_block_gain_range",
                       "population_mean_block_brier_increase_range", "informative_success_fraction_lower")
            gain = cell["population_mean_block_gain_range"][0]
            brier = cell["population_mean_block_brier_increase_range"][1]
        else:
            fields += ("mean_utility_gain", "mean_brier_increase")
            gain, brier = cell["mean_utility_gain"], cell["mean_brier_increase"]
        cells.append({key: cell[key] for key in fields})
        if not (cell["met"] and cell["informative_successes"] > 0 and rational(gain, 2048) > 0 and rational(brier, 2048) <= 0):
            reasons.append({"attempt": attempt, "levels": cell["levels"],
                            "reason": "cell lacks a strict utility gain, stable confidence loss, or an informative success"})
    return cells


def summarize(history, reviews, resources):
    attempts, reasons, used = [], [], set()
    conditions = previous = None
    selected = False
    frozen, cell_reasons, harness_reasons = [], [], []
    sampled_frames, frame_reasons = [], []
    for entry, assessment in reviews:
        if entry["status"] != "completed":
            if entry["status"] == "pending":
                reasons.append("training attempt pending")
            continue
        row = {k: entry[k] for k in ("attempt", "generation", "receipt", "pre", "post")}
        attempts.append(row)
        study = (assessment or {}).get("decision_training_update") or {}
        transfer = ((assessment or {}).get("promotion_scores") or {}).get("decision_transfer")
        frozen.append(bool(study.get("prospective_study") and transfer))
        if frozen[-1]:
            row["prospective_study"] = study["prospective_study"]
            if "source_frame" in study:
                row["source_frame"] = study["source_frame"]
            row["transfer_cells"] = _cell_results(transfer, row["attempt"], cell_reasons)
        else:
            cell_reasons.append({"attempt": row["attempt"], "reason": "no prospectively bound protected cell review"})
        factorial = ((assessment or {}).get("promotion_scores") or {}).get("decision_factorial_harnesses")
        if factorial and assessment.get("decision_harnesses_independently_executed"):
            row["decision_harness_effects"] = factorial["effects"]
            row["observed_harness_changes_by_cell"] = factorial["observed_harness_changes"]["cells"]
            for cell in row["observed_harness_changes_by_cell"]:
                if not cell["changed_input_cases"]:
                    harness_reasons.append({"attempt": row["attempt"], "levels": cell["levels"],
                                            "reason": "both harnesses produced identical inputs throughout this cell"})
            row["alternate_transfer_cells"] = _cell_results(factorial["alternate_transfer"], row["attempt"], harness_reasons)
            if not (assessment["decision_harness_evidence_current"] and factorial["all_requirements_met"]):
                harness_reasons.append({"attempt": row["attempt"], "reason": "alternate harness criteria or current evidence failed"})
        else:
            harness_reasons.append({"attempt": row["attempt"], "reason": "no protected comparison executed under both decision harnesses"})
        selected = bool(assessment and assessment["currently_selected"])
        fit = entry.get("fit_replay", {})
        update = (assessment or {}).get("decision_training_update", {})
        if not fit.get("parameter_transition_verified") or fit.get("profile") != decision_fit.PROFILE or not update:
            reasons.append("completed update has no current verified fit and protected decision review")
            previous = None
            continue
        scores = assessment["promotion_scores"]
        comp = scores["identification_comparison"]
        row.update(protocol=assessment["protocol"], promotion=assessment["promotion_status"], mean_gain=scores["mean_utility_gain"],
                   mean_uncertainty_loss_increase=scores["mean_uncertainty_loss_increase"],
                   informative_success_fraction=comp["informative_success_fraction"],
                   families=[c["family"] for c in comp["cases"]], fit_utility_before=fit["mean_utility_before"],
                   fit_utility_after=fit["mean_utility_after"])
        if not (assessment["promotion_status"] == "PROMOTED" and assessment["protected_confirmation_checked"]
                and comp["checkpoint_inference_independently_executed"] and comp["beats_always_abstain"]
                and comp["meets_informative_fraction"] and rational(row["mean_gain"], 2048) > 0
                and rational(row["mean_uncertainty_loss_increase"], 2048) <= 0):
            reasons.append("an update lacks a protected utility gain with adequate informative answers and confidence")
        draw = assessment.get("panel_draw") or {}
        partial = draw.get("sample_blocks") != draw.get("population_blocks")
        sampled_frames.append(partial)
        if partial:
            frame = assessment["decision_comparison_conditions"].get("decision_transfer", {})
            if frame.get("frame_condition_basis") != "predeclared-frame-with-sampled-originals-checked":
                frame_reasons.append("the full frame lacks prospective scientific task commitments")
            if not transfer or not all("population_mean_block_gain_range" in c for c in transfer["cells"]):
                frame_reasons.append("the selected cases lack full-cell finite-population bounds")
        captured = entry.get("governing_selection", {})
        if entry["generation"] > 1 and (not previous or captured.get("protocol") != previous or not captured.get("current")):
            reasons.append("a successor lacks its preceding eligible selection")
        previous = assessment["protocol"]
        latest = assessment["decision_comparison_conditions"]
        if conditions is not None and latest != conditions:
            reasons.append("registered decision tasks or comparison conditions changed")
        conditions = latest
        ids = set(assessment["decision_confirmation_identities"])
        if ids & used:
            reasons.append("confirmation families or original case material were reused")
        used.update(ids)
    if len(attempts) < 2:
        reasons.append("fewer than two completed updates")
    if not selected or not history["ancestry_current"]:
        reasons.append("the final checkpoint or its training ancestry is ineligible")
    costs = [r["counters"] for r in resources]
    if any(any(b[k] > a[k] for k in a) for a, b in zip(costs, costs[1:])):
        reasons.append("a later generation used more reported training resources")
    census_reasons = reasons + (["the comparison covers only a sample of the registered cases"] if any(sampled_frames) else [])
    if not sampled_frames or not all(sampled_frames):
        frame_reasons.append("each completed generation needs a stratified sample from its signed finite frame")
    finite_reasons = reasons + frame_reasons
    finite_cells = not finite_reasons and not cell_reasons
    return {"attempts": attempts, "repeated_gain_on_protected_decision_cases": not census_reasons,
            "reasons": list(dict.fromkeys(census_reasons)), "scope": "registered decisions and the inspected local confirmation rosters",
            "evaluation_design_frozen_before_each_fit_established": bool(frozen) and all(frozen),
            "each_completed_update_has_source_bound_evaluation": bool(attempts) and all("source_frame" in a for a in attempts),
            "repeated_gain_across_prospectively_registered_cells": not census_reasons and not cell_reasons,
            "cell_transfer_reasons": cell_reasons,
            "repeated_gain_under_both_decision_harnesses": not census_reasons and not cell_reasons and not harness_reasons,
            "decision_harness_transfer_reasons": harness_reasons,
            "repeated_gain_on_sampled_finite_frames": finite_cells,
            "repeated_gain_on_sampled_finite_frames_under_both_harnesses": finite_cells and not harness_reasons,
            "finite_frame_reasons": list(dict.fromkeys(finite_reasons)),
            "finite_frame_scope": "equal-weight blocks in each declared cell, conditional on unopened members' registered scientific conditions and cell assignments",
            "external_compute_independently_measured": False, "population_generalization_established": False}
