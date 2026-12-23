"""A preregistered per-case kernel obligation on opened simulated measurement studies.

Rules reconstruct the science request from the frozen task. A classification
case also binds the two recorded decisions to the adopted category and reward.
"""
import json
from pathlib import Path
import tempfile

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence import calibrated_originals, calibrated_proxy_history as calibrated, coupled_history, coupled_history_attainment
from ..evidence import calibration_mixture_posterior as mixture, coupled_guarded_epoch, coupled_guarded_response, coupled_horizon_mean
from ..evidence import coupled_mesh_refinement, coupled_threshold_passage
from ..evidence.finite_world_measurements import CONTINUOUS_FORMAT, STAGED_CONTINUOUS_FORMAT, TRAJECTORY_FORMATS
from ..numerics import continuous_forward
from ..numerics.rational import rational
from ..packages import measurement_inference
from ..packages.evidence import original_bytes, original_document
from ..policy import guarded_epoch_decisions, guarded_response_decisions, horizon_mean_decisions, probability_range_decisions
from ..policy import reading_conflict_decisions, threshold_passage_decisions
from . import calibration_probability_cases
from ..policy.identification_reward import (BOUNDED_ESTIMATES, CALIBRATED_TASK, COUPLED_BOUNDS_TASK, COUPLED_CONFLICT_TASK,
                                           COUPLED_REFINEMENT_TASK, COUPLED_TASKS, HORIZON_MEAN_TASKS, THRESHOLD_PASSAGE_TASK)

RULE = "kernel-opened-forward-identification/v1"
DECISION_RULE = "kernel-opened-forward-decisions/v2"
BINDING = "inferred"
_PROJECTED = ("measurement_digests", "simulation_digests", "simulated_channels", "prior_feasible_point",
              "measurement_witnesses", "retained_worlds", "identified_target_intervals", "prior_target_intervals")
_NATIVE_FIELDS = {"package_binding", "proof_source", "checker_build", "method_sources", "helper_sources"}


def _id(value):
    return raw_digest(canonical(value))


def validate(p):
    from .promotion import _digest
    policy = p["forward_proof"]
    require(type(policy) is dict and set(policy) == {"rule", "environment"} and policy["rule"] in (RULE, DECISION_RULE)
            and any(r.get("simulation_originals") for r in p["decision_scoring"]["cases"]),
            "FORWARD_CASE_PROOF_POLICY")
    _digest(policy["environment"])
    if "frame_proof" in p:
        # Both gates are independently rerun by the one selected host installation.
        require(policy["environment"] == p["frame_proof"]["environment"], "FORWARD_CASE_PROOF_ENVIRONMENT")


def source_request(reference, target, *, trajectory_reduction=None, steps=None, with_bounds=False):
    args = {"model_digest": reference, "target_id": target}
    operator, request_format = measurement_inference.OPERATOR, measurement_inference.REQUEST
    require(type(with_bounds) is bool and (not with_bounds or steps is not None), "FORWARD_CASE_PROOF_BINDING")
    if steps is not None:
        require(trajectory_reduction is None and type(steps) is int and 1 <= steps <= 4096, "FORWARD_CASE_PROOF_BINDING")
        operator = measurement_inference.COUPLED_SET
        request_format = coupled_history.SET_BOUNDS_REQUEST if with_bounds else coupled_history.SET_REQUEST
        args["steps"] = steps
    elif trajectory_reduction is not None:
        require(trajectory_reduction in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "FORWARD_CASE_PROOF_BINDING")
        operator, request_format = measurement_inference.CALIBRATED, calibrated.REQUEST
        args["trajectory_reduction"] = trajectory_reduction
    return _source(operator, reference, target), canonical({"format": request_format, **args})


def _source(operator, reference, target, *, observations=None):
    argument = "protocol_digest" if operator == measurement_inference.CALIBRATION_MIXTURE else "model_digest"
    observation_arg = ", observations_digest=" + json.dumps(observations) if observations is not None else ""
    src = ('language "1.0"; module promotion.forward version "1";\n'
           'import scicert.packages.measurement_inference version "1.0" as m;\n'
           'let result = 0;\n'
           'inference inferred { definition = m.' + operator + '(' + argument + '=' + json.dumps(reference)
           + ', target_id=' + json.dumps(target) + observation_arg + '); }\n')
    return src.encode("ascii")


def refinement_meshes(full):
    """Identify both child /2 sources, exact request bytes and complete scientific findings."""
    from .promotion import _digest

    code = "FORWARD_CASE_PROOF_BINDING"
    require(full.get("format") == coupled_mesh_refinement.RESULT and type(full.get("meshes")) is dict
            and full["meshes"].keys() == {"coarse", "fine"}, code)
    meshes = {}
    for phase, row in full["meshes"].items():
        steps = full[phase + "_steps"]
        source, request = source_request(full["model_digest"], full["target_id"], steps=steps, with_bounds=True)
        require(type(row) is dict and row.get("steps") == steps and row.get("request_sha256") == raw_digest(request), code)
        _digest(row.get("finding_sha256"))
        meshes[phase] = {"steps": steps, "source": raw_digest(source), "request": row["request_sha256"],
                         "finding": row["finding_sha256"]}
    return meshes


def horizon_mean_fit(full):
    """Identify the original dated fit used for the mean projection."""
    require(full.get("format") in horizon_mean_decisions.RESULT_FORMATS.values(), "FORWARD_CASE_PROOF_BINDING")
    return _child_fit(full)


def passage_fit(full):
    """Identify the original calibrated /2 fit used for the threshold envelopes."""
    require(full.get("format") == coupled_threshold_passage.RESULT, "FORWARD_CASE_PROOF_BINDING")
    return _child_fit(full)


def guarded_response_lineage(full):
    """Reconstruct the registered sources and requests of both fitted ancestors."""
    from .promotion import _digest

    code = "FORWARD_CASE_PROOF_BINDING"
    require(type(full) is dict and full.get("format") == coupled_guarded_response.RESULT, code)
    return _guarded_ancestors(full)


def guarded_epoch_lineage(full):
    """Identify all three stages between the original calibrated fit and the dated result."""
    from .promotion import _digest

    code = "FORWARD_CASE_PROOF_BINDING"
    require(type(full) is dict and full.get("format") in coupled_guarded_epoch.DATED_RESULTS, code)
    source = _source(measurement_inference.COUPLED_GUARDED_RESPONSE, full["model_digest"], full["target_id"])
    request = raw_digest(coupled_guarded_epoch.guarded_request(full, Budget()))
    require(full.get("guarded_request_sha256") == request, code)
    _digest(full.get("guarded_finding_sha256"))
    return {**_guarded_ancestors(full), "guarded": {"steps": full["steps"], "source": raw_digest(source),
                                                   "request": request, "finding": full["guarded_finding_sha256"]}}


def _guarded_ancestors(full):
    from .promotion import _digest

    code = "FORWARD_CASE_PROOF_BINDING"
    fit = _child_fit(full)
    passage_source = _source(measurement_inference.COUPLED_THRESHOLD_PASSAGE, full["model_digest"], full["target_id"])
    request = coupled_guarded_response.passage_request(full, Budget())
    request_pin = raw_digest(request)
    require(full.get("passage_request_sha256") == request_pin, code)
    _digest(full.get("passage_finding_sha256"))
    return {"fit": fit, "passage": {"steps": full["steps"], "source": raw_digest(passage_source),
                                   "request": request_pin, "finding": full["passage_finding_sha256"]}}


def _child_fit(full):
    from .promotion import _digest

    code = "FORWARD_CASE_PROOF_BINDING"
    steps = full["steps"]
    source, request = source_request(full["model_digest"], full["target_id"], steps=steps, with_bounds=True)
    require(full.get("fit_request_sha256") == raw_digest(request), code)
    _digest(full.get("fit_finding_sha256"))
    return {"steps": steps, "source": raw_digest(source), "request": full["fit_request_sha256"],
            "finding": full["fit_finding_sha256"]}


def _estimate_assessment(task, found, signed):
    code = "FORWARD_CASE_PROOF_BINDING"
    full = found.get("calibrated_finding")
    require(type(full) is dict, code)
    require(BOUNDED_ESTIMATES[task["format"]].assessable(task, full), "UNRESOLVED_OBLIGATION",
            "The decision requires exact prior and inhabited fitted ranges")
    if task["format"] in HORIZON_MEAN_TASKS:
        fit, assessment, finding_pin = "conditioned_mean", "horizon_mean_assessment", "horizon_mean_finding_sha256"
        child = horizon_mean_fit(full)
        require(found.get("horizon_mean_fit") == child, code)
        material = {"horizon_mean_fit": child}
    else:
        fit, assessment, finding_pin = "conditioned_target", "refinement_assessment", "refined_finding_sha256"
        meshes = refinement_meshes(full)
        require(found.get("refinement_meshes") == meshes, code)
        material = {"meshes": meshes}
    arms = found.get(assessment)
    require(type(arms) is dict and arms.keys() == {"baseline", "candidate"}, code)
    rewards = {k: rational(v, 128) for k, v in task["rewards"].items()}
    scale = max(rewards.values())
    require(scale > 0, code)
    named = set()
    for name, arm in arms.items():
        require(type(arm) is dict and arm.keys() == {"answer", "criterion_satisfied", "task_utility"}
                and type(arm["answer"]) is dict and type(arm["criterion_satisfied"]) is bool, code)
        answer = arm["answer"]
        mode = answer.get("action")
        require(not arm["criterion_satisfied"] or mode in ("point", "set", "abstain"), code)
        utility = rational(arm["task_utility"], 128)
        require(utility == (rewards[mode] if arm["criterion_satisfied"] else 0)
                and rational(signed[name + "_utility"], 2048) == utility / scale, code)
        if mode == "abstain" and arm["criterion_satisfied"]:
            if "witnesses" in answer:
                require(type(answer["witnesses"]) is list and all(type(w) is dict for w in answer["witnesses"]), code)
                labels = [w.get("world") for w in answer["witnesses"]]
            else:
                labels = answer.get("witness_worlds")
            require(type(labels) is list and len(labels) == 2
                    and all(type(w) is str and w in full["worlds"] and full["worlds"][w]["fit_status"] == "inhabited"
                    and full["worlds"][w][fit]["exact"] is True for w in labels), code)
            named.update(labels)
    return {**material, finding_pin: _id(full), assessment + "_sha256": _id(arms),
            "witness_worlds": sorted(named)}


def _decision_material(task, verdict, arms, signed):
    code = "FORWARD_CASE_PROOF_BINDING"
    require(verdict is not None, "UNRESOLVED_OBLIGATION", "The adopted classification has no settled verdict")
    require(type(arms) is dict and arms.keys() == {"baseline", "candidate"}, code)
    reward = rational(task["rewards"]["classify"], 128)
    require(reward > 0, code)
    for name, arm in arms.items():
        require(type(arm) is dict and arm.keys() == {"answer", "criterion_satisfied", "task_utility"}
                and type(arm["answer"]) is dict, code)
        matched = arm["answer"] == {"action": "classify", "status": verdict}
        require(arm["criterion_satisfied"] is matched and rational(arm["task_utility"], 128) == (reward if matched else 0)
                and rational(signed[name + "_utility"], 2048) == int(matched), code)
    return {"decision_verdict": verdict, "decision_assessment_sha256": _id(arms)}


def _calibrated_material(row, task, found, request, files):
    code = "FORWARD_CASE_PROOF_BINDING"
    full = found.get("calibrated_finding")
    coupled = task["format"] in COUPLED_TASKS
    with_bounds = task["format"] in (COUPLED_BOUNDS_TASK, COUPLED_CONFLICT_TASK)
    passage = task["format"] == THRESHOLD_PASSAGE_TASK
    epoch = task["format"] == guarded_epoch_decisions.TASK
    guarded = epoch or task["format"] == guarded_response_decisions.TASK
    if epoch:
        methods = ("steps", "window", "guard", "response", "observations_digest")
        result_format = (coupled_guarded_epoch.READOUT_RESULT if task["quantity"] == "acquisition-state"
                         else coupled_guarded_epoch.DATED_RESULT)
    elif guarded:
        methods, result_format = ("steps", "window", "guard", "response"), coupled_guarded_response.RESULT
    elif passage:
        methods, result_format = ("steps", "window", "guard"), coupled_threshold_passage.RESULT
    elif task["format"] in HORIZON_MEAN_TASKS:
        methods, result_format = ("steps", "window"), horizon_mean_decisions.RESULT_FORMATS[task["format"]]
    elif task["format"] == COUPLED_REFINEMENT_TASK:
        methods, result_format = ("coarse_steps", "fine_steps"), coupled_mesh_refinement.RESULT
    elif coupled:
        methods = ("steps",)
        result_format = coupled_history.SET_BOUNDS_RESULT if with_bounds else coupled_history.SET_RESULT
    else:
        methods, result_format = ("trajectory_reduction",), calibrated.RESULT
    require(type(full) is dict and full.get("format") == result_format
            and full.get("model_digest") == row["reference"]
            and full.get("target_id") == task["target_id"] and all(full.get(k) == task[k] for k in methods)
            and full.get("request_sha256") == raw_digest(request), code)
    if passage or guarded:
        kind = "outer-enclosure" if guarded else "model-conditional-passage"
        require(full.get("result_kind") in (kind, "empty-world-class")
                and full.get("status") == "OPEN" and "diagnostic" not in full, code)
    elif task["format"] == COUPLED_CONFLICT_TASK:
        require(full.get("result_kind") in ("outer-enclosure", "exact-attainable-set"), code)
    elif with_bounds:
        require(coupled_history_attainment.complete_ranges(full), code)
    else:
        require(full.get("result_kind") == "exact-attainable-set", code)
    wrapper = original_document(files, row["reference"], format_id=calibrated.MODEL,
                                fields=("physical_model", "calibrations"), original_error=code, schema_error=code)
    physical = wrapper["physical_model"]
    model = decode(original_bytes(files, physical, error_code=code))
    curves = wrapper["calibrations"]
    require(type(model) is dict and model.get("format") == CONTINUOUS_FORMAT and type(curves) is dict
            and full.get("physical_model") == physical and full.get("calibrations") == curves
            and model.get("target_id") == task["target_id"]
            and full.get("target_coordinate") == model.get("target_coordinate") == task["target_coordinate"]
            and set(curves) == set(model["channels"]), code)
    def document(pin):
        return decode(original_bytes(files, pin, error_code=code))

    reading_pins = {v["source"] for v in model["channels"].values()}
    simulations = sorted({v["dynamics"] for v in model["worlds"].values()})
    curve_pins = set(curves.values())
    ensemble = ()
    if epoch:
        specs = guarded_epoch_decisions.observation_roles(task, document)
        extra_readings = {r["reading"] for r in specs.values()}
        require(reading_pins.isdisjoint(extra_readings) and
                {n: {"reading": s["reading_digest"], "calibration": s["calibration_digest"]}
                 for n, s in full["observations"].items()} == specs, code)
        reading_pins.update(extra_readings)
        curve_pins.update(r["calibration"] for r in specs.values())
        ensemble = (task["observations_digest"],)
    measurements, calibrations = sorted(reading_pins), sorted(curve_pins)
    protected = {row["reference"], physical, *calibrations, *measurements, *ensemble}
    originals = protected | set(simulations)
    if "input" in row:
        protected.add(row["input"])
    if task["format"] in BOUNDED_ESTIMATES or passage or guarded:
        roster = {w: v["dynamics"] for w, v in model["worlds"].items()}
        require(full.get("registered_worlds") == roster and full.get("worlds", {}).keys() == roster.keys()
                and all(full["worlds"][k].get("dynamics") == v for k, v in roster.items()), code)
    else:
        require(full.get("measurement_digests") == measurements and full.get("simulation_digests") == simulations, code)
    require(found["measurement_digests"] == measurements and found["simulation_digests"] == simulations
            and full.get("originals") == sorted(originals) and set(row["protected_json"]) == protected, code)
    material = {"physical_model": physical, "calibrations": calibrations}
    if epoch:
        material["observations_digest"] = task["observations_digest"]

    chains = calibrated_originals.calibration_chains(calibrations, document, Budget())
    require(full.get("calibration_chains", {}) == chains, code)
    if chains:
        material["calibration_chains"] = chains
    if coupled:
        from ..numerics import coupled_history as solver
        nonexpansive, trending, bilinear = [], [], []
        for pin in simulations:
            law = decode(original_bytes(files, pin, error_code=code))
            require(type(law) is dict and law.get("format") in solver.FORMATS, code)
            if law["format"] == solver.NONEXPANSIVE_FORMAT:
                nonexpansive.append(pin)
            elif task["format"] in HORIZON_MEAN_TASKS or passage or guarded:
                if law["format"] == solver.TREND_FORMAT:
                    trending.append(pin)
                elif law["format"] == solver.BILINEAR_FORMAT:
                    bilinear.append(pin)
        if task["format"] in HORIZON_MEAN_TASKS or passage or guarded:
            material.update(forcing_trend_laws=trending, bilinear_laws=bilinear)
        if nonexpansive:
            material["nonexpansive_laws"] = nonexpansive
    return material


def _packets(p, key, report, files):
    for row, signed in zip(p["decision_scoring"]["cases"], report["rows"], strict=True):
        if "simulation_originals" not in row:
            continue
        found = signed.get("measurement_finding")
        require(type(found) is dict and row["case"] == signed["case"] and found["reference"] == row["reference"]
                and found["reference_format"] in (*TRAJECTORY_FORMATS, calibrated.MODEL, mixture.PROTOCOL) and set(found["simulation_digests"]) ==
                set(row["simulation_originals"]), "FORWARD_CASE_PROOF_BINDING")
        if found["reference_format"] in (CONTINUOUS_FORMAT, STAGED_CONTINUOUS_FORMAT):
            require(found.get("result_kind") == "exact-attainable-set", "FORWARD_CASE_PROOF_BINDING")
        task = decode(original_bytes(files, row["task"], error_code="FORWARD_CASE_PROOF_BINDING"))
        is_calibrated = found["reference_format"] == calibrated.MODEL
        is_probability = task["format"] == probability_range_decisions.TASK
        require(task["reference_digest"] == row["reference"] and (task["format"] in (CALIBRATED_TASK, *COUPLED_TASKS)) == is_calibrated
                and is_probability == (found["reference_format"] == mixture.PROTOCOL),
                "FORWARD_CASE_PROOF_BINDING")
        rule = p["forward_proof"]["rule"]
        if is_probability:
            require(rule == DECISION_RULE, "FORWARD_CASE_DECISION_RULE")
            req = probability_range_decisions.request(task)
            src = _source(measurement_inference.CALIBRATION_MIXTURE, row["reference"], task["target_id"])
            material = calibration_probability_cases.proof_material(row, task, found, req, files)
            verdict = probability_range_decisions.verdict(task, found["posterior_finding"])
            require(found.get("probability_status") == (verdict or "unresolved"), "FORWARD_CASE_PROOF_BINDING")
            material.update(_decision_material(task, verdict, found.get("probability_assessment"), signed))
        elif task["format"] == guarded_epoch_decisions.TASK:
            require(rule == DECISION_RULE, "FORWARD_CASE_DECISION_RULE")
            req = guarded_epoch_decisions.request(task)
            src = _source(measurement_inference.COUPLED_GUARDED_EPOCH, row["reference"], task["target_id"],
                          observations=task["observations_digest"])
            full = found["calibrated_finding"]
            verdict = guarded_epoch_decisions.verdict(task, full)
            arms = _decision_material(task, verdict, found.get("guarded_epoch_assessment"), signed)
            lineage = guarded_epoch_lineage(full)
            require(found.get("guarded_epoch_status") == verdict and found.get("guarded_epoch_lineage") == lineage,
                    "FORWARD_CASE_PROOF_BINDING")
            material = {**_calibrated_material(row, task, found, req, files), **arms, "guarded_epoch_lineage": lineage,
                        "guarded_epoch_finding_sha256": _id(full), "decision_quantity": task["quantity"],
                        "decision_unit": task["unit"]}
            if "prior_constrained_reading_ages" in full:
                material["prior_constrained_reading_ages"] = full["prior_constrained_reading_ages"]
        elif task["format"] == guarded_response_decisions.TASK:
            require(rule == DECISION_RULE, "FORWARD_CASE_DECISION_RULE")
            req = guarded_response_decisions.request(task)
            src = _source(measurement_inference.COUPLED_GUARDED_RESPONSE, row["reference"], task["target_id"])
            full = found["calibrated_finding"]
            verdict = guarded_response_decisions.verdict(task, full)
            arms = _decision_material(task, verdict, found.get("guarded_response_assessment"), signed)
            lineage = guarded_response_lineage(full)
            require(found.get("guarded_response_status") == verdict and found.get("guarded_response_lineage") == lineage,
                    "FORWARD_CASE_PROOF_BINDING")
            material = {**_calibrated_material(row, task, found, req, files), **arms, "guarded_response_lineage": lineage,
                        "guarded_response_finding_sha256": _id(full)}
            if "prior_constrained_reading_ages" in full:
                material["prior_constrained_reading_ages"] = full["prior_constrained_reading_ages"]
        elif task["format"] == THRESHOLD_PASSAGE_TASK:
            require(rule == DECISION_RULE, "FORWARD_CASE_DECISION_RULE")
            req = threshold_passage_decisions.request(task)
            src = _source(measurement_inference.COUPLED_THRESHOLD_PASSAGE, row["reference"], task["target_id"])
            full = found["calibrated_finding"]
            verdict = threshold_passage_decisions.verdict(task, full)
            arms = _decision_material(task, verdict, found.get("passage_assessment"), signed)
            require(found.get("passage_status") == verdict and found.get("passage_fit") == passage_fit(full),
                    "FORWARD_CASE_PROOF_BINDING")
            material = {**_calibrated_material(row, task, found, req, files), **arms, "passage_fit": found["passage_fit"],
                        "passage_finding_sha256": _id(full)}
        elif task["format"] == COUPLED_CONFLICT_TASK:
            require(rule == DECISION_RULE, "FORWARD_CASE_DECISION_RULE")
            src = _source(measurement_inference.COUPLED_SET, row["reference"], task["target_id"])
            req = reading_conflict_decisions.request(task)
            material = _calibrated_material(row, task, found, req, files)
            verdict = reading_conflict_decisions.verdict(task, found["calibrated_finding"])
            material.update(_decision_material(task, verdict, found.get("reading_conflict_assessment"), signed))
        elif task["format"] in BOUNDED_ESTIMATES:
            operator = (measurement_inference.COUPLED_HORIZON_MEAN if task["format"] in HORIZON_MEAN_TASKS
                        else measurement_inference.REFINED_SET)
            src = _source(operator, row["reference"], task["target_id"])
            req = BOUNDED_ESTIMATES[task["format"]].request(task)
            material = {**_estimate_assessment(task, found, signed), **_calibrated_material(row, task, found, req, files)}
        elif is_calibrated:
            method = "steps" if task["format"] in COUPLED_TASKS else "trajectory_reduction"
            require(task.get(method) is not None, "FORWARD_CASE_PROOF_BINDING")
            src, req = source_request(row["reference"], task["target_id"], with_bounds=task["format"] == COUPLED_BOUNDS_TASK,
                                      **{method: task[method]})
            material = _calibrated_material(row, task, found, req, files)
        else:
            src, req = source_request(row["reference"], task["target_id"])
            material = {}
            if found["reference_format"] == STAGED_CONTINUOUS_FORMAT and "planned_instrument_digests" in found:
                material["planned_instruments"] = found["planned_instrument_digests"]
        stmt = {"rule": rule, "environment": p["forward_proof"]["environment"], "protocol": key,
                "case": row["case"], "task": row["task"], "reference": row["reference"], "binding": BINDING,
                "source": raw_digest(src), "request": raw_digest(req),
                "measurements": found["measurement_digests"], "simulations": found["simulation_digests"],
                "projection": _id(found), **material}
        yield stmt, src, req, found


def _package_binding(source, helpers):
    # This fixed source imports only a built-in package; the language reports no
    # external module lock. Pin the actual package implementation explicitly.
    implementation = helpers.get("scicert/packages/measurement_inference/__init__.py")
    require(implementation is not None, "FORWARD_CASE_PROOF_BINDING")
    return _id({"source": source, "package": measurement_inference.NAME, "version": measurement_inference.VERSION,
                "implementation": implementation, "external_modules": []})


def verify_statement(p, key, report, files):
    """Bind every signed certificate to exactly its opened task and reconstructed finding."""
    from .promotion import _digest
    certs = report["forward_certificates"]
    require(type(certs) is dict, "FORWARD_CASE_PROOF_BINDING")
    expected = set()
    for stmt, _, _, _ in _packets(p, key, report, files):
        name = stmt["case"]
        expected.add(name)
        cert = certs.get(name)
        require(type(cert) is dict and cert.keys() == stmt.keys() | _NATIVE_FIELDS and
                all(cert[k] == v for k, v in stmt.items()), "FORWARD_CASE_PROOF_BINDING")
        for k in ("package_binding", "proof_source", "checker_build"):
            _digest(cert[k])
        for k in ("method_sources", "helper_sources"):
            require(type(cert[k]) is dict and cert[k] and all(type(s) is str and s for s in cert[k]),
                    "FORWARD_CASE_PROOF_BINDING")
            for pin in cert[k].values():
                _digest(pin)
        require(cert["package_binding"] == _package_binding(stmt["source"], cert["helper_sources"]),
                "FORWARD_CASE_PROOF_BINDING")
    require(certs.keys() == expected, "FORWARD_CASE_PROOF_BINDING")
    return certs


def _case_originals(cert):
    pins = (cert["reference"], *cert["measurements"], *cert.get("planned_instruments", ()), *cert["simulations"])
    if "observations_digest" in cert:
        pins = (*pins, cert["observations_digest"])
    if "physical_model" in cert:
        return (*pins, cert["physical_model"], *cert["calibrations"], *cert.get("wrappers", ()))
    return pins


def authorities(certs):
    result = {_id(certs)} if certs else set()
    for cert in certs.values():
        for stages in cert.get("calibration_chains", {}).values():
            result.update(stages)
        if "posterior_finding_sha256" in cert:
            result.update((cert["posterior_finding_sha256"], *cert["posterior_dependencies"]))
        if "decision_assessment_sha256" in cert:
            result.add(cert["decision_assessment_sha256"])
        if "guarded_response_lineage" in cert:
            result.add(cert["guarded_response_finding_sha256"])
            for stage in cert["guarded_response_lineage"].values():
                result.update(stage[k] for k in ("source", "request", "finding"))
        if "guarded_epoch_lineage" in cert:
            result.add(cert["guarded_epoch_finding_sha256"])
            for stage in cert["guarded_epoch_lineage"].values():
                result.update(stage[k] for k in ("source", "request", "finding"))
        if "passage_fit" in cert:
            result.add(cert["passage_finding_sha256"])
            result.update(cert["passage_fit"][k] for k in ("source", "request", "finding"))
        if "horizon_mean_assessment_sha256" in cert:
            result.update((cert["horizon_mean_assessment_sha256"], cert["horizon_mean_finding_sha256"]))
            result.update(cert["horizon_mean_fit"][k] for k in ("source", "request", "finding"))
        if "refinement_assessment_sha256" in cert:
            result.update((cert["refinement_assessment_sha256"], cert["refined_finding_sha256"]))
            for mesh in cert["meshes"].values():
                result.update(mesh[k] for k in ("source", "request", "finding"))
        result.update((_id(cert), *[cert[k] for k in ("environment", "protocol", "task", "source",
                      "request", "package_binding", "projection", "proof_source", "checker_build")],
                       *_case_originals(cert), *cert["method_sources"].values(),
                       *cert["helper_sources"].values()))
    return result


def _check_target_proof(proof, finding):
    result = proof["finding"]
    require(proof.get("prior_target_set_kernel_checked") is True
            and proof.get("identified_target_set_kernel_checked") is True, "FORWARD_CASE_PROOF_BINDING")
    if finding["reference_format"] == STAGED_CONTINUOUS_FORMAT:
        from ..language.v1 import staged_identification_native as staged
        optional = ("planned_instrument_digests", "planned_observation_forecasts", "future_outcomes_used_for_fit")
        require(proof["format"] == staged.FORMAT and result["model_format"] == STAGED_CONTINUOUS_FORMAT
                and proof.get("target_fields_kernel_checked") == ["prior_target_intervals", "identified_target_intervals"]
                and all(proof.get(key) is True for key in ("original_measurement_rows_kernel_checked",
                        "real_nuisance_feasibility_kernel_checked", "published_responses_kernel_checked",
                        "published_dependencies_kernel_checked"))
                and all(canonical(result.get(key)) == canonical(finding.get(key)) for key in
                        (*_PROJECTED, "result_kind", "uncertainty_dependencies", "stage_reduction_method", *optional)),
                "FORWARD_CASE_PROOF_BINDING")
        _require_input_audits(proof["native"], [f"{staged.NAMESPACE}.{name}" for name in ("originalArchive", "originalTarget")])
        if result.get("planned_observation_forecasts", {}).get("status") == "CONDITIONAL_ENCLOSURES":
            require(proof.get("planned_observation_enclosures_kernel_checked") is True, "FORWARD_CASE_PROOF_BINDING")
            _require_input_audits(proof["native"], [f"{staged.NAMESPACE}.{name}" for name in
                                  ("originalForecastArchive", "originalForecasts")])
    elif finding["reference_format"] == calibrated.MODEL:
        from ..language.v1 import calibrated_projection_native
        if result["format"] in (coupled_history.SET_RESULT, coupled_history.SET_BOUNDS_RESULT):
            with_bounds = result["format"] == coupled_history.SET_BOUNDS_RESULT
            expected_format = "scicert-native-coupled-history-set/2" if with_bounds else "scicert-native-coupled-history-set/1"
            checks = ("original_ode_mesh_and_probe_errors_kernel_checked", "original_sensor_fit_kernel_checked",
                      "prior_calibration_domain_coverage_kernel_checked", "original_target_projection_kernel_checked",
                      "exact_attainment_kernel_checked", "individual_and_joint_fit_diagnostics_kernel_checked")
            if with_bounds:
                checks += ("prior_target_bounds_kernel_checked", "conditioned_target_bounds_kernel_checked",
                           "physical_fit_witnesses_kernel_checked", "complete_world_ranges_kernel_checked")
        else:
            expected_format = calibrated_projection_native.FORMAT
            checks = ("calibration_inverse_sets_kernel_checked", "simulation_input_charts_kernel_checked",
                      "calibration_original_bytes_kernel_checked", "simulation_response_kernel_checked",
                      "prior_calibration_domain_coverage_kernel_checked", "branch_projections_kernel_checked",
                      "per_world_and_aggregate_ranges_kernel_checked", "original_physical_target_projection_kernel_checked")
        require(proof["format"] == expected_format
                and canonical(result) == canonical(finding["calibrated_finding"])
                and proof.get("target_enclosure_kernel_checked") is False
                and all(proof.get(k) is True for k in checks), "FORWARD_CASE_PROOF_BINDING")
    else:
        continuous = finding["reference_format"] == CONTINUOUS_FORMAT
        proof_format = "scicert-native-continuous-identification/1" if continuous else "scicert-native-forward-identification/1"
        extra_fields = ("result_kind", "uncertainty_dependencies") if continuous else ()
        extra_checks = ("continuous_responses_kernel_checked", "published_dependencies_kernel_checked") if continuous else (
            "discrete_forward_dynamics_kernel_checked",)
        require(proof["format"] == proof_format and result["model_format"] == finding["reference_format"]
                and all(canonical(result[k]) == canonical(finding[k]) for k in (*_PROJECTED, *extra_fields))
                and all(proof.get(k) is True for k in ("original_measurement_rows_kernel_checked",
                    "real_nuisance_feasibility_kernel_checked", "published_responses_kernel_checked", *extra_checks)),
                "FORWARD_CASE_PROOF_BINDING")


def _check_probability_proof(proof, finding, stmt):
    from ..evidence import calibration_chronology_refinement as refinement
    from ..language.v1 import calibration_probability_decision_native as grading

    code = "FORWARD_CASE_PROOF_BINDING"
    full = finding["posterior_finding"]
    exact = full["probability_range"]["exact"]
    require(full["probability_range_witnesses"] == stmt["probability_range_witnesses"], code)
    marker = grading._marker(stmt["task"], stmt["decision_assessment_sha256"], stmt["decision_verdict"])
    if full["format"] in (mixture.CHRONOLOGY_RESULT, refinement.RESULT):
        from ..language.v1 import calibration_chronology_native as science

        driver, theorem, base_audits = science, grading.CHRONOLOGY_THEOREM, ()
        if full["format"] == refinement.RESULT:
            from ..language.v1 import calibration_chronology_refinement_native as driver
            theorem, base_audits = grading.REFINED_THEOREM, driver.AUDITS
            require(stmt["posterior_dependencies"] == sorted(calibration_probability_cases.derived_dependencies(full)), code)
        claims = (*driver.CLAIMS, science.FAMILY_CLAIM, science.RANGE_CLAIM)
        if "future_reading" in full:
            claims += ("original_joint_chronology_forecast_kernel_checked",)
        if "report_temporal_order" in full:
            claims += (science.ORDER_CLAIM,)
        positive_flag, exact_flag = science.FAMILY_POSITIVE, science.RANGE_EXACT
        names = (*base_audits, *science.FAMILY_AUDITS, *science.RANGE_AUDITS, grading.SCORES_AUDIT, theorem, marker)
    else:
        from ..language.v1 import calibration_mixture_attainment_native as driver
        require(full["format"] == mixture.RANGE_RESULT
                and proof.get("probability_range_witnesses") == stmt["probability_range_witnesses"]
                and all(proof.get(k) == full[k] for k in ("family_request_sha256", "family_finding_sha256",
                                                          "base_request_sha256", "base_finding_sha256")), code)
        claims = ("original_convex_joint_prior_family_kernel_checked", "family_evidence_kernel_checked",
                  "original_probability_range_kernel_checked", "probability_range_attainment_kernel_checked")
        positive_flag, exact_flag = "family_positive_support_kernel_checked", "exact_probability_range_kernel_checked"
        names = (driver.ORIGINAL_THEOREM, grading.SCORES_AUDIT, grading.ORIGINAL_THEOREM, marker)
        if exact:
            names += ("exactRange",)
    positive = any(g["status"] == "BOUNDED" for g in full["family_generators"].values())
    require(proof.get("format") == driver.FORMAT and canonical(proof.get("finding")) == canonical(full)
            and all(proof.get(key) is True for key in (*claims, grading.FLAG))
            and proof.get(positive_flag) is positive and proof.get(exact_flag) is exact
            and proof.get("decision_assessment_status") == "SCORED"
            and proof.get("decision_task_sha256") == stmt["task"]
            and proof.get("decision_assessment_sha256") == stmt["decision_assessment_sha256"]
            and proof.get("probability_decision_status") == stmt["decision_verdict"], code)
    native = proof["native"]
    require(native.get("accepted") is True and native.get("kernel_checked") is True, code)
    _require_input_audits(native, [driver.NAMESPACE + "." + name for name in names])


def _check_refinement_proof(proof, finding, stmt):
    from ..language.v1 import coupled_mesh_refinement_native as driver

    code = "FORWARD_CASE_PROOF_BINDING"
    full = finding["calibrated_finding"]
    require(proof.get("format") == driver.FORMAT and canonical(proof["finding"]) == canonical(full)
            and full["fit_status"] == "inhabited" and full["prior_target"]["exact"] is True
            and full["conditioned_target"]["exact"] is True and stmt["meshes"] == refinement_meshes(full)
            and stmt["refined_finding_sha256"] == _id(full)
            and stmt["refinement_assessment_sha256"] == _id(finding["refinement_assessment"]), code)
    claims = ("original_mesh_pair_kernel_checked", "same_physical_worlds_kernel_checked",
              "per_world_refined_bounds_kernel_checked", "refined_prior_target_exact_kernel_checked",
              "refined_conditioned_target_exact_kernel_checked", "refined_fit_status_kernel_checked",
              "mesh_error_components_kernel_checked", "mesh_refinement_effects_kernel_checked")
    native = proof["native"]
    require(all(proof.get(k) is True for k in claims) and native.get("accepted") is True
            and native.get("kernel_checked") is True and native.get("per_input_kernel_proof") is True, code)
    names = [driver.ORIGINAL_THEOREM, "refinedBoundsChecked", "meshPair", "originalRegisteredContext",
             "originalMeshErrors", "originalMeshEffects", "priorBoundsExact", "fitBoundsExact", "classifiedFit"]
    witnessed = set(stmt["witness_worlds"])
    require(witnessed <= full["worlds"].keys(), code)
    for i, (name, row) in enumerate(sorted(full["worlds"].items())):
        names.extend((f"aligned{i}", f"worldClaim{i}Checked"))
        if row["fit_status"] == "inhabited":
            names.append(f"fitInhabited{i}")
        if name in witnessed:
            require(row["fit_status"] == "inhabited" and row["conditioned_target"]["exact"] is True, code)
            names.append(f"fitBounds{i}Exact")
    required = [driver.NAMESPACE + "." + n for n in names]
    required.extend(ns + ".originalCoupledHistory" for ns in driver.CHILDREN.values())
    _require_input_audits(native, required)


def _require_input_audits(native, required):
    from ..core.lean_audit import ALLOWED

    code = "FORWARD_CASE_PROOF_BINDING"
    audits = native.get("input_audits")
    require(type(audits) is dict, code)
    for name in required:
        audit = audits.get(name)
        require(type(audit) is dict and audit.get("passed") is True and audit.get("printed") is True
                and type(audit.get("axioms")) is list and all(type(a) is str and a in ALLOWED for a in audit["axioms"]), code)


def _check_coupled_laws(driver, proof, full, stmt):
    code = "FORWARD_CASE_PROOF_BINDING"
    names = proof["native"]["input_audits"]
    claims = driver.dynamics_receipt(full, names)
    require(all(proof.get(k) == value for k, value in claims.items()), code)
    for marker, roster in (("original_time_varying_forcing", stmt["forcing_trend_laws"]),
                           ("original_bilinear_interaction", stmt["bilinear_laws"]),
                           ("original_mean_driver_product", stmt["bilinear_laws"]),
                           ("original_nonexpansive_horizon", stmt.get("nonexpansive_laws", []))):
        require(proof.get(marker + "_laws", []) == roster
                and proof.get(marker + "_kernel_checked", False) is bool(roster), code)


def _check_guarded_proof(proof, finding, stmt, decision):
    from ..language.v1 import coupled_guarded_decision_native as grading, coupled_guarded_response_native as driver
    from ..language.v1 import coupled_threshold_native as passage

    code = "FORWARD_CASE_PROOF_BINDING"
    full, native = finding["calibrated_finding"], proof["native"]
    require(proof.get("format") == driver.FORMAT and canonical(proof.get("finding")) == canonical(full)
            and stmt["guarded_response_finding_sha256"] == _id(full)
            and stmt["guarded_response_lineage"] == guarded_response_lineage(full)
            and all(proof.get(k) == full[k] for k in ("fit_request_sha256", "fit_finding_sha256",
                                                      "passage_request_sha256", "passage_finding_sha256"))
            and proof.get("guarded_decision_status") == finding["guarded_response_status"] == stmt["decision_verdict"]
            and proof.get("decision_task_sha256") == stmt["task"] and proof.get("decision_assessment_status") == "SCORED"
            and proof.get("decision_assessment_sha256") == stmt["decision_assessment_sha256"]
            == _id(finding["guarded_response_assessment"]), code)
    audits = native.get("input_audits")
    require(type(audits) is dict and native.get("accepted") is True and native.get("kernel_checked") is True
            and native.get("per_input_kernel_proof") is True, code)
    _require_input_audits(native, audits)
    ages = driver.checked_prior_age_receipt(proof, full, audits)
    if ages:
        require(stmt.get("prior_constrained_reading_ages") == ages["original_prior_constrained_reading_ages"], code)
    else:
        require("prior_constrained_reading_ages" not in stmt, code)
    claims = {**passage.passage_claims(full, audits), **grading.receipt(decision, full, audits, Budget())}
    require(all(proof.get(k) == value for k, value in claims.items()) and all(proof.get(k) is True for k in
            ("original_guarded_response_kernel_checked", "original_pretrigger_readings_kernel_checked",
             "original_terminal_response_enclosure_kernel_checked", "original_terminal_branch_cover_kernel_checked")), code)
    _check_coupled_laws(driver, proof, full, stmt)
    names = [driver.ORIGINAL_THEOREM, "passageRequest", "allReadingDates", "everyTerminalBranch", "publishedAll"]
    if full["fit_status"] == "inhabited":
        names.append("inhabitedTerminal")
    _require_input_audits(native, [driver.NAMESPACE + "." + name for name in names])


def _check_guarded_epoch_proof(proof, finding, stmt, decision):
    from ..language.v1 import coupled_guarded_epoch_decision_native as grading, coupled_guarded_epoch_native as driver

    code = "FORWARD_CASE_PROOF_BINDING"
    full, native = finding["calibrated_finding"], proof["native"]
    require(proof.get("format") == driver.FORMAT and canonical(proof.get("finding")) == canonical(full)
            and stmt["guarded_epoch_finding_sha256"] == _id(full)
            and stmt["guarded_epoch_lineage"] == guarded_epoch_lineage(full)
            and stmt["observations_digest"] == full["observations_digest"]
            and all(proof.get(k) == full[k] for k in ("fit_request_sha256", "fit_finding_sha256",
                                                      "passage_request_sha256", "passage_finding_sha256",
                                                      "guarded_request_sha256", "guarded_finding_sha256"))
            and proof.get(grading.STATUS) == finding["guarded_epoch_status"] == stmt["decision_verdict"]
            and all(proof.get(k) == stmt[k] for k in ("decision_quantity", "decision_unit"))
            and proof.get("decision_task_sha256") == stmt["task"] and proof.get("decision_assessment_status") == "SCORED"
            and proof.get("decision_assessment_sha256") == stmt["decision_assessment_sha256"]
            == _id(finding["guarded_epoch_assessment"]), code)
    audits = native.get("input_audits")
    require(type(audits) is dict and native.get("accepted") is True and native.get("kernel_checked") is True
            and native.get("per_input_kernel_proof") is True, code)
    _require_input_audits(native, audits)
    parent = driver.obs._guarded_fields(full)
    claims = {**driver.guarded.guarded_claims(parent, audits, full["guarded_finding_sha256"]),
              **driver.chain_claims(full, audits), **driver.point_guard_claims(full, audits),
              **driver.post_reset_claims(full, audits), **driver.exact_projection_claims(full, audits),
              **driver.reading_conflict_claims(full, audits),
              **grading.receipt(decision, full, audits, Budget())}
    require(all(proof.get(k) == value for k, value in claims.items())
            and all(proof.get(k) is True for k in grading.science_flags(full)), code)
    ages = driver.checked_prior_age_receipt(proof, parent, audits)
    require(stmt.get("prior_constrained_reading_ages") == ages.get("original_prior_constrained_reading_ages"), code)
    _check_coupled_laws(driver, proof, parent, stmt)
    names = [driver.ORIGINAL_THEOREM, "guardedRequest", "dateWindowChecked", "jointEpochFit",
             "conditionedAcquisitionDates", "dateLocationAll", "publishedDatesAll", "publishedAll"]
    if full["fit_status"] == "inhabited":
        names.append("attainedAcquisitionDate")
    _require_input_audits(native, [driver.NAMESPACE + "." + name for name in names])


def _check_passage_proof(proof, finding, stmt, decision):
    from ..language.v1 import coupled_history_native as child, coupled_threshold_decision_native as grading
    from ..language.v1 import coupled_threshold_native as driver

    code = "FORWARD_CASE_PROOF_BINDING"
    full, verdict = finding["calibrated_finding"], stmt["decision_verdict"]
    require(proof.get("format") == driver.FORMAT and canonical(proof.get("finding")) == canonical(full)
            and full["passage_status"] == finding["passage_status"] == verdict
            and stmt["passage_finding_sha256"] == _id(full) and stmt["passage_fit"] == passage_fit(full)
            and stmt["decision_assessment_sha256"] == _id(finding["passage_assessment"])
            and proof.get("decision_task_sha256") == stmt["task"]
            and proof.get("decision_assessment_sha256") == stmt["decision_assessment_sha256"]
            and proof.get("decision_assessment_status") == "SCORED" and proof.get("passage_decision_status") == verdict, code)
    flags = ("original_threshold_guard_kernel_checked", "original_fitted_threshold_envelopes_kernel_checked",
             "original_first_attainment_kernel_checked", "original_passage_classification_kernel_checked",
             "original_dated_reading_error_bounds_kernel_checked", "original_threshold_passage_decision_utilities_kernel_checked")
    native = proof["native"]
    require(all(proof.get(k) is True for k in flags) and native.get("accepted") is True
            and native.get("kernel_checked") is True and native.get("per_input_kernel_proof") is True
            and type(native.get("input_audits")) is dict, code)
    _check_coupled_laws(driver, proof, full, stmt)
    _require_input_audits(native, native["input_audits"])
    chains = child.physical.inverse.chain_receipt(full, native["input_audits"], namespace=child.NAMESPACE)
    require(proof.get("original_calibration_chains", {}) == stmt.get("calibration_chains", {}) and
            proof.get("original_calibration_chains_kernel_checked", False) is bool(chains), code)
    grading_claims = grading.receipt(decision, full, native["input_audits"], Budget())
    require(all(proof.get(k) == v for k, v in grading_claims.items()), code)
    names = [driver.ORIGINAL_THEOREM, "fitRequest", "originalGuard", "guardMeaning", "originalRoster", "originalChart",
             "everyOriginalFit", "everyFirstHit", "passageClassification", "originalReadingErrors", "originalPassages",
             "thresholdDecisionScoresAccepted", "originalThresholdDecision"]
    names.append("originalEmpty" if verdict == "excluded" else "originalInhabited")
    if verdict in ("attainment-enclosed", "mixed-attainment"):
        names.append("witnessedFirstHit")
    if verdict in ("no-attainment", "mixed-attainment"):
        names.append("witnessedAbsence")
    for i in range(len(full["worlds"])):
        names.extend((f"meshChecked{i}", f"classified{i}", f"worldClaim{i}Checked", f"originalWorld{i}"))
    _require_input_audits(native, [child.NAMESPACE + ".originalCoupledHistory", *(driver.NAMESPACE + "." + n for n in names)])


def _check_horizon_mean_proof(proof, finding, stmt):
    from ..language.v1 import coupled_history_native as child, coupled_horizon_mean_native as driver

    code = "FORWARD_CASE_PROOF_BINDING"
    full = finding["calibrated_finding"]
    subwindow = full["format"] == coupled_horizon_mean.SUBWINDOW_RESULT
    receipt_format = driver.SUBWINDOW_FORMAT if subwindow else driver.FORMAT
    theorem = driver.SUBWINDOW_THEOREM if subwindow else driver.ORIGINAL_THEOREM
    mean_claim = "original_subwindow_mean_kernel_checked" if subwindow else "original_horizon_mean_kernel_checked"
    require(proof.get("format") == receipt_format and canonical(proof["finding"]) == canonical(full)
            and full["fit_status"] == "inhabited" and full["prior_mean"]["exact"] is True
            and full["conditioned_mean"]["exact"] is True and stmt["horizon_mean_fit"] == horizon_mean_fit(full)
            and stmt["horizon_mean_finding_sha256"] == _id(full)
            and stmt["horizon_mean_assessment_sha256"] == _id(finding["horizon_mean_assessment"]), code)
    claims = (mean_claim, "shared_reading_mean_bounds_kernel_checked",
              "original_mean_fit_status_kernel_checked", "original_dated_reading_error_bounds_kernel_checked",
              "registered_mean_display_chart_kernel_checked", "prior_mean_exact_kernel_checked",
              "conditioned_mean_exact_kernel_checked", "original_conditioned_mean_inhabited_kernel_checked")
    native = proof["native"]
    require(all(proof.get(k) is True for k in claims) and native.get("accepted") is True
            and native.get("kernel_checked") is True and native.get("per_input_kernel_proof") is True
            and type(native.get("input_audits")) is dict, code)
    _check_coupled_laws(driver, proof, full, stmt)
    names = [theorem, "priorExact", "fitExact", "fitInhabited"]
    witnesses = set(stmt["witness_worlds"])
    require(witnesses <= full["worlds"].keys(), code)
    for index, (name, world) in enumerate(sorted(full["worlds"].items())):
        names.append(f"worldClaim{index}Checked")
        if name in witnesses:
            require(world["fit_status"] == "inhabited" and world["conditioned_mean"]["exact"] is True, code)
            names.extend((f"fitExact{index}", f"fitInhabited{index}"))
    _require_input_audits(native, [child.NAMESPACE + ".originalCoupledHistory", *(driver.NAMESPACE + "." + n for n in names)])


def certify(p, key, report, files, installation):
    from ..core.lean_bridge import LeanInstallation
    from ..language.v1.joint_identification_native import certify as prove
    require(isinstance(installation, LeanInstallation), "FORWARD_CASE_KERNEL_REQUIRED")
    env = p["forward_proof"]["environment"]
    require(installation.proof_environment.identity == env, "FORWARD_CASE_PROOF_ENVIRONMENT")
    certs = {}
    for stmt, source, request, finding in _packets(p, key, report, files):
        owned = {pin: files[pin] for pin in _case_originals(stmt)}
        decision = None
        if "decision_verdict" in stmt:
            task_bytes = original_bytes(files, stmt["task"], error_code="FORWARD_CASE_PROOF_BINDING")
            if "guarded_epoch_lineage" in stmt:
                assessment = "guarded_epoch_assessment"
            elif "guarded_response_lineage" in stmt:
                assessment = "guarded_response_assessment"
            elif "passage_fit" in stmt:
                assessment = "passage_assessment"
            elif "posterior_finding_sha256" in stmt:
                assessment = "probability_assessment"
            else:
                assessment = "reading_conflict_assessment"
            decision = (task_bytes, finding[assessment])

        def run(path):
            options = {}
            if {"refinement_assessment_sha256", "horizon_mean_assessment_sha256", "posterior_finding_sha256",
                "passage_fit", "guarded_response_lineage", "guarded_epoch_lineage"}.intersection(stmt):
                from ..core.budget import Budget, Limits
                options["budget"] = Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
            return prove(source, request, binding=BINDING, adopted_digest=stmt["request"], attachments=owned,
                         installation=installation, proof_path=Path(path) / "ForwardCase.lean", decision=decision, **options)
        store = installation.artifact_directory
        if store is None:
            with tempfile.TemporaryDirectory(prefix="scicert-forward-case-") as folder:
                proof = run(folder)
        else:
            Path(store).mkdir(parents=True, exist_ok=True)
            proof = run(tempfile.mkdtemp(prefix="forward-case-", dir=store))
        native, result = proof["native"], proof["finding"]
        require(proof["source_sha256"] == stmt["source"]
                and proof["module_lock_sha256"] is None and proof["adopted_request_sha256"] == stmt["request"] and proof["binding"] == BINDING
                and result.get("protocol_digest" if "posterior_finding_sha256" in stmt else "model_digest") == stmt["reference"]
                and result["target_id"] == decode(request)["target_id"]
                and native["per_input_kernel_proof"] is True and native["proof_environment"]["manifest_sha256"] == env,
                "FORWARD_CASE_PROOF_BINDING")
        if "calibration_chains" in stmt:
            require(proof.get("original_calibration_chains_kernel_checked") is True and
                    proof.get("original_calibration_chains") == stmt["calibration_chains"], "FORWARD_CASE_PROOF_BINDING")
        if "nonexpansive_laws" in stmt:
            require(proof.get("original_nonexpansive_horizon_kernel_checked") is True and
                    proof.get("original_nonexpansive_horizon_laws") == stmt["nonexpansive_laws"],
                    "FORWARD_CASE_PROOF_BINDING")
        if "posterior_finding_sha256" in stmt:
            _check_probability_proof(proof, finding, stmt)
        elif "guarded_epoch_lineage" in stmt:
            _check_guarded_epoch_proof(proof, finding, stmt, decision)
        elif "guarded_response_lineage" in stmt:
            _check_guarded_proof(proof, finding, stmt, decision)
        elif "passage_fit" in stmt:
            _check_passage_proof(proof, finding, stmt, decision)
        elif decision is not None:
            require(proof["format"] == "scicert-native-coupled-history-set/2"
                    and proof.get("original_reading_subset_conflict_kernel_checked") is True
                    and proof.get("original_reading_conflict_decision_utilities_kernel_checked") is True
                    and proof.get("decision_assessment_status") == "SCORED"
                    and proof.get("decision_task_sha256") == stmt["task"]
                    and proof.get("decision_assessment_sha256") == stmt["decision_assessment_sha256"]
                    and result["reading_conflict"]["status"] == stmt["decision_verdict"]
                    and canonical(result) == canonical(finding["calibrated_finding"]), "FORWARD_CASE_PROOF_BINDING")
        elif "horizon_mean_assessment_sha256" in stmt:
            _check_horizon_mean_proof(proof, finding, stmt)
        elif "refinement_assessment_sha256" in stmt:
            _check_refinement_proof(proof, finding, stmt)
        else:
            _check_target_proof(proof, finding)
        certs[stmt["case"]] = {**stmt, "package_binding": _package_binding(stmt["source"], native["helper_sources"]),
                               "proof_source": native["proof_source_sha256"],
                               **{k: native[k] for k in ("checker_build", "method_sources", "helper_sources")}}
    return certs


def check_signed(gate, audit, raw, evaluator, reviewer, attachments, *, action, trust, now, age, installation):
    """Authenticate originals, custody and independent signatures before submitting each obligation to Lean."""
    from . import decision_study, identification_promotion, promotion_panel
    from .promotion import (_authority_dependencies, _protocol, _restore, _roles, _scores, _signed,
                            _unpack_observed, original_dependencies)
    full = _protocol(audit["protocol_bytes"])
    key = _id(full)
    _roles(full, trust)
    adopted, data = _restore(audit["signed_adoption"])
    _signed(key, full["adopter"], "protocol-commitment", "ADOPT", adopted, data, trust, now, None)
    draw = audit["freeze"].get("panel_draw")
    report, scores, _ = _scores(raw, full, key, panel_draw=draw, calibration_cutoff=adopted["issued_at"])
    subject = _id(report)
    first = _signed(subject, full["evaluator"], "origin", "REPORT", evaluator, attachments, trust, now, age)
    second = _signed(subject, full["reviewer"], "review", action, reviewer, attachments, trust, now, age)
    require(audit["freeze"]["adopted_at"] < evaluator["issued_at"] <= reviewer["issued_at"], "PROMOTION_FREEZE_ORDER")
    unavailable = trust.withdrawn | trust.advisories
    deps = original_dependencies(full) | authorities(scores["forward_certificates"]) | decision_study.role_authorities(full, trust)
    deps.update((key, subject, raw_digest(raw), raw_digest(audit["protocol_bytes"]), full["suite_digest"], full["harness_digest"]))
    deps.update(scores["identification_comparison"]["source_dependencies"])
    if draw is not None:
        deps.update(promotion_panel.authorities(audit["freeze"]))
    for witness in (audit["signed_adoption"], first, second):
        deps.update(_authority_dependencies(witness))
    with gate._transaction() as con:
        p = promotion_panel.project(full, key, promotion_panel.frozen(con, full, key, audit["freeze"]))
        custody, _ = gate._confirmation(con, p, trust, report=report, now=now)
        for row in custody["case_custody"]:
            deps.update(row["authority_dependencies"])
        require(deps.isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
        identification_promotion.check_proof_material(con, p, report, installation)
    files = _unpack_observed(report["observed_originals"], max_files=len(original_dependencies(p)))
    fresh = certify(p, key, report, files, installation)
    require(fresh == scores["forward_certificates"], "FORWARD_CASE_PROOF_BINDING")
    return fresh
