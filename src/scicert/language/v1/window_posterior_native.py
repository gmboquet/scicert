"""Reconstruct a finite-window functional, calibrated polygon masses and posterior normalization in Lean."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibrated_originals
from scicert.evidence import affine_history_integrals, bounded_affine_history_integrals, calibrated_proxy_history
from scicert.evidence import calibrated_proxy_integrals, calibrated_proxy_posterior, continuous_history
from scicert.evidence import physical_history_posterior, window_history, window_history_posterior
from scicert.numerics import affine_polygon, closed_intervals, continuous_forward, history_window, triangular_envelopes
from scicert.packages import evidence, measurement_inference
from . import calibrated_posterior_native as polygon, joint_identification_native as joint, window_history_native

FORMAT = "scicert-native-window-history-posterior/1"
NAMESPACE = "SciCertWindowPosterior"
ORIGINALS = "SciCert.UQ.WindowPosteriorOriginals"
WINDOW = "SciCert.UQ.PhysicalHistoryWindow"
MIXTURE = polygon.MIXTURE
RATIOS = "SciCert.UQ.CalibratedPosteriorBounds"
STUDY = "SciCert.UQ.CalibratedPosteriorStudy"
STUDY_BOUNDS = "SciCert.UQ.CalibratedPosteriorStudyBounds"
SOUND = "SciCert.UQ.WindowPosteriorBounds"
BINDING = "WINDOW_POSTERIOR_NATIVE_BINDING"


def _strings(values):
    return joint._list(map(joint._string, values))


def _study(lines, finding, documents):
    pin = finding["model_digest"]
    physical = finding["physical_model_digest"]
    window = finding["window_digest"]
    wrapper, model = decode(documents[pin]), decode(documents[physical])
    axes = finding["nuisance_axes"]
    require(axes == sorted(model["nuisance_bounds"]), BINDING)
    curves = _strings(sorted(set(wrapper["calibrations"].values())))
    readings = _strings(sorted({ch["source"] for ch in model["channels"].values()}))
    window_id = joint._string(window)
    wrapper_id = joint._string(pin)
    physical_id = joint._string(physical)
    target_id = joint._string(finding["target_id"])
    inventory = " ".join(_strings(names) for names in (axes, sorted(model["nuisance_constraints"]), sorted(model["channels"])))
    lines.extend(["abbrev Materials := List (String × Value)",
                  "def selectPins (docs : Materials) (pins : List String) : Option Materials :=",
                  "  pins.mapM fun p => do return (p, ← docs.lookup p)",
                  "def study (r : Value) (docs : Materials) := do",
                  f"  let wrapper ← docs.lookup {wrapper_id}", f"  let model ← docs.lookup {physical_id}",
                  f"  let window ← docs.lookup {window_id}", f"  let curves ← selectPins docs {curves}",
                  f"  let readings ← selectPins docs {readings}",
                  f"  {ORIGINALS}.reconstruct (n := {len(axes)}) r model {wrapper_id} {target_id} {window_id} "
                  "fun fitRequest name pin => do",
                  "    let law ← docs.lookup pin",
                  f"    {WINDOW}.reconstruct wrapper model law fitRequest window curves readings",
                  f"      {wrapper_id} {physical_id} pin {window_id} {target_id} name {inventory}",
                  "def recovered := study requestValue originalValues"])


def _scenario(report, budget, *, order_fields=()):
    band = lambda pair: polygon._band(pair, budget)
    z = band(report["normalizer"])
    lo, hi = closed_intervals.components([report["normalizer"]])[0]
    status = "BOUNDED" if lo > 0 else "ZERO_EVIDENCE" if hi == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
    require(report["status"] == status, BINDING)
    if lo == 0:
        require(all(report[key] is None for key in ("target_event_probability", "history_probabilities", "target_posterior_mean"))
                and report.get("withheld_prediction_means") is None and all(report[k] is None for k in order_fields), BINDING)
        return f"⟨{z},none⟩"
    worlds = polygon._quoted_map(report["history_probabilities"], band)
    predictions = polygon._quoted_map(report.get("withheld_prediction_means", {}), band)
    orders = joint._list(band(report[field]) for field in order_fields)
    return f"⟨{z},some ⟨{worlds},{band(report['target_event_probability'])},{band(report['target_posterior_mean'])},{orders},{predictions}⟩⟩"


def _published(lines, finding, budget):
    q = lambda x: polygon._q(x, budget)
    band = lambda x: polygon._band(x, budget)
    header = ",".join(joint._string(finding[k]) for k in ("state", "support", "time_datum", "window_statistic"))
    registered = finding["registered_event"]
    direction = str(registered["operator"] == "at-least").lower()
    registration = f"({header},{band(finding['window'])},{direction},{q(registered['threshold'])})"
    ws = []
    for name, row in sorted(finding["histories"].items()):
        budget.tick()
        p = row["window_functional"]
        coefficients = joint._list(q(p["nuisance_coefficients"][k]) for k in finding["nuisance_axes"])
        candidates = joint._list(f"({q(v['time'])},{q(v['trajectory_offset'])})" for v in p["evaluated_candidates"])
        arg = polygon._optional(p["extremizing_time"], lambda v: f"({q(v)})")
        delta = q(p["nominal_trajectory_offset"])
        operator = finding["window_statistic"]
        require(p["window"] == finding["window"] and p["statistic"] == operator
                and p["structural_error"] == finding["window_structural_error"]
                and (p["extremizing_time"] is None) == (operator == "mean")
                and set(p["nuisance_coefficients"]) == set(finding["nuisance_axes"])
                and p["mean_trajectory_offset"] == (p["nominal_trajectory_offset"] if operator == "mean" else None), BINDING)
        sensors = polygon._quoted_map(finding["propagated_error_bounds"][name]["channels"],
                                      lambda d: "⟨" + ",".join(q(d["calibrated_output"][k]) for k in
                                          ("max_abs_slope", "reduction_error", "structural_error", "calibration_discrepancy")) + "⟩")
        exact = str("target_support_closure" in row).lower()
        fields = [joint._string(name), joint._string(row["dynamics"]), band(row["integration_event_band"]),
                  band(row["evidence"]), band(row["event_mass"]), band(row["complement_mass"]), exact,
                  q(p["affine_constant"]), coefficients, q(p["structural_error"]), q(p["origin_time"]), delta,
                  arg, candidates, sensors, registration]
        ws.append("⟨" + ",".join(fields) + "⟩")

    lines.extend(["abbrev Band := ℚ × ℚ", "structure WorldReport where", "  name : String", "  pin : String",
                  "  eventBand : Band", "  evidence : Band", "  event : Band", "  complement : Band",
                  "  exact : Bool", "  constant : ℚ", "  coefficients : List ℚ", "  structural : ℚ", "  originTime : ℚ",
                  "  offset : ℚ", "  argTime : Option ℚ", "  candidates : List Band",
                  f"  errors : List (String × {polygon.INTEGRALS}.SensorErrors)",
                  "  registration : String × String × String × String × Band × Bool × ℚ", "  deriving DecidableEq",
                  f"def worlds (s : {ORIGINALS}.Reconstruction) : List WorldReport := s.worlds.map fun w =>",
                  "  ⟨w.name,w.lawPin,w.eventBand,w.integral.masses.evidence,w.integral.masses.event,",
                  "   w.integral.masses.complement,w.integral.exact,w.target.base,w.target.coefficients,",
                  "   w.target.structural,w.originTime,w.offset,w.argTime,w.candidates,w.integral.errors,w.registration⟩",
                  f"def publishedWorlds : List WorldReport := {joint._list(ws)}",
                  "abbrev Weights := List (String × ℚ)",
                  f"def priors (s : {ORIGINALS}.Reconstruction) : List (String × Weights) :=",
                  "  s.priors.map fun (name,weights) => (name,weights.map fun (k,v) => (k.2,v))"])
    reports = finding["posteriors"]
    priors = polygon._quoted_map(reports, lambda r: polygon._quoted_map(r["prior"], q))
    scenarios = polygon._quoted_map(reports, lambda r: _scenario(r, budget))
    robust = polygon._optional(finding["target_event_probability_over_priors"], band)
    lines.extend([f"def publishedPriors : List (String × Weights) := {priors}",
                  f"def publishedReports : List (String × {MIXTURE}.ScenarioView) := {scenarios}",
                  f"def publishedProbability : Option Band := {robust}"])
    return [("originalWorlds", "recovered.map worlds = some publishedWorlds"),
            ("originalPriors", "recovered.map priors = some publishedPriors"),
            ("originalGeometry", f"recovered.map {ORIGINALS}.Reconstruction.geometry = some true"),
            ("originalExactness", f"recovered.map {ORIGINALS}.Reconstruction.exact = some "
                                  f"{str(finding['effective_sensor_and_target_radii_zero']).lower()}"),
            ("originalReports", f"recovered.bind {ORIGINALS}.Reconstruction.scenarioViews = some publishedReports"),
            ("originalResultKind", f"recovered.bind {ORIGINALS}.Reconstruction.kind = some {joint._string(finding['result_kind'])}"),
            ("originalProbability", f"recovered.bind {ORIGINALS}.Reconstruction.robust = some publishedProbability")]


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.window_history_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    finding = window_history_posterior.evaluate_source(selected.value, attachments, request, budget=budget)
    if finding["posteriors"] is None:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    documents = {pin: evidence.original_bytes(attachments, pin, error_code=BINDING, nonempty=True)
                 for pin in finding["originals"]}
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {wire_document_native.MODULE}", f"import {SOUND}", "set_option maxRecDepth 50000",
                  "set_option maxHeartbeats 18000000", f"namespace {NAMESPACE}", "open SciCert.Wire"])
    audits = []
    names = window_history_native.capture(lines, audits, NAMESPACE, request, documents, budget)
    for suffix, typ in (("Bytes", "List UInt8"), ("Value", "Value")):
        entries = joint._list(f"({joint._string(pin)},{stem}{suffix})" for pin, stem in names.items())
        ident = "originalBytes" if suffix == "Bytes" else "originalValues"
        lines.append(f"def {ident} : List (String × {typ}) := {entries}")
    _study(lines, finding, documents)
    obligations = _published(lines, finding, budget)
    weights_ok = f"recovered.map {ORIGINALS}.Reconstruction.registeredWeightsOK = some true"
    obligations.append(("originalNonnegativeWeights", weights_ok))
    for label, statement in obligations:
        lines.append(f"theorem {label} : {statement} := " + kernel_decision(statement, BINDING))
        lines.append(f"#print axioms {label}")
        audits.append(f"{NAMESPACE}.{label}")
    for label, predicate, theorem in (("conditionalBounds", "conditionalSound", "conditional_sound"),
                                      ("allPriorBounds", "robustSound", "robust_sound")):
        statement = f"∀ s : {ORIGINALS}.Reconstruction, recovered = some s → s.{predicate}"
        lines.extend([f"theorem {label} : {statement} := by", "  intro s h",
                      f"  apply s.{theorem}", "  simpa [h] using originalNonnegativeWeights", f"#print axioms {label}"])
        audits.append(f"{NAMESPACE}.{label}")
        obligations.append((label, "(" + statement + ")"))
    combined = " ∧\n    ".join(s.replace("recovered", "(study r docs)", 1) for _, s in obligations)
    witness = "".join(f"apply List.Forall₂.cons ⟨rfl,{v}Valid⟩; " for v in names.values())
    lines.extend(["def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                  "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
                  "theorem original_window_posterior : ∃ r docs, Grammar.ByteDocument requestBytes r ∧",
                  f"    documentsMatch originalBytes docs ∧ {combined} := by",
                  "  refine ⟨requestValue,originalValues,requestValid,?_,?_⟩",
                  f"  · {witness}exact List.Forall₂.nil",
                  "  · exact ⟨" + ",".join(name for name, _ in obligations) + "⟩",
                  "#print axioms original_window_posterior", f"end {NAMESPACE}"])
    audits.append(NAMESPACE + ".original_window_posterior")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    modules = tuple(dict.fromkeys([*window_history_native.MODULES, *polygon.MODULES, RATIOS, STUDY, STUDY_BOUNDS,
                                  ORIGINALS, SOUND]))
    methods = tuple(dict.fromkeys([*polygon.METHODS, *window_history_native.METHODS,
                                   ORIGINALS + ".physical_event_iff", ORIGINALS + ".recorded_integral",
                                   RATIOS + ".probability_encloses", RATIOS + ".weighted_probability_point",
                                   RATIOS + ".scenario_target_encloses", RATIOS + ".scenario_target_point",
                                   STUDY + ".Study.conditional_sound", STUDY + ".Study.robust_sound",
                                   ORIGINALS + ".Reconstruction.conditional_sound",
                                   ORIGINALS + ".Reconstruction.robust_sound"]))
    helpers = (calibrated_originals, joint, polygon, window_history_native, window_history, window_history_posterior, history_window,
               continuous_forward, calibrated_proxy_history, calibrated_proxy_posterior, calibrated_proxy_integrals,
               physical_history_posterior, continuous_history, affine_history_integrals, bounded_affine_history_integrals,
               affine_polygon, closed_intervals, triangular_envelopes, wire_document_native, evidence, measurement_inference)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    return {"format": FORMAT, "source_sha256": raw_digest(source), "binding": binding, "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native,
            "original_inputs_kernel_checked": True, "original_window_functional_kernel_checked": True,
            "calibrated_polygon_and_threshold_masses_kernel_replayed": True,
            "prior_conditional_probabilities_and_means_kernel_checked": True,
            "event_probability_encloses_mixtures_within_original_mass_bounds": True,
            "local_likelihood_evidence_correspondence_established": True,
            "complete_posterior_measure_correspondence_established": False,
            "empirical_prior_or_likelihood_validity_established": False, "digest_computation": "host SHA-256",
            "source_binding": "host scientific language admission"}
