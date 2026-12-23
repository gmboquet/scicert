"""Original-byte proofs of quadratic window functionals under all registered sensor readings."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibrated_originals
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import calibrated_proxy_history as calibrated, forward_worlds, window_history
from scicert.numerics import calibrated_history_projection, closed_intervals, history_window
from scicert.packages.evidence import original_bytes

from . import calibrated_projection_aggregate as union, calibrated_projection_native as physical
from . import joint_identification_native as joint, proxy_calibration_native as inverse, window_event_native as event


NAMESPACE = event.NAMESPACE
FORMAT = "scicert-native-window-history-set/1"
CALCULUS = "SciCert.UQ.PhysicalWindowCalculus"
ORIGINALS = "SciCert.UQ.PhysicalHistoryWindow"
MODULES = [*physical.MODULES, CALCULUS, ORIGINALS, event.MODULE]
METHODS = [*physical.METHODS, *event.METHODS,
           *(CALCULUS + "." + n for n in ("Law.low_spec", "mean_integral", "nominal_represents", "discrepancy_bound")),
           *(ORIGINALS + ".Case." + n for n in ("at_exact", "at_shift", "physicalAt_iff", "event_iff",
                                              "target_value", "enclosed", "exact_range"))]


def capture(lines, audits, namespace, request, documents, budget):
    """Capture original bytes in the caller's namespace and return their local Lean names."""
    names = {p: f"doc{i}" for i, p in enumerate(sorted(documents))}
    for name, blob in [("request", request), *((names[p], documents[p]) for p in names)]:
        budget.tick()
        code, claims = wire_document_native.render_document(name, blob, source_limit=lines.remaining)
        lines.extend(code)
        audits.extend(f"{namespace}.{claim}" for claim in claims)
    return names


def _r(q, budget):
    return feasibility._rational(closed_intervals.endpoint(q), budget)


def _role(lines, role, pins, names):
    pins = sorted(set(pins))
    data = joint._list(f"({joint._string(p)},{names[p]}Bytes)" for p in pins)
    lines.extend([f"def {role}Bytes : List (String × List UInt8) := {data}",
                  f"def {role}Values : List (String × Value) := {physical._original_docs(names, pins)}"])
    return ("  · " + "".join(f"apply List.Forall₂.cons ⟨rfl,{names[p]}Valid⟩; " for p in pins)
            + "exact List.Forall₂.nil")


def _profile(lines, audits, i, axes, row, finding, budget):
    p = row["window_functional"]
    mean = p["statistic"] == "mean"
    require(p["statistic"] == finding["window_statistic"] and p["window"] == finding["window"]
            and p["structural_error"] == finding["window_structural_error"] and p["window"] == row["target"]["age_bounds"]
            and p["structural_error"] == row["target"]["structural_error"]
            and closed_intervals.endpoint(row["target"]["reduction_error"]) == 0
            and p["mean_trajectory_offset"] == (p["nominal_trajectory_offset"] if mean else None)
            and (p["extremizing_time"] is None) == mean and set(p["nuisance_coefficients"]) == set(axes),
            "WINDOW_NATIVE_FUNCTIONAL")
    names = ",".join(joint._string(finding[k]) for k in ("state", "support", "time_datum", "window_statistic"))
    limits = inverse._band(finding["window"], budget)
    event.checked(lines, audits, f"registration{i}",
                  f"checkedWorld{i}.map (fun c => (c.state,c.support,c.datum,c.statistic,c.window,c.atLeast,c.threshold))"
                  f" = some ({names},{limits},registeredAtLeast,registeredThreshold)", "WINDOW_NATIVE_REGISTRATION")
    values = feasibility._numbers([closed_intervals.endpoint(p[k]) for k in
                                   ("origin_time", "nominal_trajectory_offset", "affine_constant", "structural_error")], budget)
    coeffs = feasibility._numbers([closed_intervals.endpoint(p["nuisance_coefficients"][k]) for k in axes], budget)
    candidates = physical._bands([[r["time"], r["trajectory_offset"]] for r in p["evaluated_candidates"]], budget)
    at = "none" if mean else f"(some {_r(p['extremizing_time'], budget)})"
    event.checked(lines, audits, f"functional{i}", f"checkedWorld{i}.map (fun c => "
                  "([c.law.start,c.offset,c.target.base,c.structural],c.target.coefficients,c.argTime,c.candidates))"
                  f" = some ({values},{coeffs},{at},{candidates})", "WINDOW_NATIVE_FUNCTIONAL")


def _world(lines, audits, i, world, pin, rows, finding, axes, constraints, readings, call, budget):
    prior, target, channels, raw, observations, curves = rows
    published = finding["worlds"][world]
    replay = calibrated._report_world(raw, tuple(prior), axes, target, channels, observations, curves, budget)
    require(published["dynamics"] == pin and all(published[k] == v for k, v in replay.items()),
            "WINDOW_NATIVE_PROJECTION_RECORD")
    exact = published["result_kind"] == window_history.EXACT
    ordered = sorted(channels, key=lambda k: (len(raw["channels"][k]["nominal_bands"]), k))
    ids = " ".join(map(joint._string, (finding["model_digest"], finding["physical_model"], pin,
                                      finding["window_digest"], finding["target_id"], world)))
    inventories = " ".join(joint._list(map(joint._string, keys)) for keys in (axes, constraints, sorted(readings)))
    lines.extend([f"def recoverWorld{i} (wrapper model window request : Value) (curves readings laws : List (String × Value)) := do",
                  f"  let law ← laws.lookup {joint._string(pin)}",
                  f"  {ORIGINALS}.reconstruct wrapper model law request window curves readings {ids} {inventories}",
                  f"def checkedWorld{i} := recoverWorld{i} {call}",
                  f"def baseWorld{i} := checkedWorld{i}.map (fun c => c.base)"])
    event.checked(lines, audits, f"worldKind{i}", f"checkedWorld{i}.map (fun c => c.exact) = some {str(exact).lower()}",
                  "WINDOW_NATIVE_WORLD_KIND")
    _profile(lines, audits, i, axes, published, finding, budget)
    event.checked(lines, audits, f"eventRegistration{i}", f"checkedWorld{i}.map (fun c => (c.atLeast,c.threshold))"
                  " = some (registeredAtLeast,registeredThreshold)", "WINDOW_NATIVE_THRESHOLD")
    path = "(fun t => (c.base.targetProbe.profile.initial.value x + c.law.path t) + d t)"
    lines.extend([f"theorem pathEvent{i} (c : {ORIGINALS}.Case {len(axes)}) (hc : checkedWorld{i} = some c)",
                  f"    (x : Fin {len(axes)} → ℝ) (d : ℝ → ℝ) (y : ℝ)",
                  f"    (h : {CALCULUS}.Represents c.window.1 c.window.2 {path} y c.mode) :",
                  f"    {event.MODULE}.holds registeredAtLeast registeredThreshold y ↔",
                  f"    {CALCULUS}.PathEvent c.window.1 c.window.2 {path} c.threshold c.mode c.atLeast := by",
                  f"  have eq : (c.atLeast,c.threshold) = (registeredAtLeast,registeredThreshold) := by",
                  f"    exact Option.some.inj (by simpa only [hc, Option.map_some] using eventRegistration{i})",
                  "  have ge : c.atLeast = registeredAtLeast := congrArg Prod.fst eq",
                  "  have bound : c.threshold = registeredThreshold := congrArg Prod.snd eq",
                  "  rw [← ge, ← bound]",
                  "  exact c.event_iff x d y h"])
    event.audit(lines, audits, f"pathEvent{i}")
    physical.sensor_coverage(lines, audits, i, f"baseWorld{i}", len(axes), ordered, raw, published, budget,
                             prove=event.checked, audit=event.audit)
    for j, channel in enumerate(ordered):
        s = published["channels"][channel]
        preimage = physical._bands(s["calibration_preimage"], budget)
        ages, bounds = (inverse._band(s[k], budget) for k in ("reading_age_bounds", "reading_bounds"))
        amount = _r(s["calibration_output_discrepancy"], budget)
        event.checked(lines, audits, f"originalReading{i}_{j}",
                      f"(baseWorld{i}.bind fun w => w.channels[{j}]?.map"
                      " (fun ch => (ch.name,ch.calibration.components,ch.calibration.ageBand,ch.calibration.readingBand,ch.calibration.discrepancy)))"
                      f" = some ({joint._string(channel)},{preimage},{ages},{bounds},{amount})",
                      "WINDOW_NATIVE_SENSOR_READING")
    spec = {"world_id": world, "index": i, "exact": exact}
    for phase, field in (("prior", "prior_event"), ("fit", "event")):
        fit = phase == "fit"
        flag = str(fit).lower()
        key = ("identified_target_intervals" if fit else "prior_target_intervals") if exact else (
              "target_enclosure_intervals" if fit else "prior_target_enclosure_intervals")
        intervals = published[key]
        spec["conditioned" if fit else "prior"] = intervals
        tree = (physical._tree(lines, i, tuple(prior), raw, ordered, budget) if fit else physical._leaf(raw["prior_projection"], budget))
        cert = f"{phase}Tree{i}"
        bands = f"{phase}Set{i}"
        lines.extend([f"def {cert} : {physical.TREE}.Tree := {tree}",
                      f"def {bands} : List (ℚ × ℚ) := {physical._bands(intervals, budget)}",
                      f"def {phase}Checked{i} := checkedWorld{i}.bind fun c => c.project {flag} {cert}"])
        event.checked(lines, audits, f"{phase}Certificate{i}", f"{phase}Checked{i} = some {bands}", "WINDOW_NATIVE_BRANCHES")
        p = f"physical{phase.title()}{i}"
        rel = "↔" if exact else "→"
        lines.extend([f"def {p} (y : ℝ) : Prop := ∃ c, checkedWorld{i} = some c ∧ c.realizable {flag} y",
                      f"theorem {phase}Range{i} (y : ℝ) : {p} y {rel} {projection.MODULE}.covers y {bands} := by",
                      f"  have projection := {phase}Certificate{i}", f"  cases hc : checkedWorld{i} with",
                      f"  | none => simp [{phase}Checked{i}, hc] at projection", "  | some c =>",
                      f"    have ok : c.project {flag} {cert} = some {bands} := by simpa [{phase}Checked{i}, hc] using projection"])
        if exact:
            lines.append(f"    have ex : c.exact = true := by simpa [hc] using worldKind{i}")
        method = f"c.exact_range {flag} {cert} {bands} ok ex y" if exact else f"c.enclosed {flag} {cert} {bands} ok y"
        lines.append(f"    simpa [{p}, hc] using ({method})")
        event.audit(lines, audits, f"{phase}Range{i}")
        require(all(published[field][k] == finding["event"][k] for k in ("operator", "threshold")),
                "WINDOW_NATIVE_THRESHOLD")
        spec[field] = event.world(lines, audits, i, world, phase, published[field], raw, axes, exact, budget)
    return spec


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.window_history_set"
            and type(request) is bytes and raw_digest(request) == adopted_digest, "WINDOW_NATIVE_SOURCE")
    raw = {}
    finding = window_history.evaluate_source(selected.value, attachments, request, budget=budget, raw_projections=raw)
    if finding["result_kind"] == "unresolved":
        d = finding["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    documents = {p: original_bytes(attachments, p, error_code="WINDOW_NATIVE_ORIGINAL", nonempty=True) for p in finding["originals"]}
    wrapper, model_id, window = (finding[k] for k in ("model_digest", "physical_model", "window_digest"))
    model = decode(documents[model_id], budget.limits)
    axes = tuple(sorted(model["nuisance_bounds"]))
    laws = {name: row["dynamics"] for name, row in sorted(model["worlds"].items())}
    readings = {name: row["source"] for name, row in model["channels"].items()}
    curves = decode(documents[wrapper], budget.limits)["calibrations"]
    original_window = decode(documents[window], budget.limits)
    exact = finding["result_kind"] == window_history.EXACT
    require(finding["result_kind"] in (window_history.EXACT, window_history.OUTER) and set(laws) == set(finding["worlds"])
            and set(raw) == set(laws.values()) and set(curves) == set(readings) and finding["calibrations"] == curves
            and finding["simulation_digests"] == sorted(set(laws.values())) and finding["measurement_digests"] == sorted(readings.values())
            and set(documents) == {wrapper, model_id, window, *laws.values(), *curves.values(), *readings.values()}
            and all(finding["prior_event"][k] == finding["event"][k] for k in ("operator", "threshold"))
            and finding["registered_event"] == {k: finding["event"][k] for k in ("operator", "threshold")}
            and finding["unit"] == original_window["unit"] and finding["time_unit"] == original_window["time_unit"] == "s"
            and finding["canonical_unit"] == {"type": original_window["unit"]["type"], "scale": "1/1", "offset": "0/1"}
            and finding["target_coordinate"] == model["target_coordinate"] and finding["nuisance_axes"] == list(axes)
            and finding["event_status"] == finding["event"]["status"], "WINDOW_NATIVE_ROSTER")
    lines = SourceLines(budget.limits.bytes)
    audits = []
    lines.extend([f"import {wire_document_native.MODULE}", f"import {ORIGINALS}", f"import {event.MODULE}",
                  f"import {union.MODULE}", f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    names = capture(lines, audits, NAMESPACE, request, documents, budget)
    captures = [_role(lines, role, pins, names) for role, pins in
                (("curve", curves.values()), ("reading", readings.values()), ("law", laws.values()))]
    op = finding["event"]["operator"]
    require(op in ("at-least", "at-most"), "WINDOW_NATIVE_THRESHOLD")
    lines.extend([f"def registeredAtLeast := {str(op == 'at-least').lower()}",
                  f"def registeredThreshold : ℚ := {_r(finding['event']['threshold'], budget)}",
                  "def worldRoster (v : Value) (names : List String) : Option Unit := do",
                  "  let .object fs := v | none", '  let _ ← Fields.object? names (← Fields.field? fs "worlds")', "  pure ()"])
    roster = joint._list(map(joint._string, laws))
    event.checked(lines, audits, "completeRoster", f"worldRoster {names[model_id]}Value {roster} = some ()", "WINDOW_NATIVE_ROSTER")
    call = f"{names[wrapper]}Value {names[model_id]}Value {names[window]}Value requestValue curveValues readingValues lawValues"
    specs = [_world(lines, audits, i, world, pin, raw[pin], finding, axes, sorted(model["nuisance_constraints"]),
                    readings, call, budget) for i, (world, pin) in enumerate(laws.items())]
    union.render(lines, audits, specs, finding, budget, namespace=NAMESPACE)
    predicates = joint._list(f"(fun y : ℝ => ∃ c, recoverWorld{i} wrapper model window request curves readings laws = some c ∧ "
                             "c.realizable conditioned y)" for i in range(len(specs)))
    lines.extend(["def fromOriginals (wrapper model window request : Value) (curves readings laws : List (String × Value))",
                  f"    (conditioned : Bool) := {union.MODULE}.anyPhysical {predicates}"])
    for phase, field in (("prior", "prior_event"), ("fit", "event")):
        lines.extend([f"def {phase}Original := fromOriginals {call} {str(phase == 'fit').lower()}",
                      f"theorem {phase}OriginalLink (y : ℝ) : {union.MODULE}.possible {phase}Worlds y ↔ {phase}Original y :=",
                      f"  {union.MODULE}.possible_iff {phase}Worlds y"])
        event.aggregate(lines, audits, phase, finding[field], specs, finding, exact)
    lines.extend(["def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                  "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
                  "theorem originalWindowStudy : ∃ wrapper model window request curves readings laws,",
                  f"    Grammar.ByteDocument {names[wrapper]}Bytes wrapper ∧ Grammar.ByteDocument {names[model_id]}Bytes model ∧",
                  f"    Grammar.ByteDocument {names[window]}Bytes window ∧ Grammar.ByteDocument requestBytes request ∧",
                  "    documentsMatch curveBytes curves ∧ documentsMatch readingBytes readings ∧ documentsMatch lawBytes laws ∧",
                  f"    worldRoster model {roster} = some () ∧"])
    base = "fromOriginals wrapper model window request curves readings laws"
    relation = "↔" if exact else "→"
    for phase, flag in (("prior", "false"), ("fit", "true")):
        lines.append(f"    (∀ y, {base} {flag} y {relation} {projection.MODULE}.covers y {phase}Published) ∧")
    for field, flag in (("prior_event", "false"), ("event", "true")):
        ending = " ∧" if flag == "false" else " := by"
        lines.append(f"    {event.MODULE}.conclusion {joint._string(finding[field]['status'])} ({base} {flag})"
                     f" registeredAtLeast registeredThreshold{ending}")
    lines.extend([f"  refine ⟨{names[wrapper]}Value,{names[model_id]}Value,{names[window]}Value,requestValue,"
                  "curveValues,readingValues,lawValues,",
                  f"    {names[wrapper]}Valid,{names[model_id]}Valid,{names[window]}Valid,requestValid,"
                  "?_,?_,?_,completeRoster,?_,?_,priorEventConclusion,fitEventConclusion⟩", *captures])
    for phase in ("prior", "fit"):
        term = (f"({phase}OriginalLink y).symm.trans ({phase}Projection y)" if exact else f"{phase}EventUpper y")
        lines.append(f"  · exact fun y => {term}")
    event.audit(lines, audits, "originalWindowStudy")
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    helpers = (calibrated_originals, window_history, history_window, event, physical, union, joint, inverse, calibrated,
               physical.measurement_inference, physical.continuous_forward, physical.affine_worlds,
               physical.finite_world_measurements, forward_worlds, physical.proxy_calibration, closed_intervals,
               calibrated_history_projection, physical.affine_projection, physical.affine_feasibility,
               projection, feasibility, wire_document_native)
    native = check_owned_source(installation, MODULES, METHODS, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            "original_window_functional_kernel_checked": True, "original_sensor_fit_kernel_checked": True,
            "prior_calibration_domain_coverage_kernel_checked": True, "original_target_projection_kernel_checked": True,
            "threshold_conclusions_kernel_checked": True, "reported_physical_witnesses_kernel_checked": True,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "empirical_qualification_established": False, "causal_identification_established": False}
