"""Bind each joint calibration/history likelihood integral to its original physical inputs."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.evidence import calibrated_originals, calibration_mixture_posterior as mixture, coupled_history
from scicert.packages.evidence import original_bytes

from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_posterior_native as posterior, joint_identification_native as joint
from . import proxy_calibration_native as inverse


NAMESPACE = "SciCertCalibrationMixture"
MODULE = "SciCert.UQ.CalibrationMixtureCells"
CANONICAL = "SciCert.UQ.CoupledPosteriorCanonical"
INPUTS = "SciCert.UQ.CalibratedSensitivityOriginals"
BINDING = "CALIBRATION_MIXTURE_NATIVE_CELL"
_UNSUPPLIED = object()
MODULES = list(dict.fromkeys([*flow.MODULES, *polygon.MODULES, posterior.window.RATIOS, posterior.STUDY,
                              posterior.STUDY_BOUNDS, posterior.ORIGINALS, posterior.DOMAIN, posterior.PRIOR,
                              posterior.MEASURE, CANONICAL, MODULE, "SciCert.UQ.CalibratedSensitivity", INPUTS]))
METHODS = [MODULE + ".certify", MODULE + ".Certified.exists_original", CANONICAL + ".exists_canonical",
           posterior.MEASURE + ".original_world_masses", posterior.MEASURE + ".original_evidence_partition",
           posterior.MEASURE + ".original_prior_probability", posterior.MEASURE + ".original_prior_map",
           posterior.MEASURE + ".readingAt_iff_original"]
IMPORTS = (wire_document_native.MODULE, MODULE, INPUTS)
HELPERS = (*flow.HELPERS, flow, polygon, posterior, inverse, mixture,
           posterior.calibrated_proxy_integrals, posterior.calibrated_proxy_posterior,
           posterior.affine_history_integrals, posterior.bounded_affine_history_integrals,
           posterior.physical_history_posterior, posterior.continuous_history,
           posterior.affine_polygon, posterior.triangular_envelopes)


def _originals(wrapper_pin, attachments, budget):
    def open_pin(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code=BINDING, nonempty=True)

    wrapper_bytes = open_pin(wrapper_pin)
    wrapper = decode(wrapper_bytes, budget.limits)
    model_pin = wrapper["physical_model"]
    model_bytes = open_pin(model_pin)
    model = decode(model_bytes, budget.limits)
    curves = wrapper["calibrations"]
    readings = {name: spec["source"] for name, spec in model["channels"].items()}
    laws = {name: spec["dynamics"] for name, spec in sorted(model["worlds"].items())}
    require(curves.keys() == readings.keys(), BINDING)
    blobs = {wrapper_pin: wrapper_bytes, model_pin: model_bytes}
    for pin in sorted({*curves.values(), *readings.values(), *laws.values()} - blobs.keys()):
        blobs[pin] = open_pin(pin)
    return model_pin, model, curves, readings, laws, blobs


def _documents(lines, audits, scope, blobs, request, shared, budget):
    names = {p: f"doc{i}" for i, p in enumerate(sorted(blobs))}
    captures = [("request", raw_digest(request), request), *((names[p], p, blobs[p]) for p in names)]
    for stem, pin, blob in captures:
        budget.tick()
        if shared is not None and pin in shared:
            text, proofs = inverse._document_alias(stem, blob, shared[pin])
        else:
            text, proofs = wire_document_native.render_document(stem, blob, source_limit=lines.remaining)
        lines.extend(text)
        audits.extend(f"{scope}.{proof}" for proof in proofs)
    return names


def _errors(lines, audits, scope, j, world, pin, report, names, budget):
    require(type(report) is dict and report.keys() == {"target", "channels"}
            and type(report["channels"]) is dict and report["channels"].keys() == names, BINDING)

    def numbers(row, fields):
        return ",".join(polygon._q(row[k], budget) for k in fields)

    def physical_pair(row):
        fields = ("approximation_error", "structural_discrepancy")
        require(type(row) is dict and row.keys() == set(fields), BINDING)
        return "(" + numbers(row, fields) + ")"

    def instrument(row):
        budget.tick()
        require(type(row) is dict and row.keys() == {"physical_input", "calibrated_output"}, BINDING)
        sensor = row["calibrated_output"]
        transported = ("max_abs_slope", "reduction_error", "structural_error", "calibration_discrepancy")
        split = ("solver_error", "chronology_error", "physical_structural_contribution")
        require(type(sensor) is dict and sensor.keys() == set(transported + split), BINDING)
        return f"⟨{physical_pair(row['physical_input'])},⟨{numbers(sensor, transported)}⟩,{numbers(sensor, split)}⟩"

    channels = polygon._quoted_map(report["channels"], instrument)
    ids = f"{joint._string(world)} {joint._string(pin)}"
    label = f"originalErrorBounds{j}"
    claim = f"recoverErrors originalInputs registeredEvent registeredWithheld {ids} = some publishedErrors{j}"
    lines.extend([f"def publishedErrors{j} : ErrorBounds := ⟨{physical_pair(report['target'])},{channels}⟩",
                  f"theorem {label} : {claim} := " + kernel_decision(claim, BINDING),
                  f"#print axioms {label}"])
    audits.append(f"{scope}.{label}")


def _world(lines, audits, scope, n, j, world, pin, masses, budget):
    for key, stem in zip(mixture.MASS_FIELDS, ("evidence", "eventMass", "complementMass"), strict=True):
        lines.append(f"def {stem}{j} : Band := {polygon._band(masses[key], budget)}")
    ids = f"{joint._string(world)} {joint._string(pin)}"
    src = f"checkedWorld{j}"
    args = f"{src} {ids} registeredEvent registeredWithheld evidence{j} eventMass{j} complementMass{j}"
    good = f"{MODULE}.checked {args} = true"
    lines.extend([
        f"def {src} := recoverWorld physicalRequest originalValues {ids}",
        f"theorem replayedMasses{j} : {good} := " + kernel_decision(good, BINDING),
        f"theorem physicalMasses{j} : {MODULE}.Certified {args} :=",
        f"  {MODULE}.certify {src} (by decide : {n} = 1 ∨ {n} = 2) {ids} registeredEvent registeredWithheld",
        f"    evidence{j} eventMass{j} complementMass{j} replayedMasses{j}",
        f"def original{j} (setReq : Value) (docs : Materials) (event : Band) (withheld : List String) (e a b : ℝ) : Prop :=",
        f"  {MODULE}.Original (recoverWorld setReq docs {ids}) {ids} event withheld e a b",
        f"def inputCell{j} (d : Inputs) (event : Band) (withheld : List String) (e a b : ℝ) : Prop :=",
        f"  ∃ fit, {posterior.ORIGINALS}.setRequest? d.request = some fit ∧",
        f"    {MODULE}.Original (recoverWith fit d {ids}) {ids} event withheld e a b",
        f"theorem sourceLink{j} : {src} = recoverWith physicalRequest originalInputs {ids} := by",
        f"  unfold {src} recoverWorld",
        "  rw [physicalInputs] <;> rfl",
        f"theorem cellLink{j} (event : Band) (withheld : List String) (e a b : ℝ) :",
        f"    inputCell{j} originalInputs event withheld e a b ↔ original{j} physicalRequest originalValues event withheld e a b := by",
        f"  change (∃ fit, {posterior.ORIGINALS}.setRequest? requestValue = some fit ∧",
        f"    {MODULE}.Original (recoverWith fit originalInputs {ids}) {ids} event withheld e a b) ↔",
        f"    {MODULE}.Original {src} {ids} event withheld e a b",
        f"  rw [physicalSelection, sourceLink{j}]",
        "  constructor",
        "  · rintro ⟨fit,chosen,actual⟩; cases Option.some.inj chosen; exact actual",
        "  · exact fun actual => ⟨physicalRequest,rfl,actual⟩",
        f"theorem instrumentGraphs{j} (w : {flow.ORIGINALS}.World {n}) (_ : {src} = some w) :",
        f"    ∀ c ∈ w.channels, ∀ z y, {posterior.MEASURE}.ReadingAt w c z y ↔ {posterior.MEASURE}.OriginalReadingAt w c z y := by",
        f"  intro c _ z y; exact {posterior.MEASURE}.readingAt_iff_original w c z y",
    ])
    for stem in ("replayedMasses", "physicalMasses", "sourceLink", "cellLink", "instrumentGraphs"):
        lines.append(f"#print axioms {stem}{j}")
        audits.append(f"{scope}.{stem}{j}")


def _case_chains(lines, audits, scope, curves, laws, blobs, requested, child, budget):
    documents = {pin: decode(blobs[pin], budget.limits) for pin in set(curves.values())}
    chains = calibrated_originals.calibration_chains(documents, documents.__getitem__, budget)
    require(chains == child.get("calibration_chains", {}), BINDING)
    if requested is _UNSUPPLIED:
        requested = chains or None
    require(chains == ({} if requested is None else requested), BINDING)
    if requested is None:
        return

    # Even a label whose roster contains no chain has a checked original roster in a mixed study.
    lines.extend(["def chainPins (d : Inputs) : List String := d.curves.filterMap fun (pin, doc) =>",
                  "  match doc with",
                  "  | .object fs => match Fields.field? fs \"format\" with",
                  f"    | some (.string fmt) => if fmt = {joint._string(inverse.proxy_calibration.CHAIN_FORMAT)} "
                  "then some pin else none",
                  "    | _ => none", "  | _ => none"])
    roster = "chainPins originalInputs = " + flow.strings(sorted(chains))
    lines.append("theorem originalChainRoster : " + roster + " := " + kernel_decision(roster, BINDING))
    lines.append("#print axioms originalChainRoster")
    audits.append(scope + ".originalChainRoster")
    claims = ["chainPins input = " + flow.strings(sorted(chains))]
    proofs = ["originalChainRoster"]
    if chains:
        lines.extend([f"def chainSensor (input : Inputs) (world law channel curve : String) : Option {inverse.ORIGINALS}.Result := do",
                      "  let .object wrapper := input.wrapper | none",
                      "  let .object pins ← Fields.field? wrapper \"calibrations\" | none",
                      "  let .string pin ← Fields.field? pins channel | none",
                      "  guard (pin = curve)",
                      f"  let fit ← {posterior.ORIGINALS}.setRequest? input.request",
                      "  let w ← recoverWith fit input world law",
                      "  let c ← w.channels.find? fun c => c.name == channel",
                      "  return c.calibration"])
        tables = {}
        channels = [(j, channel, pin) for j, (channel, pin) in enumerate(sorted(curves.items())) if pin in chains]
        for j, (world, law) in enumerate(laws.items()):
            for k, channel, pin in channels:
                budget.tick()
                stem = f"sensorChain{j}_{k}"
                args = " ".join(map(joint._string, (world, law, channel, pin)))
                names = inverse.emit_chain(lines, stem, pin, documents[pin], f"chainSensor originalInputs {args}",
                                           budget, tables=tables)
                for name in names:
                    lines.append(f"#print axioms {name}")
                    audits.append(f"{scope}.{name}")
                claims.append(f"{stem}Claim (chainSensor input {args})")
                proofs.append(stem + "Original")
    witness = "⟨" + ",".join(proofs) + "⟩" if len(proofs) > 1 else proofs[0]
    lines.extend(["def chainStudy (input : Inputs) : Prop := " + " ∧\n    ".join(claims),
                  "theorem originalChains : chainStudy originalInputs := by",
                  "  unfold chainStudy", "  exact " + witness, "#print axioms originalChains"])
    audits.append(scope + ".originalChains")


def render_case(i, label, wrapper, target_id, steps, event, withheld, attachments, child_record, published_masses, budget,
                *, shared_documents=None, evaluated=None, published_errors=_UNSUPPLIED, published_chains=_UNSUPPLIED):
    """Emit unweighted original-world mass bounds and a physical model witness for this calibration."""
    require(type(i) is int and i >= 0 and type(steps) is int and 1 <= steps <= 4096 and type(event) is dict
            and event.keys() == {"lower", "upper"} and type(withheld) is list, BINDING)
    physical_pin, model, curves, readings, laws, blobs = _originals(wrapper, attachments, budget)
    request = mixture.build_child_request(wrapper, target_id, steps, event, withheld, laws, budget)
    child = (coupled_history.evaluate_source({"model_digest": wrapper, "target_id": target_id}, attachments, request,
                                             posterior=True, budget=budget) if evaluated is None else evaluated)
    if "diagnostic" in child:
        d = child["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    request_pin, finding_pin = raw_digest(request), raw_digest(canonical(child, budget.limits))
    require(child_record == {"request_sha256": request_pin, "finding_sha256": finding_pin, "result_kind": child["result_kind"],
                             "status": child["status"]} and child["format"] == coupled_history.POSTERIOR_RESULT
            and child["request_sha256"] == request_pin and child["model_digest"] == wrapper and child["target_id"] == target_id
            and child["physical_model"] == physical_pin and child["steps"] == steps and child["target_event"] == event
            and sorted(child["withheld_channels"]) == sorted(withheld) and child["originals"] == sorted(blobs)
            and child["calibrations"] == curves and child["measurement_digests"] == sorted(readings.values())
            and child["simulation_digests"] == sorted(set(laws.values()))
            and child["histories"].keys() == published_masses.keys() == laws.keys(), BINDING)
    axes = sorted(model["nuisance_bounds"])
    n = len(axes)
    require(n in (1, 2) and child["nuisance_axes"] == axes and model["target_id"] == target_id, BINDING)
    errors = child["propagated_error_bounds"]
    require(type(errors) is dict and errors.keys() == laws.keys()
            and (published_errors is _UNSUPPLIED or published_errors == errors), BINDING)
    scope = f"{NAMESPACE}.Case{i}"
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"namespace {scope}", "open SciCert.Wire", "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000",
                  f"abbrev Inputs := {INPUTS}.Inputs", f"abbrev Materials := {INPUTS}.Materials", "abbrev Band := ℚ × ℚ"])
    names = _documents(lines, audits, scope, blobs, request, shared_documents, budget)

    def values(pins):
        return joint._list(f"({joint._string(pin)},{names[pin]}Value)" for pin in sorted(set(pins)))

    inventory = " ".join(flow.strings(keys) for keys in (axes, sorted(model["nuisance_constraints"]), sorted(readings)))
    lines.extend([
        f"def wrapperPin := {joint._string(wrapper)}", f"def physicalPin := {joint._string(physical_pin)}",
        f"def targetId := {joint._string(target_id)}", f"def originalValues : Materials := {values(names)}",
        f"def registeredEvent : Band := {polygon._band([event['lower'], event['upper']], budget)}",
        f"def registeredWithheld : List String := {flow.strings(sorted(withheld))}",
        f'def physicalRequest : Value := .object [("format",.string {joint._string(coupled_history.SET_REQUEST)}),',
        f'  ("model_digest",.string wrapperPin),("target_id",.string targetId),("steps",.integer {steps})]',
        f"theorem physicalSelection : {posterior.ORIGINALS}.setRequest? requestValue = some physicalRequest := by rfl",
        f"def originalInputs : Inputs := ⟨{names[wrapper]}Value,{names[physical_pin]}Value,requestValue,",
        f"  {values(curves.values())},{values(readings.values())},{values(laws.values())}⟩",
        f"theorem capturedInputs : {INPUTS}.inputsForRequest originalValues targetId wrapperPin requestValue (some physicalPin)",
        "    = some originalInputs := by rfl",
        f"theorem physicalInputs : {INPUTS}.inputsForRequest originalValues targetId wrapperPin physicalRequest (some physicalPin)",
        "    = some {originalInputs with request := physicalRequest} := by rfl",
        f"def recoverWith (setReq : Value) (d : Inputs) (world pin : String) : Option ({flow.ORIGINALS}.World {n}) := do",
        "  let law ← d.laws.lookup pin",
        f"  {flow.ORIGINALS}.reconstruct d.wrapper d.model law setReq d.curves d.readings",
        f"    wrapperPin physicalPin pin targetId world {inventory}",
        f"def recoverWorld (setReq : Value) (docs : Materials) (world pin : String) := do",
        f"  let d ← {INPUTS}.inputsForRequest docs targetId wrapperPin setReq (some physicalPin)",
        "  recoverWith setReq d world pin",
        "structure InstrumentErrors where",
        "  physicalInput : ℚ × ℚ",
        f"  calibratedOutput : {polygon.INTEGRALS}.SensorErrors",
        "  calibratedSolver : ℚ",
        "  calibratedChronology : ℚ",
        "  calibratedPhysicalStructural : ℚ",
        "  deriving DecidableEq",
        "structure ErrorBounds where",
        "  target : ℚ × ℚ",
        "  channels : List (String × InstrumentErrors)",
        "  deriving DecidableEq",
        "def recoverErrors (d : Inputs) (event : Band) (withheld : List String) (world pin : String) : Option ErrorBounds := do",
        f"  let fit ← {posterior.ORIGINALS}.setRequest? d.request",
        "  let w ← recoverWith fit d world pin",
        f"  let row ← {posterior.ORIGINALS}.integrateWorld world pin w event withheld none",
        "  let channels ← row.integral.errors.mapM fun (name,e) => do",
        "    let c ← w.channels.find? fun sensor => sensor.name == name",
        "    let result : InstrumentErrors := ⟨(c.response.reduction,c.response.structural),e,",
        "      e.slope * c.probe.solverError,e.slope * c.probe.chronologyError,e.slope * c.probe.structural⟩",
        "    return (name,result)",
        "  return ⟨(w.target.reduction,w.target.structural),channels⟩",
    ])
    for theorem in ("physicalSelection", "capturedInputs", "physicalInputs"):
        lines.append(f"#print axioms {theorem}")
        audits.append(f"{scope}.{theorem}")
    for j, (world, pin) in enumerate(laws.items()):
        budget.tick()
        row = child["histories"][world]
        require(row["dynamics"] == pin and published_masses[world] == {key: row[key] for key in mixture.MASS_FIELDS}, BINDING)
        _world(lines, audits, scope, n, j, world, pin, published_masses[world], budget)
        _errors(lines, audits, scope, j, world, pin, errors[world], readings.keys(), budget)
    _case_chains(lines, audits, scope, curves, laws, blobs, published_chains, child, budget)
    lines.append(f"end {scope}")
    return lines.source(), audits, {
        "index": i, "label": label, "projection_namespace": scope, "request": request, "request_sha256": request_pin,
        "finding_sha256": finding_pin, "wrapper_pin": wrapper, "physical_pin": physical_pin, "target_id": target_id,
        "steps": steps, "nuisance_axes": axes, "world_indices": {world: j for j, world in enumerate(laws)},
        "laws": laws, "curves": curves, "readings": readings, "documents": {pin: f"{scope}.{stem}" for pin, stem in names.items()},
    }
