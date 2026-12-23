"""Certify original calibrated terminal readings on the same fitted guarded trajectory."""
from pathlib import Path

from scicert.core import measures, wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_guarded_observations as evidence
from scicert.packages.evidence import original_bytes
from . import coupled_guarded_response_native as guarded, joint_identification_native as joint
from . import coupled_guarded_observation_conflict_native as conflict
from . import proxy_calibration_native as inverse

FORMAT = "scicert-native-coupled-guarded-observations/1"
NAMESPACE = "SciCertCoupledGuardedObservations"
ORIGINAL_THEOREM = "originalGuardedObservations"
MODULE = "SciCert.UQ.CoupledGuardedObservations"
READER = "SciCert.UQ.CoupledGuardedObservationOriginals"
BINDING = "COUPLED_GUARDED_OBSERVATIONS_NATIVE_BINDING"
G, T, CHILD = guarded.NAMESPACE, guarded.T, guarded.CHILD
AT, AFFINE = guarded.AT, guarded.AFFINE
SCALE = f"{T}.scale {T}.offset"
polygon = guarded.polygon
dynamics_receipt = guarded.dynamics_receipt
checked_prior_age_receipt = guarded.checked_prior_age_receipt
prior_age_claims = guarded.prior_age_claims


def _audit(lines, audits, name, namespace=NAMESPACE):
    lines.append(f"#print axioms {name}")
    audits.append(f"{namespace}.{name}")


def _checked(lines, audits, name, prop, namespace=NAMESPACE):
    lines.append(f"theorem {name} : {prop} := " + kernel_decision(prop, BINDING))
    _audit(lines, audits, name, namespace)


def _bands(value, budget):
    require(type(value) is list, BINDING)
    return joint._list(inverse._band(p, budget) for p in value)


def _optional_bounds(value, budget):
    return polygon._optional(value, lambda p: inverse._band(p, budget))


def _capture(lines, audits, label, blob, namespace=NAMESPACE):
    decls, names = wire_document_native.render_document(label, blob, source_limit=lines.remaining)
    lines.extend(decls)
    audits.extend(f"{namespace}.{name}" for name in names)


def _marker(finding, budget):
    return "terminalObservationInputs_" + raw_digest(canonical(finding, budget.limits))[7:]


def _chain_finding(finding, pins):
    return {"calibration_chains": {p: stages for p, stages in finding.get("calibration_chains", {}).items() if p in pins}}


def chain_claims(finding, audits, *, namespace=NAMESPACE):
    """Authenticate reused sensors in the fit and every occurrence of a terminal calibration chain."""
    initial = set(finding["calibrations"].values())
    terminal = {r["calibration_digest"] for r in finding["observations"].values()}
    chains = finding.get("calibration_chains", {})
    require(type(chains) is dict and chains.keys() <= initial | terminal, BINDING)
    inverse.chain_receipt(_chain_finding(finding, initial), audits, namespace=CHILD)
    inverse.chain_receipt(_chain_finding(finding, terminal), audits, namespace=namespace)
    if not chains:
        return {}
    audited = set(audits)
    for i, (_, row) in enumerate(sorted(finding["observations"].items())):
        pin = row["calibration_digest"]
        if pin in chains:
            stages = chains[pin]
            order = raw_digest(canonical(stages))[7:]
            require(f"{namespace}.terminalChain{i}ChainIdentity{len(stages)}_{pin[7:]}_{order}" in audited, BINDING)
    return {"original_calibration_chains_kernel_checked": True, "original_calibration_chains": chains}


def _inputs(finding, child, material, selected, request, adopted, budget, *, result_format=evidence.RESULT):
    shared = ("model_digest", "target_id", "physical_model", "target_coordinate", "target_state", "unit", "time_unit",
              "time_datum", "guard", "response", "window", "steps", "fit_request_sha256", "fit_finding_sha256",
              "passage_request_sha256", "passage_finding_sha256", "reading_error_bounds", "reading_age_bounds",
              "calibrations", "registered_worlds")
    require(finding["format"] == result_format and finding["request_sha256"] == adopted == raw_digest(request)
            and all(finding[k] == selected.value[k] for k in ("observations_digest", "target_id", "model_digest"))
            and child["format"] == guarded.evidence.RESULT and all(finding[k] == child[k] for k in shared)
            and finding.get("prior_constrained_reading_ages") == child.get("prior_constrained_reading_ages")
            and finding["guarded_request_sha256"] == raw_digest(material["guarded_request"]) == child["request_sha256"]
            and finding["guarded_finding_sha256"] == raw_digest(canonical(child, budget.limits))
            and (finding["prefit_status"], finding["prefit_passage_status"]) == (child["fit_status"], child["passage_status"]),
            BINDING)
    observations = finding["observations"]
    extra = {finding["observations_digest"]} | {r[k] for r in observations.values() for k in ("reading_digest", "calibration_digest")}
    require(finding["originals"] == sorted(set(child["originals"]) | extra)
            and finding["worlds"].keys() == child["worlds"].keys() == finding["registered_worlds"].keys()
            and finding["branches_by_law"].keys() == child["branches_by_law"].keys()
            and all(r["dynamics"] == child["worlds"][name]["dynamics"] and r["prefit_status"] == child["worlds"][name]["fit_status"]
                    for name, r in finding["worlds"].items()), BINDING)
    return sorted(extra - set(child["originals"]))


def _read_attachments(lines, audits, extra, attachments, budget, namespace=NAMESPACE):
    for i, pin in enumerate(extra):
        budget.tick()
        _capture(lines, audits, f"attachment{i}", original_bytes(attachments, pin, error_code=BINDING, nonempty=True), namespace)
    for label, suffix, typ in (("extraBytes", "Bytes", "List (String × List UInt8)"), ("extraValues", "Value", f"{CHILD}.Materials")):
        items = joint._list(f"({joint._string(pin)},attachment{i}{suffix})" for i, pin in enumerate(extra))
        lines.append(f"def {label} : {typ} := {items}")
    witnesses = "".join(f"apply List.Forall₂.cons ⟨rfl,attachment{i}Valid⟩; " for i in range(len(extra)))
    lines.extend([f"theorem extraDocuments : {CHILD}.documentsMatch extraBytes extraValues := by",
                  "  " + witnesses + "exact List.Forall₂.nil"])


def _registration(lines, audits, finding, attachments, budget, *, epoch=False, namespace=NAMESPACE):
    quote = joint._string
    roles = " ".join(quote(finding[k]) for k in ("model_digest", "physical_model", "target_id", "observations_digest"))
    rows = []
    for name, r in sorted(finding["observations"].items()):
        reading = decode(original_bytes(attachments, r["reading_digest"], error_code=BINDING, nonempty=True), budget.limits)
        require(reading["channel"] == name and reading["unit"] == r["reading_unit"]
                and all(reading[key] == r[key] for key in ("age", "absolute_error", "quantity", "support", "time_unit", "time_datum")),
                BINDING)
        require(r["time_unit"] == "s" and r["time_datum"] == finding["time_datum"], BINDING)
        chart = inverse._chart(measures.unit(r["reading_unit"], budget), budget)
        fields = [quote(name), *(quote(r[k]) for k in ("reading_digest", "calibration_digest", "quantity", "support", "time_datum")),
                  inverse._band(r["age"], budget), chart, polygon._q(r["absolute_error"], budget),
                  polygon._q(r["canonical_absolute_error"], budget), inverse._band(r["reading_bounds"], budget),
                  polygon._q(r["calibration_output_discrepancy"], budget), "some " + inverse._band(r["calibration_domain"], budget),
                  _bands(r["epoch_preimage" if epoch else "terminal_preimage"], budget)]
        rows.append("⟨" + ",".join(fields) + "⟩")
    request_fn = "epochGuardedRequest" if epoch else "guardedRequest"
    register = "registerEpoch" if epoch else "register"
    age = " epochBounds" if epoch else ""
    lines.extend([f"def recover (req : Value) (base extra : {CHILD}.Materials) :=",
                  f"  {READER}.{register} req (base ++ extra) {roles} {T}.window {T}.chart{age}",
                  f"def original := recover requestValue {CHILD}.originalValues extraValues",
                  f"def entries : List {READER}.Entry := original.getD []",
                  f"def sensors := entries.map {READER}.Entry.sensor",
                  f"def views : List {READER}.View := {joint._list(rows)}",
                  f"theorem guardedRequest : {READER}.{request_fn} requestValue = some {G}.requestValue := by rfl"])
    _audit(lines, audits, "guardedRequest", namespace)
    _checked(lines, audits, "admittedRegistration", "original.isSome = true", namespace)
    lines.extend(["theorem recoveredEntries : original = some entries := by", "  cases h : original with",
                  "  | none => have ok := admittedRegistration; simp [h] at ok", "  | some es => simp [entries,h]"])
    _checked(lines, audits, "publishedMeasurements", f"entries.map ({READER}.view {SCALE}) = views", namespace)
    curves, tables, claims = {}, {}, []
    for i, (_, r) in enumerate(sorted(finding["observations"].items())):
        pin = r["calibration_digest"]
        if pin not in curves:
            curves[pin] = decode(original_bytes(attachments, pin, error_code=BINDING, nonempty=True), budget.limits)
        doc = curves[pin]
        if doc["format"] != inverse.proxy_calibration.CHAIN_FORMAT:
            continue
        stem = f"terminalChain{i}"
        sensor_at = f"fun es : List {READER}.Entry => es[{i}]?.map (fun e => e.sensor.transfer)"
        lines.append(f"def terminalTransfer{i} (es : List {READER}.Entry) := ({sensor_at}) es")
        for method in inverse.emit_chain(lines, stem, pin, doc, f"terminalTransfer{i} entries", budget, transfer=True, tables=tables):
            _audit(lines, audits, method, namespace)
        claims.append((f"{stem}Claim (terminalTransfer{i} entries)", f"{stem}Original"))
    return claims


def _groups(lines, audits, finding, budget, *, epoch=False, namespace=NAMESPACE):
    groups = finding["calibration_groups"]
    require(groups.keys() == {r["calibration_digest"] for r in finding["observations"].values()}, BINDING)
    group_pins = joint._list(map(joint._string, sorted(groups)))
    lines.append(f"def calibrationPins : List String := {group_pins}")
    checks = [(f"({MODULE}.groups sensors).mergeSort (· ≤ ·) = calibrationPins", "originalGroups")]
    for i, (pin, r) in enumerate(sorted(groups.items())):
        channels = sorted(n for n, s in finding["observations"].items() if s["calibration_digest"] == pin)
        require(r["channels"] == channels, BINDING)
        p = joint._string(pin)
        ms = f"({MODULE}.members sensors {p})"
        name_list = joint._list(map(joint._string, channels))
        preimage = r["epoch_preimage" if epoch else "terminal_preimage"]
        check = (f"{ms}.map {MODULE}.Sensor.name = {name_list} ∧ {MODULE}.readingBounds {ms} = {_optional_bounds(r['reading_bounds'],budget)} ∧ "
                 f"{MODULE}.groupInverse {SCALE} sensors {p} = {_bands(preimage,budget)}")
        checks.append((check, f"groupEvidence{i}"))
    preimage = finding["joint_epoch_preimage" if epoch else "joint_terminal_preimage"]
    lines.append(f"def jointIntervals : List (ℚ × ℚ) := {_bands(preimage,budget)}")
    checks.extend([(f"{MODULE}.joint {SCALE} sensors = jointIntervals", "jointIntervalsChecked"),
                   (f"{MODULE}.aligned sensors = true ∧ sensors.isEmpty = false", "originalSharedCalibration")])
    claims = []
    for check, proof in checks:
        _checked(lines, audits, proof, check, namespace)
        claims.append((check, proof))
    individual = (f"∀ s ∈ sensors, ∀ y, {AFFINE}.covers y ({MODULE}.inverse {SCALE} s) ↔ "
                  f"{MODULE}.accepts {SCALE} s y")
    group = (f"∀ pin ∈ {MODULE}.groups sensors, ∀ y, {AFFINE}.covers y ({MODULE}.groupInverse {SCALE} sensors pin) ↔ "
             f"{MODULE}.GroupAccepts {SCALE} sensors pin y")
    for name, prop, body in (
            ("individualCalibration", individual, f"fun s _ y => {MODULE}.inverse_iff _ _ s {T}.positiveScale y"),
            ("sharedGroupValues", group, f"fun p hp y => {MODULE}.group_iff _ _ {T}.positiveScale sensors originalSharedCalibration.1 p hp y")):
        lines.append(f"theorem {name} : {prop} := {body}")
        _audit(lines, audits, name, namespace)
        claims.append((prop, name))
    lines.extend([f"theorem jointMeaning (y : ℝ) : {AFFINE}.covers y jointIntervals ↔ {MODULE}.AllReadings {SCALE} sensors y := by",
                  f"  rw [← jointIntervalsChecked]", "  have ne : sensors ≠ [] := by",
                  "    intro h; have measured := originalSharedCalibration.2; simp [h] at measured",
                  f"  exact {MODULE}.joint_iff _ _ {T}.positiveScale _ originalSharedCalibration.1 ne y"])
    _audit(lines, audits, "jointMeaning", namespace)
    claims.append((f"∀ y, {AFFINE}.covers y jointIntervals ↔ {MODULE}.AllReadings {SCALE} sensors y", "jointMeaning"))
    return claims


def _laws(lines, audits, finding, laws, budget):
    proofs = []
    for pin, j in laws.items():
        packet = finding["branches_by_law"][pin]
        before = f"{guarded.ORIGINALS}.regions [{G}.branches{j}]"
        rows = ["immediate", "delayed", "no_hit"]
        require(packet.keys() == set(rows), BINDING)
        declared = joint._list(_bands(packet[k], budget) for k in rows)
        branches = joint._list(f"{G}.branches{j}.{k}" for k in ("immediate", "delayed", "noHit"))
        lines.extend([f"def before{j} := {before}",
                      f"def sensorBranches{j} : List (List (ℚ × ℚ)) := {declared}",
                      f"def after{j} := {AFFINE}.normalize sensorBranches{j}.flatten"])
        prop = (f"{MODULE}.domainOK {SCALE} sensors before{j} = true ∧ "
                f"{MODULE}.filtered {SCALE} sensors before{j} = after{j} ∧ "
                f"{branches}.map (fun b => {MODULE}.filtered {SCALE} sensors b.toList) = sensorBranches{j}")
        _checked(lines, audits, f"calibratedBranches{j}", prop)
        proofs.append((prop, f"calibratedBranches{j}"))
    return proofs


def _publication(lines, audits, suffix, fit, regions, row, budget, namespace=NAMESPACE):
    require((row["terminal_bounds"] is None) == (row["terminal_regions"] is None) == (row["fit_status"] != "inhabited"),
            BINDING)
    typed = polygon._optional(row["terminal_regions"], lambda intervals: _bands(intervals, budget))
    hull = _optional_bounds(row["terminal_bounds"], budget)
    prop = f"{MODULE}.publishedRegions {fit} {regions} = {typed} ∧ {MODULE}.publishedHull {fit} {regions} = {hull}"
    label = f"published{suffix}"
    _checked(lines, audits, label, prop, namespace)
    return prop, label


def _worlds(lines, audits, finding, laws, dimension, budget):
    names = sorted(finding["worlds"])
    world = f"{guarded.passage.flow.ORIGINALS}.World {dimension}"
    lines.append(f"def physical (fit : Value) (docs : {CHILD}.Materials) : Nat → ℝ → Prop")
    for i, _ in enumerate(names):
        lines.append(f"  | {i}, y => ∃ w : {world}, {T}.source{i} fit docs = some w ∧ ∃ z Y, "
                     f"{guarded.HIT}.OriginalPaths w true z Y ∧ {G}.terminal w Y y")
    lines.append("  | _, _ => False")
    proofs = []
    for i, name in enumerate(names):
        row = finding["worlds"][name]
        j = laws[row["dynamics"]]
        prefit = f"{T}.report{i}.fit"
        label = joint._string(row["fit_status"])
        lines.append(f"def view{i} : {MODULE}.View := ⟨{label},after{j}⟩")
        computed = f"{MODULE}.worldFit {prefit} before{j} ({MODULE}.filtered {SCALE} sensors before{j}) = view{i}.fit"
        _checked(lines, audits, f"worldFit{i}", computed)
        proofs.extend([(computed, f"worldFit{i}"),
                       _publication(lines, audits, i, f"view{i}.fit", f"view{i}.regions", row, budget)])
        physical = f"(physical {AT} {i})"
        theorem = f"worldSound{i}"
        term = f"{MODULE}.WorldSound (physical fit docs {i}) {SCALE} sensors view{i}.fit view{i}.regions"
        lines.extend([f"theorem prefitBound{i} : ∀ v, {physical} v → {AFFINE}.covers v before{j} := by",
                      "  rintro v ⟨w,hw,z,Y,path,terminal⟩",
                      f"  exact ({G}.worldTerminal{i} w hw z Y path v terminal).1",
                      f'theorem prefitInhabited{i} : {prefit} = "inhabited" → ∃ v, {physical} v := by'])
        if row["prefit_status"] == "inhabited":
            lines.extend(["  intro _", f"  obtain ⟨w,hw,z,Y,v,path,terminal⟩ := {G}.inhabited{i}",
                          "  exact ⟨v,w,hw,z,Y,path,terminal⟩"])
        else:
            lines.extend(["  intro h", f'  exact ((by decide +kernel : {prefit} ≠ "inhabited") h).elim'])
        lines.extend([f"theorem {theorem} : {term.replace('physical fit docs', 'physical ' + AT)} := by",
                      f"  have sound := {MODULE}.world_sound {physical} {SCALE} sensors {prefit} before{j} "
                      f"{T}.positiveScale calibratedBranches{j}.1 prefitBound{i} prefitInhabited{i}",
                      f"  rw [worldFit{i},calibratedBranches{j}.2.1] at sound", "  exact sound"])
        _audit(lines, audits, theorem)
        proofs.append((term, theorem))
    items = joint._list(f"({i},view{i})" for i in range(len(names)))
    lines.extend([f"def roster : List (Nat × {MODULE}.View) := {items}",
                  f"def fitStatus := {MODULE}.rosterFit (roster.map Prod.snd)",
                  f"def terminalRegions := {MODULE}.rosterRegions (roster.map Prod.snd)"])
    classification = (f"fitStatus = {joint._string(finding['fit_status'])} ∧ "
                      f"{guarded.ORIGINALS}.kind fitStatus = {joint._string(finding['result_kind'])}")
    _checked(lines, audits, "rosterClassification", classification)
    proofs.extend([(classification, "rosterClassification"),
                   _publication(lines, audits, "All", "fitStatus", "terminalRegions", finding, budget)])
    pred = "(fun v => ∃ e ∈ roster, physical fit docs e.1 v)"
    claim = f"{MODULE}.WorldSound {pred} {SCALE} sensors fitStatus terminalRegions"
    nested = guarded.passage.flow.union._every([f"worldSound{i}" for i in range(len(names))])
    lines.extend([f"theorem originalJointTerminalFit : {claim.replace('physical fit docs','physical ' + AT)} := by",
                  f"  apply {MODULE}.roster_sound roster (physical {AT}) {SCALE} sensors",
                  f"  have allRows : {guarded.passage.ORIGINALS}.Every (fun e : Nat × {MODULE}.View =>",
                  f"    {MODULE}.WorldSound (physical {AT} e.1) {SCALE} sensors e.2.fit e.2.regions) roster := {nested}",
                  f"  exact {guarded.passage.ORIGINALS}.every_mem allRows"])
    _audit(lines, audits, "originalJointTerminalFit")
    proofs.append((claim, "originalJointTerminalFit"))
    return proofs


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_observations"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    material = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=material)
    if "diagnostic" in finding:
        e = finding["diagnostic"]
        raise VerificationError(e["code"], e["message"], e["path"])
    child = material["guarded_finding"]
    extra = _inputs(finding, child, material, selected, request, adopted_digest, budget)
    code, audits, _, lock = guarded.render_evaluated(selected, material["guarded_request"], finding["guarded_request_sha256"],
                                                     attachments, budget, child, material)
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {READER}", f"import {conflict.MODULE}", code.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    _capture(lines, audits, "request", request)
    _read_attachments(lines, audits, extra, attachments, budget)
    chains = _registration(lines, audits, finding, attachments, budget)
    proofs = _groups(lines, audits, finding, budget)
    laws = {}
    for name in sorted(finding["registered_worlds"]):
        pin = finding["registered_worlds"][name]
        if pin not in laws:
            laws[pin] = len(laws)
    proofs.extend(_laws(lines, audits, finding, laws, budget))
    proofs.extend(_worlds(lines, audits, finding, laws, len(material["child"]["nuisance_axes"]), budget))
    proofs.extend(conflict.emit(lines, audits, finding, budget))
    proofs.extend(chains)
    _finish(lines, audits, finding, child, proofs, _marker(finding, budget))
    return lines.source(), audits, finding, lock


def _finish(lines, audits, finding, child, proofs, marker, *, request_fn="guardedRequest",
            namespace=NAMESPACE, original_theorem=ORIGINAL_THEOREM, bind_request=False):
    proofs.append((f"entries.map ({READER}.view {SCALE}) = views", "publishedMeasurements"))
    statements = " ∧ ".join(f"({p})" for p, _ in proofs)
    witnesses = ",".join(theorem for _, theorem in proofs)
    arguments = "req fit" if bind_request else "fit"
    original_request = "requestValue " if bind_request else ""
    lines.extend([f"def registeredConclusions ({arguments} : Value) (docs : {CHILD}.Materials) : Prop := {statements}",
                  f"theorem documentedTerminalFit : registeredConclusions {original_request}{AT} := ⟨{witnesses}⟩",
                  "def OriginalResult : Prop := ∃ req g passage fit base extra, Grammar.ByteDocument requestBytes req ∧",
                  f"    Grammar.ByteDocument {G}.requestBytes g ∧ Grammar.ByteDocument {T}.requestBytes passage ∧ "
                  f"Grammar.ByteDocument {CHILD}.requestBytes fit ∧",
                  f"    {CHILD}.documentsMatch {CHILD}.originalBytes base ∧ {CHILD}.documentsMatch extraBytes extra ∧",
                  f"    {READER}.{request_fn} req = some g ∧ {guarded.ORIGINALS}.passageRequest g = some passage ∧",
                  f"    {guarded.passage.ORIGINALS}.setRequest? passage = some fit ∧ {T}.adopted passage = some ({finding['steps']},{T}.window) ∧",
                  f"    Grammar.ByteDocument {T}.displayUnitBytes {T}.displayUnitValue ∧ {T}.displayChart base = some {T}.chart ∧",
                  f"    0 < {T}.scale ∧ {guarded.ORIGINALS}.response g {T}.chart.1 = some {G}.responseLaw ∧",
                  f"    {guarded.passage.ORIGINALS}.readGuard passage {T}.chart = some ({T}.guardRecord,{T}.threshold) ∧",
                  f"    {CHILD}.roster base = some () ∧ {T}.registered base = some () ∧ {T}.documentedErrors fit base ∧",
                  f"    {T}.originalWorldPassages fit base ∧ {G}.originalBranches fit base ∧ recover req base extra = some entries ∧",
                  f"    registeredConclusions {'req ' if bind_request else ''}fit base",
                  f"theorem {original_theorem} : OriginalResult := by",
                  f"  refine ⟨requestValue,{G}.requestValue,{T}.requestValue,{CHILD}.requestValue,{CHILD}.originalValues,extraValues,",
                  f"    requestValid,{G}.requestValid,{T}.requestValid,{CHILD}.requestValid,?_,extraDocuments,guardedRequest,",
                  f"    {G}.passageRequest,{T}.fitRequest,{T}.adoptedWindow,{T}.displayUnitValid,{T}.originalChart,",
                  f"    {T}.positiveScale,{G}.registeredResponse,{T}.originalGuard,",
                  f"    {CHILD}.completeRoster,{T}.originalRoster,{T}.originalReadingErrors,{T}.originalPassages,",
                  f"    {G}.checkedOriginalBranches,recoveredEntries,documentedTerminalFit⟩",
                  "  " + "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(child["originals"])))
                  + "exact List.Forall₂.nil"])
    _audit(lines, audits, original_theorem, namespace)
    lines.append(f"theorem {marker} : OriginalResult := {original_theorem}")
    _audit(lines, audits, marker, namespace)
    lines.append(f"end {namespace}")


def _guarded_fields(finding):
    base = {**finding, "fit_status": finding["prefit_status"], "passage_status": finding["prefit_passage_status"],
            "worlds": {n: {**r, "fit_status": r["prefit_status"]} for n, r in finding["worlds"].items()}}
    return {**base, **_chain_finding(finding, set(finding["calibrations"].values()))}


def observation_dependencies(claims):
    modules, methods, helpers = guarded.native_dependencies(claims)
    modules.extend(["SciCert.UQ.CalibratedSensitivity", "SciCert.UQ.ProxyPrediction", MODULE, READER])
    methods.extend(MODULE + "." + t for t in ("inverse_iff", "domain_graph", "domain_sound", "reading_bounds_iff",
                                              "group_iff", "filtered_iff", "joint_iff", "world_sound", "WorldSound.published",
                                              "roster_sound"))
    if claims.get("original_calibration_chains_kernel_checked"):
        methods.extend(inverse.CHAIN_METHODS)
    helpers.extend([Path(__file__), Path(evidence.__file__), Path(evidence.closed_intervals.__file__),
                    Path(evidence.calibrated_originals.__file__), Path(evidence.proxy_calibration.__file__), Path(inverse.__file__)])
    return modules, methods, helpers


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest, BINDING)
    checked = set(audits)
    base = guarded.guarded_claims(_guarded_fields(finding), audits, finding["guarded_finding_sha256"])
    claims = {**base, **chain_claims(finding, checked), **conflict.claims(finding, checked)}
    required = [ORIGINAL_THEOREM, _marker(finding, budget), "publishedMeasurements",
                "guardedRequest", "admittedRegistration", "originalGroups", "originalSharedCalibration", "jointMeaning",
                "individualCalibration", "sharedGroupValues", "jointIntervalsChecked", "rosterClassification",
                "originalJointTerminalFit", "publishedAll"]
    for i in range(len(finding["worlds"])):
        required.extend([f"worldFit{i}", f"worldSound{i}", f"published{i}"])
    for i in range(len(finding["calibration_groups"])):
        required.append(f"groupEvidence{i}")
    for j in range(len(finding["branches_by_law"])):
        required.append(f"calibratedBranches{j}")
    require(all(f"{NAMESPACE}.{s}" in checked for s in required), BINDING)
    modules, methods, helpers = observation_dependencies(claims)
    modules.append(conflict.MODULE)
    methods.extend(conflict.METHODS)
    helpers.append(Path(conflict.__file__))
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            **{k: finding[k] for k in ("fit_request_sha256", "fit_finding_sha256", "passage_request_sha256",
                                       "passage_finding_sha256", "guarded_request_sha256", "guarded_finding_sha256")},
            **claims, "original_terminal_observations_kernel_checked": True, "original_joint_terminal_fit_kernel_checked": True,
            "original_conditioned_terminal_regions_kernel_checked": True, "source_binding": "host scientific language admission",
            "digest_computation": "host SHA-256", "empirical_qualification_established": False}
