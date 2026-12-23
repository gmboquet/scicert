"""Certify adopted accuracy limits on a fitted physical window observable."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import dissipative_mean_criterion as evidence
from . import calibrated_posterior_native as polygon, dissipative_window_native as mean
from . import joint_identification_native as joint


FORMAT = "scicert-native-dissipative-window-mean/2"
NAMESPACE = "SciCertDissipativeMeanCriterion"
ORIGINAL_THEOREM = "originalMeanCriterion"
MODULE = "SciCert.UQ.DissipativeMeanCriterion"
BINDING = "DISSIPATIVE_MEAN_CRITERION_NATIVE_BINDING"
BASE, CHILD = mean.NAMESPACE, mean.CHILD
UNION = "SciCert.UQ.CalibratedWorldUnion"
AFFINE = "SciCert.Statistics.AffineProjection"
AT_INPUT = f"{CHILD}.requestValue {CHILD}.originalValues {BASE}.window"
PARAMS = f"(fit : Value) (docs : {CHILD}.Materials) (win : {mean.cases.MODULE}.Window)"
VERDICTS = ("established", "witnessed-violation", "excluded", "unresolved")


def fit_tag(finding):
    return {evidence.RESULT: "", evidence.RATE_RESULT: "Rate", evidence.INTERVENTION_RESULT: "Effect"}[finding["format"]]


def original_theorem(finding):
    return {evidence.RESULT: ORIGINAL_THEOREM, evidence.RATE_RESULT: "originalNetRateCriterion",
            evidence.INTERVENTION_RESULT: "originalInterventionCriterion"}[finding["format"]]


def all_fitted_theorem(finding):
    return {evidence.RESULT: "everyFittedMean", evidence.RATE_RESULT: "everyFittedNetRate",
            evidence.INTERVENTION_RESULT: "everyFittedInterventionEffect"}[finding["format"]]


def claim_prefix(finding):
    return {evidence.RESULT: "original_mean_criterion", evidence.RATE_RESULT: "original_net_rate_criterion",
            evidence.INTERVENTION_RESULT: "original_forcing_intervention_criterion"}[finding["format"]]


def criterion_claims(finding):
    prefix = claim_prefix(finding)
    status = finding["criterion_status"]
    return {f"{prefix}_kernel_checked": True, f"{prefix}_established_kernel_checked": status == "established",
            f"{prefix}_violation_kernel_checked": status == "witnessed-violation"}


def native_dependencies(finding):
    modules, methods, helpers = mean.native_dependencies(
        include_rate=finding["format"] == evidence.RATE_RESULT,
        include_intervention=finding["format"] == evidence.INTERVENTION_RESULT)
    return ([*modules, MODULE], [*methods, MODULE + ".fits_sound", MODULE + ".separated_sound"],
            [*helpers, Path(__file__), Path(evidence.__file__)])


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, claim):
    lines.append(f"theorem {name} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, name)


def _classify(lines, audits, finding, budget):
    c, status, name = (finding[k] for k in ("criterion", "criterion_status", "criterion_witness_world"))
    profile = evidence.BY_RESULT[finding["format"]]
    tag = fit_tag(finding)
    require(status in VERDICTS and c["unit"] == finding[profile.unit_field] and
            ((type(name) is str and name in finding["worlds"]) if status == "witnessed-violation" else name is None), BINDING)
    witness = "none" if name is None else "some " + joint._string(name)
    roster = f"{tag.lower()}Worlds" if tag else "worlds"
    unit = "netRateUnit" if profile == evidence.RATE else "chart.1"
    selected_offset = "0" if tag else f"{BASE}.offset"
    hull = f"fit{tag}DisplayHull"
    credited = f"assessableFit{tag}Hull"
    lines.extend([
        f"def selectedUnit : String := {BASE}.{unit}",
        f"def selectedOffset : ℚ := {selected_offset}",
        f"def selectedHull : Option (ℚ × ℚ) := {BASE}.{hull}",
        f"def selectedAssessableHull : Option (ℚ × ℚ) := {BASE}.{credited}",
        f"def criterion : {MODULE}.Criterion := ⟨{joint._string(c['unit'])},"
        f"{polygon._band(c['acceptable'], budget)},{polygon._q(c['maximum_width'], budget)}⟩",
        f"def reportedStatus : String := {joint._string(status)}",
        f"def reportedWitness : Option String := {witness}",
        f"noncomputable def displayValue (v : ℝ) : ℝ := (v-(selectedOffset : ℝ))/({BASE}.scale : ℝ)",
        f"def fitted {PARAMS} := {BASE}.{roster} fit docs win true",
        f"def firstWitness {PARAMS} (c : {MODULE}.Criterion) : Option String :=",
        f"  (({BASE}.reportedWorldStatus.zip (fitted fit docs win)).find? (fun row =>",
        '    row.1.1 == row.2.name && row.1.2 == "attained" && !row.2.bands.isEmpty &&',
        f"    {MODULE}.separated c {BASE}.scale selectedOffset row.2.bands)).map (fun row => row.2.name)",
        f"def hullFits (c : {MODULE}.Criterion) : Bool := match selectedAssessableHull with",
        f"  | some b => {MODULE}.fits c b",
        "  | none => false",
        f"def assess {PARAMS} (c : {MODULE}.Criterion) : String × Option String :=",
        f'  if {BASE}.reportedFitStatus = "excluded" then ("excluded",none)',
        f'  else if {BASE}.reportedFitStatus ≠ "inhabited" then ("unresolved",none)',
        '  else if hullFits c then ("established",none)',
        "  else match firstWitness fit docs win c with",
        '    | some name => ("witnessed-violation",some name)',
        '    | none => ("unresolved",none)',
    ])
    _checked(lines, audits, "decodedCriterion", f"{MODULE}.readCriterion requestValue selectedUnit = some criterion")
    lines.append(f"theorem derivedMean : {MODULE}.baseRequest requestValue = some {BASE}.requestValue := by rfl")
    _audit(lines, audits, "derivedMean")
    _checked(lines, audits, "orderedRoster",
             f"{BASE}.worldNames.Pairwise (· < ·) ∧ {BASE}.reportedWorldStatus.map Prod.fst = {BASE}.worldNames")
    _checked(lines, audits, "classified", f"assess {AT_INPUT} criterion = (reportedStatus,reportedWitness)")


def _established(lines, audits, finding, budget):
    tag = fit_tag(finding)
    all_fitted = all_fitted_theorem(finding)
    field = evidence.BY_RESULT[finding["format"]].quantity
    band = polygon._band(finding[f"assessable_conditioned_{field}_hull"], budget)
    fitted_range, inhabited = f"fit{tag}Range", f"fit{tag}Inhabited"
    lines.append(f"def displayBand : ℚ × ℚ := {band}")
    _checked(lines, audits, "registeredHullFits",
             f"selectedHull = some displayBand ∧ selectedAssessableHull = some displayBand ∧ "
             f"{MODULE}.fits criterion displayBand = true")
    lines.extend([
        f"theorem {all_fitted} (v : ℝ) (hv : {UNION}.possible (fitted {AT_INPUT}) v) :",
        f"    {AFFINE}.inside (displayValue v) criterion.acceptable ∧ displayBand.2-displayBand.1 ≤ criterion.maximumWidth := by",
        f"  obtain ⟨b,hb,contains⟩ := ({BASE}.{fitted_range} v hv).2",
        "  have eq : displayBand = b := Option.some.inj (registeredHullFits.1.symm.trans hb)",
        "  have selected : SciCert.Statistics.AffineProjection.inside (displayValue v) displayBand := by",
        "    simpa only [displayValue,selectedOffset,Rat.cast_zero] using (eq.symm ▸ contains)",
        f"  exact {MODULE}.fits_sound criterion displayBand registeredHullFits.2.2 _ selected",
        f"theorem established : (∃ v, {UNION}.possible (fitted {AT_INPUT}) v) ∧",
        "    ∃ b, selectedHull = some b ∧ selectedAssessableHull = some b ∧",
        "      b.2-b.1 ≤ criterion.maximumWidth ∧",
        f"      ∀ v, {UNION}.possible (fitted {AT_INPUT}) v → {AFFINE}.inside (displayValue v) criterion.acceptable := by",
        f"  obtain ⟨v,hv⟩ := {BASE}.{inhabited}",
        f"  exact ⟨⟨v,hv⟩,displayBand,registeredHullFits.1,registeredHullFits.2.1,({all_fitted} v hv).2,",
        f"    fun u hu => ({all_fitted} u hu).1⟩",
    ])
    _audit(lines, audits, all_fitted)
    _audit(lines, audits, "established")
    return (f"(∃ v, {UNION}.possible (fitted fit docs win) v) ∧ ∃ b, selectedHull = some b ∧ "
            "selectedAssessableHull = some b ∧ b.2-b.1 ≤ criterion.maximumWidth ∧ "
            f"∀ v, {UNION}.possible (fitted fit docs win) v → {AFFINE}.inside (displayValue v) criterion.acceptable",
            "established")


def _violation(lines, audits, finding):
    name = finding["criterion_witness_world"]
    index = sorted(finding["worlds"]).index(name)
    literal = joint._string(name)
    tag = fit_tag(finding) or "Mean"
    bands = f"{BASE}.fit{tag}Bands{index}"
    query = f"{BASE}.window"
    if tag == "Effect":
        effect = mean.intervention.MODULE
        indices = f"{BASE}.sourceState{index} {BASE}.effectState{index}"
        observable = f"{effect}.actualEffect w {BASE}.intervention {BASE}.window {indices} z"
        possible = f"{effect}.possible"
        query += f" {BASE}.intervention {indices}"
    elif tag == "Rate":
        observable = f"{mean.cases.RATE}.actualRate w {BASE}.window Y"
        possible = f"{mean.cases.RATE}.possible"
    else:
        observable = f"{mean.cases.MODULE}.actualMean w {BASE}.window Y"
        possible = f"{mean.MODULE}.possible"
    _checked(lines, audits, "selectedWitness", f"firstWitness {AT_INPUT} criterion = some {literal} ∧ "
             f"{MODULE}.separated criterion {BASE}.scale selectedOffset {bands} = true")
    member = "List.Mem.head _"
    for _ in range(index):
        member = f"List.mem_cons_of_mem _ ({member})"
    lines.extend([
        f"def namedViolation {PARAMS} (name : String) : Prop :=",
        f"  ∃ v, ∃ w ∈ fitted fit docs win, w.name = name ∧ w.possible v ∧ ¬ {AFFINE}.inside (displayValue v) criterion.acceptable",
        f"theorem violation : namedViolation {AT_INPUT} {literal} := by",
        f"  obtain ⟨w,hw,claim⟩ := {CHILD}.attainedOriginal{index}",
        "  obtain ⟨y,z,Y,real⟩ := SciCert.UQ.CoupledHistoryAttainedRange.inhabited",
        f"    w {CHILD}.attainedBranches{index} claim.1 (by decide +kernel)",
        f"  let v := {observable}",
        f"  have realized : {possible} ({BASE}.source{index} {CHILD}.requestValue {CHILD}.originalValues)",
        f"      {query} true v := ⟨w,hw,z,Y,y,real,rfl⟩",
        f"  exact ⟨v,_,{member},rfl,realized,{MODULE}.separated_sound criterion {BASE}.scale selectedOffset",
        f"    {bands} {BASE}.positiveScale selectedWitness.2 v ({BASE}.fit{tag}Sound{index} v realized)⟩",
    ])
    _audit(lines, audits, "violation")
    return (f"firstWitness fit docs win criterion = some {literal} ∧ namedViolation fit docs win {literal}",
            "⟨selectedWitness.1,violation⟩")


def _outcome(lines, audits, finding, budget):
    status = finding["criterion_status"]
    if status == "established":
        return _established(lines, audits, finding, budget)
    if status == "witnessed-violation":
        return _violation(lines, audits, finding)
    if status == "excluded":
        tag = fit_tag(finding)
        fitted = f"fit{tag}Excluded"
        empty = f"excluded{tag}Data.2" if tag else "conditionedHullAvailability.2.2"
        return (f"(¬ ∃ v, {UNION}.possible (fitted fit docs win) v) ∧ selectedAssessableHull = none",
                f"⟨{BASE}.{fitted},{BASE}.{empty}⟩")
    missed = f'{BASE}.reportedFitStatus ≠ "excluded" ∧ hullFits criterion = false'
    _checked(lines, audits, "unresolvedReasons", f"{missed} ∧ firstWitness {AT_INPUT} criterion = none")
    return (f"{missed} ∧ firstWitness fit docs win criterion = none", "unresolvedReasons")


def _original(lines, audits, finding, outcome, proof):
    docs = "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    lines.extend([
        f"def criterionConclusion {PARAMS} : Prop :=",
        f"  {BASE}.conclusion fit docs win ∧ {BASE}.worldNames.Pairwise (· < ·) ∧",
        f"  {BASE}.reportedWorldStatus.map Prod.fst = {BASE}.worldNames ∧",
        "  assess fit docs win criterion = (reportedStatus,reportedWitness) ∧",
        f"  ({outcome})",
        f"theorem {original_theorem(finding)} : ∃ req base fit docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {BASE}.requestBytes base ∧ Grammar.ByteDocument {CHILD}.requestBytes fit ∧",
        f"    {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧ {MODULE}.baseRequest req = some base ∧",
        f"    {MODULE}.readCriterion req selectedUnit = some criterion ∧",
        f"    {BASE}.adopted base = some ({finding['steps']},{BASE}.window) ∧ {BASE}.derivedFit base = some fit ∧",
        f"    {CHILD}.roster docs = some () ∧ {BASE}.display docs = some {BASE}.chart ∧",
        f"    {BASE}.documentedErrors fit docs ∧ criterionConclusion fit docs {BASE}.window := by",
        f"  refine ⟨requestValue,{BASE}.requestValue,{CHILD}.requestValue,{CHILD}.originalValues,",
        f"    requestValid,{BASE}.requestValid,{CHILD}.requestValid,?_,derivedMean,decodedCriterion,",
        f"    {BASE}.adoptedWindow,{BASE}.adoptedFit,{CHILD}.completeRoster,{BASE}.originalDisplay,",
        f"    {BASE}.originalReadingErrors,{BASE}.originalConclusion,orderedRoster.1,orderedRoster.2,classified,{proof}⟩",
        "  " + docs + "exact List.Forall₂.nil",
    ])
    _audit(lines, audits, original_theorem(finding))


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.dissipative_window_mean"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    materials = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    base = materials["mean_finding"]
    base_request = materials["mean_request"]
    base_pin = raw_digest(base_request)
    require(finding["format"] in evidence.RESULTS and finding["request_sha256"] == adopted_digest and
            finding["mean_request_sha256"] == base_pin and
            finding["mean_finding_sha256"] == raw_digest(canonical(base, budget.limits)) and
            all(finding[k] == v for k, v in base.items() if k not in ("format", "request_sha256")), BINDING)
    source, audits, _, lock = mean.render_study(selected, base_request, base_pin, attachments, budget,
                                               evaluated=(base, materials))
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {MODULE}", source.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    syntax, checked_docs = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(syntax)
    audits.extend(f"{NAMESPACE}.{claim}" for claim in checked_docs)
    _classify(lines, audits, finding, budget)
    outcome, proof = _outcome(lines, audits, finding, budget)
    _original(lines, audits, finding, outcome, proof)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, lock


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    status = finding["criterion_status"]
    require(finding["format"] in evidence.RESULTS and finding["request_sha256"] == adopted_digest and status in VERDICTS
            and f"{NAMESPACE}.{original_theorem(finding)}" in audits and
            (f"{NAMESPACE}.established" in audits) == (status == "established") and
            (f"{NAMESPACE}.violation" in audits) == (status == "witnessed-violation"), BINDING)
    claims = {**mean.mean_claims(finding, audits), **criterion_claims(finding)}
    modules, methods, helpers = native_dependencies(finding)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "stationary_sampling_law_established": False}
