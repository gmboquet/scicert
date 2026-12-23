"""Bind first-passage statements to the original finite-window guard and joint physical fit."""
from pathlib import Path

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_history, coupled_threshold_passage as evidence
from scicert.numerics import threshold_time
from . import coupled_horizon_mean_native as mean, coupled_threshold_worlds as worlds
from . import joint_identification_native as joint

NAMESPACE, ORIGINALS, ROSTER = worlds.NAMESPACE, worlds.ORIGINALS, worlds.ROSTER
FORMAT = "scicert-native-coupled-threshold-passage/1"
ORIGINAL_THEOREM = "originalThresholdPassage"
CHILD, BINDING = worlds.CHILD, worlds.BINDING
flow, polygon = worlds.flow, worlds.polygon
dynamics_receipt = mean.dynamics_receipt


def _adopt(lines, audits, finding, request, budget):
    local = []
    mean._request(lines, local, finding, request, budget, ORIGINALS)
    audits.extend(name.replace(mean.NAMESPACE + ".", NAMESPACE + ".", 1) for name in local)
    guard = finding["guard"]
    require(guard["unit"] == finding["unit"] and guard["direction"] in ("at-or-above", "at-or-below")
            and finding["time_unit"] == "s" and finding["time_datum"] == finding["window"]["time_datum"], BINDING)
    level = polygon._q(guard["threshold"], budget)
    lines.extend([f"def above : Bool := {str(guard['direction'] == 'at-or-above').lower()}",
                  f"def threshold : ℚ := {polygon._q(finding['canonical_threshold'],budget)}",
                  f"def guardRecord : {ORIGINALS}.Guard := ⟨above,{level},{joint._string(guard['unit'])}⟩",
                  f"def aggregateReport : {ROSTER}.Report := {worlds.report(finding,budget)}"])
    worlds.checked(lines, audits, "originalGuard",
                   f"{ORIGINALS}.readGuard requestValue chart = some (guardRecord,threshold)")
    worlds.checked(lines, audits, "guardScale", "threshold = scale * guardRecord.threshold + offset")
    lines.extend(["def displayGuard (v : ℝ) : Prop := if above then",
                  "  (guardRecord.threshold:ℝ) ≤ (v-(offset:ℝ))/(scale:ℝ) else (v-(offset:ℝ))/(scale:ℝ) ≤ (guardRecord.threshold:ℝ)",
                  f"theorem guardMeaning (v : ℝ) : 0 ≤ {worlds.MATH}.margin above threshold v ↔ displayGuard v := by",
                  f"  rw [guardScale]; exact {worlds.MATH}.margin_in_display above scale offset guardRecord.threshold positiveScale v"])
    worlds.audit(lines, audits, "guardMeaning")


def _collection(lines, audits, finding, proofs, dimension):
    names = sorted(finding["worlds"])
    entries = joint._list(f"entry{i}" for i in range(len(names)))
    lines.append(f"def entries : List {ROSTER}.Entry := {entries}")
    claim = f"{ROSTER}.summarize entries = aggregateReport ∧ {ROSTER}.kind aggregateReport = {joint._string(finding['result_kind'])}"
    worlds.checked(lines, audits, "passageClassification", claim)
    world = f"{flow.ORIGINALS}.World {dimension}"
    lines.extend([f"def sources {mean.worlds.PARAMS} : List (Option ({world})) :=",
                  f"  registeredWorlds.map fun p => {CHILD}.recoverWorld req docs p.1 p.2"])
    def world_law(p):
        return f"(∀ w : {world}, some w ∈ sources req docs → {p})"
    def universal(label, pred, methods):
        prop = world_law(pred)
        each = flow.union._every(methods)
        lines.extend([f"theorem {label} : {prop.replace('sources req docs','sources ' + worlds.AT)} := by",
                      f"  have allSources : {ORIGINALS}.Every (fun src => ∀ w : {world}, src = some w → {pred})",
                      f"      (sources {worlds.AT}) := {each}",
                      f"  intro w member; exact {ORIGINALS}.every_mem allSources (some w) member w rfl"])
        worlds.audit(lines, audits, label)
        return prop, label
    path = f"{worlds.MATH}.Paths w true z Y"
    original = f"{worlds.MATH}.OriginalPaths w true z Y"
    indices = range(len(names))
    terms = [*proofs, (claim, "passageClassification"),
             (f"∀ v, 0 ≤ {worlds.MATH}.margin above threshold v ↔ displayGuard v", "guardMeaning"),
             universal("everyOriginalFit", f"∀ z Y, {path} ↔ {original}", [f"originalPaths{i}" for i in indices]),
             universal("everyFirstHit", f"{ROSTER}.Scoped w window above threshold aggregateReport",
                       [f"wholeScope{i}" for i in indices])]
    def example(label, i, outcome=None):
        pred = f"∃ w : {world}, some w ∈ sources req docs ∧ ∃ z Y, {original}"
        if outcome == "hit":
            pred += f" ∧ ∃ t, {worlds.MATH}.FirstHit w window above threshold Y t"
        elif outcome == "miss":
            pred += f" ∧ ∀ t, ¬ {worlds.MATH}.Hit w window above threshold Y t"
        lines.extend([f"theorem {label} : {pred.replace('sources req docs','sources ' + worlds.AT)} := by",
                      f"  obtain ⟨w,hw,_⟩ := originalWorld{i}",
                      f"  refine ⟨w,?_,?_⟩",
                      f"  · change some w ∈ " + joint._list(f"{CHILD}.checkedWorld{j}" for j in indices),
                      f"    rw [← hw]; exact {mean.worlds.brackets._member(i)}"])
        if outcome == "hit":
            lines.extend([f"  · obtain ⟨z,Y,t,fit,hit⟩ := actualExample{i} w hw",
                          f"    exact ⟨z,Y,(originalPaths{i} w hw z Y).mp fit,t,hit⟩"])
        elif outcome == "miss":
            lines.extend([f"  · obtain ⟨z,Y,fit,miss⟩ := actualExample{i} w hw",
                          f"    exact ⟨z,Y,(originalPaths{i} w hw z Y).mp fit,miss⟩"])
        else:
            lines.extend([f"  · obtain ⟨z,Y,fit⟩ := occupied{i} w hw",
                          f"    exact ⟨z,Y,(originalPaths{i} w hw z Y).mp fit⟩"])
        worlds.audit(lines, audits, label)
        return pred, label
    def selected(status):
        match = next((i for i, name in enumerate(names) if finding["worlds"][name]["fit_status"] == "inhabited"
                      and (status is None or finding["worlds"][name]["passage_status"] == status)), None)
        require(match is not None, BINDING)
        return match
    if finding["fit_status"] == "inhabited":
        terms.append(example("originalInhabited", selected(None)))
    elif finding["fit_status"] == "excluded":
        terms.append(universal("originalEmpty", f"¬ ∃ z Y, {original}", [
            f"fun w hw ⟨z,Y,h⟩ => emptyFit{i} w hw ⟨z,Y,(originalPaths{i} w hw z Y).mpr h⟩" for i in indices]))
    if finding["passage_status"] in ("mixed-attainment", "attainment-enclosed"):
        terms.append(example("witnessedFirstHit", selected("attainment-enclosed"), "hit"))
    if finding["passage_status"] in ("mixed-attainment", "no-attainment"):
        terms.append(example("witnessedAbsence", selected("no-attainment"), "miss"))
    prop = " ∧ ".join(f"({p})" for p, _ in terms)
    witness = ",".join(p for _, p in terms)
    lines.extend([f"def originalWorldPassages {mean.worlds.PARAMS} : Prop := {prop}",
                  f"theorem originalPassages : originalWorldPassages {worlds.AT} := ⟨{witness}⟩"])
    worlds.audit(lines, audits, "originalPassages")


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_threshold_passage"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    material = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=material)
    return render_evaluated(selected, request, adopted_digest, attachments, budget, finding, material, decision=decision)


def render_evaluated(selected, request, adopted_digest, attachments, budget, finding, material, *, decision=None):
    """Render the one retained fit and its endpoint witnesses, including inside a guarded response."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    if "diagnostic" in finding:
        d = finding["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    fit = evidence.fit_request(selected.value, finding["steps"], budget)
    child, raw, projections = (material[k] for k in ("child", "raw", "projections"))
    pin = raw_digest(fit)
    roster = {n: r["dynamics"] for n, r in finding["worlds"].items()}
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest and
            child["format"] == coupled_history.SET_BOUNDS_RESULT and "reading_conflict" not in child and
            pin == child["request_sha256"] == finding["fit_request_sha256"] and
            raw_digest(canonical(child, budget.limits)) == finding["fit_finding_sha256"] and
            roster == finding["registered_worlds"] == {n: r["dynamics"] for n, r in child["worlds"].items()} and
            raw.keys() == projections.keys() == finding["segments_by_law"].keys() == set(roster.values()) and
            all(finding[k] == child[k] for k in ("model_digest","target_id","steps","physical_model",
                                                  "target_coordinate","calibrations","originals")), BINDING)
    source, audits, _ = flow.render_value(selected.value, fit, pin, attachments, budget, evaluated=(child, raw))
    lines = SourceLines(budget.limits.bytes)
    if decision is not None:
        from . import coupled_threshold_decision_native as grading
        lines.append(f"import {grading.MODULE}")
    lines.extend([f"import {ROSTER}", source.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    _adopt(lines, audits, finding, request, budget)
    laws, terms = {}, []
    for i, (name, row) in enumerate(sorted(finding["worlds"].items())):
        law = roster[name]
        if law not in laws:
            j = laws[law] = len(laws)
            segments = finding["segments_by_law"][law]
            require(bool(segments) == (row["fit_status"] != "excluded") and
                    child["ode_traces"][law]["target"]["state"] == finding["target_state"], BINDING)
            worlds.mesh(lines, j, segments, projections[law], tuple(raw[law][0]), budget)
        terms.extend(worlds.world(lines, audits, i, laws[law], name, law, row, child, child["nuisance_axes"], budget))
    _collection(lines, audits, finding, terms, len(child["nuisance_axes"]))
    local = []
    mean.display._reading_errors(lines, local, finding, budget)
    audits.extend(name.replace(mean.display.NAMESPACE + ".", NAMESPACE + ".", 1) for name in local)
    docs = "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    lines.extend([
        f"theorem {ORIGINAL_THEOREM} : ∃ req fit docs, Grammar.ByteDocument requestBytes req ∧",
        "    Grammar.ByteDocument displayUnitBytes displayUnitValue ∧",
        f"    Grammar.ByteDocument {CHILD}.requestBytes fit ∧ {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧",
        f"    adopted req = some ({finding['steps']},window) ∧ {ORIGINALS}.setRequest? req = some fit ∧",
        f"    {CHILD}.roster docs = some () ∧ registered docs = some () ∧ displayChart docs = some chart ∧",
        f"    {ORIGINALS}.readGuard req chart = some (guardRecord,threshold) ∧ 0 < scale ∧",
        "    documentedErrors fit docs ∧ originalWorldPassages fit docs := by",
        f"  refine ⟨requestValue,{CHILD}.requestValue,{CHILD}.originalValues,requestValid,displayUnitValid,{CHILD}.requestValid,",
        f"    ?_,adoptedWindow,fitRequest,{CHILD}.completeRoster,originalRoster,originalChart,originalGuard,positiveScale,",
        "    originalReadingErrors,originalPassages⟩", "  " + docs + "exact List.Forall₂.nil",
    ])
    worlds.audit(lines, audits, ORIGINAL_THEOREM)
    if decision is not None:
        grading.render(lines, audits, decision, finding, budget)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def passage_claims(finding, audits):
    checked = set(audits)
    require(f"{CHILD}.originalCoupledHistory" in checked and all(f"{NAMESPACE}.{s}" in checked for s in
            (ORIGINAL_THEOREM, "originalGuard","guardMeaning","fitRequest","originalRoster","originalChart","originalReadingErrors",
             "passageClassification","everyFirstHit","everyOriginalFit","originalPassages")), BINDING)
    for label, applies in (("originalInhabited", finding["fit_status"] == "inhabited"),
                           ("originalEmpty", finding["fit_status"] == "excluded"),
                           ("witnessedFirstHit", finding["passage_status"] in ("mixed-attainment","attainment-enclosed")),
                           ("witnessedAbsence", finding["passage_status"] in ("mixed-attainment","no-attainment"))):
        require((f"{NAMESPACE}.{label}" in checked) == applies, BINDING)
    for i in range(len(finding["worlds"])):
        require(all(f"{NAMESPACE}.{s}" in checked for s in
                    (f"classified{i}",f"meshChecked{i}",f"worldClaim{i}Checked",f"originalWorld{i}")), BINDING)
    dynamics = dynamics_receipt(finding, checked)
    chains = flow.physical.inverse.chain_receipt(finding, checked, namespace=CHILD)
    return {**dynamics, **chains, "original_threshold_guard_kernel_checked": True,
            "original_fitted_threshold_envelopes_kernel_checked": True, "original_first_attainment_kernel_checked": True,
            "original_passage_classification_kernel_checked": True, "original_dated_reading_error_bounds_kernel_checked": True}


def native_dependencies(claims):
    modules, methods, helpers = mean.display.native_dependencies()
    envelope = "SciCert.UQ.FirstHitEnvelope"
    modules.extend([mean.MODULE, mean.SUBWINDOW_READER, "SciCert.UQ.CoupledHistoryWindowAverage", worlds.WINDOW,
                    envelope, worlds.MATH, ORIGINALS, ROSTER])
    methods.extend([envelope + ".root_spec",envelope + ".root_none",
                    *(worlds.MATH + "." + s for s in ("source_target","paths_iff_original","inhabited_iff","least_of_hit",
                                                    "margin_in_display","world_sound")),
                    *(ORIGINALS + "." + s for s in ("projected","nominal_bounds","endpoints_sound")),ROSTER + ".scope_sound"])
    modules, methods = flow.with_product_proofs(modules, methods, claims)
    helpers.extend([Path(__file__), Path(worlds.__file__), Path(mean.__file__), Path(mean.worlds.__file__),
                    Path(mean.worlds.brackets.__file__), Path(evidence.__file__),
                    Path(evidence.coupled_horizon_mean.__file__), Path(threshold_time.__file__)])
    return modules, methods, helpers


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest, BINDING)
    claims = passage_claims(finding, audits)
    modules, methods, helpers = native_dependencies(claims)
    decision_claims = {}
    if decision is not None:
        from scicert.policy import threshold_passage_decisions as policy
        from . import coupled_threshold_decision_native as grading
        decision_claims = grading.receipt(decision, finding, audits, budget)
        modules.extend(["SciCert.UQ.CoupledReadingSubset", "SciCert.UQ.CoupledReadingDecision", grading.MODULE])
        methods.extend(grading.METHODS)
        helpers.extend([Path(grading.__file__), Path(policy.__file__)])
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)),
                                audits, code, proof_path, budget, helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native, **claims, **decision_claims,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False}
