"""Replay both original meshes and certify their joint posterior intersection."""
from pathlib import Path

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_chronology_refinement as evidence, calibration_mixture_posterior as mixture
from scicert.packages.evidence import original_bytes

from . import calibration_chronology_native as study, joint_identification_native as joint


FORMAT = "scicert-native-coupled-calibration-mixture-posterior/5"
NAMESPACE = "SciCertRefinedCalibrationChronology"
MODULE = "SciCert.UQ.CalibrationChronologyRefinement"
ORIGINAL_THEOREM = "originalRefinedJointChronologyPosterior"
BINDING = "JOINT_CHRONOLOGY_REFINEMENT_NATIVE_BINDING"
CLAIMS = ("original_joint_chronology_mesh_pair_kernel_checked", "original_joint_chronology_refined_masses_kernel_checked",
          "same_joint_chronology_physical_measure_kernel_checked", *study.CLAIMS)
AUDITS = ("meshPair", "parentRegistration", "coarseSteps", "fineSteps", "matchedRegistrations", "originalCellRoster",
          "sharedMeasure", "validPriorTables", "publishedScenarios", "publishedHulls", "publishedKind", ORIGINAL_THEOREM)


def _scope(phase):
    return f"{phase.title()}.{study.NAMESPACE}"


def _checked(lines, audits, name, statement):
    lines.extend([f"theorem {name} : {statement} := " + kernel_decision(statement, BINDING), f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")


def _registration(lines, audits, finding):
    coarse, fine = map(_scope, evidence.PHASES)
    protocol, target = (joint._string(finding[k]) for k in ("protocol_digest", "target_id"))
    lines.extend([
        f"abbrev Materials := {study.CONTEXT}.Materials",
        f"def requested (r : Value) := {MODULE}.requests r {protocol} {target}",
        f"def publishedRoster := {coarse}.publishedRoster",
        f"def publishedPriors := {coarse}.publishedPriors",
        "def registered (r : Value) (docs : Materials) := do",
        "  let (base,_) ← requested r",
        f"  {study.ORIGINALS}.registration base docs {protocol} {target}",
        "def declared (r : Value) (docs : Materials) := (registered r docs).map (fun q => (q.roster,q.priors))",
        f"def coarseInput (r : Value) (docs : Materials) (row : {study.MIXTURE}.Row) := do",
        "  let (base,_) ← requested r",
        f"  {coarse}.recoveredCell base docs row",
        f"def fineInput (r : Value) (docs : Materials) (row : {study.MIXTURE}.Row) := do",
        "  let (_,base) ← requested r",
        f"  {fine}.recoveredCell base docs row",
    ])
    _checked(lines, audits, "meshPair", f"requested requestValue = some ({coarse}.requestValue,{fine}.requestValue)")
    _checked(lines, audits, "parentRegistration", "declared requestValue originalValues = some (publishedRoster,publishedPriors)")
    _checked(lines, audits, "matchedRegistrations", f"{fine}.publishedRoster = publishedRoster ∧ {fine}.publishedPriors = publishedPriors")
    for phase in evidence.PHASES:
        scope = _scope(phase)
        count = finding["mesh_inputs"][phase]["steps"]
        _checked(lines, audits, phase + "Steps", f"({scope}.registered {scope}.requestValue originalValues).map (·.steps) = some {count}")


def _original(lines, audits, original_docs):
    coarse, fine = map(_scope, evidence.PHASES)
    rows = f"{coarse}.publishedRows {fine}.publishedRows publishedRows"
    lookup = "(coarseInput r docs) (fineInput r docs)"
    lines.extend([
        "def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
        "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
        "theorem originalsMatch : documentsMatch originalBytes originalValues := by",
        "  " + original_docs.removeprefix("  · "),
        "def originalRows (r : Value) (docs : Materials) : Prop := ∀ row ∈ publishedRows,",
        f"  {MODULE}.checked {lookup} {coarse}.publishedRows {fine}.publishedRows row = true",
        f"def represents (r : Value) (docs : Materials) (m : {study.MIXTURE}.Masses) : Prop :=",
        f"  {MODULE}.Paired {lookup} {rows} m ∧ {study.MIXTURE}.RowBounds publishedRoster publishedRows m",
    ])
    _checked(lines, audits, "originalCellRoster", "originalRows requestValue originalValues")
    lines.extend([
        "theorem sharedMeasure : ∃ measure, represents requestValue originalValues measure := by",
        f"  apply {MODULE}.joined (by decide) _ _ publishedRoster {rows}",
        f"  · simpa [coarseInput,meshPair,publishedRoster] using {coarse}.originalCellRoster",
        f"  · simpa [fineInput,meshPair,matchedRegistrations.1] using {fine}.originalCellRoster",
        "  · exact originalCellRoster",
        "#print axioms sharedMeasure",
        f"theorem {ORIGINAL_THEOREM} : ∃ req a b docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {coarse}.requestBytes a ∧ Grammar.ByteDocument {fine}.requestBytes b ∧",
        f"    documentsMatch originalBytes docs ∧ {coarse}.originalBytes = originalBytes ∧ {fine}.originalBytes = originalBytes ∧",
        "    requested req = some (a,b) ∧ declared req docs = some (publishedRoster,publishedPriors) ∧",
        f"    {fine}.declared b docs = some (publishedRoster,publishedPriors) ∧ originalRows req docs ∧",
        "    recomputed = expectedScenarios ∧",
        f"    {study.MIXTURE}.hulls publishedRoster recomputed = expectedHulls ∧ {study.MIXTURE}.kind recomputed = expectedKind ∧",
        "    (∃ measure, represents req docs measure) ∧",
        "    (∀ measure, represents req docs measure → ∀ name p, (name,p) ∈ publishedPriors →",
        f"      {study.MIXTURE}.ViewSound publishedRoster publishedRows p measure ({study.MIXTURE}.scenario publishedRoster publishedRows p) ∧",
        f"      ∀ q ∈ publishedRoster.queries, {study.MIXTURE}.RatioSound ({study.MIXTURE}.hull recomputed q)",
        f"        ({study.MIXTURE}.numerator publishedRows p measure q) ({study.MIXTURE}.trueMass publishedRows p measure .evidence)) := by",
        f"  refine ⟨requestValue,{coarse}.requestValue,{fine}.requestValue,originalValues,requestValid,",
        f"    {coarse}.requestValid,{fine}.requestValid,originalsMatch,rfl,rfl,meshPair,parentRegistration,",
        "    ?_,originalCellRoster,publishedScenarios,publishedHulls,publishedKind,sharedMeasure,?_⟩",
        f"  · rw [{fine}.parentRegistration,matchedRegistrations.1,matchedRegistrations.2]",
        "  · intro measure physical",
        f"    exact {study.MIXTURE}.posterior_sound publishedRoster publishedRows publishedPriors measure validPriorTables physical.2",
        f"#print axioms {ORIGINAL_THEOREM}",
    ])
    audits.extend(f"{NAMESPACE}.{name}" for name in ("sharedMeasure", ORIGINAL_THEOREM))


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    materials = {}
    finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    require(finding["format"] == evidence.RESULT and materials.keys() == finding["mesh_inputs"].keys() == set(evidence.PHASES), BINDING)
    docs = {pin: original_bytes(attachments, pin, error_code=BINDING, nonempty=True) for pin in finding["originals"]}
    lines, audits = SourceLines(budget.limits.bytes), []
    imports = [f"import {MODULE}", *(line for _, case, children in materials.values() for line in study.imports(case, children))]
    if decision is not None:
        from . import calibration_probability_decision_native as grading
        require(evidence.attainment.FIELD in finding, grading.BINDING)
        imports.append(f"import {grading.CHRONOLOGY_MODULE}")
    lines.extend([*dict.fromkeys(imports), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    names = study.flow.window_history_native.capture(lines, audits, NAMESPACE, request, docs, budget)
    original_docs = study.flow.window_history_native._role(lines, "original", docs, names)
    shared = {pin: (f"{NAMESPACE}.{name}", docs[pin]) for pin, name in names.items()}
    for phase, (raw, case, children) in materials.items():
        adopted = finding["mesh_inputs"][phase]
        require(adopted["request_sha256"] == raw_digest(raw) and adopted["finding_sha256"] == raw_digest(canonical(case, budget.limits))
                and case["originals"] == finding["originals"] and case["child_findings"] == adopted["child_findings"]
                and case["propagated_error_bounds"] == adopted["propagated_error_bounds"], BINDING)
        lines.append(f"namespace {phase.title()}")
        claims = study.render_body(lines, raw, case, children, docs, budget, shared=shared, aggregates=False)
        lines.append(f"end {phase.title()}")
        audits.extend(f"{NAMESPACE}.{phase.title()}.{claim}" for claim in claims)
    _registration(lines, audits, finding)
    current = []
    study._reports(lines, current, finding, budget)
    _original(lines, audits, original_docs)
    if "prior_family" in finding:
        study._family(lines, current, finding, budget, refined=True)
    if evidence.attainment.FIELD in finding:
        study._range(lines, current, finding, budget, refined=True)
    audits.extend(f"{NAMESPACE}.{audit.removeprefix(study.NAMESPACE + '.')}" for audit in current)
    if decision is not None:
        grading.render_chronology(lines, audits, decision, request, finding, budget)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest
            and all(f"{NAMESPACE}.{name}" in audits for name in AUDITS), BINDING)
    modules, methods, helpers = [MODULE], [
        MODULE + ".common_masses", MODULE + ".joined_row", MODULE + ".joined", study.SOURCES + ".canonical_original_model"], [study, evidence]
    claims = dict.fromkeys(CLAIMS, True)
    base = {k: finding[k] for k in ("calibrations", "calibration_chains", "calibration_chains_by_calibration", "future_reading",
                                   evidence.chronology.ORDER_QUERY) if k in finding}
    base["format"] = mixture.CHRONOLOGY_RESULT
    for phase in evidence.PHASES:
        m, a, h, phase_claims = study.proof_requirements(base, audits, code, namespace=f"{NAMESPACE}.{_scope(phase)}")
        modules.extend(m)
        methods.extend(a)
        helpers.extend(h)
        claims.update(phase_claims)
    if "prior_family" in finding:
        require(all(f"{NAMESPACE}.{name}" in audits for name in study.FAMILY_AUDITS), BINDING)
        modules.append(study.FAMILY)
        methods.append(study.FAMILY + ".sound")
        claims.update({study.FAMILY_CLAIM: True, study.FAMILY_POSITIVE: finding["family_result_kind"] == "outer-enclosure"})
    if evidence.attainment.FIELD in finding:
        require(all(f"{NAMESPACE}.{name}" in audits for name in study.RANGE_AUDITS), BINDING)
        modules.append(study.RANGE)
        methods.extend((study.RANGE + ".sound", "SciCert.UQ.ConvexEvidence.attain_between"))
        helpers += [evidence.attainment, evidence.attainment.calibration_mixture_attainment]
        claims.update({study.RANGE_CLAIM: True, study.RANGE_EXACT: finding["probability_range"]["exact"]})
    if decision is not None:
        from scicert.policy import probability_range_decisions
        from . import calibration_probability_decision_native as grading
        require(claims.get(study.FAMILY_CLAIM) is True and claims.get(study.RANGE_CLAIM) is True, grading.BINDING)
        modules.extend((grading.MODULE, grading.CHRONOLOGY_MODULE))
        methods.extend(grading.CHRONOLOGY_METHODS)
        helpers.extend((grading, probability_range_decisions))
        claims.update(grading.receipt(decision, finding, audits, budget))
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=[Path(__file__), *(Path(m.__file__) for m in dict.fromkeys(helpers))],
                                source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native, **claims}
