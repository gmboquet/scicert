"""Replay original likelihood support before and after omitting each reading."""
from pathlib import Path

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_chronology_conflict as evidence, calibration_mixture_posterior as mixture
from scicert.packages.evidence import original_bytes

from . import calibration_chronology_native as study, joint_identification_native as joint


FORMAT = "scicert-native-joint-calibration-chronology-conflict/1"
NAMESPACE = "SciCertJointChronologyConflict"
MODULE = "SciCert.UQ.CalibrationChronologyConflict"
CLAIM = "original_joint_calibration_chronology_reading_conflict_kernel_checked"
ORIGINAL_THEOREM = "originalJointChronologyReadingConflict"
BINDING = "JOINT_CHRONOLOGY_CONFLICT_NATIVE_BINDING"
SUPPORTS = {"positive-evidence": "positive", "zero-evidence": "zero", "unresolved": "unresolved"}
VERDICTS = {"compatible": "compatible", "minimal-conflict": "minimalConflict",
            "nonminimal-conflict": "nonminimalConflict", "unresolved": "unresolved"}


def _scope(index):
    return f"Fit{index}.{study.NAMESPACE}"


def _checked(lines, audits, name, statement):
    lines.extend([f"theorem {name} : {statement} := " + kernel_decision(statement, BINDING), f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")


def _trial(lines, audits, index, summary, budget):
    path = _scope(index)
    support = SUPPORTS[summary["fit_status"]]
    band = study.polygon._band(summary["evidence"], budget)
    generator_bands = study.polygon._quoted_map(summary["generator_evidence"], lambda b: study.polygon._band(b, budget))
    parameters = f"{path}.publishedRoster {path}.publishedRows {path}.publishedPriors"
    lines.extend([
        f"noncomputable def trial{index} (docs : Materials) : {MODULE}.Trial :=",
        f"  {MODULE}.trial {path}.publishedRows {path}.publishedPriors ({path}.represents {path}.requestValue docs)",
        f"def support{index} : {MODULE}.Support := .{support}",
    ])
    _checked(lines, audits, f"supportAccepted{index}", f"{MODULE}.support {parameters} = support{index}")
    _checked(lines, audits, f"evidenceAccepted{index}",
             f"{path}.issuedFamilyEvidence = some {band} ∧ "
             f"{path}.issuedGenerators.map (fun (name,row) => (name,row.evidence)) = {generator_bands}")
    lines.extend([
        f"theorem trialAccepted{index} : {MODULE}.Valid support{index} (trial{index} originalValues) := by",
        f"  rw [← supportAccepted{index}]",
        f"  apply {MODULE}.support_sound (roster := {path}.publishedRoster)",
        f"  · apply {study.SOURCES}.all_original _ _ (by decide)",
        "    intro row member",
        f"    obtain ⟨input,bound,valid,_,_⟩ := {path}.originalCellRoster row member",
        "    exact ⟨input,bound,valid⟩",
        "  · intro measure physical",
        f"    have bounds := {study.SOURCES}.row_bounds _ {path}.publishedRoster {path}.publishedRows",
        f"      {path}.originalCellRoster measure physical",
        f"    exact {study.FAMILY}.sound {parameters} measure {path}.validPriorTables {path}.familyWeights bounds",
        f"#print axioms trialAccepted{index}",
    ])
    audits.append(f"{NAMESPACE}.trialAccepted{index}")


def _original(lines, audits, finding, materials):
    protocol, target = (joint._string(finding[k]) for k in ("protocol_digest", "target_id"))
    verdict = VERDICTS[finding["reading_conflict"]["status"]]
    count = len(materials)
    omitted_values = joint._list(f"({joint._string(name)},{_scope(i)}.requestValue)" for i, (name, *_) in enumerate(materials) if i)
    omitted_trials = joint._list(f"(support{i},trial{i} docs)" for i in range(1, count))
    byte_proofs = [f"Grammar.ByteDocument {_scope(i)}.requestBytes {_scope(i)}.requestValue" for i in range(count)]
    document_proofs = [f"{_scope(i)}.originalBytes = originalBytes" for i in range(count)]
    proofs = [f"{_scope(i)}.requestValid" for i in range(count)] + ["rfl"] * count
    lines.extend([
        f"def registered (request : Value) (docs : Materials) := {MODULE}.requests request docs {protocol} {target}",
        f"def issuedRequests := ({_scope(0)}.requestValue,{omitted_values})",
        f"noncomputable def controls (docs : Materials) : List {MODULE}.Control := {omitted_trials}",
    ])
    _checked(lines, audits, "requestedOmissions", "registered requestValue originalValues = some issuedRequests")
    _checked(lines, audits, "classificationAccepted", f"{MODULE}.classify support0 (controls originalValues) = .{verdict}")
    lines.extend([
        f"theorem controlsAccepted : ∀ c ∈ controls originalValues, {MODULE}.Valid c.1 c.2 := by",
        "  intro c member",
        "  unfold controls at member",
    ])
    for i in range(1, count):
        lines.extend(["  rcases List.mem_cons.mp member with equal | member", f"  · exact equal.symm ▸ trialAccepted{i}"])
    lines.extend([
        "  cases member",
        f"theorem {ORIGINAL_THEOREM} : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        f"    {_scope(0)}.documentsMatch originalBytes docs ∧ registered req docs = some issuedRequests ∧",
        *(f"    {fact} ∧" for fact in (*byte_proofs, *document_proofs)),
        f"    {MODULE}.Valid support0 (trial0 docs) ∧ (∀ c ∈ controls docs, {MODULE}.Valid c.1 c.2) ∧",
        f"    {MODULE}.Meaning (trial0 docs) (controls docs) .{verdict} := by",
        f"  refine ⟨requestValue,originalValues,requestValid,{_scope(0)}.originalsMatch,requestedOmissions,",
        "    " + ",".join(proofs) + ",trialAccepted0,controlsAccepted,?_⟩",
        "  rw [← classificationAccepted]",
        f"  exact {MODULE}.classify_sound trialAccepted0 controlsAccepted",
        "#print axioms controlsAccepted",
        f"#print axioms {ORIGINAL_THEOREM}",
    ])
    audits.extend(f"{NAMESPACE}.{name}" for name in ("controlsAccepted", ORIGINAL_THEOREM))


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    materials = []
    finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    require(finding["format"] == evidence.RESULT and [item[0] for item in materials] == [None, *finding["readings"]], BINDING)
    docs = {pin: original_bytes(attachments, pin, error_code=BINDING, nonempty=True) for pin in finding["originals"]}
    lines, audits = SourceLines(budget.limits.bytes), []
    imports = [f"import {MODULE}", *(line for _, _, case, children in materials for line in study.imports(case, children))]
    lines.extend([*dict.fromkeys(imports), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    names = study.flow.window_history_native.capture(lines, audits, NAMESPACE, request, docs, budget)
    study.flow.window_history_native._role(lines, "original", docs, names)
    shared = {pin: (f"{NAMESPACE}.{name}", docs[pin]) for pin, name in names.items()}
    lines.append(f"abbrev Materials := {study.CONTEXT}.Materials")
    for index, (omitted, raw, case, children) in enumerate(materials):
        summary = finding["fit"] if omitted is None else finding["omissions"][omitted]
        require(summary["request_sha256"] == raw_digest(raw)
                and summary["finding_sha256"] == raw_digest(canonical(case, budget.limits))
                and case["originals"] == finding["originals"], BINDING)
        lines.append(f"namespace Fit{index}")
        claims = study.render_body(lines, raw, case, children, docs, budget, shared=shared)
        lines.append(f"end Fit{index}")
        audits.extend(f"{NAMESPACE}.Fit{index}.{claim}" for claim in claims)
        _trial(lines, audits, index, summary, budget)
    _original(lines, audits, finding, materials)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    names = ("requestedOmissions", "classificationAccepted", "controlsAccepted", ORIGINAL_THEOREM)
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest
            and all(f"{NAMESPACE}.{name}" in audits for name in names), BINDING)
    modules, methods, helpers = [MODULE], [MODULE + ".support_sound", MODULE + ".classify_sound"], [study, evidence]
    chain_keys = ("calibration_chains", "calibration_chains_by_calibration")
    chain_claims = {}
    summaries = [finding["fit"], *(finding["omissions"][name] for name in finding["readings"])]
    for i, summary in enumerate(summaries):
        require(all(f"{NAMESPACE}.{name}{i}" in audits for name in ("supportAccepted", "evidenceAccepted", "trialAccepted")), BINDING)
        common = {**{k: finding[k] for k in ("calibrations", "prior_family", *chain_keys) if k in finding},
                  "format": mixture.CHRONOLOGY_RESULT,
                  "family_result_kind": "outer-enclosure" if summary["fit_status"] == "positive-evidence" else summary["fit_status"]}
        m, a, h, claims = study.proof_requirements(common, audits, code, namespace=f"{NAMESPACE}.{_scope(i)}")
        chain_claims = {k: v for k, v in claims.items() if k.startswith("original_calibration_chains")}
        modules.extend(m)
        methods.extend(a)
        helpers.extend(h)
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=[Path(__file__), *(Path(m.__file__) for m in dict.fromkeys(helpers))],
                                source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native, CLAIM: True, **chain_claims}
