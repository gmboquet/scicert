"""Bind joint calibration and physical-world posterior probabilities to the registered originals."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_mixture_posterior as mixture, calibrated_originals
from scicert.evidence import calibrated_history_sensitivity, coupled_calibration_sensitivity
from scicert.packages import evidence, measurement_inference
from . import calibration_mixture_cases as cases, calibrated_posterior_native as polygon
from . import joint_identification_native as joint, window_history_native as windows

NAMESPACE = "SciCertCalibrationMixture"
ORIGINAL_THEOREM = "originalCalibrationPosterior"
MODEL = "SciCert.UQ.CalibrationMixturePosterior"
SOURCES = "SciCert.UQ.CalibrationMixtureSources"
POSTERIOR_LAW = "SciCert.UQ.CalibrationMixtureLaw"
CONTEXT = "SciCert.UQ.CalibratedSensitivityOriginals"
FORMAT = "scicert-native-coupled-calibration-mixture-posterior/1"
BINDING = "CALIBRATION_MIXTURE_NATIVE_BINDING"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, proposition):
    lines.append(f"theorem {name} : {proposition} := " + kernel_decision(proposition, BINDING))
    _audit(lines, audits, name)


def _pair_map(mapping, render):
    return joint._list(f"(({joint._string(c)},{joint._string(w)}),{render(value)})"
                       for c, group in sorted(mapping.items()) for w, value in sorted(group.items()))


def _originals(lines, audits, request, attachments, finding, budget):
    documents = {pin: evidence.original_bytes(attachments, pin, error_code=BINDING, nonempty=True)
                 for pin in finding["originals"]}
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire"])
    names = windows.capture(lines, audits, NAMESPACE, request, documents, budget)
    for stem, field in (("targetReport", "common_target"), ("measurementReport", "common_measurements")):
        code, claims = wire_document_native.render_document(stem, canonical(finding[field], budget.limits),
                                                           source_limit=lines.remaining)
        lines.extend(code)
        audits.extend(f"{NAMESPACE}.{name}" for name in claims)
    witness = windows._role(lines, "original", documents, names)
    lines.extend(["def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                  "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
                  "theorem originalDocuments : documentsMatch originalBytes originalValues := by", witness,
                  f"end {NAMESPACE}"])
    return {pin: (f"{NAMESPACE}.{stem}", documents[pin]) for pin, stem in names.items()}


def _registration(lines, audits, finding, budget):
    quoted = joint._string
    names = lambda values: joint._list(map(quoted, values))
    priors = {k: row["prior"] for k, row in finding["posteriors"].items()}
    weights = polygon._quoted_map(priors, lambda prior: _pair_map(prior, lambda q: polygon._q(q, budget)))
    target = quoted(finding["target_id"])
    event = polygon._band([finding["event"][k] for k in ("lower", "upper")], budget)
    lines.extend([
        f"abbrev Registration := {MODEL}.Registration", f"abbrev Materials := {MODEL}.Materials",
        f"def declared : Registration := ⟨{target},{quoted(finding['physical_model'])},",
        f"    {polygon._quoted_map(finding['calibrations'], quoted)},{polygon._quoted_map(finding['worlds'], quoted)},",
        f"    {weights},{event},{names(sorted(finding['withheld_channels']))},{finding['steps']}⟩",
        "def registered (r : Value) (docs : Materials) : Option Registration := do",
        f"  let protocol ← docs.lookup {quoted(finding['protocol_digest'])}",
        f"  {MODEL}.registration r protocol docs {quoted(finding['protocol_digest'])} {target}",
        f"def channelNames : List String := {names(sorted(finding['common_measurements']))}",
        "def commonStudy (r : Value) (docs : Materials) (q : Registration) : Option Unit := do",
        f"  let expected ← {CONTEXT}.reportedContext targetReportValue measurementReportValue channelNames",
        "  for label in q.labels do",
        f"    let input ← {MODEL}.childInputs r docs q label",
        f"    let (actual,_) ← {CONTEXT}.context input.model input.readings channelNames",
        "    guard (actual = expected)", "  return ()",
    ])
    _checked(lines, audits, "originalRegistration", "registered requestValue originalValues = some declared")
    _checked(lines, audits, "originalContext", "commonStudy requestValue originalValues declared = some ()")


def _cell(lines, audits, index, label, j, world, row, budget):
    case, suffix = f"Case{index}", f"{index}w{j}"
    cell, prop = f"cell{suffix}", f"original{suffix}"
    bands = [polygon._band(row[k], budget) for k in mixture.MASS_FIELDS]
    lines.extend([
        f"def row{suffix} : {MODEL}.Row := ⟨({joint._string(label)},{joint._string(world)}),{','.join(bands)}⟩",
        f"def {prop} (r : Value) (docs : Materials) (q : Registration) (e a b : ℝ) : Prop :=",
        f"  match {MODEL}.childInputs r docs q {joint._string(label)} with",
        "  | none => False",
        f"  | some inputs => {case}.inputCell{j} inputs q.event q.withheld e a b",
        f"def {cell} (r : Value) (docs : Materials) (q : Registration) : {SOURCES}.Cell :=",
        f"  ⟨row{suffix},{prop} r docs q⟩",
        f"theorem certified{suffix} : {SOURCES}.Certified ({cell} requestValue originalValues declared) := by",
        f"  change (∃ e a b, {prop} requestValue originalValues declared e a b) ∧",
        f"    ∀ e a b, {prop} requestValue originalValues declared e a b →",
        f"    CalibratedPosteriorBounds.MassBound row{suffix}.evidence e ∧",
        f"    CalibratedPosteriorBounds.MassBound row{suffix}.event a ∧",
        f"    CalibratedPosteriorBounds.MassBound row{suffix}.complement b ∧ e = a + b",
        f"  simp only [{prop},selected{index},{case}.cellLink{j}]",
        f"  exact ⟨{case}.physicalMasses{j}.exists_original,{case}.physicalMasses{j}.bounds⟩",
    ])
    _audit(lines, audits, "certified" + suffix)
    return suffix


def _combine_cells(lines, audits, finding, metadata, budget):
    suffixes, error_claims, error_proofs = [], [], []
    for i, (label, meta) in enumerate(metadata):
        lines.append(f"theorem selected{i} : {MODEL}.childInputs requestValue originalValues declared "
                     f"{joint._string(label)} = some Case{i}.originalInputs := by rfl")
        _audit(lines, audits, f"selected{i}")
        require(meta["world_indices"].keys() == finding["worlds"].keys(), BINDING)
        for world in sorted(finding["worlds"]):
            j = meta["world_indices"][world]
            suffixes.append(_cell(lines, audits, i, label, j, world, finding["masses"][label][world], budget))
            selection = f"{MODEL}.childInputs r docs q {joint._string(label)}"
            law = joint._string(finding["worlds"][world])
            recover = f"Case{i}.recoverErrors input q.event q.withheld {joint._string(world)} {law}"
            error_claims.append(f"(({selection}).bind (fun input => {recover})) = some Case{i}.publishedErrors{j}")
            error_proofs.append(f"  · rw [selected{i}]; exact Case{i}.originalErrorBounds{j}")
    rows = joint._list("row" + k for k in suffixes)
    cells = joint._list(f"cell{k} r docs q" for k in suffixes)
    lines.extend([
        f"def publishedRows : List {MODEL}.Row := {rows}",
        f"def cells (r : Value) (docs : Materials) (q : Registration) : List {SOURCES}.Cell := {cells}",
        f"theorem certifiedCells : ∀ c ∈ cells requestValue originalValues declared, {SOURCES}.Certified c := by",
        "  unfold cells",
        *(f"  refine List.forall_mem_cons.mpr ⟨certified{k},?_⟩" for k in suffixes),
        "  intro c impossible; cases impossible",
    ])
    lines.extend(["def uncertainty (r : Value) (docs : Materials) (q : Registration) : Prop :=",
                  "  " + " ∧\n  ".join(error_claims),
                  "theorem originalUncertainty : uncertainty requestValue originalValues declared := by",
                  "  unfold uncertainty", "  refine ⟨" + ",".join("?_" for _ in suffixes) + "⟩", *error_proofs])
    _audit(lines, audits, "originalUncertainty")
    _checked(lines, audits, "rowRoster", f"{MODEL}.validRows declared publishedRows = true")
    _checked(lines, audits, "distinctKeys", "(publishedRows.map (fun row => row.key)).Nodup")


def _published(lines, audits, finding, budget):
    band = lambda v: polygon._band(v, budget)
    calibrations = lambda v: polygon._quoted_map(v, band)
    pairs = lambda v: _pair_map(v, band)

    def view(row):
        fields = [joint._string(row["status"]), band(row["evidence"])]
        for key, render in (("target_event_probability", band), ("calibration_probabilities", calibrations),
                            ("joint_probabilities", pairs)):
            fields.append(polygon._optional(row[key], render))
        return "⟨" + ",".join(fields) + "⟩"

    lines.extend([
        f"def published : {MODEL}.Reports := {polygon._quoted_map(finding['posteriors'], view)}",
        f"def agrees (q : Registration) : Prop := {MODEL}.report q publishedRows = published ∧",
        f"  {MODEL}.kind published = {joint._string(finding['result_kind'])} ∧",
        f"  {MODEL}.hull published = {polygon._optional(finding['target_event_probability_over_priors'], band)} ∧",
        f"  {MODEL}.calibrationHulls q published = "
        + polygon._optional(finding["calibration_probabilities_over_priors"], calibrations) + " ∧",
        f"  {MODEL}.jointHulls q published = " + polygon._optional(finding["joint_probabilities_over_priors"], pairs),
        "instance (q : Registration) : Decidable (agrees q) := by unfold agrees; infer_instance",
    ])
    _checked(lines, audits, "publishedPosterior", "agrees declared")


def _chain_selections(lines, audits, labels):
    claims, selections, proofs = [], [], []
    for i, label in enumerate(labels):
        claims.append(f"(match {MODEL}.childInputs req docs q {joint._string(label)} with\n"
                      f"   | some d => Case{i}.chainStudy d\n   | none => False)")
        selections.append(f"selected{i}")
        proofs.append(f"Case{i}.originalChains")
    lines.extend(["def chainSelections (req : Value) (docs : Materials) (q : Registration) : Prop :=",
                  "  " + " ∧\n  ".join(claims),
                  "theorem originalCalibrationChains : chainSelections requestValue originalValues declared := by",
                  "  unfold chainSelections", "  rw [" + ",".join(selections) + "]",
                  "  exact ⟨" + ",".join(proofs) + "⟩"])
    _audit(lines, audits, "originalCalibrationChains")


def _theorem(lines, audits, chains):
    chain_claim = "chainSelections req docs declared ∧ " if chains else ""
    chain_proof = "originalCalibrationChains," if chains else ""
    lines.extend([
        "theorem originalCalibrationPosterior : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        "    documentsMatch originalBytes docs ∧ registered req docs = some declared ∧",
        f"    commonStudy req docs declared = some () ∧ uncertainty req docs declared ∧ {chain_claim}agrees declared ∧",
        f"    (∃ e a b, {SOURCES}.Represents (cells req docs declared) e a b) ∧",
        f"    (∀ e a b, {SOURCES}.Represents (cells req docs declared) e a b →",
        f"      {MODEL}.Conclusions declared publishedRows e a b ∧ {POSTERIOR_LAW}.Conclusions declared publishedRows e) := by",
        "  refine ⟨requestValue,originalValues,requestValid,originalDocuments,originalRegistration,",
        f"    originalContext,originalUncertainty,{chain_proof}publishedPosterior,?_,?_⟩",
        f"  · exact {SOURCES}.exists_original _ certifiedCells distinctKeys",
        "  · intro e a b original",
        f"    have bounds : {MODEL}.RowBounds publishedRows e a b := {SOURCES}.rowBounds _ certifiedCells e a b original",
        f"    exact ⟨{MODEL}.sound declared publishedRows rowRoster e a b bounds,",
        f"           {POSTERIOR_LAW}.posterior_law declared publishedRows rowRoster e a b bounds⟩",
    ])
    _audit(lines, audits, "originalCalibrationPosterior")


def render_study(selected, request, adopted_digest, attachments, budget, *, evaluated=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    if evaluated is None:
        children = {}
        finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, findings=children)
    else:
        finding, children = evaluated
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    require(finding["format"] == mixture.RESULT and finding["request_sha256"] == adopted_digest
            and finding["target_id"] == selected.value["target_id"]
            and finding["protocol_digest"] == selected.value["protocol_digest"]
            and children.keys() == finding["calibrations"].keys(), BINDING)
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([*(f"import {m}" for m in dict.fromkeys((*cases.IMPORTS, SOURCES, POSTERIOR_LAW))),
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    shared = _originals(lines, audits, request, attachments, finding, budget)
    metadata = []
    chains = finding.get("calibration_chains_by_calibration")
    require(chains is None or type(chains) is dict and chains.keys() == finding["calibrations"].keys(), BINDING)
    for i, (label, wrapper) in enumerate(sorted(finding["calibrations"].items())):
        code, claims, meta = cases.render_case(
            i, label, wrapper, finding["target_id"], finding["steps"], finding["event"], finding["withheld_channels"],
            attachments, finding["child_findings"][label], finding["masses"][label], budget,
            shared_documents=shared, evaluated=children[label], published_errors=finding["propagated_error_bounds"][label],
            published_chains=chains[label] if chains is not None else None)
        lines.append(code.rstrip("\n"))
        audits.extend(claims)
        metadata.append((label, meta))
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire SciCert.UQ"])
    _registration(lines, audits, finding, budget)
    _combine_cells(lines, audits, finding, metadata, budget)
    _published(lines, audits, finding, budget)
    if chains is not None:
        _chain_selections(lines, audits, sorted(chains))
    _theorem(lines, audits, chains is not None)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def _chain_receipt(finding, audits):
    claims = cases.inverse.chain_receipt(finding, audits)
    if not claims:
        require("calibration_chains_by_calibration" not in finding and "calibration_chains" not in finding, BINDING)
        return {}
    groups = finding.get("calibration_chains_by_calibration")
    require(type(groups) is dict and groups.keys() == finding["calibrations"].keys()
            and NAMESPACE + ".originalCalibrationChains" in audits, BINDING)
    by_scope = {}
    for name in audits:
        by_scope.setdefault(name.rpartition(".")[0], set()).add(name)
    for i, label in enumerate(sorted(groups)):
        scope = f"{NAMESPACE}.Case{i}"
        names = by_scope.get(scope, set())
        require(scope + ".originalChainRoster" in names and scope + ".originalChains" in names, BINDING)
        cases.inverse.chain_receipt({"calibration_chains": groups[label]}, names, namespace=scope)
    return {**claims, "original_calibration_chains_by_calibration": groups}


def native_dependencies(finding, audits):
    require(f"{NAMESPACE}.{ORIGINAL_THEOREM}" in audits, BINDING)
    modules = list(dict.fromkeys((*cases.MODULES, MODEL, SOURCES, POSTERIOR_LAW)))
    methods = list(dict.fromkeys((*cases.METHODS, MODEL + ".sound", MODEL + ".kind_exact",
                                 SOURCES + ".rowBounds", SOURCES + ".exists_original", POSTERIOR_LAW + ".posterior_law")))
    helpers = (*cases.HELPERS, cases, mixture, calibrated_originals, coupled_calibration_sensitivity,
               calibrated_history_sensitivity, measurement_inference, evidence, polygon, joint, windows, wire_document_native)
    chains = _chain_receipt(finding, audits)
    if chains:
        methods = list(dict.fromkeys((*methods, *cases.inverse.CHAIN_METHODS)))
        helpers = (*helpers, *cases.inverse.CHAIN_HELPERS)
    claims = {**chains, "original_joint_calibration_prior_kernel_checked": True, "original_calibration_world_masses_kernel_checked": True,
            "original_mixture_normalizers_kernel_checked": True, "original_mixture_target_probabilities_kernel_checked": True,
            "original_calibration_probabilities_kernel_checked": True, "original_calibration_world_probabilities_kernel_checked": True,
            "original_calibration_world_error_bounds_kernel_checked": True,
            "normalized_joint_calibration_world_law_kernel_checked": True}
    return modules, methods, [Path(__file__), *(Path(m.__file__) for m in helpers)], claims


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    require(finding["format"] == mixture.RESULT, BINDING)
    modules, methods, helpers, claims = native_dependencies(finding, audits)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "causal_identification_established": False}
