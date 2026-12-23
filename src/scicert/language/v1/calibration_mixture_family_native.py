"""Original-source posterior bounds over the convex hull of registered joint priors."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_mixture_family as family, calibration_mixture_posterior as mixture

from . import calibrated_posterior_native as polygon, calibration_mixture_native as base
from . import joint_identification_native as joint


FORMAT = "scicert-native-coupled-calibration-mixture-posterior/2"
NAMESPACE = "SciCertCalibrationPriorFamily"
ORIGINAL_THEOREM = "originalCalibrationPriorFamily"
MODULE = "SciCert.UQ.CalibrationMixtureFamily"
CONVEX = "SciCert.UQ.ConvexEvidence"
CHILD = base.NAMESPACE
BINDING = "CALIBRATION_MIXTURE_FAMILY_NATIVE_BINDING"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, claim):
    lines.append(f"theorem {name} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, name)


QUERIES = (("Target", "target_event_probability"), ("Calibrations", "calibration_probabilities"),
           ("Worlds", "world_probabilities"), ("Joint", "joint_probabilities"))


def _report(lines, audits, finding, budget):
    band = lambda value: polygon._band(value, budget)
    named = lambda values: polygon._quoted_map(values, band)
    renderers = {"Target": band, "Calibrations": named, "Worlds": named,
                 "Joint": lambda values: base._pair_map(values, band)}

    def generator(record):
        fields = [joint._string(record["status"]), band(record["evidence"])]
        for name, key in QUERIES:
            fields.append(polygon._optional(record[key], renderers[name]))
        return "⟨" + ",".join(fields) + "⟩"

    lines.extend([
        f"def publishedGenerators : {MODULE}.Generators := "
        + polygon._quoted_map(finding["family_generators"], generator),
        "abbrev Registration := " + base.MODEL + ".Registration",
        f"def generatorReport (q : Registration) : Prop := "
        f"{MODULE}.generators q {CHILD}.publishedRows = publishedGenerators",
        "instance (q : Registration) : Decidable (generatorReport q) := by unfold generatorReport; infer_instance",
    ])
    _checked(lines, audits, "originalGenerators", f"generatorReport {CHILD}.declared")
    evidence = polygon._optional(finding["family_evidence"], band)
    status = joint._string(finding["family_status"])
    kind = joint._string(finding["family_result_kind"])
    lines.extend([
        f"def familyResultKind : String := if {MODULE}.hasPositive publishedGenerators then \"outer-enclosure\"",
        f"  else if {MODULE}.allZero publishedGenerators then \"zero-evidence\" else \"unresolved\"",
        f"def evidenceReport : Prop := {MODULE}.familyEvidence publishedGenerators = {evidence} ∧",
        f"  {MODULE}.familyStatus publishedGenerators = {status} ∧ familyResultKind = {kind}",
        "instance : Decidable evidenceReport := by unfold evidenceReport; infer_instance",
    ])
    _checked(lines, audits, "originalFamilyEvidence", "evidenceReport")
    conditional = finding["conditional_family_bounds"]
    require(conditional is None or type(conditional) is dict and conditional.keys() == {k for _, k in QUERIES},
            BINDING)
    for name, key in QUERIES:
        arguments = "publishedGenerators" if name == "Target" else "q publishedGenerators"
        available = polygon._optional(finding["family_" + key], renderers[name])
        conditioned = polygon._optional(None if conditional is None else conditional[key], renderers[name])
        predicate = "report" + name
        lines.extend([
            f"def {predicate} (q : Registration) : Prop := {MODULE}.family{name} {arguments} = {available} ∧",
            f"  {MODULE}.conditional{name} {arguments} = {conditioned}",
            f"instance (q : Registration) : Decidable ({predicate} q) := by unfold {predicate}; infer_instance",
        ])
        _checked(lines, audits, "originalFamily" + name, f"{predicate} {CHILD}.declared")
    predicates = ["generatorReport q", "evidenceReport", *("report" + name + " q" for name, _ in QUERIES)]
    proofs = ["originalGenerators", "originalFamilyEvidence", *("originalFamily" + name for name, _ in QUERIES)]
    lines.extend(["def publishedFamily (q : Registration) : Prop := " + " ∧ ".join(predicates),
                  f"theorem originalReport : publishedFamily {CHILD}.declared := ⟨" + ",".join(proofs) + "⟩"])
    _audit(lines, audits, "originalReport")


def _original(lines, audits, chains):
    declared, rows = CHILD + ".declared", CHILD + ".publishedRows"
    sources, model = base.SOURCES, base.MODEL
    chain = f"{CHILD}.chainSelections derived docs {declared} ∧ " if chains else ""
    chain_proof = CHILD + ".originalCalibrationChains," if chains else ""
    lines.append(f"theorem originalFamilyRequest : {MODULE}.baseRequest requestValue = some {CHILD}.requestValue := by rfl")
    _audit(lines, audits, "originalFamilyRequest")
    _checked(lines, audits, "originalFamilyRoster", f"{MODULE}.checks {declared} {rows} = true")
    lines.extend([
        f"theorem {ORIGINAL_THEOREM} : ∃ adopted derived docs, Grammar.ByteDocument requestBytes adopted ∧",
        f"    Grammar.ByteDocument {CHILD}.requestBytes derived ∧ {MODULE}.baseRequest adopted = some derived ∧",
        f"    {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧ {CHILD}.registered derived docs = some {declared} ∧",
        f"    {CHILD}.commonStudy derived docs {declared} = some () ∧ {CHILD}.uncertainty derived docs {declared} ∧",
        f"    {chain}{CHILD}.agrees {declared} ∧ publishedFamily {declared} ∧",
        f"    (∃ e a b, {sources}.Represents ({CHILD}.cells derived docs {declared}) e a b) ∧",
        f"    (∀ e a b, {sources}.Represents ({CHILD}.cells derived docs {declared}) e a b →",
        f"      {model}.Conclusions {declared} {rows} e a b ∧",
        f"      {base.POSTERIOR_LAW}.Conclusions {declared} {rows} e ∧",
        f"      {MODULE}.Conclusions {declared} {rows} e a b) := by",
        f"  refine ⟨requestValue,{CHILD}.requestValue,{CHILD}.originalValues,requestValid,{CHILD}.requestValid,",
        f"    originalFamilyRequest,{CHILD}.originalDocuments,{CHILD}.originalRegistration,{CHILD}.originalContext,",
        f"    {CHILD}.originalUncertainty,{chain_proof}{CHILD}.publishedPosterior,originalReport,?_,?_⟩",
        f"  · exact {sources}.exists_original _ {CHILD}.certifiedCells {CHILD}.distinctKeys",
        "  · intro e a b original",
        f"    have bounds : {model}.RowBounds {rows} e a b :=",
        f"      {sources}.rowBounds _ {CHILD}.certifiedCells e a b original",
        f"    exact ⟨{model}.sound {declared} {rows} {CHILD}.rowRoster e a b bounds,",
        f"           {base.POSTERIOR_LAW}.posterior_law {declared} {rows} {CHILD}.rowRoster e a b bounds,",
        f"           {MODULE}.sound {declared} {rows} originalFamilyRoster e a b bounds⟩",
    ])
    _audit(lines, audits, ORIGINAL_THEOREM)


def render_study(selected, request, adopted_digest, attachments, budget, *, evaluated=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    if evaluated is None:
        children, materials = {}, {}
        finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, findings=children,
                                          materials=materials)
    else:
        finding, children, materials = evaluated
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    derived, base_finding = materials["base_request"], materials["base_finding"]
    pin = raw_digest(derived)
    require(finding["format"] == mixture.FAMILY_RESULT and finding["request_sha256"] == adopted_digest
            and finding["prior_family"] == mixture.PRIOR_FAMILY and finding["base_request_sha256"] == pin
            and finding["base_finding_sha256"] == raw_digest(canonical(base_finding, budget.limits))
            and all(k in finding and finding[k] == v for k, v in base_finding.items() if k not in ("format", "request_sha256"))
            and finding["family_generators"].keys() == base_finding["posteriors"].keys(), BINDING)
    code, audits, _, lock = base.render_study(selected, derived, pin, attachments, budget,
                                              evaluated=(base_finding, children))
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {MODULE}", code.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    capture, names = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(capture)
    audits.extend(f"{NAMESPACE}.{name}" for name in names)
    _report(lines, audits, finding, budget)
    _original(lines, audits, "calibration_chains_by_calibration" in finding)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, lock


def native_dependencies(finding, audits, extra_helpers=()):
    modules, methods, helpers, claims = base.native_dependencies(finding, audits)
    return ([*modules, CONVEX, MODULE],
            [*methods, CONVEX + ".positive_iff", CONVEX + ".ratio_average", CONVEX + ".ratio_enclosed", MODULE + ".sound"],
            [*helpers, Path(__file__), Path(family.__file__), *extra_helpers], claims)


def family_claims(finding, audits):
    required = [ORIGINAL_THEOREM, "originalFamilyRequest", "originalFamilyRoster", "originalGenerators",
                "originalFamilyEvidence", "originalReport", *("originalFamily" + name for name, _ in QUERIES)]
    require(all(f"{NAMESPACE}.{name}" in audits for name in required), BINDING)
    return {"base_request_sha256": finding["base_request_sha256"], "base_finding_sha256": finding["base_finding_sha256"],
            "family_status": finding["family_status"],
            "original_convex_joint_prior_family_kernel_checked": True, "family_evidence_kernel_checked": True,
            "family_target_event_probability_kernel_checked": True, "family_calibration_probabilities_kernel_checked": True,
            "family_world_probabilities_kernel_checked": True, "family_joint_probabilities_kernel_checked": True,
            "family_positive_support_kernel_checked": any(v["status"] == "BOUNDED" for v in finding["family_generators"].values())}


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     extra_helpers=()):
    require(finding["format"] == mixture.FAMILY_RESULT and finding["request_sha256"] == adopted_digest, BINDING)
    family = family_claims(finding, audits)
    modules, methods, helpers, claims = native_dependencies(finding, audits, extra_helpers)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget, helpers=helpers,
                                source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims, **family,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "causal_identification_established": False}
