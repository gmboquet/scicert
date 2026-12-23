"""Certify probability ranges and the positive priors bracketing their attained intervals.

The lower witness has the smallest upper probability bound, and the upper witness has the largest
lower probability bound. Their actual probabilities bracket the certified interval.
"""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_mixture_attainment as attainment, calibration_mixture_posterior as mixture

from . import calibration_mixture_family_native as family


FORMAT = "scicert-native-coupled-calibration-mixture-posterior/3"
NAMESPACE = "SciCertCalibrationProbabilityRange"
ORIGINAL_THEOREM = "originalCalibrationProbabilityRange"
MODULE = "SciCert.UQ.CalibrationMixtureAttainment"
BINDING = "CALIBRATION_MIXTURE_RANGE_NATIVE_BINDING"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, claim):
    lines.append(f"theorem {name} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, name)


def _quantity(query, finding):
    quoted = family.joint._string
    kind = query["quantity"]
    if kind == "target_event":
        return ".target", ".target"
    if "calibration" in query:
        label = query["calibration"]
        require(label in finding["calibrations"], BINDING)
    if "world" in query:
        world = query["world"]
        require(world in finding["worlds"], BINDING)
    if kind == "joint":
        i = sorted(finding["calibrations"]).index(label)
        j = sorted(finding["worlds"]).index(world)
        return f".joint {quoted(label)} {quoted(world)}", f".joint {family.CHILD}.row{i}w{j}"
    require(kind in ("calibration", "world"), BINDING)
    selector = f".{kind} {quoted(query[kind])}"
    return selector, selector


def _interval(value, budget):
    require(type(value) is list and len(value) <= 1, BINDING)
    return "some " + family.polygon._band(value[0], budget) if value else "none"


def _report(lines, audits, finding, budget):
    record = finding["probability_range"]
    require(type(record) is dict and record.keys() == {"attainable_lower_bound", "attainable_upper_bound", "exact"}
            and type(record["exact"]) is bool, BINDING)
    lower = _interval(record["attainable_lower_bound"], budget)
    upper = _interval(record["attainable_upper_bound"], budget)
    names = finding["probability_range_witnesses"]
    roster = finding["family_generators"]
    if names is None:
        require(not record["attainable_lower_bound"], BINDING)
        low_witness, high_witness = "none", "none"
    else:
        require(type(names) is dict and names.keys() == {"lower", "upper"} and record["attainable_lower_bound"]
                and all(name in roster and roster[name]["status"] == "BOUNDED" for name in names.values()), BINDING)
        low_witness, high_witness = ("some " + family.joint._string(names[k]) for k in ("lower", "upper"))
    status = finding["probability_range_status"]
    selector, quantity = _quantity(finding["probability_range_query"], finding)
    lines.extend([
        f"abbrev q := {family.CHILD}.declared", f"abbrev rows := {family.CHILD}.publishedRows",
        f"def selector : {MODULE}.Selector := {selector}",
        f"def quantity : {family.MODULE}.Quantity := {quantity}",
        f"def published : {MODULE}.Report := ⟨{lower},{upper},{low_witness},{high_witness},"
        + str(record["exact"]).lower() + "," + family.joint._string(status) + "⟩"])
    lines.append(f"theorem adoptedFamily : {MODULE}.baseRequest requestValue = some {family.NAMESPACE}.requestValue := by rfl")
    _audit(lines, audits, "adoptedFamily")
    _checked(lines, audits, "registeredSelector", f"{MODULE}.readQuery requestValue = some selector")
    _checked(lines, audits, "registeredQuantity", f"{MODULE}.quantity? q rows selector = some quantity")
    _checked(lines, audits, "publishedRange", f"{MODULE}.compute {family.NAMESPACE}.publishedGenerators selector = published")
    lines.extend([
        f"theorem originalRange : {MODULE}.compute ({family.MODULE}.generators q rows) selector = published := by",
        f"  have matched : {family.MODULE}.generators q rows = {family.NAMESPACE}.publishedGenerators :=",
        f"    {family.NAMESPACE}.originalGenerators",
        "  rw [matched]", "  exact publishedRange"])
    _audit(lines, audits, "originalRange")


def _original(lines, audits, finding):
    base, prior, sources = family.CHILD, family.NAMESPACE, family.base.SOURCES
    chain_claim = f"{base}.chainSelections baseReq docs q ∧ " if "calibration_chains_by_calibration" in finding else ""
    chain_proof = f"{base}.originalCalibrationChains," if chain_claim else ""
    lines.extend([
        f"def semanticRange (source : Value) (docs : {base}.Materials) : Prop := ∀ e a b,",
        f"  {sources}.Represents ({base}.cells source docs q) e a b →",
        f"    {MODULE}.Conclusions q rows e a b selector quantity",
        f"theorem physicalRange : semanticRange {base}.requestValue {base}.originalValues := by",
        "  intro e a b original",
        f"  exact {MODULE}.sound q rows {prior}.originalFamilyRoster e a b",
        f"    ({sources}.rowBounds _ {base}.certifiedCells e a b original) selector quantity registeredQuantity"])
    _audit(lines, audits, "physicalRange")
    exact = finding["probability_range"]["exact"]
    if exact:
        lines.extend([
            f"def exactRangeFrom (source : Value) (docs : {base}.Materials) : Prop := ∀ e a b,",
            f"  {sources}.Represents ({base}.cells source docs q) e a b → ∀ x : ℝ,",
            f"  {MODULE}.Attainable q rows e a quantity x ↔ {MODULE}.covered published.lower x",
            f"theorem exactRange : exactRangeFrom {base}.requestValue {base}.originalValues := by",
            "  intro e a b original x",
            f"  have eq : ({MODULE}.compute ({family.MODULE}.generators q rows) selector).exact = true := by",
            "    rw [originalRange]; rfl",
            "  simpa only [originalRange] using (physicalRange e a b original).exact eq x"])
        _audit(lines, audits, "exactRange")
    exact_claim = " ∧ exactRangeFrom baseReq docs" if exact else ""
    exact_proof = ",exactRange" if exact else ""
    lines.extend([
        f"theorem {ORIGINAL_THEOREM} : ∃ req familyReq baseReq docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {prior}.requestBytes familyReq ∧ Grammar.ByteDocument {base}.requestBytes baseReq ∧",
        f"    {MODULE}.baseRequest req = some familyReq ∧ {family.MODULE}.baseRequest familyReq = some baseReq ∧",
        f"    {base}.documentsMatch {base}.originalBytes docs ∧ {base}.registered baseReq docs = some q ∧",
        f"    {base}.commonStudy baseReq docs q = some () ∧ {base}.uncertainty baseReq docs q ∧",
        f"    {chain_claim}{base}.agrees q ∧ {prior}.publishedFamily q ∧ {MODULE}.readQuery req = some selector ∧",
        f"    {MODULE}.quantity? q rows selector = some quantity ∧ {MODULE}.compute ({family.MODULE}.generators q rows) selector = published ∧",
        f"    (∃ e a b, {sources}.Represents ({base}.cells baseReq docs q) e a b) ∧ semanticRange baseReq docs{exact_claim} := by",
        f"  exact ⟨requestValue,{prior}.requestValue,{base}.requestValue,{base}.originalValues,",
        f"    requestValid,{prior}.requestValid,{base}.requestValid,adoptedFamily,{prior}.originalFamilyRequest,",
        f"    {base}.originalDocuments,{base}.originalRegistration,{base}.originalContext,{base}.originalUncertainty,",
        f"    {chain_proof}{base}.publishedPosterior,{prior}.originalReport,registeredSelector,registeredQuantity,originalRange,",
        f"    {sources}.exists_original _ {base}.certifiedCells {base}.distinctKeys,physicalRange{exact_proof}⟩"])
    _audit(lines, audits, ORIGINAL_THEOREM)


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    children, materials = {}, {}
    finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, findings=children, materials=materials)
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    derived, child = materials["family_request"], materials["family_finding"]
    pin = raw_digest(derived)
    require(finding["format"] == mixture.RANGE_RESULT and finding["request_sha256"] == adopted_digest
            and finding["probability_range_query"] == attainment.read_query(decode(request, budget.limits))
            and finding["family_request_sha256"] == pin
            and finding["family_finding_sha256"] == raw_digest(canonical(child, budget.limits))
            and all(k in finding and finding[k] == v for k, v in child.items() if k not in ("format", "request_sha256")),
            BINDING)
    code, audits, _, lock = family.render_study(selected, derived, pin, attachments, budget,
                                               evaluated=(child, children, materials))
    lines = SourceLines(budget.limits.bytes)
    if decision is not None:
        from . import calibration_probability_decision_native as grading
        lines.append(f"import {grading.MODULE}")
    lines.extend([f"import {MODULE}", code.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    declarations, names = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(declarations)
    audits.extend(f"{NAMESPACE}.{name}" for name in names)
    _report(lines, audits, finding, budget)
    _original(lines, audits, finding)
    if decision is not None:
        grading.render(lines, audits, decision, request, finding, budget)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, lock


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    required = (ORIGINAL_THEOREM, "adoptedFamily", "registeredSelector", "registeredQuantity", "publishedRange",
                "originalRange", "physicalRange")
    exact = finding["probability_range"]["exact"]
    require(type(exact) is bool and (f"{NAMESPACE}.exactRange" in audits) is exact
            and finding["format"] == mixture.RANGE_RESULT and finding["request_sha256"] == adopted_digest
            and all(f"{NAMESPACE}.{name}" in audits for name in required), BINDING)
    inherited = family.family_claims(finding, audits)
    modules, methods, helpers, claims = family.native_dependencies(finding, audits)
    modules = [*modules, MODULE]
    methods = [*methods, family.CONVEX + ".attain_between", MODULE + ".sound"]
    helpers = [*helpers, Path(attainment.__file__), Path(__file__)]
    require((f"{NAMESPACE}.originalProbabilityDecision" in audits) == (decision is not None), BINDING)
    if decision is not None:
        from . import calibration_probability_decision_native as grading, joint_identification_replay as replay
        from scicert.policy import probability_range_decisions as policy
        claims.update(grading.receipt(decision, finding, audits, budget))
        modules.append(grading.MODULE)
        methods.extend(grading.METHODS)
        helpers.extend(Path(m.__file__) for m in (grading, policy, replay))
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims, **inherited,
            "family_request_sha256": finding["family_request_sha256"], "family_finding_sha256": finding["family_finding_sha256"],
            "probability_range_status": finding["probability_range_status"],
            "probability_range_witnesses": finding["probability_range_witnesses"],
            "original_probability_range_kernel_checked": True, "probability_range_attainment_kernel_checked": True,
            "exact_probability_range_kernel_checked": exact,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "causal_identification_established": False}
