"""Bind structural sensitivity to a complete roster of calibrated studies and original readings."""
from pathlib import Path

from scicert.core import measures, wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_worlds, calibrated_history_sensitivity, calibrated_proxy_history
from scicert.evidence import finite_world_measurements, forward_worlds
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.numerics import affine_feasibility, affine_projection, calibrated_history_projection
from scicert.numerics import closed_intervals, continuous_forward, proxy_calibration
from scicert.packages import evidence, measurement_inference
from . import calibrated_projection_native as physical, calibrated_projection_aggregate as union
from . import calibrated_sensitivity_cases as cases, calibrated_sensitivity_sets as sets
from . import joint_identification_native as joint, proxy_calibration_native as inverse


FORMAT = "scicert-native-calibrated-history-sensitivity/1"
COUPLED_FORMAT = "scicert-native-calibrated-history-sensitivity/2"
NAMESPACE = cases.NAMESPACE
MODEL = "SciCert.UQ.CalibratedSensitivityOriginals"
MODULES = [*cases.MODULES, sets.DISCRIMINATION, sets.MODULE, MODEL]
METHODS = list(dict.fromkeys([*cases.METHODS, *sets.METHODS, MODEL + ".align"]))
BINDING = "SENSITIVITY_NATIVE_PROTOCOL"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, proposition):
    lines.append(f"theorem {name} : {proposition} := " + kernel_decision(proposition, BINDING))
    _audit(lines, audits, name)


def _documents(lines, audits, request, store, finding, budget):
    """Declare shared original documents once. The reported context has separate byte declarations."""
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire"])
    shared = {}

    def declare(label, raw):
        budget.tick()
        code, names = wire_document_native.render_document(label, raw, source_limit=lines.remaining)
        lines.extend(code)
        audits.extend(f"{NAMESPACE}.{n}" for n in names)

    declare("request", request)
    for i, pin in enumerate(finding["originals"]):
        raw = evidence.original_bytes(store, pin, error_code="SENSITIVITY_NATIVE_ORIGINAL", nonempty=True)
        stem = f"input{i}"
        declare(stem, raw)
        shared[pin] = (f"{NAMESPACE}.{stem}", raw)
    for label, field in (("targetReport", "common_target"), ("measurementReport", "common_measurements")):
        declare(label, canonical(finding[field], budget.limits))
    for label, suffix, ty in (("originalValues", "Value", "Value"), ("originalBytes", "Bytes", "List UInt8")):
        rows = joint._list(f"({joint._string(pin)},{stem}{suffix})" for pin, (stem, _) in shared.items())
        lines.append(f"def {label} : List (String × {ty}) := {rows}")
    lines.append(f"end {NAMESPACE}")
    return shared


def _protocol(lines, audits, report, alternatives, channels):
    pin = joint._string(report['protocol_digest'])
    target = joint._string(report['target_id'])
    choice_list = joint._list(f"⟨{joint._string(k)},{joint._string(v['model_digest'])},"
                              f"{joint._string(v['trajectory_reduction'])}⟩" for k, v in alternatives.items())
    lines.extend([f"def names : List String := {joint._list(map(joint._string, alternatives))}",
                  f"def channels : List String := {joint._list(map(joint._string, channels))}",
                  f"def choices : List {MODEL}.Choice := {choice_list}",
                  f"abbrev Materials := {MODEL}.Materials",
                  f"def roster (r : Value) (docs : Materials) : Option (List {MODEL}.Choice) := do",
                  f"  {MODEL}.choices r (← docs.lookup {pin}) {pin} {target} names",
                  f"def chosen (r : Value) (docs : Materials) (i : Nat) : Option {MODEL}.Inputs := do",
                  "  let cs ← roster r docs", "  let c ← cs[i]?", f"  {MODEL}.inputs docs {target} c",
                  "def common (r : Value) (docs : Materials) : Option (List (ℚ × ℚ)) := do",
                  f"  {MODEL}.sharedContext r (← docs.lookup {pin}) docs {pin} {target} names channels",
                  "    targetReportValue measurementReportValue"])
    _checked(lines, audits, "registeredAlternatives", "roster requestValue originalValues = some choices")


def _link(lines, audits, i, metadata):
    p = f"Case{i}.{physical.NAMESPACE}"
    docs = metadata["documents"]
    wrapper = docs[metadata["wrapper_pin"]] + "Value"
    model = docs[metadata["physical_pin"]] + "Value"
    child = metadata["request_value"]
    lines.extend([f"def dataAt{i} : {MODEL}.Inputs := ⟨{wrapper},{model},{child},{p}.curveValues,"
                  f"{p}.readingValues,{p}.lawValues⟩",
                  f"theorem adoptedAt{i} : chosen requestValue originalValues {i} = some dataAt{i} := by rfl",
                  f"def physicalAt{i} (r : Value) (docs : Materials) (y : ℝ) : Prop :=",
                  f"  ∃ a, chosen r docs {i} = some a ∧ {p}.fromOriginals a.wrapper a.model a.request",
                  "    a.curves a.readings a.laws true y",
                  f"theorem agreesAt{i} (y : ℝ) : physicalAt{i} requestValue originalValues y ↔ fitAt{i} y := by",
                  f"  unfold physicalAt{i}", f"  rw [adoptedAt{i}]",
                  f"  constructor", "  · rintro ⟨a,h,hy⟩", "    cases Option.some.inj h",
                  f"    exact (originalFitAt{i} y).mp hy",
                  f"  · intro h; exact ⟨dataAt{i},rfl,(originalFitAt{i} y).mpr h⟩"])
    for name in (f"adoptedAt{i}", f"agreesAt{i}"):
        _audit(lines, audits, name)


def _original_claim(lines, audits, shared, report, count):
    us, ss = union.MODULE, sets.MODULE
    predicates = joint._list(f"physicalAt{i} req docs" for i in range(count))
    pairs = "".join(f"List.Forall₂.cons agreesAt{i} (" for i in range(count)) + "List.Forall₂.nil" + ")" * count
    lines.extend([f"def physical (req : Value) (docs : Materials) : List (ℝ → Prop) := {predicates}",
                  "def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                  "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
                  "theorem originalScenarios : List.Forall₂ (fun p q : ℝ → Prop => ∀ y, p y ↔ q y)",
                  "    (physical requestValue originalValues) (sensitivityScenarios.map CalibratedWorldUnion.World.possible) :=",
                  f"  {pairs}"])
    _audit(lines, audits, "originalScenarios")
    any_predicate = f"{us}.anyPhysical (physical req docs) y"
    every_predicate = f"{ss}.allPhysical (physical req docs) y"
    quant = [("any", any_predicate, report['any_alternative']), ("every", every_predicate, report['every_alternative'])]
    claims, proofs = [], []
    for stem, predicate, entry in quant:
        equivalence = stem + "Link"
        claims.extend([f"({projection.MODULE}.covers y {stem}Lower → {predicate})",
                       f"({predicate} → {projection.MODULE}.covers y {stem}Upper)"])
        proofs.extend([f"fun h => {equivalence}.mpr ({stem}LowerSound y h)",
                       f"fun h => {stem}UpperSound y ({equivalence}.mp h)"])
        if entry['exact']:
            claims.append(f"({predicate} ↔ {projection.MODULE}.covers y {stem}Upper)")
            proofs.append(f"{equivalence}.trans ({stem}ScenarioRange y)")
    lines.extend(["theorem originalSensitivity : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
                  "    documentsMatch originalBytes docs ∧ roster req docs = some choices ∧",
                  "    common req docs = some modeledAges ∧ ∀ y : ℝ,", "    " + " ∧ ".join(claims) + " := by",
                  "  refine ⟨requestValue,originalValues,requestValid,?_,registeredAlternatives,commonStudy,?_⟩",
                  "  · " + "".join(f"apply List.Forall₂.cons ⟨rfl,{stem}Valid⟩; " for stem, _ in shared.values()) +
                  "exact List.Forall₂.nil", "  · intro y", f"    have h := {MODEL}.align originalScenarios y",
                  f"    have anyLink := h.1.trans ({us}.possible_iff sensitivityScenarios y).symm",
                  f"    have everyLink := h.2.trans ({ss}.allPossible_iff sensitivityScenarios y).symm",
                  "    exact ⟨" + ", ".join(proofs) + "⟩"])
    _audit(lines, audits, "originalSensitivity")


def _render_cases(lines, audits, alternatives, target, attachments, shared, findings, raw, budget, case_driver, method_key):
    indexed = list(enumerate(alternatives.items()))
    materials, completed, bounded, first = {}, {}, {}, {}
    # Coverage can fail for a wider numerical reduction. Reconstruct its physical
    # predicate using the registered wrapper of a sibling with a complete projection.
    for i, (name, row) in sorted(indexed, key=lambda entry: entry[1][1]["attainable_upper_bound"] is None):
        budget.tick()
        pin, method = row["model_digest"], row[method_key]
        key = pin, method
        if row["attainable_upper_bound"] is None:
            j = bounded.get(pin)
            require(j is not None and findings[name]["result_kind"] == "unresolved", BINDING)
            code, claims, meta = case_driver.render_unbounded_case(
                i, j, materials[j], pin, target, method, attachments, row, budget,
                shared_documents=shared, evaluated=findings[name])
        elif key in completed:
            j = completed[key]
            require(row == indexed[j][1][1], BINDING)
            code, claims, meta = case_driver.reuse_case(i, j, materials[j], budget)
        else:
            code, claims, meta = case_driver.render_case(
                i, pin, target, method, attachments, row, budget, shared_documents=shared,
                evaluated=(findings[name], raw[name]))
            completed[key] = i
            bounded.setdefault(pin, i)
        lines.append(code.rstrip("\n"))
        audits.extend(claims)
        materials[i] = meta
    specs = []
    for i, (name, row) in indexed:
        meta = materials[i]
        anchor = first.setdefault(row["model_digest"], i)
        if anchor != i:
            code, claims = case_driver.render_equivalence(anchor, i, materials[anchor], meta, budget)
            lines.append(code.rstrip("\n"))
            audits.extend(claims)
        specs.append({"index": i, "name": name, "exact": meta["exact"], "bounded": row["attainable_upper_bound"] is not None,
                      "worlds": sorted(meta["world_indices"])})
    return specs, materials


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibrated_history_sensitivity"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    findings, raw = {}, {}
    result = calibrated_history_sensitivity.evaluate_source(selected.value, attachments, request, budget=budget,
                                                            findings=findings, raw_projections=raw)
    if result["result_kind"] == "unresolved":
        d = result["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    alternatives = result["alternatives"]
    require(list(alternatives) == sorted(findings) == sorted(raw) and len(alternatives) >= 2, BINDING)
    is_coupled = result["format"] == calibrated_history_sensitivity.COUPLED_RESULT
    if is_coupled:
        from . import coupled_calibration_native as coupled

        driver, method_key, imports = coupled.cases, "steps", coupled.cases.IMPORTS
    else:
        driver, method_key, imports = cases, "trajectory_reduction", (MODEL, cases.INVARIANT)
    lines = SourceLines(budget.limits.bytes)
    imports = dict.fromkeys((*imports, wire_document_native.MODULE, sets.DISCRIMINATION))
    lines.extend([*(f"import {module}" for module in imports),
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    audits = []
    shared = _documents(lines, audits, request, attachments, result, budget)
    specs, materials = _render_cases(lines, audits, alternatives, result["target_id"], attachments, shared,
                                     findings, raw, budget, driver, method_key)
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire SciCert.UQ"])
    if is_coupled:
        coupled.protocol(lines, audits, result)
        coupled.representations(lines, audits, result, budget)
    else:
        _protocol(lines, audits, result, alternatives, sorted(result["common_measurements"]))
    ages = joint._list(inverse._band(row["modeled_target_age_bounds"], budget) for row in alternatives.values())
    lines.append(f"def modeledAges : List (ℚ × ℚ) := {ages}")
    _checked(lines, audits, "commonStudy", "common requestValue originalValues = some modeledAges")
    for spec in specs:
        i = spec["index"]
        if is_coupled:
            coupled.link(lines, audits, i, materials[i])
        else:
            _link(lines, audits, i, materials[i])
    sets.render(lines, audits, specs, result, budget)
    witness = result["sensitivity_witness"]
    if witness is not None:
        indexes = {spec["name"]: spec["index"] for spec in specs}
        a, b = (indexes[witness[k]] for k in ("attainable_in", "excluded_in"))
        y = "(distinguishingValue : ℝ)"
        lines.extend([f"theorem originalDistinguishingTarget : physicalAt{a} requestValue originalValues {y} ∧",
                      f"    ¬ physicalAt{b} requestValue originalValues {y} :=",
                      f"  ⟨(agreesAt{a} _).mpr distinguishingTarget.1, "
                      f"fun h => distinguishingTarget.2.1 ((agreesAt{b} _).mp h)⟩"])
        _audit(lines, audits, "originalDistinguishingTarget")
    _original_claim(lines, audits, shared, result, len(specs))
    if is_coupled:
        coupled.conclusion(lines, audits, shared, result)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, result, selected.module_lock_sha256


def _chain_receipt(finding, audits):
    by_wrapper = finding.get("calibration_chains_by_wrapper")
    if by_wrapper is None:
        require("calibration_chains" not in finding, BINDING)
        return {}
    alternatives = finding["alternatives"]
    require(type(by_wrapper) is dict and set(by_wrapper) == {a["model_digest"] for a in alternatives.values()}, BINDING)
    coupled = finding["format"] == calibrated_history_sensitivity.COUPLED_RESULT
    if coupled:
        from . import coupled_history_native
        child = coupled_history_native.NAMESPACE
    else:
        child = inverse.NAMESPACE
    method = "steps" if coupled else "trajectory_reduction"
    checked, scopes, inventory = set(), set(), {}
    for i, (_, row) in enumerate(sorted(alternatives.items())):
        pin = row["model_digest"]
        key = (pin, row[method])
        # Equivalent methods share one original projection. An unresolved reduction can use
        # the other bounded reduction on the same registered wrapper.
        if row["attainable_upper_bound"] is None or key in scopes:
            continue
        scopes.add(key)
        scoped = by_wrapper[pin]
        inverse.chain_receipt({"calibration_chains": scoped}, audits, namespace=f"{NAMESPACE}.Case{i}.{child}")
        checked.add(pin)
        for curve, order in scoped.items():
            require(inventory.setdefault(curve, order) == order, BINDING)
    require(checked == by_wrapper.keys() and inventory and inventory == finding.get("calibration_chains"), BINDING)
    return {"original_calibration_chains_kernel_checked": True, "original_calibration_chains": inventory,
            "original_calibration_chains_by_wrapper": by_wrapper}


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    helpers = (cases, sets, physical, inverse, joint, union, calibrated_history_sensitivity, calibrated_proxy_history,
               affine_worlds, finite_world_measurements, forward_worlds, calibrated_history_projection, closed_intervals,
               affine_projection, affine_feasibility, continuous_forward, proxy_calibration, feasibility, projection,
               measures, inverse.calibrated_originals, evidence, measurement_inference, wire_document_native)
    modules, methods, fmt = MODULES, METHODS, FORMAT
    extra = {"within_wrapper_reduction_equivalence_kernel_checked": True}
    if finding["format"] == calibrated_history_sensitivity.COUPLED_RESULT:
        from . import coupled_calibration_native as coupled

        require(all(f"{NAMESPACE}.{name}" in audits for name in ("originalSensitivity", "originalSensitivityConclusion")),
                BINDING)
        modules, methods, additional_helpers = coupled.proof_dependencies()
        helpers = (*helpers, coupled, *additional_helpers)
        fmt = COUPLED_FORMAT
        extra = {"original_common_physical_model_kernel_checked": True,
                 "within_wrapper_mesh_equivalence_kernel_checked": True,
                 "coupled_physical_attainment_bounds_kernel_checked": True,
                 "any_alternative_exact_kernel_checked": finding["any_alternative"]["exact"],
                 "every_alternative_exact_kernel_checked": finding["every_alternative"]["exact"]}
        representation = coupled.representation_receipt(finding, audits)
        if representation:
            methods = [*methods, coupled.REPRESENTATION_THEOREM]
            extra.update(representation)
    extra.update(_chain_receipt(finding, audits))
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    return {"format": fmt, **extra, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native,
            "complete_alternative_roster_kernel_checked": True, "common_target_and_measurements_kernel_checked": True,
            "target_clock_ranges_kernel_checked": True, "original_alternative_target_bounds_kernel_checked": True,
            "some_and_every_alternative_bounds_kernel_checked": True, "sensitivity_conclusion_kernel_checked": True,
            "numerical_failure_diagnostics": ("host coupled ODE projection" if fmt == COUPLED_FORMAT else "host calibrated projection"),
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "empirical_qualification_established": False, "causal_identification_established": False}
