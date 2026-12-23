"""Tie coupled sensitivity bounds to whole-instrument choices and a common physical study."""
from . import calibrated_sensitivity_native as sensitivity, calibrated_sensitivity_sets as sets
from . import coupled_calibration_cases as cases, coupled_history_native as flow, joint_identification_native as joint
from ...core.errors import require
from ...evidence import coupled_calibration_sensitivity
from ...numerics.closed_intervals import endpoint


MODEL = "SciCert.UQ.CoupledCalibrationSensitivity"
REPRESENTATION_THEOREM = MODEL + ".checkedRepresentation_sound"
REPRESENTATION_FIELD = "calibration_representation_equivalences"


def proof_dependencies():
    modules = list(dict.fromkeys([*cases.MODULES, sets.DISCRIMINATION]))
    methods = list(dict.fromkeys([*cases.METHODS, *sets.METHODS, sensitivity.MODEL + ".align",
                                 MODEL + ".evaluationInputs_eq"]))
    return modules, methods, (cases, *cases.HELPERS, coupled_calibration_sensitivity)


def protocol(lines, audits, report):
    pin, target, physical = (joint._string(report[k]) for k in ("protocol_digest", "target_id", "physical_model"))
    alternatives = report["alternatives"]
    rows = joint._list(f"⟨{joint._string(name)},{joint._string(row['model_digest'])},{row['steps']},{physical}⟩"
                       for name, row in alternatives.items())
    lines.extend([
        f"def names : List String := {joint._list(map(joint._string, alternatives))}",
        f"def channels : List String := {joint._list(map(joint._string, sorted(report['common_measurements'])))}",
        f"def choices : List {MODEL}.Choice := {rows}",
        f"abbrev Materials := {MODEL}.Materials",
        f"def roster (r : Value) (docs : Materials) : Option (List {MODEL}.Choice) := do",
        f"  {MODEL}.choices r (← docs.lookup {pin}) {pin} {target} names",
        "def common (r : Value) (docs : Materials) : Option (List (ℚ × ℚ)) := do",
        f"  {MODEL}.sharedContext r (← docs.lookup {pin}) docs {pin} {target} names channels",
        "    targetReportValue measurementReportValue",
        "def selectedInputs (r : Value) (docs : Materials) (declared evaluation : Nat) :",
        "    Option (Value × Value × Materials) := do",
        "  let entries ← roster r docs", "  let c ← entries[declared]?", "  let e ← entries[evaluation]?",
        f"  let a ← {MODEL}.inputs docs {target} c", f"  let b ← {MODEL}.evaluationInputs docs {target} c e",
        "  let children := [(c.wrapper,b.wrapper),(c.physical,b.model)] ++ b.curves ++ b.readings ++ b.laws",
        "  return (a.request,b.request,children.mergeSort (fun x y => x.1 ≤ y.1))",
    ])
    sensitivity._checked(lines, audits, "registeredAlternatives", "roster requestValue originalValues = some choices")


def representations(lines, audits, report, budget):
    pairs = report.get(REPRESENTATION_FIELD, [])
    if not pairs:
        return
    target = joint._string(report["target_id"])
    indices = {}
    for index, row in enumerate(report["alternatives"].values()):
        indices.setdefault(row["model_digest"], index)
    lines.extend([
        "def selectedCalibrationPair (r : Value) (docs : Materials) (left right : Nat)",
        f"    (channel leftPin rightPin : String) : Option {MODEL}.TransferPair := do",
        "  let entries ← roster r docs",
        "  let a ← entries[left]?",
        "  let b ← entries[right]?",
        f"  {MODEL}.calibrationPair docs {target} a b channel leftPin rightPin",
    ])
    for index, pair in enumerate(pairs):
        left, right = (indices[pair[key]] for key in ("anchor_wrapper", "equivalent_wrapper"))
        require(list(pair["channels"]) == sorted(report["common_measurements"]), sensitivity.BINDING)
        for column, (name, channel) in enumerate(pair["channels"].items()):
            stem = f"calibrationRepresentation{index}_{column}"
            args = (name, channel["anchor_calibration"], channel["equivalent_calibration"])
            selected = f"selectedCalibrationPair requestValue originalValues {left} {right} " + " ".join(
                joint._string(arg) for arg in args)
            knots = joint._list(sensitivity.inverse._band(knot, budget) for knot in channel["canonical_knots"])
            radius = sensitivity.feasibility._rational(endpoint(channel["canonical_output_discrepancy"]), budget)
            lines.extend([
                f"def {stem}Pair : Option {MODEL}.TransferPair := {selected}",
                f"def {stem}Knots : List (ℚ × ℚ) := {knots}",
                f"def {stem}Radius : ℚ := {radius}",
            ])
            sensitivity._checked(lines, audits, stem + "Checked",
                                 f"{MODEL}.checkRepresentation {stem}Pair {stem}Knots {stem}Radius = true")
            lines.extend([
                f"theorem {stem} : {MODEL}.RepresentationInvariant {stem}Pair {stem}Knots {stem}Radius :=",
                f"  {REPRESENTATION_THEOREM} {stem}Checked",
            ])
            sensitivity._audit(lines, audits, stem)


def representation_receipt(report, audits):
    pairs = report.get(REPRESENTATION_FIELD, [])
    if not pairs:
        return {}
    for index, pair in enumerate(pairs):
        for column in range(len(pair["channels"])):
            stem = f"{sensitivity.NAMESPACE}.calibrationRepresentation{index}_{column}"
            require(stem in audits and stem + "Checked" in audits, sensitivity.BINDING)
    return {"original_calibration_representation_equivalences_kernel_checked": True}


def link(lines, audits, index, meta):
    # A numerical failure can borrow an admitted mesh only from the identical registered wrapper.
    # Both requests are reconstructed: the failed mesh remains identifiable in its own row.
    evaluator = meta["certified_index"]
    child = f"Case{index}.{flow.NAMESPACE}"
    selection = f"selectedInputs requestValue originalValues {index} {evaluator}"
    lines.extend([
        f"theorem adoptedAt{index} : {selection} =",
        f"    some ({child}.requestValue,{child}.physicsRequest,{child}.originalValues) := by rfl",
        f"def physicalAt{index} (r : Value) (docs : Materials) (y : ℝ) : Prop :=",
        f"  ∃ inputs, selectedInputs r docs {index} {evaluator} = some inputs ∧",
        f"    {child}.physicalSet inputs.2.1 inputs.2.2 true y",
        f"theorem agreesAt{index} (y : ℝ) : physicalAt{index} requestValue originalValues y ↔ fitAt{index} y := by",
        f"  unfold physicalAt{index}", f"  rw [adoptedAt{index}]",
        "  constructor", "  · rintro ⟨v,h,hy⟩", "    cases Option.some.inj h",
        f"    exact (originalFitAt{index} y).mp hy",
        f"  · intro h", f"    exact ⟨_,rfl,(originalFitAt{index} y).mpr h⟩",
    ])
    for theorem in (f"adoptedAt{index}", f"agreesAt{index}"):
        sensitivity._audit(lines, audits, theorem)


def conclusion(lines, audits, shared, report):
    """State the reported categorical comparison against its registered bytes and physical meanings."""
    status = report["sensitivity_status"]
    if status == "identical-attainable-sets":
        claim = (f"∀ y, {sets.UNION}.anyPhysical (physical req docs) y → "
                 f"{sets.MODULE}.allPhysical (physical req docs) y")
        proof = [
            "    intro y hy", f"    have eq := {sensitivity.MODEL}.align originalScenarios y",
            f"    obtain ⟨a,ha,h⟩ := ({sets.UNION}.possible_iff sensitivityScenarios y).mpr (eq.1.mp hy)",
            f"    apply eq.2.mpr", f"    apply ({sets.MODULE}.allPossible_iff sensitivityScenarios y).mp",
            "    intro b hb", "    exact (identicalPhysicalSets a b ha hb y).mp h",
        ]
    elif status == "demonstrated-difference":
        witness = report["sensitivity_witness"]
        names = list(report["alternatives"])
        a, b = (names.index(witness[k]) for k in ("attainable_in", "excluded_in"))
        claim = (f"physicalAt{a} req docs (distinguishingValue : ℝ) ∧ "
                 f"¬ physicalAt{b} req docs (distinguishingValue : ℝ)")
        proof = ["    exact originalDistinguishingTarget"]
    else:
        claim = (f"(∀ y, {sets.COVERS} y anyLower → {sets.COVERS} y everyUpper) ∧ anyUpper ≠ everyLower")
        proof = ["    exact ⟨noDistinguishingBound,inconclusiveBounds.2⟩"]
    witnesses = "".join(f"apply List.Forall₂.cons ⟨rfl,{stem}Valid⟩; " for stem, _ in shared.values())
    lines.extend([
        "theorem originalSensitivityConclusion : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        "    documentsMatch originalBytes docs ∧ roster req docs = some choices ∧",
        f"    common req docs = some modeledAges ∧ ({claim}) := by",
        "  refine ⟨requestValue,originalValues,requestValid,?_,registeredAlternatives,commonStudy,?_⟩",
        f"  · {witnesses}exact List.Forall₂.nil", "  ·", *proof,
    ])
    sensitivity._audit(lines, audits, "originalSensitivityConclusion")
