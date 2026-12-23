"""Bind coupled-history attainment certificates to the decoded original worlds."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.evidence import affine_projection_native as projection
from scicert.numerics import closed_intervals
from . import calibrated_projection_aggregate as union, calibrated_projection_native as physical
from . import coupled_conflict_native as conflict, joint_identification_native as joint


SAFE = "SciCert.UQ.CoupledHistoryAttainment"
MODULE = "SciCert.UQ.CoupledHistoryAttainedRange"
MODULES = ["SciCert.UQ.ProxyPrediction", SAFE, MODULE]
METHODS = [*(SAFE + "." + name for name in ("canonical_reduction_enclosed", "safe_compatible", "individual_witness",
                                             "branch_point_sound", "branch_compatible", "branch_convex")),
           *(MODULE + "." + name for name in ("branch_inhabited", "branch_attained", "bounds_sound", "inhabited"))]
BINDING = "COUPLED_HISTORY_ATTAINMENT_NATIVE_BINDING"
COVERS = projection.MODULE + ".covers"


def _preamble(src):
    # An absent witness certifies separation of the sufficient bands from the
    # nominal prior range. It supplies no physical exclusion of that instrument.
    src.lines.extend(f"""
open {conflict.ORIGINALS} (World Channel)
open {conflict.MODULE} (SensorOf nominalPrior disjoint assignment individual coherent all_individuals)
open {SAFE} (individualWitness individual_witness individual_exists safeBands)
inductive InputAttainment where
  | witnessed (index : Nat) (point : List ℚ) (value : ℚ)
  | missing (tree : {physical.TREE}.Tree) (extent : ℚ × ℚ)
def InputAttainment.present : InputAttainment → Bool
  | .witnessed .. => true
  | .missing .. => false
def checkInput {{n}} (w : World n) (c : SensorOf w) : InputAttainment → Bool
  | .witnessed j p q => individualWitness w c p j q
  | .missing tree e => decide (nominalPrior w c tree = some [e]) && disjoint e (safeBands c)
def inputFact {{n}} (w : World n) (c : SensorOf w) : InputAttainment → Prop
  | .witnessed j p q => individualWitness w c p j q = true ∧
      {feasibility.MODULE}.Fits n w.prior (assignment n p) ∧
      w.law.Physical w.h w.steps (assignment n p) (w.law.trajectory (assignment n p)) ∧
      c.compatible (assignment n p) (w.law.trajectory (assignment n p))
  | .missing tree e => nominalPrior w c tree = some [e] ∧ disjoint e (safeBands c) = true
theorem inputFact_of_check {{n}} (w : World n) (c : SensorOf w) (r : InputAttainment)
    (good : checkInput w c r = true) : inputFact w c r := by
  cases r with
  | witnessed j p q => exact ⟨good,individual_witness w c p j q good⟩
  | missing tree e => simpa [inputFact,checkInput] using good
abbrev NamedInput := String × InputAttainment
def checkInputs {{n}} (w : World n) : List (SensorOf w) → List NamedInput → Bool
  | [], [] => true
  | c::cs, a::rs => ((c.name == a.1) && checkInput w c a.2) && checkInputs w cs rs
  | _, _ => false
def originalInputs {{n}} (w : World n) (cs : List (SensorOf w)) (rs : List NamedInput) : Prop :=
  List.Forall₂ (fun (c : SensorOf w) (a : NamedInput) => c.name = a.1 ∧ inputFact w c a.2) cs rs
theorem originalInputs_of_check {{n}} (w : World n) (cs : List (SensorOf w)) (rs : List NamedInput)
    (good : checkInputs w cs rs = true) : originalInputs w cs rs := by
  induction cs generalizing rs with
  | nil => cases rs with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp [checkInputs] at good
  | cons c cs ih =>
    cases rs with
    | nil => simp [checkInputs] at good
    | cons a rs =>
      obtain ⟨⟨name,ok⟩,rest⟩ := (show (c.name = a.1 ∧ checkInput w c a.2 = true) ∧
        checkInputs w cs rs = true by simpa only [checkInputs,Bool.and_eq_true,beq_iff_eq] using good)
      exact List.Forall₂.cons ⟨name,inputFact_of_check w c a.2 ok⟩ (ih rs rest)
theorem witnessedInputs {{n}} (w : World n) (cs : List (SensorOf w)) (rs : List NamedInput)
    (records : originalInputs w cs rs) (present : rs.all (fun a => a.2.present) = true) :
    ∀ c ∈ cs, individual w c := by
  unfold originalInputs at records
  induction records with
  | nil => simp
  | @cons c a cs rs head tail ih =>
    obtain ⟨isPresent,others⟩ := (show a.2.present = true ∧ rs.all (fun row => row.2.present) = true by
      simpa only [List.all_cons,Bool.and_eq_true] using present)
    have fact := head.2
    have yes : individual w c := by
      cases h : a.2 with
      | missing tree e => simp [h,InputAttainment.present] at isPresent
      | witnessed j p q =>
        rw [h] at fact
        exact individual_exists w c p j q fact.1
    intro c' hc
    rcases List.mem_cons.mp hc with rfl | mem
    · exact yes
    · exact ih others _ mem
def certifiedFitStatus (bs : List {MODULE}.Branch) (outer : List (ℚ × ℚ)) (rs : List NamedInput) : String :=
  if !bs.isEmpty then "attained" else if !outer.isEmpty then "unresolved" else
    if rs.all (fun a => a.2.present) then "individually-attainable-jointly-incompatible" else "excluded"
""".strip().splitlines())


def _point(src, point):
    require(type(point) is dict and set(point) == set(src.axes), BINDING)
    return feasibility._numbers([closed_intervals.endpoint(point[k]) for k in src.axes], src.budget)


def _natural(index):
    require(type(index) is int and index >= 0, BINDING)
    return str(index)


def _branch(src, ordered, branch):
    require(set(branch) == {"bands", "lower_point", "upper_point", "nominal_target_range", "attained_target_interval"}
            and set(branch["bands"]) == set(ordered), BINDING)
    indices = joint._list(_natural(branch["bands"][k]) for k in ordered)
    points = [_point(src, branch[k]) for k in ("lower_point", "upper_point")]
    nominal = physical.inverse._band(branch["nominal_target_range"], src.budget)
    bounded = branch["attained_target_interval"]
    attained = "none" if bounded is None else "some " + physical.inverse._band(bounded, src.budget)
    return f"⟨{indices},{points[0]},{points[1]},{nominal},{attained}⟩"


def _readings(src, i, ordered, witnesses, raw):
    require(set(witnesses) == set(ordered), BINDING)
    for j, name in enumerate(ordered):
        src.budget.tick()
        record = witnesses[name]
        if record is None:
            prior = raw["channels"][name]["prior_projection"]
            bounds = [feasibility._rational(prior[k][0], src.budget) for k in ("lower", "upper")]
            value = f".missing sensorTree{i}_{j} ({','.join(bounds)})"
        else:
            require(set(record) == {"band_index", "point", "nominal_input"}, BINDING)
            val = feasibility._rational(closed_intervals.endpoint(record["nominal_input"]), src.budget)
            value = f".witnessed {_natural(record['band_index'])} {_point(src, record['point'])} ({val})"
        yield f"({joint._string(name)},{value})"


def _world(src, spec, report):
    i, name = spec["index"], spec["world_id"]
    pin = src.laws[name]
    raw = src.raw[pin][3]
    ordered = sorted(src.channels, key=lambda c: (len(raw["channels"][c]["nominal_bands"]), c))
    require(set(report) == {"prior_branch", "attained_branches", "attainable_lower_bound",
                            "individual_witnesses", "physical_fit_status"}, BINDING)
    bs, rs, inner = f"attainedBranches{i}", f"individualInputs{i}", f"attainedSet{i}"
    inputs = report["individual_witnesses"]
    src.lines.extend([
        f"def {bs} : List {MODULE}.Branch := {joint._list(_branch(src, ordered, b) for b in report['attained_branches'])}",
        f"def {rs} : List NamedInput := {joint._list(_readings(src, i, ordered, inputs, raw))}",
        f"def {inner} : List (ℚ × ℚ) := {physical._bands(report['attainable_lower_bound'], src.budget)}",
    ])
    fit_status = report["physical_fit_status"]
    require(fit_status in ("attained", "excluded", "individually-attainable-jointly-incompatible", "unresolved"), BINDING)
    good = f"{bs}.all ({MODULE}.branchOK w) = true"
    input_check = f"checkInputs w w.channels {rs} = true"
    checked = f"{good} ∧ {input_check}"
    src.checked(f"attainedEvidence{i}", f"checkedWorld{i}.map (fun w => decide ({checked})) = some true")
    numerical = [f"{MODULE}.intervals {bs} = {inner}",
                 f"certifiedFitStatus {bs} fitSet{i} {rs} = {joint._string(fit_status)}"]
    src.checked(f"attainedReport{i}", " ∧ ".join(numerical))
    terms = [good, f"originalInputs w w.channels {rs}", *numerical,
             f"w.project true fitTree{i} = some fitSet{i}", f"(∀ y, {COVERS} y {inner} → w.realizable true y)"]
    proofs = ["good", "inputs", f"attainedReport{i}.1", f"attainedReport{i}.2", "outer", "lower"]
    status_proof = []
    if fit_status == "attained":
        terms.append("coherent w")
        proofs.append(f"({conflict.MODULE}.coherent_iff w).mpr ({MODULE}.inhabited w {bs} good (by decide +kernel))")
    elif fit_status != "unresolved":
        terms.append("¬ coherent w")
        proofs.append(f"{conflict.MODULE}.joint_excluded w fitTree{i} outer")
        if fit_status == "individually-attainable-jointly-incompatible":
            terms.append("all_individuals w")
            proofs.append(f"witnessedInputs w w.channels {rs} inputs (by decide +kernel)")
    else:
        terms.append(f"({bs} = [] ∧ fitSet{i} ≠ [])")
        status_proof.append(f"  have unresolved : {terms[-1]} := by decide +kernel")
        proofs.append("unresolved")
    upper_key = "identified_target_intervals" if spec["exact"] else "target_enclosure_intervals"
    tight = report["attainable_lower_bound"] == src.finding["worlds"][name][upper_key]
    if tight:
        src.checked(f"attainedFitEqual{i}", f"{inner} = fitSet{i}")
        terms.append(f"(∀ y, w.realizable true y ↔ {COVERS} y fitSet{i})")
        proofs.append(f"fun y => ⟨w.enclosed true fitTree{i} fitSet{i} outer y,"
                      f"fun hy => lower y (attainedFitEqual{i}.symm ▸ hy)⟩")
    wtype = f"{conflict.ORIGINALS}.World {len(src.axes)}"
    src.lines.extend([
        f"def attainedWorldClaim{i} (w : {wtype}) : Prop := " + " ∧ ".join(terms),
        f"theorem attainedWorld{i} (w : {wtype}) (hw : checkedWorld{i} = some w) : attainedWorldClaim{i} w := by",
        f"  have both : {checked} := by simpa [hw] using attainedEvidence{i}",
        "  obtain ⟨good,inputOK⟩ := both",
        f"  have inputs := originalInputs_of_check w w.channels {rs} inputOK",
        f"  have outer : w.project true fitTree{i} = some fitSet{i} := by simpa [fitChecked{i},hw] using fitCertificate{i}",
        f"  have lower (y : ℝ) (hy : {COVERS} y {inner}) : w.realizable true y :=",
        f"    {MODULE}.bounds_sound w {bs} good y (attainedReport{i}.1.symm ▸ hy)",
        *status_proof, "  exact ⟨" + ",".join(proofs) + "⟩",
    ])
    src.audit(f"attainedWorld{i}")
    original = f"recoverWorld r docs {joint._string(name)} {joint._string(pin)}"
    claim = f"(∃ w, {original} = some w ∧ attainedWorldClaim{i} w)"
    label = f"attainedOriginal{i}"
    at_bytes = claim.replace("recoverWorld r docs", "recoverWorld requestValue originalValues", 1)
    src.lines.extend([
        f"theorem {label} : {at_bytes} := by", f"  cases hw : checkedWorld{i} with",
        f"  | none => have pass := worldKind{i}; simp [hw] at pass", f"  | some w => exact ⟨w,hw,attainedWorld{i} w hw⟩",
        f"theorem attainedRange{i} (y : ℝ) (hy : {COVERS} y {inner}) : physicalFit{i} y := by",
        f"  obtain ⟨w,hw,_⟩ := {label}", f"  change checkedWorld{i} = some w at hw",
        f"  have both : {checked} := by simpa [hw] using attainedEvidence{i}",
        f"  exact ⟨w,hw,{MODULE}.bounds_sound w {bs} both.1 y (attainedReport{i}.1.symm ▸ hy)⟩",
    ])
    src.audit(label)
    src.audit(f"attainedRange{i}")
    if tight:
        enclosure = f"(fitRange{i} y).mp" if spec["exact"] else f"fitRange{i} y"
        src.lines.extend([f"theorem attainedFitRange{i} (y : ℝ) : physicalFit{i} y ↔ {COVERS} y fitSet{i} :=",
                          f"  ⟨{enclosure},fun hy => attainedRange{i} y (attainedFitEqual{i}.symm ▸ hy)⟩"])
        src.audit(f"attainedFitRange{i}")
    return label, claim


def render(src, specs):
    """Return original-byte claims for each named world and the reported two-sided target bound."""
    by_world = src.finding["attainment_by_world"]
    require(set(by_world) == set(src.laws) and [s["world_id"] for s in specs] == list(src.laws), BINDING)
    _preamble(src)
    claims = [_world(src, spec, by_world[spec["world_id"]]) for spec in specs]
    published = src.finding["conditioned_target"]
    require(set(published) == {"attainable_lower_bound", "attainable_upper_bound", "exact"}
            and type(published["exact"]) is bool, BINDING)
    worlds = joint._list(f"⟨{joint._string(s['world_id'])},physicalFit{s['index']},attainedSet{s['index']}⟩" for s in specs)
    src.lines.extend([f"def attainedWorlds : List {union.MODULE}.World := {worlds}",
                      f"def attainedLower : List (ℚ × ℚ) := {physical._bands(published['attainable_lower_bound'], src.budget)}",
                      f"def attainedUpper : List (ℚ × ℚ) := {physical._bands(published['attainable_upper_bound'], src.budget)}"])
    exact = published["exact"]
    eq_test = f"decide (attainedLower = attainedUpper) = {str(exact).lower()}"
    src.checked("attainedUnion", f"{union.MODULE}.intervals attainedWorlds = attainedLower ∧ "
                f"fitPublished = attainedUpper ∧ {eq_test}")
    evidence = union._every(f"attainedRange{s['index']}" for s in specs)
    src.lines.extend([
        f"theorem everyAttained : {union.MODULE}.Every {union.MODULE}.Attained attainedWorlds := {evidence}",
        f"theorem lowerAttained (y : ℝ) (hy : {COVERS} y attainedLower) : physicalSet requestValue originalValues true y := by",
        f"  obtain ⟨w,hw,hit⟩ := ({union.MODULE}.covers_intervals attainedWorlds y).mp (attainedUnion.1.symm ▸ hy)",
        f"  exact ({union.MODULE}.possible_iff attainedWorlds y).mp ⟨w,hw,({union.MODULE}.Every.member everyAttained hw) y hit⟩",
        f"theorem conditionedEnclosed (y : ℝ) (hy : physicalSet requestValue originalValues true y) : {COVERS} y attainedUpper := by",
        f"  have source := ({union.MODULE}.possible_iff fitWorlds y).mpr hy",
        "  rw [← attainedUnion.2.1]",
        "  exact (fitProjection y).mp source" if all(s["exact"] for s in specs) else "  exact fitProjection y source",
    ])
    pt = "physicalSet r docs true y"
    terms = [eq_test, f"(∀ y, {COVERS} y attainedLower → {pt})", f"(∀ y, {pt} → {COVERS} y attainedUpper)"]
    facts = ["attainedUnion.2.2", "lowerAttained", "conditionedEnclosed"]
    if exact:
        terms.append(f"(∀ y, {pt} ↔ {COVERS} y attainedUpper)")
        facts.append("fun y => ⟨conditionedEnclosed y,fun hy => lowerAttained y ((of_decide_eq_true attainedUnion.2.2).symm ▸ hy)⟩")
    claim = "(" + " ∧ ".join(terms) + ")"
    label = "originalConditionedTarget"
    src.lines.append(f"theorem {label} : {claim.replace('physicalSet r docs', 'physicalSet requestValue originalValues')} := "
                     + "⟨" + ",".join(facts) + "⟩")
    for name in ("lowerAttained", "conditionedEnclosed", label):
        src.audit(name)
    return [*claims, (label, claim)]
