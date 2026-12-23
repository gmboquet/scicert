"""Certify physical target brackets before conditioning on the original readings."""
from scicert.core.errors import require
from . import calibrated_projection_aggregate as union, calibrated_projection_native as physical
from . import coupled_attainment_native as fitted, coupled_conflict_native as conflict, joint_identification_native as joint


MODULE = "SciCert.UQ.CoupledHistoryPriorAttainment"
MODULES = [MODULE]
METHODS = [f"{MODULE}.{name}" for name in ("prior_bounds_sound", "prior_inhabited")]
BINDING = "COUPLED_HISTORY_PRIOR_ATTAINMENT_NATIVE_BINDING"


def _world(src, spec, branch):
    i, name = spec["index"], spec["world_id"]
    src.budget.tick()
    require(type(branch) is dict and branch.get("bands") == {}, BINDING)
    bounded = branch["attained_target_interval"]
    inner = [] if bounded is None else [bounded]
    outer_key = "prior_target_intervals" if spec["exact"] else "prior_target_enclosure_intervals"
    equal = inner == src.finding["worlds"][name][outer_key]
    b, lower, upper = f"priorBranch{i}", f"priorInnerSet{i}", f"priorSet{i}"
    src.lines.extend([
        f"def {b} : {fitted.MODULE}.Branch := {fitted._branch(src, (), branch)}",
        f"def {lower} : List (ℚ × ℚ) := {physical._bands(inner, src.budget)}",
    ])
    accepted = f"{MODULE}.priorBranchOK w {b} = true"
    extent = f"{upper} = [({b}.nominal.1 - w.target.radius, {b}.nominal.2 + w.target.radius)]"
    src.checked(f"priorEndpoints{i}", f"checkedWorld{i}.map (fun w => decide ({accepted} ∧ {extent})) = some true")
    src.checked(f"priorInnerInterval{i}", f"{fitted.MODULE}.intervals [{b}] = {lower}")
    if equal:
        src.checked(f"priorBoundsEqual{i}", f"{lower} = {upper}")
    attainable = f"(∀ y, {fitted.COVERS} y {lower} → w.realizable false y)"
    outer = f"w.project false priorTree{i} = some {upper}"
    terms = [accepted, extent, outer, "(∃ y, w.realizable false y)", attainable]
    facts = ["good", "extent", "outer", f"{MODULE}.prior_inhabited w {b} good", "lower"]
    if equal:
        terms.append(f"(∀ y, w.realizable false y ↔ {fitted.COVERS} y {upper})")
        facts.append(f"fun y => ⟨w.enclosed false priorTree{i} {upper} outer y, "
                     f"fun hy => lower y (priorBoundsEqual{i}.symm ▸ hy)⟩")
    world_type = f"{conflict.ORIGINALS}.World {len(src.axes)}"
    src.lines.extend([
        f"def priorAttainmentClaim{i} (w : {world_type}) : Prop := " + " ∧ ".join(terms),
        f"theorem priorPhysicalBracket{i} (w : {world_type}) (hw : checkedWorld{i} = some w) :",
        f"    {attainable} := by",
        f"  have info : {accepted} ∧ {extent} := by simpa [hw] using priorEndpoints{i}",
        f"  have ok : [{b}].all ({MODULE}.priorBranchOK w) = true := by simp [info.1]",
        "  intro y hy",
        f"  exact {MODULE}.prior_bounds_sound w [{b}] ok y (priorInnerInterval{i}.symm ▸ hy)",
        f"theorem priorWorldBound{i} (w : {world_type}) (hw : checkedWorld{i} = some w) :",
        f"    priorAttainmentClaim{i} w := by",
        f"  obtain ⟨good,extent⟩ : {accepted} ∧ {extent} := by simpa [hw] using priorEndpoints{i}",
        f"  have outer : {outer} := by simpa [priorChecked{i},hw] using priorCertificate{i}",
        f"  have lower := priorPhysicalBracket{i} w hw",
        "  exact ⟨" + ",".join(facts) + "⟩",
    ])
    decoded = f"recoverWorld r docs {joint._string(name)} {joint._string(src.laws[name])}"
    claim = f"(∃ w, {decoded} = some w ∧ priorAttainmentClaim{i} w)"
    original = claim.replace("recoverWorld r docs", "recoverWorld requestValue originalValues", 1)
    label = f"priorAttainmentOriginal{i}"
    src.lines.extend([
        f"theorem {label} : {original} := by",
        f"  cases hw : checkedWorld{i} with",
        f"  | none => have h := worldKind{i}; simp [hw] at h",
        f"  | some w => exact ⟨w,hw,priorWorldBound{i} w hw⟩",
        f"theorem priorLowerRange{i} (y : ℝ) (hy : {fitted.COVERS} y {lower}) : physicalPrior{i} y := by",
        f"  obtain ⟨w,hw,_⟩ := {label}",
        f"  exact ⟨w,hw,priorPhysicalBracket{i} w hw y hy⟩",
    ])
    src.audit(label)
    return label, claim


def render(src, specs):
    """Link every named original prior and the aggregate bracket to the request bytes."""
    by_world, report = src.finding["attainment_by_world"], src.finding["prior_target"]
    require(set(by_world) == set(src.laws) and [s["world_id"] for s in specs] == list(src.laws), BINDING)
    require(set(report) == {"attainable_lower_bound", "attainable_upper_bound", "exact"}
            and type(report["exact"]) is bool, BINDING)
    claims = [_world(src, s, by_world[s["world_id"]]["prior_branch"]) for s in specs]
    worlds = joint._list(f"⟨{joint._string(s['world_id'])},physicalPrior{s['index']},priorInnerSet{s['index']}⟩"
                         for s in specs)
    src.lines.extend([
        f"def priorInnerWorlds : List {union.MODULE}.World := {worlds}",
        f"def priorInner : List (ℚ × ℚ) := {physical._bands(report['attainable_lower_bound'], src.budget)}",
        f"def priorOuter : List (ℚ × ℚ) := {physical._bands(report['attainable_upper_bound'], src.budget)}",
    ])
    equality = f"decide (priorInner = priorOuter) = {str(report['exact']).lower()}"
    src.checked("priorBracketUnion", f"{union.MODULE}.intervals priorInnerWorlds = priorInner ∧ "
                f"priorPublished = priorOuter ∧ {equality}")
    evidence = union._every(f"priorLowerRange{s['index']}" for s in specs)
    source = "(priorOriginal y).mp hy" if all(s["exact"] for s in specs) else "priorOriginal y hy"
    src.lines.extend([
        f"theorem priorEveryInner : {union.MODULE}.Every {union.MODULE}.Attained priorInnerWorlds := {evidence}",
        f"theorem priorInnerPhysical (y : ℝ) (hy : {fitted.COVERS} y priorInner) :",
        "    physicalSet requestValue originalValues false y := by",
        f"  obtain ⟨w,hw,hit⟩ := ({union.MODULE}.covers_intervals priorInnerWorlds y).mp (priorBracketUnion.1.symm ▸ hy)",
        f"  exact ({union.MODULE}.possible_iff priorInnerWorlds y).mp",
        f"    ⟨w,hw,({union.MODULE}.Every.member priorEveryInner hw) y hit⟩",
        "theorem priorOuterPhysical (y : ℝ) (hy : physicalSet requestValue originalValues false y) :",
        f"    {fitted.COVERS} y priorOuter := priorBracketUnion.2.1 ▸ ({source})",
    ])
    physical_prior = "physicalSet r docs false y"
    terms = [equality, f"(∀ y, {fitted.COVERS} y priorInner → {physical_prior})",
             f"(∀ y, {physical_prior} → {fitted.COVERS} y priorOuter)"]
    proofs = ["priorBracketUnion.2.2", "priorInnerPhysical", "priorOuterPhysical"]
    if report["exact"]:
        terms.append(f"(∀ y, {physical_prior} ↔ {fitted.COVERS} y priorOuter)")
        proofs.append("fun y => ⟨priorOuterPhysical y, "
                      "fun hy => priorInnerPhysical y ((of_decide_eq_true priorBracketUnion.2.2).symm ▸ hy)⟩")
    claim = "(" + " ∧ ".join(terms) + ")"
    original = claim.replace("physicalSet r docs", "physicalSet requestValue originalValues")
    label = "originalPriorTarget"
    src.lines.append(f"theorem {label} : {original} := ⟨" + ",".join(proofs) + "⟩")
    src.audit(label)
    return [*claims, (label, claim)]
