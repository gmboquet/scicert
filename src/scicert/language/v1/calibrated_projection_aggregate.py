"""Assemble the physical target union over the original study's named worlds."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import affine_projection_native
from . import joint_identification_native as joint
from . import proxy_calibration_native as calibration


MODULE = "SciCert.UQ.CalibratedWorldUnion"
METHODS = [f"{MODULE}.{method}" for method in
           ("union_encloses", "union_exact", "candidates_enclose", "candidates_exact")]
NAMESPACE = "SciCertCalibratedProjection"


def _every(proofs):
    return "".join(f"⟨{proof}, " for proof in proofs) + "True.intro" + "⟩" * len(proofs)


def render_union(lines, audits, namespace, phase, physical, world_specs, intervals, budget):
    """Lift each named world's physical projection to a normalized union."""
    budget.tick()
    exact = all(spec["exact"] for spec in world_specs)
    worlds, sound, attained = [], [], []
    for spec in world_specs:
        i = spec["index"]
        worlds.append(f"⟨{joint._string(spec['world_id'])}, {physical}{i}, {phase}Set{i}⟩")
        theorem = f"{phase}Range{i}"
        sound.append(f"fun y => ({theorem} y).mp" if spec["exact"] else theorem)
        if exact:
            attained.append(f"fun y => ({theorem} y).mpr")
    bands = joint._list(calibration._band(pair, budget) for pair in intervals)
    lines.append(f"def {phase}Worlds : List {MODULE}.World := {joint._list(worlds)}")
    lines.append(f"def {phase}Published : List (ℚ × ℚ) := {bands}")
    equality = f"{MODULE}.intervals {phase}Worlds = {phase}Published"
    lines.append(f"theorem {phase}Union : {equality} := " + kernel_decision(equality, "CALIBRATED_NATIVE_UNION"))
    lines.append(f"theorem {phase}Encloses : {MODULE}.Every {MODULE}.Encloses {phase}Worlds := {_every(sound)}")
    if exact:
        lines.append(f"theorem {phase}Attained : {MODULE}.Every {MODULE}.Attained {phase}Worlds := {_every(attained)}")
    implication = "↔" if exact else "→"
    union = f"{MODULE}.union_exact {phase}Encloses {phase}Attained" if exact else f"{MODULE}.union_encloses {phase}Encloses"
    lines.extend([f"theorem {phase}Projection (y : ℝ) : {MODULE}.possible {phase}Worlds y {implication}",
                  f"    {affine_projection_native.MODULE}.covers y {phase}Published := by",
                  f"  rw [← {phase}Union]", f"  exact {union} y"])
    for name in (phase + "Union", phase + "Projection"):
        lines.append(f"#print axioms {name}")
        audits.append(f"{namespace}.{name}")


def render(lines, audits, world_specs, finding, budget, *, namespace=NAMESPACE):
    exact = finding["result_kind"] == "exact-attainable-set"
    prior = "prior_target_intervals" if exact else "prior_target_enclosure_intervals"
    fitted = "identified_target_intervals" if exact else "target_enclosure_intervals"
    retained = "retained_worlds" if exact else "possibly_retained_worlds"
    names = [w["world_id"] for w in world_specs]
    require(names == sorted(finding["worlds"]) and names
            and exact == all(w["exact"] for w in world_specs), "CALIBRATED_NATIVE_WORLD_INVENTORY")

    def audit(name):
        lines.append(f"#print axioms {name}")
        audits.append(f"{namespace}.{name}")

    for phase, key, physical in (("prior", prior, "physicalPrior"), ("fit", fitted, "physicalFit")):
        render_union(lines, audits, namespace, phase, physical, world_specs, finding[key], budget)
    implication = "↔" if exact else "→"
    candidates = joint._list(map(joint._string, finding[retained]))
    listing = f"{MODULE}.candidates fitWorlds = {candidates}"
    lines.append(f"theorem retainedNames : {listing} := " + kernel_decision(listing, "CALIBRATED_NATIVE_RETAINED"))
    selection = f"{MODULE}.candidates_exact fitEncloses fitAttained" if exact else f"{MODULE}.candidates_enclose fitEncloses"
    lines.extend([f"theorem retainedWorlds (name : String) : {MODULE}.feasible fitWorlds name {implication}",
                  f"    name ∈ ({candidates} : List String) := by",
                  "  rw [← retainedNames]", f"  exact {selection} name"])
    audit("retainedNames")
    audit("retainedWorlds")

    intervals = finding[fitted]
    if not intervals:
        status = "empty-world-class"
        forward = "(fitProjection y).mp hy" if exact else "fitProjection y hy"
        lines.extend([f"theorem emptyFit (y : ℝ) (hy : {MODULE}.possible fitWorlds y) : False :=",
                      f"  {forward}"])
        audit("emptyFit")
    elif not exact:
        status = "outer-enclosure-model-conditional/v1"
    elif len(intervals) == 1 and intervals[0][0] == intervals[0][1]:
        status = "point-model-conditional/v1"
        value = f"(({calibration._band(intervals[0], budget)} : ℚ × ℚ).1 : ℝ)"
        projection = affine_projection_native.MODULE
        lines.extend([f"theorem pointFit (y : ℝ) : {MODULE}.possible fitWorlds y ↔ y = {value} := by",
                      f"  rw [fitProjection]", f"  simp only [fitPublished, {projection}.covers, {projection}.inside, or_false]",
                      "  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩"])
        audit("pointFit")
    else:
        status = "set-model-conditional/v1"
    require(finding["identification_status"] == status, "CALIBRATED_NATIVE_IDENTIFICATION_STATUS")
