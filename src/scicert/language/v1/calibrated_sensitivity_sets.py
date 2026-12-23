"""Certify target unions, intersections and distinguishing witnesses across registrations."""
from ...core.errors import require
from ...core.lean_source import kernel_decision
from ...evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from ...evidence import calibrated_history_sensitivity
from ...numerics import closed_intervals
from . import calibrated_projection_aggregate as aggregate, joint_identification_native as joint
from . import proxy_calibration_native as calibration
from .prospective_discrimination_native import MODULE as DISCRIMINATION


MODULE = "SciCert.UQ.CalibratedSensitivity"
NAMESPACE = "SciCertHistorySensitivity"
UNION = aggregate.MODULE
COVERS = projection.MODULE + ".covers"
METHODS = [MODULE + "." + method for method in ("covers_meet", "covers_intersection", "allPossible_iff",
                                                "union_attains", "intersection_encloses", "intersection_attains",
                                                "pool_upper", "pool_lower", "any_represented", "all_represented",
                                                "identical_by_representation", "identical_of_bounds")]
METHODS.extend([UNION + ".possible_iff", UNION + ".union_encloses", UNION + ".contained_sound",
                DISCRIMINATION + ".contains_iff", DISCRIMINATION + ".contains_sound"])
BINDING = "CALIBRATED_SENSITIVITY_NATIVE_SET_BINDING"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _decision(lines, audits, name, claim):
    lines.append(f"theorem {name} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, name)


def _bands(entries, budget):
    require(type(entries) is list, BINDING)
    return joint._list(calibration._band(p, budget) for p in entries)


def _physical_source(spec, value, proof):
    theorem = f"rangeAt{spec['index']} {value}"
    return f"({theorem}).mp {proof}" if spec["exact"] else f"{theorem} {proof}"


def _roster(lines, audits, specs, alternatives, budget):
    upper, lower, bounded, upper_proofs, lower_proofs = [], [], [], [], []
    for spec in specs:
        budget.tick()
        name, i = spec["name"], spec["index"]
        case = alternatives[name]
        low, high = case["attainable_lower_bound"], case["attainable_upper_bound"]
        require(type(low) is list and case["exact"] is (high is not None and low == high)
                and spec["bounded"] is (high is not None)
                and spec["exact"] is (case["result_kind"] == "exact-attainable-set")
                and case["verification_status"] != "RESOURCE_LIMIT", BINDING)
        low_wire = _bands(low, budget)
        checked = f"scenarioPublished{i}"
        upper_bands = f"setAt{i}" if spec["bounded"] else "[]"
        if spec["bounded"]:
            require(case["result_kind"] in ("exact-attainable-set", "outer-enclosure"), BINDING)
            _decision(lines, audits, checked, f"lowerAt{i} = {low_wire} ∧ setAt{i} = {_bands(high, budget)} ∧ "
                      f"decide (lowerAt{i} = setAt{i}) = {str(case['exact']).lower()}")
            bounded.append(f"scenarioUpper{i}")
            upper_proofs.append(f"fun y h => {_physical_source(spec, 'y', 'h')}")
        else:
            require(case["result_kind"] == "unresolved" and not low
                    and case["diagnostic"]["code"] == "UNRESOLVED_OBLIGATION", BINDING)
            _decision(lines, audits, checked, f"lowerAt{i} = []")
        if case["exact"]:
            theorem = f"scenarioTight{i}"
            lines.extend([
                f"theorem {theorem} (y : ℝ) : fitAt{i} y ↔ {COVERS} y setAt{i} := by",
                f"  have eq : lowerAt{i} = setAt{i} := of_decide_eq_true {checked}.2.2",
                f"  exact ⟨fun h => {_physical_source(spec, 'y', 'h')}, fun h => lowerRangeAt{i} y (eq.symm ▸ h)⟩",
            ])
            _audit(lines, audits, theorem)
        entry = joint._string(name)
        # An unbounded entry contributes its physical predicate to the named roster only.
        lines.extend([f"def scenarioUpper{i} : {UNION}.World := ⟨{entry},fitAt{i},{upper_bands}⟩",
                      f"def scenarioLower{i} : {UNION}.World := ⟨{entry},fitAt{i},lowerAt{i}⟩"])
        upper.append(f"scenarioUpper{i}")
        lower.append(f"scenarioLower{i}")
        lower_proofs.append(f"lowerRangeAt{i}")
    lines.extend([
        f"def sensitivityScenarios : List {UNION}.World := {joint._list(upper)}",
        f"def lowerScenarios : List {UNION}.World := {joint._list(lower)}",
        f"def boundedScenarios : List {UNION}.World := {joint._list(bounded)}",
        f"theorem upperScenariosSound : {UNION}.Every {UNION}.Encloses boundedScenarios := {aggregate._every(upper_proofs)}",
        f"theorem lowerScenariosSound : {UNION}.Every {UNION}.Attained lowerScenarios := {aggregate._every(lower_proofs)}",
    ])
    _audit(lines, audits, "upperScenariosSound")
    _audit(lines, audits, "lowerScenariosSound")


def _group(lines, audits, g, pin, members, group, budget):
    first = members[0]["index"]
    low, high = group["attainable_lower_bound"], group["attainable_upper_bound"]
    names = [s["name"] for s in members]
    require(names == group["alternatives"] and type(low) is list and type(high) is list
            and group["exact"] is (low == high), BINDING)
    literal = joint._string(pin)
    known, bounds, guarantees, enclosures = [], [], [], []
    for member in members:
        budget.tick()
        i = member["index"]
        known.append(f"scenarioLower{i}")
        attained = f"lowerRangeAt{i} y h"
        folded = "h"
        if first != i:
            equivalence = f"(sameFitAt{first}_{i} y)"
            attained = f"{equivalence}.mpr ({attained})"
            folded = f"({equivalence}.mp h)"
        guarantees.append(f"fun y h => {attained}")
        if member["bounded"]:
            bounds.append(f"scenarioUpper{i}")
            enclosures.append(f"fun y h => {_physical_source(member, 'y', folded)}")
    require(bounds, BINDING)
    lines.extend([
        f"def groupLowerMembers{g} : List {UNION}.World := {joint._list(known)}",
        f"def groupUpperMembers{g} : List {UNION}.World := {joint._list(bounds)}",
        f"def groupLower{g} : List (ℚ × ℚ) := {_bands(low, budget)}",
        f"def groupUpper{g} : List (ℚ × ℚ) := {_bands(high, budget)}",
    ])
    cert = f"groupBounds{g}"
    _decision(lines, audits, f"originalGroupNames{g}",
              f"((choices.filter (fun c => c.wrapper == {literal})).map (fun c => c.name)) = "
              f"groupLowerMembers{g}.map {UNION}.World.name")
    _decision(lines, audits, cert, f"{UNION}.intervals groupLowerMembers{g} = groupLower{g} ∧ "
              f"{MODULE}.intersection groupUpperMembers{g} = groupUpper{g} ∧ "
              f"decide (groupLower{g} = groupUpper{g}) = {str(group['exact']).lower()}")
    lines.extend([
        f"theorem groupLowerSound{g} (y : ℝ) : {COVERS} y groupLower{g} → fitAt{first} y := by",
        f"  have contributions : {UNION}.Every (fun w => ∀ y, {COVERS} y w.bands → fitAt{first} y) "
        f"groupLowerMembers{g} := {aggregate._every(guarantees)}",
        f"  rw [← {cert}.1]; exact {MODULE}.pool_lower contributions y",
        f"theorem groupUpperSound{g} (y : ℝ) : fitAt{first} y → {COVERS} y groupUpper{g} := by",
        f"  have contributions : {UNION}.Every (fun w => ∀ y, fitAt{first} y → {COVERS} y w.bands) "
        f"groupUpperMembers{g} := {aggregate._every(enclosures)}",
        f"  rw [← {cert}.2.1]; exact {MODULE}.pool_upper (ws := groupUpperMembers{g}) "
        "(by intro h; cases h) contributions y",
        f"def groupUpperEntry{g} : {UNION}.World := ⟨{literal},fitAt{first},groupUpper{g}⟩",
        f"def groupLowerEntry{g} : {UNION}.World := ⟨{literal},fitAt{first},groupLower{g}⟩",
    ])
    _audit(lines, audits, f"groupLowerSound{g}")
    _audit(lines, audits, f"groupUpperSound{g}")
    if group["exact"]:
        lines.extend([
            f"theorem groupTight{g} (y : ℝ) : fitAt{first} y ↔ {COVERS} y groupUpper{g} := by",
            f"  have eq : groupLower{g} = groupUpper{g} := of_decide_eq_true {cert}.2.2",
            f"  exact ⟨groupUpperSound{g} y,fun h => groupLowerSound{g} y (eq.symm ▸ h)⟩",
        ])
        _audit(lines, audits, f"groupTight{g}")


def _groups(lines, audits, specs, report, budget):
    alternatives, groups = report["alternatives"], report["physical_groups"]
    members = {}
    for s in specs:
        members.setdefault(alternatives[s["name"]]["model_digest"], []).append(s)
    require(members.keys() == groups.keys() and report["result_kind"] ==
            ("exact-attainable-set" if all(g["exact"] for g in groups.values()) else "outer-enclosure"), BINDING)
    towards_groups, towards_names = {}, []
    positions = {s["name"]: j for j, s in enumerate(specs)}
    for g, pin in enumerate(sorted(groups)):
        scenarios = members[pin]
        rep = scenarios[0]
        _group(lines, audits, g, pin, scenarios, groups[pin], budget)
        for s in scenarios:
            i, r = s["index"], rep["index"]
            iff = "fun _ => Iff.rfl" if i == r else f"fun y => (sameFitAt{r}_{i} y).symm"
            towards_groups[s["name"]] = (f"⟨groupUpperEntry{g},List.get_mem pooledUpperScenarios "
                                         f"⟨{g},by decide +kernel⟩,{iff}⟩")
        pos = positions[rep["name"]]
        towards_names.append(f"⟨scenarioUpper{rep['index']},List.get_mem sensitivityScenarios ⟨{pos},by decide +kernel⟩,"
                             "fun _ => Iff.rfl⟩")
    for side, prop in (("Upper", "Encloses"), ("Lower", "Attained")):
        entries = joint._list(f"group{side}Entry{g}" for g in range(len(groups)))
        proofs = aggregate._every([f"group{side}Sound{g}" for g in range(len(groups))])
        lines.extend([f"def pooled{side}Scenarios : List {UNION}.World := {entries}",
                      f"theorem pooled{side}Sound : {UNION}.Every {UNION}.{prop} pooled{side}Scenarios := {proofs}"])
        _audit(lines, audits, f"pooled{side}Sound")
    forward = aggregate._every([towards_groups[s["name"]] for s in specs])
    lines.extend([
        f"theorem namesToGroups : {MODULE}.Represented sensitivityScenarios pooledUpperScenarios := {forward}",
        f"theorem groupsToNames : {MODULE}.Represented pooledUpperScenarios sensitivityScenarios := "
        f"{aggregate._every(towards_names)}",
    ])
    _audit(lines, audits, "namesToGroups")
    _audit(lines, audits, "groupsToNames")


def _summary(lines, audits, name, enclosure, budget):
    union = name == "any"
    low, high = enclosure["attainable_lower_bound"], enclosure["attainable_upper_bound"]
    exact = enclosure["exact"]
    require(type(low) is list and type(high) is list and exact is (low == high), BINDING)
    lower, upper = f"{name}Lower", f"{name}Upper"
    operation = UNION + ".intervals" if union else MODULE + ".intersection"
    relation = UNION + ".possible" if union else MODULE + ".allPossible"
    upper_sound = UNION + ".union_encloses pooledUpperSound" if union else (
        MODULE + ".intersection_encloses (ws := pooledUpperScenarios) (by intro h; cases h) pooledUpperSound")
    lower_sound = MODULE + ".union_attains pooledLowerSound" if union else (
        MODULE + ".intersection_attains (ws := pooledLowerScenarios) (by intro h; cases h) pooledLowerSound")
    to_groups = MODULE + (".any_represented namesToGroups" if union else ".all_represented groupsToNames")
    to_names = MODULE + (".any_represented groupsToNames" if union else ".all_represented namesToGroups")
    lift = UNION + ".possible_iff" if union else MODULE + ".allPossible_iff"
    cert = f"{name}PublishedBounds"
    lines.extend([f"def {lower} : List (ℚ × ℚ) := {_bands(low, budget)}",
                  f"def {upper} : List (ℚ × ℚ) := {_bands(high, budget)}"])
    _decision(lines, audits, cert, f"{operation} pooledLowerScenarios = {lower} ∧ {operation} pooledUpperScenarios = {upper} ∧ "
              f"decide ({lower} = {upper}) = {str(exact).lower()}")
    lines.extend([
        f"theorem {name}UpperSound (y : ℝ) : {relation} sensitivityScenarios y → {COVERS} y {upper} := by",
        f"  intro h; rw [← {cert}.2.1]; exact {upper_sound} y ({to_groups} y h)",
        f"theorem {name}LowerSound (y : ℝ) (hy : {COVERS} y {lower}) : {relation} sensitivityScenarios y := by",
        f"  have cover : {COVERS} y ({operation} pooledLowerScenarios) := by rwa [{cert}.1]",
        f"  have physical := {lower_sound} y cover",
        f"  exact {to_names} y (({lift} pooledUpperScenarios y).mpr (({lift} pooledLowerScenarios y).mp physical))",
    ])
    theorem = f"{name}ScenarioRange"
    if exact:
        lines.extend([
            f"theorem {theorem} (y : ℝ) : {relation} sensitivityScenarios y ↔ {COVERS} y {upper} := by",
            f"  have eq : {lower} = {upper} := of_decide_eq_true {cert}.2.2",
            f"  exact ⟨{name}UpperSound y, fun h => {name}LowerSound y (eq.symm ▸ h)⟩",
        ])
    else:
        lines.append(f"theorem {theorem} (y : ℝ) : {relation} sensitivityScenarios y → {COVERS} y {upper} := {name}UpperSound y")
    for key in (name + "UpperSound", name + "LowerSound", theorem):
        _audit(lines, audits, key)


def _contrast(lines, audits, specs, report, budget):
    status, witness = report["sensitivity_status"], report["sensitivity_witness"]
    basis = report["sensitivity_basis"]
    if status == "demonstrated-difference":
        require(basis == "attainable-set-bounds" and type(witness) is dict
                and witness.keys() == {"value", "attainable_in", "excluded_in", "attaining_world"}, BINDING)
        a, b = witness["attainable_in"], witness["excluded_in"]
        by_name = {s["name"]: s for s in specs}
        require(a in by_name and b in by_name and a != b and by_name[a]["bounded"] and by_name[b]["bounded"]
                and report["alternatives"][a]["model_digest"] != report["alternatives"][b]["model_digest"], BINDING)
        attaining, excluded, w = by_name[a], by_name[b], witness["attaining_world"]
        worlds = sorted(attaining["worlds"])
        require(w in worlds, BINDING)
        i, j, k = attaining["index"], excluded["index"], worlds.index(w)
        value = feasibility._rational(closed_intervals.endpoint(witness["value"]), budget)
        if report["format"] == calibrated_history_sensitivity.COUPLED_RESULT:
            # A /2 lower bracket has a physical witness even in a partly enclosed world.
            lower = f"worldLowerAt{i}_{k}"
            proof = f"worldAttainedAt{i}_{k} (distinguishingValue : ℝ)"
            worlds_term = f"Case{i}.SciCertCoupledHistory.fitWorlds"
        else:
            lower = f"worldSetAt{i}_{k}"
            proof = f"(worldRangeAt{i}_{k} (distinguishingValue : ℝ)).mpr"
            worlds_term = f"Case{i}.SciCertCalibratedProjection.fitWorlds"
        lines.append(f"def distinguishingValue : ℚ := {value}")
        _decision(lines, audits, "distinguishingMembership",
                  f"{DISCRIMINATION}.contains distinguishingValue {lower} = true ∧ "
                  f"{DISCRIMINATION}.contains distinguishingValue setAt{j} = false")
        y = "(distinguishingValue : ℝ)"
        lines.extend([
            f"theorem distinguishingTarget : {MODULE}.namedFit {joint._string(a)} sensitivityScenarios {y} ∧",
            f"    (¬ {MODULE}.namedFit {joint._string(b)} sensitivityScenarios {y}) ∧",
            f"    ∃ world ∈ {worlds_term}, world.name = {joint._string(w)} ∧ world.possible {y} := by",
            f"  have world := {proof} ({DISCRIMINATION}.contains_sound distinguishingMembership.1)",
            f"  have miss : ¬ fitAt{j} {y} := by",
            "    intro h",
            f"    have member := ({DISCRIMINATION}.contains_iff distinguishingValue setAt{j}).mpr ({_physical_source(excluded, y, 'h')})",
            "    simp [distinguishingMembership.2] at member",
            f"  exact ⟨worldMemberAt{i}_{k} {y} world,miss,worldNamedAt{i}_{k} {y} world⟩",
        ])
        _audit(lines, audits, "distinguishingTarget")
        return
    require(witness is None, BINDING)
    if status == "identical-attainable-sets":
        if basis == "same-original-physical-wrapper":
            require(len(report["physical_groups"]) == 1, BINDING)
            equality = f"{MODULE}.identical_by_representation (g := groupUpperEntry0) namesToGroups"
        else:
            require(basis == "attainable-set-bounds" and len(report["physical_groups"]) > 1, BINDING)
            _decision(lines, audits, "allBoundsCoincide", "anyUpper = everyLower")
            equality = f"{MODULE}.identical_of_bounds anyUpperSound everyLowerSound allBoundsCoincide"
        lines.extend([
            f"theorem identicalPhysicalSets (a b : {UNION}.World) (ha : a ∈ sensitivityScenarios)",
            "    (hb : b ∈ sensitivityScenarios) (y : ℝ) : a.possible y ↔ b.possible y :=",
            f"  {equality} a b ha hb y",
        ])
        _audit(lines, audits, "identicalPhysicalSets")
        return
    require(status == basis == "inconclusive" and len(report["physical_groups"]) > 1, BINDING)
    _decision(lines, audits, "inconclusiveBounds",
              f"{UNION}.contained anyLower everyUpper = true ∧ anyUpper ≠ everyLower")
    lines.extend([
        f"theorem noDistinguishingBound (y : ℝ) (h : {COVERS} y anyLower) : {COVERS} y everyUpper :=",
        f"  {UNION}.contained_sound anyLower everyUpper inconclusiveBounds.1 y h",
    ])
    _audit(lines, audits, "noDistinguishingBound")


def render(lines, audits, specs, report, budget):
    alternatives = report["alternatives"]
    require(specs and [s["name"] for s in specs] == sorted(alternatives)
            and len({s["index"] for s in specs}) == len(specs)
            and all(type(s["index"]) is int and s["index"] >= 0 and type(s["exact"]) is bool
                    and type(s["bounded"]) is bool for s in specs), BINDING)
    _roster(lines, audits, specs, alternatives, budget)
    _groups(lines, audits, specs, report, budget)
    _summary(lines, audits, "any", report["any_alternative"], budget)
    _summary(lines, audits, "every", report["every_alternative"], budget)
    _contrast(lines, audits, specs, report, budget)
