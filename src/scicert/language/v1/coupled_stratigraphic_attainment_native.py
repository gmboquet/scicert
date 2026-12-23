"""Certify attained bounds and fit explanations on original dated ODE cells."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.numerics import closed_intervals

from . import calibrated_projection_aggregate as union
from . import calibrated_projection_native as physical
from . import coupled_attainment_native as attained
from . import coupled_prior_attainment_native as prior
from . import joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledStratigraphicAttainment"
ORIGINALS = "SciCert.UQ.CoupledStratigraphicOriginals"
MODULES = [*attained.MODULES, *prior.MODULES, MODULE]
METHODS = [*attained.METHODS, *prior.METHODS,
           *(f"{MODULE}.{method}" for method in ("ReadingWitness.sound", "paired", "summarize_sound", "FitInterpretation.conflict"))]
BINDING = "COUPLED_STRATIGRAPHIC_ATTAINMENT_NATIVE_BINDING"
COVERS = attained.COVERS


def _reading(src, name, item):
    require(set(item) == {"band_index", "point", "nominal_input"}, BINDING)
    return ("⟨" + ",".join((
        joint._string(name), attained._natural(item["band_index"]), attained._point(src, item["point"]),
        feasibility._rational(closed_intervals.endpoint(item["nominal_input"]), src.budget),
    )) + "⟩")


def _case(src, phase, index, archive, cell, world, raw, published, evidence, archive_exact):
    lines, budget = src.lines, src.budget
    stem = phase + str(index)
    original = stem + "Original"
    branches, lower = stem + "PhysicalBranches", stem + "Lower"
    check, proof = stem + "PhysicalWitnesses", stem + "LowerRange"
    conditioned = phase != "prior"
    require((raw is None) == (evidence is None), BINDING)

    published_readings, branch_data = {}, []
    if evidence is None:
        inner = []
    elif not conditioned:
        branch_data = [evidence["prior_branch"]]
        band = branch_data[0]["attained_target_interval"]
        inner = [] if band is None else [band]
    else:
        require(evidence["individual_witnesses"].keys() == set(src.channels), BINDING)
        published_readings = {name: item for name, item in sorted(evidence["individual_witnesses"].items())
                              if item is not None}
        branch_data = evidence["attained_branches"]
        inner = evidence["attainable_lower_bound"]
    ordered = (sorted(raw["channels"], key=lambda k: (len(raw["channels"][k]["nominal_bands"]), k))
               if conditioned and raw is not None else ())
    method = attained.MODULE if conditioned else prior.MODULE
    check_branch = "branchOK" if conditioned else "priorBranchOK"
    sound_range = "bounds_sound" if conditioned else "prior_bounds_sound"
    lines.extend([
        f"def {branches} : List {attained.MODULE}.Branch := "
        + joint._list(attained._branch(src, ordered, b) for b in branch_data),
        f"def {lower} : List (ℚ × ℚ) := {physical._bands(inner, budget)}",
    ])
    src.checked(stem + "LowerIntervals", f"{attained.MODULE}.intervals {branches} = {lower}")
    checked = f"{branches}.all ({method}.{check_branch} e.world) = true"
    src.checked(check, f"{original}.map (fun e => {branches}.all ({method}.{check_branch} e.world)) = some true")
    lines.extend([
        f"theorem {proof} (y : ℝ) (hy : {COVERS} y {lower}) : {ORIGINALS}.candidate {original} .{phase} y := by",
        f"  have witness := {check}",
        f"  cases hw : {original} with",
        "  | none => simp [hw] at witness",
        "  | some e =>",
        f"    have pass : {checked} := by simpa [hw] using witness",
        f"    have physical := {method}.{sound_range} e.world {branches} pass y ({stem}LowerIntervals.symm ▸ hy)",
        "    exact ⟨e,by first | exact hw | rfl,physical⟩",
    ])
    src.audit(proof)
    if not conditioned:
        return (lower, proof, None, None)
    readings = stem + "ReadingWitnesses"
    record = stem + "FitRecord"
    fact = stem + "FitEvidence"
    case_key = f"⟨{joint._string(archive)},{cell},{joint._string(world)}⟩"
    lines.extend([
        f"def {readings} : List {MODULE}.ReadingWitness := "
        + joint._list(_reading(src, name, item) for name, item in published_readings.items()),
        f"def {record} : {MODULE}.CellRecord := "
        f"⟨{case_key},{str(raw is not None).lower()},{stem}Bands,{str(bool(branch_data)).lower()},{readings}⟩",
    ])
    src.checked(stem + "FitKey", f"{original}.map (·.key) = some {record}.key")
    src.checked(stem + "InputChecks",
                f"{original}.map (fun e => {readings}.all (fun r => r.checked e.world)) = some true")
    if raw is None:
        src.checked(stem + "NoDatedPrior", f"{original}.bind (fun e => e.world.project false {stem}Tree) = some []")
    exact = archive_exact if published is None else published["result_kind"] == "exact-attainable-set"
    outer = f"({stem}Range y).mp candidate" if exact else f"{stem}Range y candidate"
    lines.extend([
        f"theorem {fact} : ∃ e, {original} = some e ∧ {MODULE}.CellSound .{phase} e {record} := by",
        f"  have names := {stem}FitKey",
        f"  cases hw : {original} with",
        "  | none => simp [hw] at names",
        "  | some e =>",
        f"    have key : e.key = {record}.key := by simpa [hw] using names",
        f"    have checkedReadings : {readings}.all (fun r => r.checked e.world) = true := by",
        f"      simpa [hw] using {stem}InputChecks",
        "    refine ⟨e,by first | exact hw | rfl,⟨key,?_,?_,?_,?_⟩⟩",
        "    · intro y hy",
        f"      have candidate : {ORIGINALS}.candidate {original} .{phase} y := ⟨e,hw,hy⟩",
        f"      exact {outer}",
    ])
    if branch_data:
        lines.extend([
            "    · intro _",
            f"      have pass : {checked} := by simpa [hw] using {check}",
            f"      exact {attained.MODULE}.inhabited e.world {branches} pass (by decide +kernel)",
        ])
    else:
        lines.append(f"    · simp [{record}]")
    if raw is None:
        lines.extend([
            "    · intro _ y hy",
            f"      have empty : e.world.project false {stem}Tree = some [] := by simpa [hw] using {stem}NoDatedPrior",
            f"      exact e.world.enclosed false {stem}Tree [] empty y hy",
        ])
    else:
        lines.append(f"    · simp [{record}]")
    lines.extend([
        "    · intro r used",
        f"      exact {MODULE}.ReadingWitness.sound (List.all_eq_true.mp checkedReadings r used)",
    ])
    src.audit(fact)
    return lower, proof, record, fact


def _world_claims(lines, sources, phase, groups, cases, finding):
    ctx = next(iter(sources.values()))
    recorded, checked = phase + "FitRecords", phase + "FitEvidence"
    source = f"{ORIGINALS}.orderedCases recovered .{phase}"
    lines.extend([
        f"def {recorded} : List {MODULE}.CellRecord := {joint._list(x[2] for x in cases)}",
        f"theorem {checked} : {MODULE}.atEach .{phase} (fun i => ({source})[i]?) {recorded} := "
        + union._every(x[3] for x in cases),
    ])
    ctx.checked(phase + "FitCount", f"({source}).length = {recorded}.length")
    paired = phase + "FitPaired"
    lines.append(f"theorem {paired} : List.Forall₂ ({MODULE}.CellSound .{phase}) ({source}) {recorded} := "
                 f"{MODULE}.paired {phase}FitCount {checked}")
    ctx.audit(paired)
    claims, references = [], {}
    for i, (archive, world, report) in enumerate(groups):
        src = sources[archive]
        readings = report["individual_witness_cells"]
        require(readings.keys() == set(src.channels), BINDING)
        named = joint._list(f"({joint._string(ch)},{'none' if cell is None else f'some {attained._natural(cell)}'})"
                            for ch, cell in sorted(readings.items()))
        selected = joint._list(attained._natural(cell) for cell in report["attained_cells"])
        possible = joint._list(attained._natural(cell) for cell in report["possible_cells"])
        expected = f"⟨{joint._string(report['status'])},{selected},{possible},{named}⟩"
        args = f"{joint._string(archive)} {joint._string(world)}"
        proposed = f"{phase}WorldFit{i}"
        claim = f"{phase}OriginalWorldFit{i}"
        lines.append(f"def {proposed} : {MODULE}.FitReport := {expected}")
        src.checked(proposed + "Summarized", f"{MODULE}.summarize {recorded} {args} "
                    f"{joint._list(joint._string(c) for c in sorted(src.channels))} = {proposed}")
        proposition = f"{MODULE}.FitInterpretation .{phase} ({source}) {args} {proposed}"
        lines.append(f"theorem {claim} : {proposition} := by")
        lines.append(f"  rw [← {proposed}Summarized]")
        lines.append(f"  exact {MODULE}.summarize_sound {paired} {args} _")
        src.audit(claim)
        references[archive, world] = (proposed, claim)
        claims.append((claim, proposition.replace("recovered", "(study r c ds ps)", 1)))
        if report["status"] == "individually-attainable-jointly-incompatible":
            conflict = f"{phase}OriginalJointConflict{i}"
            proposition = (f"{MODULE}.NamedConflict .{phase} ({source}) {args} "
                           f"({proposed}.readings.map Prod.fst)")
            lines.append(f"theorem {conflict} : {proposition} := "
                         f"{claim}.conflict (by decide +kernel) (by decide +kernel)")
            src.audit(conflict)
            claims.append((conflict, proposition.replace("recovered", "(study r c ds ps)", 1)))
    if "histories" in finding:
        report = finding["heldout_validation"] if phase == "withheld" else finding
        nodes = joint._list(f"({joint._string(a)},{phase}WorldFit{i}.status)" for i, (a, _, _) in enumerate(groups))
        lines.append(f"def {phase}Statuses : List (String × String) := {nodes}")
        seen = f"({phase}Statuses.filter (fun row => row.2 == \"attained\")).map Prod.fst |>.eraseDups"
        pending = (f"({phase}Statuses.filter (fun row => row.2 == \"unresolved\" && "
                   f"!({phase}Statuses.any fun a => a.1 == row.1 && a.2 == \"attained\"))).map Prod.fst |>.eraseDups")
        for suffix, actual, key in (("Witnessed", seen, "witnessed_archive_histories"),
                                    ("Undecided", pending, "unresolved_archive_histories")):
            label = phase + suffix
            expected = joint._list(joint._string(a) for a in report[key])
            src = next(iter(sources.values()))
            src.checked(label, f"({actual}) = {expected}")
            claims.append((label, f"(({actual}) = {expected})"))
    return claims, references


def emit_phase(lines, sources, phase, modes, finding, raw_modes, budget):
    """Prove the phase's whole target bracket and its named world fit evidence."""
    ctx = next(iter(sources.values()))
    fitted = phase != "prior"
    field = "conditioned_target" if fitted else "prior_target"
    cases, entries, groups = [], [], []
    for mode_index, (archive, mode) in enumerate(modes):
        report = mode["heldout_validation"] if phase == "withheld" else mode
        kind = mode["result_kind"] == "exact-attainable-set"
        witnesses = "world_witnesses" if kind else "relaxation_witnesses"
        raw_mode = raw_modes[archive]
        raw_cells = raw_mode["withheld" if phase == "withheld" else "fit"]
        archive_lowers, archive_outers = [], []
        for cell, (_, _, raw) in zip(report["cells"], raw_cells, strict=True):
            evidence = cell["attainment_by_world"]
            require(evidence.keys() == cell[witnesses].keys(), BINDING)
            for world, pin in sorted(raw_mode["worlds"].items()):
                budget.tick()
                item = _case(sources[archive], phase, len(entries), archive, cell["calibration_cell"],
                             world, raw.get(pin), cell[witnesses].get(world), evidence.get(world), kind)
                archive_outers.append(f"{phase}{len(entries)}Bands")
                entries.append(f"({joint._string(archive)},{item[0]})")
                archive_lowers.append(item[0])
                cases.append(item)
        if fitted:
            require(report["physical_fit_by_world"].keys() == raw_mode["worlds"].keys(), BINDING)
            groups.extend((archive, world, value) for world, value in sorted(report["physical_fit_by_world"].items()))
        bracket = report[field]
        lower = physical._bands(bracket["attainable_lower_bound"], budget)
        upper = physical._bands(bracket["attainable_upper_bound"], budget)
        ctx.checked(f"{phase}ArchiveBracket{mode_index}",
                    f"{projection.MODULE}.normalize ({joint._list(archive_lowers)}.flatten) = {lower} ∧ "
                    f"{projection.MODULE}.normalize ({joint._list(archive_outers)}.flatten) = {upper} ∧ "
                    f"decide (({lower} : List (ℚ × ℚ)) = {upper}) = {str(bracket['exact']).lower()}")
    report = finding["heldout_validation"] if phase == "withheld" else finding
    if phase == "withheld":
        require(report["prior_target"] == finding["conditioned_target"]
                and all(m["heldout_validation"]["prior_target"] == m["conditioned_target"] for _, m in modes), BINDING)
    bracket = report[field]
    lower = phase + "AttainedLower"
    upper = phase + "AttainableUpper"
    roster, model = phase + "LowerEntries", phase + "LowerWorlds"
    original_cases = f"{ORIGINALS}.orderedCases recovered .{phase}"
    lines.extend([
        f"def {roster} : List (String × List (ℚ × ℚ)) := {joint._list(entries)}",
        f"def {model} := {ORIGINALS}.plan recovered .{phase} {roster}",
        f"def {lower} : List (ℚ × ℚ) := {physical._bands(bracket['attainable_lower_bound'], budget)}",
        f"def {upper} : List (ℚ × ℚ) := {physical._bands(bracket['attainable_upper_bound'], budget)}",
    ])
    ctx.checked(phase + "LowerCount", f"({original_cases}).length = {roster}.length")
    equality = f"decide ({lower} = {upper}) = {str(bracket['exact']).lower()}"
    check = phase + "BracketUnion"
    ctx.checked(check, f"{union.MODULE}.intervals {model} = {lower} ∧ {phase}Set = {upper} ∧ {equality}")
    universal = phase + "EveryLower"
    lower_proof, upper_proof = phase + "OriginalLower", phase + "OriginalUpper"
    possible = f"{ORIGINALS}.originalPossible recovered .{phase} y"
    lines.extend([
        f"theorem {universal} : {union.MODULE}.Every {union.MODULE}.Attained {model} := "
        + union._every(x[1] for x in cases),
        f"theorem {lower_proof} (y : ℝ) (hit : {COVERS} y {lower}) : {possible} := by",
        f"  have inside := ({union.MODULE}.covers_intervals {model} y).mp ({check}.1.symm ▸ hit)",
        "  obtain ⟨w,used,hy⟩ := inside",
        f"  exact ({ORIGINALS}.possible_original_iff recovered .{phase} y).mp",
        f"    (({ORIGINALS}.plan_complete recovered .{phase} {roster} {phase}LowerCount y).mp",
        f"      ⟨w,used,({union.MODULE}.Every.member {universal} used) y hy⟩)",
        f"theorem {upper_proof} (y : ℝ) (hit : {possible}) : {COVERS} y {upper} := by",
        f"  have h := ({ORIGINALS}.possible_original_iff recovered .{phase} y).mpr hit",
        f"  rw [← {check}.2.1]",
        f"  exact ({phase}Projection y).mp h" if finding["result_kind"] == "exact-attainable-set" else
        f"  exact {phase}Projection y h",
    ])
    proposition = [equality, f"(∀ y, {COVERS} y {lower} → {possible})",
                   f"(∀ y, {possible} → {COVERS} y {upper})"]
    proofs = [f"{check}.2.2", lower_proof, upper_proof]
    if bracket["exact"]:
        proposition.append(f"(∀ y, {possible} ↔ {COVERS} y {upper})")
        proofs.append(f"fun y => ⟨{upper_proof} y,fun hy => "
                      f"{lower_proof} y ((of_decide_eq_true {check}.2.2).symm ▸ hy)⟩")
    result = phase + "OriginalBracket"
    claim = "(" + " ∧ ".join(proposition) + ")"
    lines.append(f"theorem {result} : {claim} := ⟨{','.join(proofs)}⟩")
    ctx.audit(result)
    world_claims, references = _world_claims(lines, sources, phase, groups, cases, finding) if fitted else ([], {})
    return [(result, claim.replace("recovered", "(study r c ds ps)")), *world_claims], references
