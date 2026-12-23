"""Date enclosures for the fitted trajectory and common calibrated epoch reading."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.evidence import coupled_guarded_epoch as evidence
from scicert.numerics.closed_intervals import endpoint
from . import calibrated_projection_native as projection
from . import coupled_guarded_observations_native as obs

MODULE = "SciCert.UQ.CoupledGuardedEpochChronology"
METHODS = [MODULE + "." + s for s in ("regions_sound", "original_joint_support", "roster_enclosed", "published")]
WITNESS_METHODS = [MODULE + "." + s for s in ("fitted_point_path", "witness_date")]
PROJECTION_METHODS = [MODULE + "." + name for name in ("checked_date_projection", "terminal_cover")]


def effective_window(finding, pin):
    if finding["format"] == evidence.READOUT_RESULT:
        return finding["acquisition_age_window_by_law"][pin]
    return finding["admissible_epoch_age_bounds"]


def projection_trees(lines, audits, j, report, certificate, budget, namespace, *, guard_limited):
    required = {"method", "tested_date_regions"}
    refined = "retained_date_regions" in report
    method = "outer-affine-date-projection/v1" if refined else "outer-affine-date-infeasibility/v1"
    require(report.keys() == (required | {"retained_date_regions"} if refined else required) and report["method"] == method,
            "GUARDED_EPOCH_DATE_PROJECTION_BINDING")
    prior, components = certificate
    regions, retained = report["tested_date_regions"], report.get("retained_date_regions", [])
    require(regions and len(regions) == len(components) and bool(retained) == refined,
            "GUARDED_EPOCH_DATE_PROJECTION_BINDING")
    trees = []
    for k, raw in enumerate(components):
        ordered = sorted(raw["channels"], key=lambda name: (len(raw["channels"][name]["nominal_bands"]), name))
        trees.append(projection._tree(lines, f"DateProjection{j}Band{k}", prior, raw, ordered, budget))
    name = f"testedDateRegions{j}"
    lines.extend([f"def {name} : List (ℚ × ℚ) := {obs._bands(regions, budget)}",
                  f"def refinedDateRegions{j} : List (ℚ × ℚ) := {obs._bands(retained, budget)}",
                  f"def dateProjectionTrees{j} : List {projection.TREE}.Tree := {obs.joint._list(trees)}"])
    age = f"lawAge{j}" if guard_limited else "acquisitionBounds"
    prop = (f"{MODULE}.regions {obs.T}.window.upper {obs.G}.responseLaw.rate {age} "
            f"before{j} jointIntervals = {name}")
    label = f"testedDatesReplayed{j}"
    obs._checked(lines, audits, label, prop, namespace)
    return prop, label


def condition_world(lines, audits, i, j, dimension, budget, *, namespace, epoch, params, excluded, guard_limited):
    check = (f"{obs.CHILD}.checkedWorld{i}.map (fun w => {MODULE}.checkDateProjection "
             f"w testedDateRegions{j} dateProjectionTrees{j}) = some (some refinedDateRegions{j})")
    label = f"datedProjectionTreesChecked{i}"
    obs._checked(lines, audits, label, check, namespace)
    t, g, root = obs.T, obs.G, obs.guarded.HIT
    world = f"{obs.guarded.passage.flow.ORIGINALS}.World {dimension}"
    ages = f"lawAge{j}" if guard_limited else "acquisitionBounds"
    age_proof = (f"lawAgeInside{i} w hw z Y path y x paired admitted" if guard_limited else
                 f"{MODULE}.activeDate_inside activeDateWindow (ageContains{i} w hw z path.1) admitted")
    lines.extend([
        f"theorem conditionedDateAt{i} (w : {world}) (hw : {t}.source{i} {obs.AT} = some w)",
        f"    (z : Fin {dimension} → ℝ) (Y : ℝ → Fin w.states.length → ℝ)",
        f"    (path : {root}.OriginalPaths w true z Y) (y x : ℝ) (paired : {epoch}.AtEpoch w {params} z Y y x)",
        f"    (admitted : datesAccept (w.targetProbe.age.value z)) (reading : {obs.MODULE}.AllReadings {obs.SCALE} sensors x) :",
        f"    {obs.AFFINE}.covers (w.targetProbe.age.value z) refinedDateRegions{j} := by",
        f"  have ok : {MODULE}.checkDateProjection w testedDateRegions{j} dateProjectionTrees{j} = some refinedDateRegions{j} := by",
        f"    have h : {obs.CHILD}.checkedWorld{i} = some w := hw",
        f"    exact Option.some.inj (by simpa [h] using {label})",
        f"  have age := {age_proof}",
        f"  have bounded := epochTerminalBound{i} w hw z Y path y x paired",
        f"  have diff := {epoch}.epoch_difference w {params} z Y y x paired",
        f"  have date := {MODULE}.regions_sound {t}.window.upper {g}.responseLaw.rate {ages}",
        f"    before{j} jointIntervals (w.targetProbe.age.value z) y x age bounded ((jointMeaning x).mpr reading) diff",
        f"  rw [testedDatesReplayed{j}] at date",
        f"  exact {MODULE}.checked_date_projection w _ _ ok z Y (({t}.originalPaths{i} w hw z Y).mpr path) date",
    ])
    obs._audit(lines, audits, f"conditionedDateAt{i}", namespace)
    post = f"{epoch}.Post (epochPair fit docs {i}) {obs.SCALE} sensors y"
    if excluded:
        claim, conclusion = f"∀ y, ¬ {post}", f"originalDateConflict{i}"
    else:
        claim, conclusion = f"∀ y, {post} → {obs.AFFINE}.covers y after{j}", f"refinedTerminalBound{i}"
    lines.extend([f"theorem {conclusion} : {claim.replace('fit docs',obs.AT)} := by",
                  "  rintro y ⟨x,⟨w,hw,z,Y,path,paired,admitted⟩,reading⟩",
                  f"  have age := conditionedDateAt{i} w hw z Y path y x paired admitted reading"])
    if excluded:
        lines.append("  exact age")
    else:
        lines.extend([
            f"  have bounded := epochTerminalBound{i} w hw z Y path y x paired",
            f"  have diff := {epoch}.epoch_difference w {params} z Y y x paired",
            f"  have cover := {MODULE}.terminal_cover {t}.window.upper {g}.responseLaw.rate refinedDateRegions{j}",
            "    jointIntervals (w.targetProbe.age.value z) y x age ((jointMeaning x).mpr reading) diff",
            f"  rw [← epochBranches{j}.2.1]",
            f"  exact (SciCert.UQ.CalibratedSensitivity.covers_meet y before{j} refinedTerminal{j}).mpr ⟨bounded,cover⟩",
        ])
    obs._audit(lines, audits, conclusion, namespace)
    return [(check, label), (claim, conclusion)]


def point_witness(lines, audits, i, j, witness, axes, original_bands, target, budget, *, namespace, epoch, params,
                  isolated=False):
    """Replay one dated fit at the exact nuisance point named in the finding."""
    code = "GUARDED_EPOCH_ACQUISITION_WITNESS_BINDING"
    require(type(witness) is dict and witness.keys() - {"guard_endpoint"} == {"age", "point", "branches", "hit_by"}, code)
    local_hit = "guard_endpoint" in witness
    if local_hit:
        endpoint_record = witness["guard_endpoint"]
        require(type(endpoint_record) is dict and endpoint_record.keys() == {"row", "side"}
                and type(endpoint_record["row"]) is int and endpoint_record["row"] >= 0
                and endpoint_record["side"] in ("start", "end"), code)
    require(witness["point"].keys() == set(axes) and witness["branches"].keys() == original_bands.keys(), code)
    ordered = sorted(original_bands, key=lambda name: (len(original_bands[name]["nominal_bands"]), name))
    require(all(type(value) is int and value >= 0 for value in witness["branches"].values()), code)
    p, indices, age, hit = (f"{stem}{i}" for stem in ("acquisitionPoint", "acquisitionIndices", "acquisitionAge", "acquisitionHit"))
    dimension = len(axes)
    t, g, at, aff, sensor, scale = obs.T, obs.G, obs.AT, obs.AFFINE, obs.MODULE, obs.SCALE
    root = obs.guarded.HIT
    safe = "SciCert.UQ.CoupledHistoryAttainment"
    wtype = f"{obs.guarded.passage.flow.ORIGINALS}.World {dimension}"
    z = f"(SciCert.UQ.CoupledHistoryConflict.assignment {dimension} {p})"
    lines.extend([
        f"def {p} : List ℚ := {feasibility._numbers([endpoint(witness['point'][axis]) for axis in axes], budget)}",
        f"def {indices} : List Nat := {obs.joint._list(str(witness['branches'][name]) for name in ordered)}",
        f"def {age} : ℚ := {obs.polygon._q(witness['age'], budget)}",
        f"def {hit} : ℚ := {obs.polygon._q(witness['hit_by'], budget)}",
        f"def acquisitionPointShift{i} := {g}.responseLaw.rate * ({t}.window.upper - {age})",
    ])
    assignment_ok = (f"(w.channels.map fun c => c.name) = {obs.joint._list(map(obs.joint._string, ordered))} ∧ "
                     f"{safe}.branchPointOK w {indices} {p} = true ∧ "
                     f"SciCert.UQ.WindowEvent.atPoint {dimension} w.targetProbe.age.base w.targetProbe.age.coefficients {p} = {age}")
    actual_check = f"{obs.CHILD}.checkedWorld{i}.map (fun w => decide ({assignment_ok})) = some true"
    guard_time = f"{t}.window.lower ≤ {hit}" if local_hit else f"hitBy{j} = {hit}"
    clock_check = (f"acquisitionBounds.1 ≤ {age} ∧ {age} ≤ acquisitionBounds.2 ∧ {guard_time} ∧ "
                   f"{hit} ≤ {age} ∧ {age} ≤ {t}.window.upper")
    shift = f"(acquisitionPointShift{i},acquisitionPointShift{i})"
    guaranteed = f"({epoch}.guaranteed {shift} jointIntervals)"
    terminal_regions = f"before{j}"
    covered = f"SciCert.UQ.CalibratedSensitivity.meet {terminal_regions} {guaranteed}"
    readings_check = f"{covered} = {terminal_regions}"
    checks = [(actual_check, f"pointFitsOriginal{i}"), (clock_check, f"pointClock{i}"), (readings_check, f"pointReadings{i}")]
    if local_hit:
        right = "true" if endpoint_record["side"] == "end" else "false"
        endpoint_check = (f"{MODULE}.endpointPointOK w {t}.above {t}.threshold {t}.rows{j} "
                          f"{endpoint_record['row']} {right} {hit} {p}")
        actual_guard = f"{obs.CHILD}.checkedWorld{i}.map (fun w => {endpoint_check}) = some true"
        checks.append((actual_guard, f"pointHitOriginal{i}"))
    for claim, label in checks:
        obs._checked(lines, audits, label, claim, namespace)
    meaning = (f"∃ w : {wtype}, {t}.source{i} fit docs = some w ∧ ∃ Y y x, {root}.OriginalPaths w true {z} Y ∧ "
               f"{epoch}.AtEpoch w {params} {z} Y y x ∧ datesAccept ({age} : ℝ) ∧ "
               f"{sensor}.AllReadings {scale} sensors x ∧ w.targetProbe.age.value {z} = ({age} : ℝ)")
    admit = (f"{obs.guarded.passage.worlds.WINDOW}.admitted w {t}.window = true ∧ "
             f"(w.states.get w.targetProbe.state).name = {obs.joint._string(target)}")
    mesh = (f"{root}.rowsOK w {t}.window {t}.above {t}.threshold {t}.rows{j} = true ∧ "
            f"{obs.guarded.passage.ORIGINALS}.checkedEndpoints w {t}.rows{j} {t}.points{j} = true")
    support = "SciCert.UQ.ProxyCalibration.inside"
    label = f"conditionedDateWitness{i}"
    lines.extend([
        f"theorem {label} : {meaning.replace('fit docs', at)} := by",
        f"  obtain ⟨w,hw,_⟩ := {t}.originalWorld{i}",
        f"  have ok : {assignment_ok} := by simpa [hw] using pointFitsOriginal{i}",
        f"  have data : ({admit}) ∧ ({mesh}) := by simpa [hw] using {t}.meshChecked{i}",
        f"  let z := {z}",
        "  let Y := w.law.trajectory z",
        f"  have original : {root}.OriginalPaths w true z Y := {MODULE}.fitted_point_path w {t}.window {p} {indices} data.1.1 ok.2.1",
        f"  have exactDate : w.targetProbe.age.value z = ({age} : ℝ) := {MODULE}.witness_date w {p} {age} ok.2.2",
        f"  have time : {support} acquisitionBounds ({age} : ℝ) :=",
        f"    ⟨by exact_mod_cast pointClock{i}.1,by exact_mod_cast pointClock{i}.2.1⟩",
        f"  have dated := ({MODULE}.dateWindow_iff epochBounds readingDates _).mp ⟨acquisitionBounds,activeDateWindow,time⟩",
        f"  have paths := ({t}.originalPaths{i} w hw z Y).mpr original",
    ])
    if local_hit:
        lines.extend([
            f"  have reached : {endpoint_check} = true := by simpa [hw] using pointHitOriginal{i}",
            f"  obtain ⟨u,first,early⟩ := {MODULE}.fitted_endpoint_hit w {t}.window {t}.above {t}.threshold "
            f"{t}.rows{j} {endpoint_record['row']} {right} {hit} {p} Y data.1.1 data.2.1 paths reached",
        ])
    else:
        lines.extend([
            f"  have bounds := {obs.guarded.passage.ORIGINALS}.endpoints_sound w {t}.rows{j} {t}.points{j} data.2.2",
            f"  have hits := {root}.world_sound w {t}.window {t}.above {t}.threshold true {t}.rows{j} data.1.1 data.2.1 bounds",
            f"  obtain ⟨u,first,withinLaw⟩ := hits.hitBy hitBy{j} registeredRoot{j}.1 z Y paths",
            f"  have early : u ≤ ({hit} : ℝ) := by simpa only [pointClock{i}.2.2.1] using withinLaw",
        ])
    lines.extend([
        f"  rw [{t}.guardScale] at first",
        f"  have beforeDate : ({hit} : ℝ) ≤ w.targetProbe.age.value z := by",
        f"    have realBound : ({hit} : ℝ) ≤ ({age} : ℝ) := by exact_mod_cast pointClock{i}.2.2.2.1",
        "    simpa only [exactDate] using realBound",
        f"  have beforeEnd : w.targetProbe.age.value z ≤ {t}.window.upper := by",
        f"    have bound : ({age} : ℝ) ≤ ({t}.window.upper : ℝ) := by exact_mod_cast pointClock{i}.2.2.2.2",
        "    simpa only [exactDate] using bound",
        f"  obtain ⟨y,terminal⟩ := ({g}.branchSound{i} w hw).existsTerminal z Y paths",
        f"  obtain ⟨x,paired⟩ := {epoch}.hit_epoch_at w {params} z Y y terminal ⟨u,first,early.trans beforeDate⟩ beforeEnd",
        f"  have terminalCover := epochTerminalBound{i} w hw z Y original y x paired",
        f"  have overlap : {aff}.covers y ({covered}) := pointReadings{i}.symm ▸ terminalCover",
        f"  have acceptedTerminal := ((SciCert.UQ.CalibratedSensitivity.covers_meet y {terminal_regions} {guaranteed}).mp overlap).2",
        f"  have atShift : {support} {shift} (y-x) := by",
        f"    rw [{epoch}.epoch_difference w {params} z Y y x paired,exactDate]",
        f"    simp [{support},acquisitionPointShift{i},Rat.cast_mul,Rat.cast_sub]",
        f"  have reading := (jointMeaning x).mp ({epoch}.guaranteed_sound {shift} jointIntervals acceptedTerminal atShift)",
        "  exact ⟨w,hw,Y,y,x,original,paired,dated.2,reading,exactDate⟩",
    ])
    obs._audit(lines, audits, label, namespace)
    if not isolated:
        lines.extend([
            f"theorem datedPointOccupied{i} : ∃ y, {epoch}.Post (epochPair {at} {i}) {scale} sensors y := by",
            f"  obtain ⟨w,hw,Y,y,x,path,paired,admitted,reading,exactDate⟩ := {label}",
            f"  refine ⟨y,x,⟨w,hw,{z},Y,path,paired,?_⟩,reading⟩",
            "  rw [exactDate]; exact admitted",
        ])
        obs._audit(lines, audits, f"datedPointOccupied{i}", namespace)
    return [*checks, (meaning, label)]


def _published(lines, audits, suffix, fit, regions, row, budget, namespace, *, projection="acquisition_age", name="publishedDates"):
    value, hull = row[projection + "_regions"], row[projection + "_bounds"]
    require((value is None) == (hull is None) == (row["fit_status"] != "inhabited"),
            "GUARDED_EPOCH_ACQUISITION_DATE_BINDING")
    bands = obs.polygon._optional(value, lambda bs: obs._bands(bs, budget))
    interval = obs._optional_bounds(hull, budget)
    claim = f"{obs.MODULE}.publishedRegions {fit} {regions} = {bands} ∧ {obs.MODULE}.publishedHull {fit} {regions} = {interval}"
    label = f"{name}{suffix}"
    obs._checked(lines, audits, label, claim, namespace)
    return claim, label


def _location(lines, audits, suffix, fit, regions, actual, bound, namespace, *, name="dateLocation"):
    stmt = (f"∀ a, {actual} → (∀ bs, {obs.MODULE}.publishedRegions {fit} {regions} = some bs → {obs.AFFINE}.covers a bs) ∧ "
            f"(∀ b, {obs.MODULE}.publishedHull {fit} {regions} = some b → SciCert.UQ.ProxyCalibration.inside b a)")
    label = f"{name}{suffix}"
    lines.append(f"theorem {label} : {stmt.replace('fit docs',obs.AT)} := fun a h => {MODULE}.published {fit} {regions} a ({bound} a h)")
    obs._audit(lines, audits, label, namespace)
    return stmt, label


def emit(lines, audits, finding, laws, dimension, budget, *, namespace, epoch, params, dated=False):
    support = finding["joint_acquisition_support"]
    require(finding["acquisition_age_regions_by_law"].keys() == support["terminal_cover_by_law"].keys() == laws.keys()
            and support["time_datum"] == finding["time_datum"] and support["semantics"] == "outer-enclosure",
            "GUARDED_EPOCH_ACQUISITION_DATE_BINDING")
    t, g, at, aff, sensors = obs.T, obs.G, obs.AT, obs.AFFINE, obs.MODULE
    roster = sorted(finding["worlds"])
    guard_limited = finding["format"] == evidence.READOUT_RESULT
    exclusions = finding.get("acquisition_date_exclusions_by_law", {})
    refinements = finding.get("acquisition_date_refinements_by_law", {})
    world = f"{obs.guarded.passage.flow.ORIGINALS}.World {dimension}"
    lines.extend([f"def pairedEnd : ℚ := {obs.polygon._q(support['window_end'], budget)}",
                  f"def pairedRate : ℚ := {obs.polygon._q(support['rate_per_second'], budget)}"])
    clock_claim = (f"{t}.window.datum = {obs.joint._string(support['time_datum'])} ∧ "
                   f"{t}.window.upper = pairedEnd ∧ {g}.responseLaw.rate = pairedRate")
    obs._checked(lines, audits, "publishedJointClock", clock_claim, namespace)
    proofs = [(clock_claim, "publishedJointClock")]
    for pin, j in laws.items():
        regions = obs._bands(finding["acquisition_age_regions_by_law"][pin], budget)
        cover = obs._bands(support["terminal_cover_by_law"][pin], budget)
        lines.extend([f"def dateRegions{j} : List (ℚ × ℚ) := {regions}",
                      f"def pairedTerminals{j} : List (ℚ × ℚ) := {cover}"])
        earlier = f"before{j} = pairedTerminals{j}"
        cover_label = f"publishedJointTerminalCover{j}"
        obs._checked(lines, audits, cover_label, earlier, namespace)
        proofs.append((earlier, cover_label))
        age = f"lawAge{j}" if guard_limited else "acquisitionBounds" if dated else "epochBounds"
        calculation = f"{MODULE}.regions {t}.window.upper {g}.responseLaw.rate {age} before{j} jointIntervals"
        if guard_limited and effective_window(finding, pin) is None:
            calculation = f"(if lawDates{j}.isSome then {calculation} else [])"
        elif dated and effective_window(finding, pin) is None:
            calculation = f"(if admittedDates.isSome then {calculation} else [])"
        if pin in exclusions:
            prop = f"dateRegions{j} = []"
        else:
            expected = f"refinedDateRegions{j}" if pin in refinements else calculation
            prop = f"{expected} = dateRegions{j}"
        label = f"originalDateRegions{j}"
        obs._checked(lines, audits, label, prop, namespace)
        proofs.append((prop, label))
    lines.append(f"def acquiredPair (fit : Value) (docs : {obs.CHILD}.Materials) : Nat → ℝ → ℝ → Prop")
    constraint = "datesAccept (w.targetProbe.age.value z) ∧ " if dated else ""
    for i in range(len(roster)):
        lines.append(f"  | {i}, a, y => ∃ w : {world}, {t}.source{i} fit docs = some w ∧ ∃ z Y x, "
                     f"{obs.guarded.HIT}.OriginalPaths w true z Y ∧ {epoch}.AtEpoch w {params} z Y y x ∧ "
                     f"{constraint}{sensors}.AllReadings {obs.SCALE} sensors x ∧ w.targetProbe.age.value z = a")
    lines.extend(["  | _, _, _ => False",
                  f"def acquiredAt (fit : Value) (docs : {obs.CHILD}.Materials) (i : Nat) (a : ℝ) : Prop :=",
                  "  ∃ y, acquiredPair fit docs i a y"])
    for i, name in enumerate(roster):
        row = finding["worlds"][name]
        pin = row["dynamics"]
        j = laws[pin]
        age = f"lawAge{j}" if guard_limited else "acquisitionBounds" if dated else "epochBounds"
        no_dates = dated and effective_window(finding, pin) is None
        excluded = pin in exclusions
        refined = pin in refinements
        lines.append(f"def dateView{i} : {sensors}.View := ⟨view{i}.fit,dateRegions{j}⟩")
        paired = (f"∀ a y, acquiredPair fit docs {i} a y → " + ("False" if no_dates or excluded else
                  f"{MODULE}.JointSupport pairedEnd pairedRate {age} pairedTerminals{j} jointIntervals a y"))
        if refined:
            paired += f" ∧ {aff}.covers a dateRegions{j}"
        joint_label = f"jointAcquisitionSupport{i}"
        date_arg = "admitted," if dated else ""
        pair_suffix = ",admitted" if dated else ""
        lines.extend([f"theorem {joint_label} : {paired.replace('fit docs',at)} := by",
                      f"  rintro a y ⟨w,hw,z,Y,x,path,pair,{date_arg}accepted,date⟩"])
        if no_dates:
            lines.append(f"  exact emptyDates{i} y x ⟨w,hw,z,Y,path,pair,admitted⟩")
        elif excluded:
            lines.append(f"  exact originalDateConflict{i} y ⟨x,⟨w,hw,z,Y,path,pair,admitted⟩,accepted⟩")
        else:
            lines.extend([f"  have covered := epochTerminalBound{i} w hw z Y path y x pair",
                          "  have ne : sensors ≠ [] := by intro h; have ok := originalSharedCalibration.2; simp [h] at ok"])
            if dated:
                age_proof = (f"lawAgeInside{i} w hw z Y path y x pair admitted" if guard_limited else
                             f"{MODULE}.activeDate_inside activeDateWindow (ageContains{i} w hw z path.1) admitted")
                lines.extend([f"  have h := {age_proof}",
                              f"  have b := {MODULE}.joint_support_at w {params} {age} sensors before{j}",
                              f"    originalSharedCalibration.1 ne {t}.positiveScale z Y h y x pair accepted covered"])
            else:
                lines.extend([f"  have b := {MODULE}.original_joint_support w {params} {age} sensors before{j} (ageContains{i} w hw)",
                              f"    originalSharedCalibration.1 ne {t}.positiveScale z Y path y x pair accepted covered"])
            lines.append(f"  rw [jointIntervalsChecked,publishedJointTerminalCover{j},publishedJointClock.2.1,publishedJointClock.2.2,date] at b")
            if refined:
                lines.extend([f"  have narrowed := conditionedDateAt{i} w hw z Y path y x pair admitted accepted",
                              f"  rw [originalDateRegions{j},date] at narrowed", "  exact ⟨b,narrowed⟩"])
            else:
                lines.append("  exact b")
        obs._audit(lines, audits, joint_label, namespace)
        proofs.append((paired, joint_label))
        bound = f"∀ a, acquiredAt fit docs {i} a → {aff}.covers a dateRegions{j}"
        lines.extend([f"theorem dateBound{i} : {bound.replace('fit docs',at)} := by", "  rintro a ⟨y,pair⟩"])
        if no_dates or excluded:
            lines.append(f"  exact ({joint_label} a y pair).elim")
        elif refined:
            lines.append(f"  exact ({joint_label} a y pair).2")
        else:
            lines.extend([f"  obtain ⟨inAge,terminal,reading⟩ := {joint_label} a y pair",
                          f"  have b := {MODULE}.regions_sound pairedEnd pairedRate {age} pairedTerminals{j} jointIntervals",
                          "    a y _ inAge terminal reading (by ring)",
                          f"  rw [← publishedJointTerminalCover{j},← publishedJointClock.2.1,← publishedJointClock.2.2,originalDateRegions{j}] at b",
                          "  exact b"])
        obs._audit(lines, audits, f"dateBound{i}", namespace)
        proofs.extend([(bound, f"dateBound{i}"), _published(lines, audits, i, f"view{i}.fit", f"dateRegions{j}", row, budget, namespace)])
        proofs.append(_location(lines, audits, i, f"view{i}.fit", f"dateRegions{j}",
                                f"acquiredAt fit docs {i} a", f"dateBound{i}", namespace))
        occupied = (f'(view{i}.fit = "inhabited" → ∃ a, acquiredAt fit docs {i} a) ∧ '
                    f'(view{i}.fit = "excluded" → ∀ a, ¬ acquiredAt fit docs {i} a)')
        lines.extend([f"theorem acquiredFit{i} : {occupied.replace('fit docs',at)} := by",
                      "  constructor", "  · intro h",
                      f"    obtain ⟨y,x,⟨w,hw,z,Y,path,pair{pair_suffix}⟩,accepted⟩ := worldSound{i}.inhabited h",
                      f"    exact ⟨_,y,w,hw,z,Y,x,path,pair,{date_arg}accepted,rfl⟩",
                      f"  · rintro h a ⟨y,w,hw,z,Y,x,path,pair,{date_arg}accepted,_⟩",
                      f"    exact worldSound{i}.empty h y ⟨x,⟨w,hw,z,Y,path,pair{pair_suffix}⟩,accepted⟩"])
        obs._audit(lines, audits, f"acquiredFit{i}", namespace)
        proofs.append((occupied, f"acquiredFit{i}"))
    every = obs.guarded.passage.flow.union._every([f"dateBound{i}" for i in range(len(roster))])
    items = obs.joint._list(f"({i},dateView{i})" for i in range(len(roster)))
    lines.extend([f"def dateRoster : List (Nat × {sensors}.View) := {items}",
                  f"def allDates := {sensors}.rosterRegions (dateRoster.map Prod.snd)"])
    claim = f"∀ a, (∃ e ∈ dateRoster, acquiredAt fit docs e.1 a) → {aff}.covers a allDates"
    lines.extend([f"theorem conditionedAcquisitionDates : {claim.replace('fit docs',at)} := by",
                  f"  have each : {obs.guarded.passage.ORIGINALS}.Every (fun e : Nat × {sensors}.View => "
                  f"∀ a, acquiredAt {at} e.1 a → {aff}.covers a e.2.regions) dateRoster := {every}",
                  "  rintro a ⟨e,mem,path⟩",
                  f"  exact {MODULE}.roster_enclosed (dateRoster.map Prod.snd) e.2 (List.mem_map.mpr ⟨e,mem,rfl⟩) a "
                  f"(({obs.guarded.passage.ORIGINALS}.every_mem each e mem) a path)"])
    obs._audit(lines, audits, "conditionedAcquisitionDates", namespace)
    proofs.extend([(claim, "conditionedAcquisitionDates"),
                   _published(lines, audits, "All", "fitStatus", "allDates", finding, budget, namespace)])
    proofs.append(_location(lines, audits, "All", "fitStatus", "allDates",
                            "(∃ e ∈ dateRoster, acquiredAt fit docs e.1 a)", "conditionedAcquisitionDates", namespace))
    if finding["fit_status"] == "inhabited":
        i = next(i for i, name in enumerate(roster) if finding["worlds"][name]["fit_status"] == "inhabited")
        claim = "∃ e ∈ dateRoster, ∃ a, acquiredAt fit docs e.1 a"
        member = obs.guarded.passage.mean.worlds.brackets._member(i)
        lines.extend([f"theorem attainedAcquisitionDate : {claim.replace('fit docs',at)} := by",
                      f"  exact ⟨({i},dateView{i}),{member},(acquiredFit{i}).1 (by decide +kernel)⟩"])
        obs._audit(lines, audits, "attainedAcquisitionDate", namespace)
        proofs.append((claim, "attainedAcquisitionDate"))
    return proofs
