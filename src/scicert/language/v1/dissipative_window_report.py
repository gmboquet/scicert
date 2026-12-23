"""Assemble original physical window-mean enclosures across the registered world roster."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import calibrated_projection_aggregate as union, calibrated_projection_native as projection
from . import joint_identification_native as joint, proxy_calibration_native as calibration


NAMESPACE = "SciCertDissipativeWindow"
CHILD = "SciCertCoupledHistory"
MODEL = "SciCert.UQ.DissipativeWindowOriginals"
PROJECTION = "SciCert.UQ.DissipativeWindowProjection"
RATE = "SciCert.UQ.DissipativeWindowRate"
INTERVENTION = "SciCert.UQ.DissipativeForcingIntervention"
AFFINE = "SciCert.Statistics.AffineProjection"
BINDING = "DISSIPATIVE_WINDOW_NATIVE_REPORT"
AT_INPUT = f"{CHILD}.requestValue {CHILD}.originalValues window"
PARAMS = f"(fitReq : SciCert.Wire.Value) (docs : {CHILD}.Materials) (win : {MODEL}.Window)"


def _audit(lines, audits, label):
    lines.append(f"#print axioms {label}")
    audits.append(f"{NAMESPACE}.{label}")


def _check(lines, audits, label, claim):
    lines.append(f"theorem {label} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, label)


def _option_band(band, budget):
    return "none" if band is None else "some " + calibration._band(band, budget)


def _phase(lines, audits, finding, names, phase, budget, *, extra=""):
    flag, key = ("false", "prior") if phase == "prior" else ("true", "conditioned")
    prefix = phase + extra
    if extra:
        field = "net_rate" if extra == "Rate" else "intervention_effect"
        roster_name, observable, origin = f"{extra.lower()}Worlds", extra, "0"
    else:
        field, roster_name, observable, origin = "mean", "worlds", "Mean", "offset"
    intervals = f"{prefix}Intervals"
    display = f"{prefix}DisplayHull"
    roster = f"({roster_name} {AT_INPUT} {flag})"
    lines.extend([
        f"def {intervals} : List (ℚ × ℚ) := {projection._bands(finding[f'{key}_{field}_intervals'], budget)}",
        f"def {display} : Option (ℚ × ℚ) := {_option_band(finding[f'{key}_{field}_hull'], budget)}",
    ])
    _check(lines, audits, prefix + "Union", f"{union.MODULE}.intervals {roster} = {intervals}")
    _check(lines, audits, prefix + "ChartHull", f"{PROJECTION}.displayHull scale {origin} {intervals} = {display}")
    every = union._every([f"{phase}{observable}Sound{i}" for i in range(len(names))])
    lines.extend([
        f"theorem {prefix}Every : {union.MODULE}.Every {union.MODULE}.Encloses {roster} := {every}",
        f"theorem {prefix}Range (v : ℝ) (real : {union.MODULE}.possible {roster} v) :",
        f"    {AFFINE}.covers v {intervals} ∧ ∃ b, {display} = some b ∧ {AFFINE}.inside ((v-{origin})/scale) b := by",
        f"  have hit := {union.MODULE}.union_encloses {prefix}Every v real",
        f"  rw [{prefix}Union] at hit",
        f"  refine ⟨hit,?_⟩",
        f"  simpa only [{prefix}ChartHull,Rat.cast_zero] using "
        f"{PROJECTION}.display_encloses scale {origin} positiveScale {intervals} v hit",
    ])
    _audit(lines, audits, prefix + "Range")


def _inhabited(lines, audits, phase, index, *, extra=""):
    prior = phase == "prior"
    prefix = phase + extra
    roster = f"{extra.lower()}Worlds" if extra else "worlds"
    if extra == "Effect":
        observable = f"{INTERVENTION}.actualEffect w intervention window sourceState{index} effectState{index} z"
    elif extra == "Rate":
        observable = f"{RATE}.actualRate w window Y"
    else:
        observable = f"{MODEL}.actualMean w window Y"
    flag = "false" if prior else "true"
    witness = f"{CHILD}.{'priorAttainmentOriginal' if prior else 'attainedOriginal'}{index}"
    member = "List.Mem.head _"
    for _ in range(index):
        member = f"List.mem_cons_of_mem _ ({member})"
    lines.extend([
        f"theorem {prefix}Inhabited : ∃ v, {union.MODULE}.possible ({roster} {AT_INPUT} {flag}) v := by",
        f"  obtain ⟨w,hw,claim⟩ := {witness}",
    ])
    if prior:
        lines.append("  have admitted : ∃ y, w.realizable false y := claim.2.2.2.1")
    else:
        lines.extend([
            "  have admitted : ∃ y, w.realizable true y := SciCert.UQ.CoupledHistoryAttainedRange.inhabited",
            f"    w {CHILD}.attainedBranches{index} claim.1 (by decide +kernel)",
        ])
    lines.extend([
        "  obtain ⟨y,z,Y,real⟩ := admitted",
        f"  exact ⟨{observable},_,{member},w,hw,z,Y,y,real,rfl⟩",
    ])
    _audit(lines, audits, prefix + "Inhabited")


def _extra(lines, audits, finding, names, first_attained, budget, extra):
    rate = extra == "Rate"
    key = "net_rate" if rate else "intervention_effect"
    roster_name = f"{extra.lower()}Worlds"
    conclusion = "netRateConclusion" if rate else "interventionConclusion"
    theorem = "originalNetRate" if rate else "originalEffect"
    worlds = []
    for i, name in enumerate(names):
        budget.tick()
        observable = (f"{RATE}.possible (source{i} fitReq docs) win fit" if rate else
                      f"{INTERVENTION}.possible (source{i} fitReq docs) win intervention sourceState{i} effectState{i} fit")
        worlds.append(f"⟨{joint._string(name)},{observable},if fit then fit{extra}Bands{i} else prior{extra}Bands{i}⟩")
    lines.append(f"def {roster_name} {PARAMS} (fit : Bool) : List {union.MODULE}.World := {joint._list(worlds)}")
    for phase in ("prior", "fit"):
        _phase(lines, audits, finding, names, phase, budget, extra=extra)
    credited = _option_band(finding[f"assessable_conditioned_{key}_hull"], budget)
    lines.append(f"def assessableFit{extra}Hull : Option (ℚ × ℚ) := {credited}")
    availability = (f'(if reportedFitStatus = "inhabited" then fit{extra}DisplayHull else none) = '
                    f"assessableFit{extra}Hull")
    _check(lines, audits, f"assessable{extra}Hull", availability)
    props, proofs = [availability], [f"assessable{extra}Hull"]
    if rate:
        lines.append(f"def netRateUnit : String := {joint._string(finding['net_rate_unit'])}")
        _check(lines, audits, "originalRateUnit", 'chart.1 ++ "/s" = netRateUnit')
        props.append('chart.1 ++ "/s" = netRateUnit')
        proofs.append("originalRateUnit")
    for i in range(len(names)):
        if rate:
            props.append(f"{RATE}.Balance (source{i} fitReq docs) win")
            proofs.append(f"rateBalance{i}")
        else:
            props.append(f"{INTERVENTION}.RegisteredPair (source{i} fitReq docs) intervention win "
                         f"sourceState{i} effectState{i}")
            proofs.append(f"originalPair{i}")
    for phase, flag in (("prior", "false"), ("fit", "true")):
        roster = f"({roster_name} fitReq docs win {flag})"
        prefix = phase + extra
        props.extend([
            f"{roster}.map {union.MODULE}.World.name = worldNames",
            f"{union.MODULE}.intervals {roster} = {prefix}Intervals",
            f"{PROJECTION}.displayHull scale 0 {prefix}Intervals = {prefix}DisplayHull",
            f"∀ v, {union.MODULE}.possible {roster} v → {AFFINE}.covers v {prefix}Intervals ∧ "
            f"∃ b, {prefix}DisplayHull = some b ∧ {AFFINE}.inside ((v-0)/scale) b",
        ])
        proofs.extend(["rfl", prefix + "Union", prefix + "ChartHull", prefix + "Range"])
    fitted = f"∃ v, {union.MODULE}.possible ({roster_name} fitReq docs win true) v"
    if first_attained is not None:
        _inhabited(lines, audits, "fit", first_attained, extra=extra)
        props.append(fitted)
        proofs.append(f"fit{extra}Inhabited")
    elif finding["conditioned_fit_status"] == "excluded":
        _check(lines, audits, f"excluded{extra}Data", f"fit{extra}Intervals = [] ∧ assessableFit{extra}Hull = none")
        lines.extend([
            f"theorem fit{extra}Excluded : ¬ ∃ v, {union.MODULE}.possible ({roster_name} {AT_INPUT} true) v := by",
            "  rintro ⟨v,hv⟩",
            f"  have covered := (fit{extra}Range v hv).1",
            f"  rw [excluded{extra}Data.1] at covered",
            "  exact covered",
        ])
        _audit(lines, audits, f"fit{extra}Excluded")
        props.extend((f"¬ ({fitted})", f"assessableFit{extra}Hull = none"))
        proofs.extend((f"fit{extra}Excluded", f"excluded{extra}Data.2"))
    lines.extend([
        f"def {conclusion} {PARAMS} : Prop :=",
        "  " + " ∧\n  ".join("(" + item + ")" for item in props),
        f"theorem {theorem} : {conclusion} {AT_INPUT} :=",
        "  ⟨" + ",".join(proofs) + "⟩",
    ])
    _audit(lines, audits, theorem)
    return conclusion, theorem


def emit(lines, audits, finding, child, budget, *, extra=""):
    """Emit the report inside the window namespace after its per-world range proofs."""
    names = sorted(finding["worlds"])
    require(names and names == sorted(child["worlds"]) == sorted(child["attainment_by_world"]), BINDING)
    worlds, statuses, checked_statuses, original_statuses, child_proofs = [], [], [], [], []
    first_attained = None
    for i, name in enumerate(names):
        budget.tick()
        row = finding["worlds"][name]
        status = child["attainment_by_world"][name]["physical_fit_status"]
        require(row["dynamics"] == child["worlds"][name]["dynamics"] and row["physical_fit_status"] == status, BINDING)
        if first_attained is None and status == "attained":
            first_attained = i
        label = joint._string(name)
        worlds.append(f"⟨{label},{PROJECTION}.possible (source{i} fitReq docs) win fit,"
                      f"if fit then fitMeanBands{i} else priorMeanBands{i}⟩")
        statuses.append(f"({label},{joint._string(status)})")
        checked_statuses.append(f"({label},{CHILD}.certifiedFitStatus {CHILD}.attainedBranches{i} "
                                f"{CHILD}.fitSet{i} {CHILD}.individualInputs{i})")
        original_statuses.append(f"(∃ w, source{i} fitReq docs = some w ∧ {CHILD}.attainedWorldClaim{i} w)")
        child_proofs.append(f"{CHILD}.attainedOriginal{i}")

    fit_status, kind = finding["conditioned_fit_status"], finding["result_kind"]
    has_fit = bool(finding["conditioned_mean_intervals"])
    expected = "inhabited" if first_attained is not None else "unresolved" if has_fit else "excluded"
    require(fit_status == expected and (first_attained is None or has_fit) and
            kind == ("outer-enclosure" if has_fit else "empty-world-class"), BINDING)
    lines.extend([
        f"def worlds {PARAMS} (fit : Bool) : List {union.MODULE}.World := {joint._list(worlds)}",
        f"def worldNames : List String := {joint._list(map(joint._string, names))}",
        f"def reportedWorldStatus : List (String × String) := {joint._list(statuses)}",
        f"def childWorldStatus : List (String × String) := {joint._list(checked_statuses)}",
        f"def originalWorldStatus (fitReq : SciCert.Wire.Value) (docs : {CHILD}.Materials) : Prop :=",
        "  " + " ∧ ".join(original_statuses),
        f"theorem originalFitFacts : originalWorldStatus {CHILD}.requestValue {CHILD}.originalValues :=",
        "  ⟨" + ",".join(child_proofs) + "⟩" if len(child_proofs) > 1 else "  " + child_proofs[0],
        "theorem worldStatuses : childWorldStatus = reportedWorldStatus := by",
        "  simp only [childWorldStatus,reportedWorldStatus," +
        ",".join(f"{CHILD}.attainedReport{i}.2" for i in range(len(names))) + "]",
    ])
    _audit(lines, audits, "originalFitFacts")
    _audit(lines, audits, "worldStatuses")
    for phase in ("prior", "fit"):
        _phase(lines, audits, finding, names, phase, budget)
    _inhabited(lines, audits, "prior", 0)
    if first_attained is not None:
        _inhabited(lines, audits, "fit", first_attained)
    elif fit_status == "excluded":
        lines.extend([
            f"theorem fitExcluded : ¬ ∃ v, {union.MODULE}.possible (worlds {AT_INPUT} true) v := by",
            "  rintro ⟨v,hv⟩",
            "  exact (fitRange v hv).1",
        ])
        _audit(lines, audits, "fitExcluded")

    credited = _option_band(finding["assessable_conditioned_mean_hull"], budget)
    lines.extend([
        f"def reportedFitStatus : String := {joint._string(fit_status)}",
        f"def reportedKind : String := {joint._string(kind)}",
        f"def assessableFitHull : Option (ℚ × ℚ) := {credited}",
        'def fitStatusOf (rows : List (String × String)) (bands : List (ℚ × ℚ)) : String :=',
        '  if rows.any (fun r => r.2 == "attained") then "inhabited" else if bands.isEmpty then "excluded" else "unresolved"',
        'def resultKindOf (bands : List (ℚ × ℚ)) : String := if bands.isEmpty then "empty-world-class" else "outer-enclosure"',
    ])
    _check(lines, audits, "classifiedFit", "fitStatusOf reportedWorldStatus fitIntervals = reportedFitStatus")
    _check(lines, audits, "classifiedKind", "resultKindOf fitIntervals = reportedKind")
    _check(lines, audits, "assessableHull",
           '(if reportedFitStatus = "inhabited" then fitDisplayHull else none) = assessableFitHull')
    if fit_status == "inhabited":
        availability = "fitDisplayHull.isSome = true ∧ assessableFitHull = fitDisplayHull"
    elif fit_status == "unresolved":
        availability = "fitIntervals ≠ [] ∧ fitDisplayHull.isSome = true ∧ assessableFitHull = none"
    else:
        availability = "fitIntervals = [] ∧ fitDisplayHull = none ∧ assessableFitHull = none"
    _check(lines, audits, "conditionedHullAvailability", availability)
    props = [
        "originalWorldStatus fitReq docs", "childWorldStatus = reportedWorldStatus",
        f"chart = ({joint._string(finding['unit'])},scale,offset)", "0 < scale",
        "fitStatusOf reportedWorldStatus fitIntervals = reportedFitStatus", "resultKindOf fitIntervals = reportedKind",
        '(if reportedFitStatus = "inhabited" then fitDisplayHull else none) = assessableFitHull', availability,
    ]
    proofs = ["originalFitFacts", "worldStatuses", "rfl", "positiveScale", "classifiedFit", "classifiedKind",
              "assessableHull", "conditionedHullAvailability"]
    for phase, flag in (("prior", "false"), ("fit", "true")):
        roster = f"(worlds fitReq docs win {flag})"
        props.extend([
            f"{roster}.map {union.MODULE}.World.name = worldNames",
            f"{union.MODULE}.intervals {roster} = {phase}Intervals",
            f"{PROJECTION}.displayHull scale offset {phase}Intervals = {phase}DisplayHull",
            f"∀ v, {union.MODULE}.possible {roster} v → {AFFINE}.covers v {phase}Intervals ∧ "
            f"∃ b, {phase}DisplayHull = some b ∧ {AFFINE}.inside ((v-offset)/scale) b",
        ])
        proofs.extend(["rfl", phase + "Union", phase + "ChartHull", phase + "Range"])
    if extra:
        conclusion, proof = _extra(lines, audits, finding, names, first_attained, budget, extra)
        props.append(f"{conclusion} fitReq docs win")
        proofs.append(proof)
    props.append(f"∃ v, {union.MODULE}.possible (worlds fitReq docs win false) v")
    proofs.append("priorInhabited")
    if fit_status == "inhabited":
        props.append(f"∃ v, {union.MODULE}.possible (worlds fitReq docs win true) v")
        proofs.append("fitInhabited")
    elif fit_status == "excluded":
        props.append(f"¬ ∃ v, {union.MODULE}.possible (worlds fitReq docs win true) v")
        proofs.append("fitExcluded")
    lines.extend([
        f"def conclusion {PARAMS} : Prop := " + " ∧ ".join(f"({prop})" for prop in props),
        f"theorem originalConclusion : conclusion {AT_INPUT} := ⟨" + ",".join(proofs) + "⟩",
    ])
    _audit(lines, audits, "originalConclusion")
