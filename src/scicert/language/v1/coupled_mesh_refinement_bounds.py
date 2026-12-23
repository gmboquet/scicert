"""Lift the two mesh certificates through the same named continuum worlds."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import calibrated_projection_aggregate as union, calibrated_projection_native as projection
from . import coupled_history_native as flow, joint_identification_native as joint


MODULE = "SciCert.UQ.CoupledMeshRefinement"
ALIGN = "SciCert.UQ.CoupledCalibrationSensitivity"
NAMESPACE = "SciCertCoupledMeshRefinement"
BINDING = "COUPLED_MESH_REFINEMENT_NATIVE_BINDING"
COARSE = "Coarse." + flow.NAMESPACE
FINE = "Fine." + flow.NAMESPACE
CHILDREN = {"coarse": COARSE, "fine": FINE}
AT = f"{COARSE}.requestValue {FINE}.requestValue {COARSE}.originalValues"
PARAMS = f"(coarse fine : Value) (docs : {COARSE}.Materials)"
COVERS = "SciCert.Statistics.AffineProjection.covers"


def audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def checked(lines, audits, name, prop):
    lines.append(f"theorem {name} : {prop} := " + kernel_decision(prop, BINDING))
    audit(lines, audits, name)


def _bounds(lines, ident, record, budget):
    require(set(record) == {"attainable_lower_bound", "attainable_upper_bound", "exact"}
            and type(record["exact"]) is bool, BINDING)
    fields = [projection._bands(record[k], budget) for k in ("attainable_lower_bound", "attainable_upper_bound")]
    lines.append(f"def {ident} : {MODULE}.Bounds := ⟨{','.join(fields)}⟩")


def _fact(lines, audits, name, params, at, terms):
    lines.extend([
        f"def {name} {params} : Prop := " + " ∧ ".join(f"({term})" for term, _ in terms),
        f"theorem {name}Checked : {name} {at} := ⟨" + ",".join(proof for _, proof in terms) + "⟩",
    ])
    audit(lines, audits, name + "Checked")


def _bracket_facts(term, pred, record, proof, exactness):
    equal = f"decide ({term}.lower = {term}.upper) = {str(record['exact']).lower()}"
    terms = [(f"{MODULE}.Brackets ({pred}) {term}", proof), (equal, exactness)]
    if record["exact"]:
        terms.append((f"∀ y, ({pred}) y ↔ {COVERS} y {term}.upper",
                      f"{MODULE}.exact_range {proof} (of_decide_eq_true {exactness})"))
    return terms


def _world(lines, audits, i, name, row, findings, budget):
    pin = row["dynamics"]
    label, law = joint._string(name), joint._string(pin)
    lines.extend([
        f"def source{i} (r : Value) (docs : {COARSE}.Materials) := {COARSE}.recoverWorld r docs {label} {law}",
        f"def physical{i} (r : Value) (docs : {COARSE}.Materials) := {MODULE}.physical (source{i} r docs)",
    ])
    aligned = f"{ALIGN}.aligned (source{i} coarse docs) (source{i} fine docs) = true"
    checked(lines, audits, f"aligned{i}", f"{ALIGN}.aligned {COARSE}.checkedWorld{i} {FINE}.checkedWorld{i} = true")
    terms = [(aligned, f"aligned{i}"),
             (f"∀ fit y, physical{i} coarse docs fit y ↔ physical{i} fine docs fit y",
              f"{ALIGN}.aligned_realizable aligned{i}")]
    for mesh, ns in CHILDREN.items():
        terms.append((f"{ns}.originalWorldReadings{i} {mesh} docs", f"{ns}.sharedReadingRealization{i}"))
        trace = findings[mesh]["ode_traces"][pin]
        recovered = f"(source{i} {mesh} docs)"
        if "interaction_model" in trace:
            terms.append((f"{ns}.originalProductClaims{i} {recovered}", f"{ns}.originalProductAndMean{i}"))
        elif "forcing_trend_model" in trace:
            states = flow.strings(trace["physical_state_order"])
            terms.append((f"{flow.TREND_ORIGINALS}.Certified {states} {recovered}", f"{ns}.trendWorld{i}"))
        elif "finite_horizon_error_rule" in trace:
            terms.append((f"{ns}.nonexpansiveClaim{i} {recovered}", f"{ns}.originalNonexpansive{i}"))
    for phase, key, flag in (("prior", "prior_target", "false"), ("fit", "conditioned_target", "true")):
        inner, upper = ("priorInnerSet", "priorSet") if phase == "prior" else ("attainedSet", "fitSet")
        lower_proof = "priorLowerRange" if phase == "prior" else "attainedRange"
        child_bounds = []
        for mesh, ns in CHILDREN.items():
            child_row = findings[mesh]["worlds"][name]
            require(child_row["dynamics"] == pin, BINDING)
            extent = f"{mesh}{phase.title()}{i}"
            child_bounds.append(extent)
            lines.append(f"def {extent} : {MODULE}.Bounds := ⟨{ns}.{inner}{i},{ns}.{upper}{i}⟩")
            enclosure = f"{ns}.{phase}Range{i}"
            if child_row["result_kind"] == "exact-attainable-set":
                enclosure = f"fun y => ({enclosure} y).mp"
            lines.extend([
                f"theorem {extent}Sound : {MODULE}.Brackets ({MODULE}.physical {ns}.checkedWorld{i} {flag}) {extent} :=",
                f"  ⟨{ns}.{lower_proof}{i},{enclosure}⟩",
            ])
        merged = phase + "Bounds" + str(i)
        record = row[key]
        _bounds(lines, merged, record, budget)
        left, right = child_bounds
        combination = f"{MODULE}.combine {left} {right} = {merged}"
        checked(lines, audits, f"{merged}Merged", combination)
        checked(lines, audits, f"{merged}Exact",
                f"decide ({merged}.lower = {merged}.upper) = {str(record['exact']).lower()}")
        sound = merged + "Sound"
        lines.extend([
            f"theorem {sound} : {MODULE}.Brackets ({MODULE}.physical {COARSE}.checkedWorld{i} {flag}) {merged} :=",
            f"  {merged}Merged ▸ {MODULE}.paired aligned{i} {flag} {left} {right} {left}Sound {right}Sound",
        ])
        terms.append((combination, merged + "Merged"))
        terms += _bracket_facts(merged, f"physical{i} coarse docs {flag}", record, sound, merged + "Exact")

    statuses = []
    first_witness = None
    for mesh, ns in CHILDREN.items():
        status = findings[mesh]["attainment_by_world"][name]["physical_fit_status"]
        statuses.append(joint._string(status))
        if first_witness is None and status == "attained":
            first_witness = ns
        claim = f"{ns}.certifiedFitStatus {ns}.attainedBranches{i} {ns}.fitSet{i} {ns}.individualInputs{i} = {statuses[-1]}"
        terms.append((claim, f"{ns}.attainedReport{i}.2"))
    fit_status = row["fit_status"]
    require(fit_status in ("inhabited", "excluded", "unresolved") and
            (fit_status == "inhabited") == (first_witness is not None), BINDING)
    lines.extend([
        f'def hasWitness{i} : Bool := {statuses[0]} == "attained" || {statuses[1]} == "attained"',
        f"def fitStatus{i} := {joint._string(fit_status)}",
    ])
    status_eq = f"{MODULE}.fitStatus hasWitness{i} fitBounds{i} = fitStatus{i}"
    checked(lines, audits, f"classified{i}", status_eq)
    terms.append((status_eq, f"classified{i}"))
    lines.extend([
        f"theorem priorInhabited{i} : ∃ y, {MODULE}.physical {COARSE}.checkedWorld{i} false y := by",
        f"  obtain ⟨w,hw,claim⟩ := {COARSE}.priorAttainmentOriginal{i}",
        "  obtain ⟨y,real⟩ := claim.2.2.2.1",
        "  exact ⟨y,w,hw,real⟩",
    ])
    terms.append((f"∃ y, physical{i} coarse docs false y", f"priorInhabited{i}"))
    if first_witness is not None:
        ns = first_witness
        side = "inl" if ns == COARSE else "inr"
        lines.extend([
            f"theorem fitInhabited{i} : ∃ y, {MODULE}.physical {COARSE}.checkedWorld{i} true y := by",
            f"  obtain ⟨w,hw,claim⟩ := {ns}.attainedOriginal{i}",
            f"  obtain ⟨y,real⟩ := SciCert.UQ.CoupledHistoryAttainedRange.inhabited w {ns}.attainedBranches{i} claim.1 (by decide +kernel)",
            f"  exact {MODULE}.paired_inhabited aligned{i} true (Or.{side} ⟨y,w,hw,real⟩)",
        ])
        audit(lines, audits, f"fitInhabited{i}")
        terms.append((f"∃ y, physical{i} coarse docs true y", f"fitInhabited{i}"))
    elif fit_status == "excluded":
        terms.append((f"¬ ∃ y, physical{i} coarse docs true y",
                      f"{MODULE}.empty_range fitBounds{i}Sound (by decide +kernel)"))
    _fact(lines, audits, f"worldClaim{i}", PARAMS, AT, terms)


def _member(index):
    proof = "List.Mem.head _"
    for _ in range(index):
        proof = f"List.mem_cons_of_mem _ ({proof})"
    return proof


def _population(lines, audits, names, finding, budget):
    terms = []
    lines.extend([
        f"theorem originalPopulation (rows : List {MODULE}.Named) (y : ℝ) :",
        f"    {MODULE}.possible rows y ↔ {union.MODULE}.anyPhysical (rows.map {MODULE}.Named.physical) y := by",
        "  constructor",
        "  · rintro ⟨r,hr,hit⟩",
        "    exact ⟨r.physical,List.mem_map.mpr ⟨r,hr,rfl⟩,hit⟩",
        "  · rintro ⟨p,hp,hit⟩",
        "    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp",
        "    exact ⟨r,hr,hit⟩",
    ])
    for phase, key, flag in (("prior", "prior_target", "false"), ("fit", "conditioned_target", "true")):
        rows = phase + "Worlds"
        bounds = phase + "Bounds"
        items = [f"⟨{joint._string(name)},physical{i} req docs {flag},{bounds}{i}⟩" for i, name in enumerate(names)]
        lines.append(f"def {rows} (req : Value) (docs : {COARSE}.Materials) : List {MODULE}.Named := {joint._list(items)}")
        record = finding[key]
        _bounds(lines, bounds, record, budget)
        combination = f"{MODULE}.aggregate ({rows} coarse docs) = {bounds}"
        at_rows = f"({rows} {COARSE}.requestValue {COARSE}.originalValues)"
        checked(lines, audits, bounds + "Merged", f"{MODULE}.aggregate {at_rows} = {bounds}")
        checked(lines, audits, bounds + "Exact",
                f"decide ({bounds}.lower = {bounds}.upper) = {str(record['exact']).lower()}")
        every = union._every([f"{bounds}{i}Sound" for i in range(len(names))])
        pred = f"{COARSE}.physicalSet {COARSE}.requestValue {COARSE}.originalValues {flag}"
        lines.extend([
            f"theorem {phase}Population (req : Value) (docs : {COARSE}.Materials) (y : ℝ) :",
            f"    {MODULE}.possible ({rows} req docs) y ↔ {COARSE}.physicalSet req docs {flag} y :=",
            f"  originalPopulation ({rows} req docs) y",
            f"theorem {phase}Every : {MODULE}.Every (fun r => {MODULE}.Brackets r.physical r.bounds) {at_rows} := {every}",
            f"theorem {bounds}Sound : {MODULE}.Brackets ({pred}) {bounds} := by",
            f"  have both : {MODULE}.Brackets ({MODULE}.possible {at_rows}) {bounds} :=",
            f"    {bounds}Merged ▸ {MODULE}.aggregate_checked {at_rows} {phase}Every",
            f"  exact ⟨fun y hy => ({phase}Population _ _ y).mp (both.1 y hy),",
            f"    fun y hy => both.2 y (({phase}Population _ _ y).mpr hy)⟩",
        ])
        terms.append((combination, bounds + "Merged"))
        terms += _bracket_facts(bounds, f"{COARSE}.physicalSet coarse docs {flag}", record, bounds + "Sound", bounds + "Exact")
    lines.extend([
        f"def reportedWorldStatuses := {joint._list(f'fitStatus{i}' for i in range(len(names)))}",
        f'def someWitness := reportedWorldStatuses.any (· == "inhabited")',
        f"def reportedFitStatus := {joint._string(finding['fit_status'])}",
        f"def reportedKind := {joint._string(finding['result_kind'])}",
    ])
    for label, prop in (("classifiedFit", f"{MODULE}.fitStatus someWitness fitBounds = reportedFitStatus"),
                        ("classifiedKind", f"{MODULE}.kind fitBounds = reportedKind")):
        checked(lines, audits, label, prop)
        terms.append((prop, label))
    fit_status = finding["fit_status"]
    require(fit_status in ("inhabited", "excluded", "unresolved"), BINDING)
    phases = [("prior", "false", 0)]
    if fit_status == "inhabited":
        hits = [i for i, name in enumerate(names) if finding["worlds"][name]["fit_status"] == "inhabited"]
        require(hits, BINDING)
        phases.append(("fit", "true", hits[0]))
    elif fit_status == "excluded":
        terms.append((f"¬ ∃ y, {COARSE}.physicalSet coarse docs true y",
                      f"{MODULE}.empty_range fitBoundsSound (by decide +kernel)"))
    for phase, flag, i in phases:
        claim = f"∃ y, {COARSE}.physicalSet coarse docs {flag} y"
        lines.extend([
            f"theorem {phase}Inhabited : ∃ y, {COARSE}.physicalSet {COARSE}.requestValue {COARSE}.originalValues {flag} y := by",
            f"  obtain ⟨y,hit⟩ := {phase}Inhabited{i}",
            f"  exact ⟨y,({phase}Population _ _ y).mp ⟨_,{_member(i)},hit⟩⟩",
        ])
        terms.append((claim, phase + "Inhabited"))
    return terms


def emit(lines, audits, finding, findings, budget):
    names = sorted(finding["worlds"])
    require(names and all(names == sorted(c["worlds"]) for c in findings.values()), BINDING)
    terms = []
    for i, name in enumerate(names):
        budget.tick()
        _world(lines, audits, i, name, finding["worlds"][name], findings, budget)
        terms.append((f"worldClaim{i} coarse fine docs", f"worldClaim{i}Checked"))
    terms.extend(_population(lines, audits, names, finding, budget))
    _fact(lines, audits, "refinedBounds", PARAMS, AT, terms)
