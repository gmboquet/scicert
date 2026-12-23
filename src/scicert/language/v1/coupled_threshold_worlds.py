"""Emit original fitted endpoint projections, continuous guard envelopes and passage claims."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.numerics import closed_intervals
from . import calibrated_projection_native as projection, coupled_horizon_mean_native as mean
from . import joint_identification_native as joint

NAMESPACE = "SciCertCoupledThresholdPassage"
ORIGINALS = "SciCert.UQ.CoupledThresholdOriginals"
MATH = "SciCert.UQ.CoupledFirstHit"
ROSTER = "SciCert.UQ.CoupledThresholdRoster"
WINDOW = mean.worlds.SUBWINDOW_MODULE
CHILD, AT = mean.CHILD, mean.AT
BINDING = "COUPLED_THRESHOLD_PASSAGE_NATIVE_BINDING"
polygon, flow = mean.polygon, mean.flow


def audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def checked(lines, audits, name, prop):
    lines.append(f"theorem {name} : {prop} := " + kernel_decision(prop, BINDING))
    audit(lines, audits, name)


def report(row, budget):
    lo = polygon._optional(row["earliest_possible_time_lower_bound"], lambda q: f"({polygon._q(q, budget)})")
    interval = polygon._optional(row["first_attainment_time_bounds"], lambda v: polygon._band(v, budget))
    return f"⟨{joint._string(row['fit_status'])},{joint._string(row['passage_status'])},{interval},{lo}⟩"


def mesh(lines, index, segments, projections, prior, budget):
    rows, points, dates = [], [], []
    for j, s in enumerate(segments):
        budget.tick()
        require(s.keys() == {"step", "start", "end", "solver_error", "nominal_start", "nominal_end",
                             "signed_start", "signed_end"} and type(s["step"]) is int and s["step"] >= 0, BINDING)
        values = [str(s["step"]), *(polygon._q(s[k], budget) for k in ("start", "end", "solver_error")),
                  *(polygon._band(s[k], budget) for k in ("nominal_start", "nominal_end", "signed_start", "signed_end"))]
        rows.append("⟨" + ",".join(values) + "⟩")
        if j == 0:
            dates.append((closed_intervals.endpoint(s["start"]), s["nominal_start"]))
        dates.append((closed_intervals.endpoint(s["end"]), s["nominal_end"]))
    require(len(dates) == len(projections) and projections.keys() == {t for t, _ in dates}, BINDING)
    for j, (time, band) in enumerate(dates):
        constant, coefficients, projected = projections[time]
        ordered = sorted(projected["channels"], key=lambda k: (len(projected["channels"][k]["nominal_bands"]), k))
        tree = projection._tree(lines, f"{index}Endpoint{j}", prior, projected, ordered, budget)
        form = f"⟨{feasibility._rational(constant,budget)},{feasibility._numbers(coefficients,budget)}⟩"
        points.append(f"⟨{form},{polygon._band(band,budget)},{tree}⟩")
    lines.extend([f"def rows{index} : List {MATH}.Row := {joint._list(rows)}",
                  f"def points{index} : List {ORIGINALS}.Point := {joint._list(points)}"])


def world(lines, audits, i, j, name, pin, row, child, axes, budget):
    src = f"source{i} req docs"
    checked_world = f"{CHILD}.checkedWorld{i}"
    rows, points, entry, local = f"rows{j}", f"points{j}", f"entry{i}", f"report{i}"
    status = row["fit_status"]
    require(status in ("inhabited", "excluded", "unresolved"), BINDING)
    active = status != "excluded"
    req_docs = mean.worlds.PARAMS
    original = f"{CHILD}.recoverWorld req docs {joint._string(name)} {joint._string(pin)}"
    axes_count = len(axes)
    state = joint._string(child["ode_traces"][pin]["target"]["state"])
    scope = f"{ROSTER}.Scoped w window above threshold"
    path = f"{MATH}.Paths w true z Y"
    occupied = f"∃ z Y, {path}"
    base = f"{WINDOW}.admitted w window = true ∧ (w.states.get w.targetProbe.state).name = {state}"
    certified = (f"{MATH}.rowsOK w window above threshold {rows} = true ∧ "
                 f"{ORIGINALS}.checkedEndpoints w {rows} {points} = true")
    fit = (f'if !{CHILD}.attainedBranches{i}.isEmpty then "inhabited" else '
           f'if {CHILD}.fitSet{i}.isEmpty then "excluded" else "unresolved"')
    lines.extend([f"def source{i} {req_docs} := {original}",
                  f"def {entry} : {ROSTER}.Entry := ⟨{joint._string(status)},{MATH}.first {rows} true,{MATH}.first {rows} false⟩",
                  f"def {local} : {ROSTER}.Report := {report(row,budget)}"])
    checked(lines, audits, f"classified{i}", f"({fit}) = {entry}.fit ∧ {ROSTER}.summarize [{entry}] = {local}")
    data = f"({base}) ∧ ({certified})" if active else base
    checked(lines, audits, f"meshChecked{i}", f"{checked_world}.map (fun w => decide ({data})) = some true")
    terms = [f"({base})", f"{MATH}.SourceTarget w",
             f"(∀ z Y, {path} ↔ {MATH}.OriginalPaths w true z Y)",
             f"(({fit}) = {entry}.fit ∧ {ROSTER}.summarize [{entry}] = {local})"]
    proofs = ["admit", f"{MATH}.source_target w window admit.1", f"{MATH}.paths_iff_original w window admit.1 true",
              f"classified{i}"]
    setup = [f"  have data : {data} := by simpa [hw] using meshChecked{i}",
             f"  have admit : {base} := " + ("data.1" if active else "data")]
    if active:
        terms.extend([f"({certified})", f"{MATH}.NominalBounds w true {rows}",
                      f"{MATH}.WorldSound w window above threshold true {rows}"])
        proofs.extend(["data.2", "nominal", "sound"])
        setup.extend([f"  have nominal := {ORIGINALS}.endpoints_sound w {rows} {points} data.2.2",
                      f"  have sound := {MATH}.world_sound w window above threshold true {rows} admit.1 data.2.1 nominal"])
        for scope_name in (local, "aggregateReport"):
            covers = f"{ROSTER}.accepts {scope_name} {entry}.early {entry}.certain = true"
            proof = f"{scope_name}Applies{i}"
            checked(lines, audits, proof, covers)
            terms.append(f"{scope} {scope_name}")
            proofs.append(f"{ROSTER}.scope_sound sound {scope_name} {proof}")
    else:
        require(status == "excluded", BINDING)
        terms.extend([f"{rows} = []", f"¬ ({occupied})", f"{scope} {local}", f"{scope} aggregateReport"])
        proofs.extend(["rfl", "emptyFit", "fun z Y fit => False.elim (emptyFit ⟨z,Y,fit⟩)",
                       "fun z Y fit => False.elim (emptyFit ⟨z,Y,fit⟩)"])
        setup.extend([f"  have empty : w.project true {CHILD}.fitTree{i} = some [] := by",
                      f"    simpa [{CHILD}.fitChecked{i},hw,{CHILD}.fitSet{i}] using {CHILD}.fitCertificate{i}",
                      f"  have emptyFit : ¬ ({occupied}) := fun h =>",
                      f"    ({flow.conflict.MODULE}.joint_excluded w _ empty) (({flow.conflict.MODULE}.coherent_iff w).mpr "
                      f"(({MATH}.inhabited_iff w true).mp h))"])
    witness = None
    if status == "inhabited":
        setup.extend([f"  have branches : {CHILD}.attainedBranches{i}.all ({mean.worlds.attained.MODULE}.branchOK w) = true ∧ "
                      f"{CHILD}.checkInputs w w.channels {CHILD}.individualInputs{i} = true := by",
                      f"    simpa [hw] using {CHILD}.attainedEvidence{i}",
                      f"  have occupied : {occupied} := ({MATH}.inhabited_iff w true).mpr",
                      f"    ({mean.worlds.attained.MODULE}.inhabited w {CHILD}.attainedBranches{i} branches.1 (by decide +kernel))"])
        terms.append(f"({occupied})")
        proofs.append("occupied")
        if row["passage_status"] == "no-attainment":
            witness = f"∃ z Y, {path} ∧ ∀ t, ¬ {MATH}.Hit w window above threshold Y t"
            setup.extend([f"  have actualExample : {witness} := by",
                          "    obtain ⟨z,Y,fit⟩ := occupied",
                          "    exact ⟨z,Y,fit,sound.noHit (by decide +kernel) z Y fit⟩"])
        elif row["passage_status"] == "attainment-enclosed":
            witness = f"∃ z Y t, {path} ∧ {MATH}.FirstHit w window above threshold Y t"
            upper = polygon._q(row["first_attainment_time_bounds"][1], budget)
            setup.extend([f"  have actualExample : {witness} := by",
                          "    obtain ⟨z,Y,fit⟩ := occupied",
                          f"    obtain ⟨t,first,_⟩ := sound.hitBy ({upper}) (by decide +kernel) z Y fit",
                          "    exact ⟨z,Y,t,fit,first⟩"])
        if witness:
            terms.append(f"({witness})")
            proofs.append("actualExample")
    predicate = f"worldClaim{i}"
    lines.extend([f"def {predicate} (w : {flow.ORIGINALS}.World {axes_count}) : Prop := " + " ∧ ".join(terms),
                  f"theorem {predicate}Checked (w : {flow.ORIGINALS}.World {axes_count}) (hw : {checked_world} = some w) : "
                  f"{predicate} w := by", *setup, "  exact ⟨" + ",".join(proofs) + "⟩"])
    audit(lines, audits, f"{predicate}Checked")
    def expose(label, prop):
        position = terms.index(prop)
        suffix = ".2" * position + (".1" if position + 1 < len(terms) else "")
        lines.extend([f"theorem {label}{i} (w : {flow.ORIGINALS}.World {axes_count}) (hw : {checked_world} = some w) :",
                      f"    {prop} := ({predicate}Checked w hw){suffix}"])
    expose("wholeScope", f"{scope} aggregateReport")
    expose("originalPaths", f"(∀ z Y, {path} ↔ {MATH}.OriginalPaths w true z Y)")
    if status == "inhabited":
        expose("occupied", f"({occupied})")
        if witness:
            expose("actualExample", f"({witness})")
    elif status == "excluded":
        expose("emptyFit", f"¬ ({occupied})")
    label = f"originalWorld{i}"
    lines.extend([f"theorem {label} : ∃ w, source{i} {AT} = some w ∧ {predicate} w := by",
                  f"  obtain ⟨w,hw,_⟩ := {CHILD}.priorAttainmentOriginal{i}",
                  f"  exact ⟨w,hw,{predicate}Checked w hw⟩"])
    audit(lines, audits, label)
    wrap = lambda expr: f"(∃ w, {src} = some w ∧ {expr})"
    claims = [(wrap(f"{predicate} w"), label),
              (f"{CHILD}.originalWorldReadings{i} req docs", f"{CHILD}.sharedReadingRealization{i}")]
    trace = child["ode_traces"][pin]
    if "interaction_model" in trace:
        claims.append((f"{CHILD}.originalProductClaims{i} ({src})", f"{CHILD}.originalProductAndMean{i}"))
    elif "forcing_trend_model" in trace:
        claims.append((f"{flow.TREND_ORIGINALS}.Certified {flow.strings(trace['physical_state_order'])} ({src})",
                       f"{CHILD}.trendWorld{i}"))
    elif "finite_horizon_error_rule" in trace:
        claims.append((f"{CHILD}.nonexpansiveClaim{i} ({src})", f"{CHILD}.originalNonexpansive{i}"))
    return claims
