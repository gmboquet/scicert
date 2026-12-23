"""Emit original-world theorems for a prospective reading and its released update."""
from ...core.errors import require
from ...core.lean_source import kernel_decision
from ...core.measures import unit
from ...evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from ...evidence import forward_worlds, prospective_proxy
from ...numerics import closed_intervals
from . import calibrated_projection_native as calibrated, joint_identification_native as joint
from . import proxy_calibration_native as inverse
from .prospective_discrimination_native import MODULE as DISCRIMINATION


NAMESPACE = "SciCertProspectiveProxy"
ORIGINALS = "SciCert.UQ.ProspectiveProxyOriginals"
GRAPH = "SciCert.UQ.ProspectiveProxyGraph"
PREDICTION = "SciCert.UQ.ProxyPrediction"
BINDING = "PROSPECTIVE_NATIVE_WORLD_BINDING"


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _decision(lines, audits, name, statement):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, BINDING))
    _audit(lines, audits, name)


def _facts(lines, audits, stem, index, original, obj_type, facts):
    """Check the reconstructed object once, including the existence of the object."""
    i = index
    expr = f"{stem}Facts{i}"
    cert = f"{stem}Certificate{i}"
    extract = f"{stem}Verified{i}"
    lines.extend([
        f"def {expr} (obj : {obj_type}) : Prop :=",
        "  " + " ∧\n  ".join(facts),
        f"instance {expr}Dec (obj : {obj_type}) : Decidable ({expr} obj) := by",
        f"  unfold {expr}; infer_instance",
    ])
    _decision(lines, audits, cert, f"{original}.map (fun obj => decide ({expr} obj)) = some true")
    lines.extend([
        f"theorem {extract} (obj : {obj_type}) (h : {original} = some obj) : {expr} obj := by",
        f"  have ok : decide ({expr} obj) = true := by simpa [h] using {cert}",
        "  exact of_decide_eq_true ok",
    ])
    _audit(lines, audits, extract)


def _ordered(raw):
    if "channel_order" in raw:
        return raw["channel_order"]
    return sorted(raw["channels"], key=lambda name: (len(raw["channels"][name]["nominal_bands"]), name))


def _branch_tree(lines, stem, dimension, data, published, budget, *, phase):
    prior, response, channels, raw, _, _ = data
    ordered = _ordered(raw)
    axes = [name for kind, name, side in prior if kind == "bound" and side == "upper"]
    require(len(axes) == dimension == len(response.coefficients) and len(ordered) == len(channels)
            and set(ordered) == channels.keys() == raw["channels"].keys(), BINDING)
    branch_key, extrema, field = "branches", "nominal_target_extrema", "target_interval"
    if phase == "issued":
        branch_key, extrema, field = "fitted_input_branches", "nominal_input_extrema", "input_interval"
    elif phase == "baseline" and published["result_kind"] == prospective_proxy.OUTER:
        branch_key, field = "relaxation_branches", "target_enclosure"
    claimed = published[branch_key]
    require(len(claimed) == len(raw["branches"]), BINDING)
    for branch, entry in zip(raw["branches"], claimed, strict=True):
        require(entry == {"bands": branch["bands"], extrema: forward_worlds._extrema(
            branch["row_labels"], axes, branch["projection"], budget),
            field: forward_worlds.wire_intervals([branch["interval"]], budget)[0]}, BINDING)
    if phase != "issued":
        excluded = published["infeasible_prefixes"]
        require(len(excluded) == len(raw["exclusions"]), BINDING)
        for item, entry in zip(raw["exclusions"], excluded, strict=True):
            require(entry == {"bands": item["bands"], "contradiction": forward_worlds._weights(
                item["row_labels"], item["multipliers"], budget)}, BINDING)
    return calibrated._tree(lines, stem, tuple(prior), raw, ordered, budget)


def _channel_bands(raw, budget):
    sensors = []
    for channel in _ordered(raw):
        intervals = forward_worlds.wire_intervals(raw["channels"][channel]["nominal_bands"], budget)
        sensors.append(f"({joint._string(channel)},{calibrated._bands(intervals, budget)})")
    return joint._list(sensors)


def _kind(report, law_pin):
    require(report["dynamics"] == law_pin and report["result_kind"] in (prospective_proxy.EXACT, prospective_proxy.OUTER),
            BINDING)
    return report["result_kind"] == prospective_proxy.EXACT


def _registration(lines, audits, i, finding, budget):
    (kind, dimensions, origin), scale, offset = unit(finding["unit"], budget)
    dimension = "⟨" + ",".join(map(str, dimensions)) + "⟩"
    ty = f"(.point {dimension} {joint._string(origin)})" if kind == "point" else f"(.difference {dimension})"
    chart = f"⟨{ty},{feasibility._rational(scale, budget)},{feasibility._rational(offset, budget)}⟩"
    fields = ("channel", "quantity", "support", "time_datum", "time_unit", "family", "collection", "calibration_digest")
    labels = joint._list(joint._string(finding[k]) for k in fields)
    age = inverse._band(finding["registered_age"], budget)
    radius = feasibility._rational(closed_intervals.endpoint(finding["absolute_error"]), budget)
    _decision(lines, audits, f"registeredMetadata{i}",
              f"recovered{i}.map (fun c => ([c.channel,c.quantity,c.support,c.datum,c.timeUnit,"
              f"c.family,c.collection,c.calibrationPin],c.outputUnit,c.age,c.instrumentRadius)) = "
              f"some ({labels},{chart},{age},{radius})")


def _issue(lines, audits, i, dimension, issued, data, law_pin, budget):
    exact = _kind(issued, law_pin)
    raw = data[3]
    require(issued["input_support"] == forward_worlds.wire_intervals(raw["conditioned_intervals"], budget), BINDING)
    tree = _branch_tree(lines, f"Issued{i}", dimension, data, issued, budget, phase="issued")
    inputs = f"issuedInputs{i}"
    output = f"issuedSet{i}"
    obj = f"recovered{i}"
    obj_type = f"{ORIGINALS}.Case {dimension}"
    lines.extend([
        f"def {inputs} : List (ℚ × ℚ) := {calibrated._bands(issued['input_support'], budget)}",
        f"def {output} : List (ℚ × ℚ) := {calibrated._bands(issued['reading_center_support'], budget)}",
    ])
    metadata = feasibility._numbers([closed_intervals.endpoint(v) for v in
                                    (*issued["age_bounds"], issued["reduction_error"], issued["structural_error"],
                                     issued["calibration_output_discrepancy"])], budget)
    _facts(lines, audits, "issue", i, obj, obj_type, [
        f"obj.projectInput {tree} = some {inputs}",
        f"obj.projectReading {inputs} = {output}",
        f"{ORIGINALS}.coversDomain obj.curve.knots {inputs} = true",
        f"obj.exact = {str(exact).lower()}",
        f"{calibrated.ORIGINALS}.curveDomain? obj.curve.knots = some {inverse._band(issued['calibration_domain'], budget)}",
        f"{PREDICTION}.image obj.segments {inputs} = {calibrated._bands(issued['nominal_output_support'], budget)}",
        f"[obj.future.target.ageLower,obj.future.target.ageUpper,obj.future.target.reduction,"
        f"obj.future.target.structural,obj.curve.discrepancy] = {metadata}",
        f"obj.future.channels.map (fun ch => (ch.name,ch.sensor.bands)) = {_channel_bands(raw, budget)}",
    ])
    domain = f"forecastDomain{i}"
    relation = "↔" if exact else "→"
    input_range = f"issuedInputRange{i}"
    lines.extend([
        f"theorem {input_range} (c : {obj_type}) (hc : {obj} = some c) (x : ℝ) :",
        f"    c.future.realizable true x {relation} {projection.MODULE}.covers x {inputs} := by",
        f"  have h := issueVerified{i} c hc",
        f"  have projected : c.future.possible true x ↔ {projection.MODULE}.covers x {inputs} :=",
        f"    ({calibrated.TREE}.check_iff h.1 c.future.target_radius_nonneg x).symm",
    ])
    if exact:
        lines.extend([
            "  have kind : c.exact = true := h.2.2.2.1",
            "  have future : c.future.exact = true := (Bool.and_eq_true.mp kind).1",
            f"  exact ({calibrated.ORIGINALS}.world_exact c.future true x future).trans projected",
        ])
    else:
        lines.append(f"  exact fun hx => projected.mp ({calibrated.ORIGINALS}.world_enclosed c.future true x hx)")
    _audit(lines, audits, input_range)
    lines.extend([
        f"theorem {domain} (c : {obj_type}) (hc : {obj} = some c) (x : ℝ) (hx : c.future.realizable true x) :",
        f"    ∃ s ∈ c.segments, {inverse.CALIBRATION}.inside (s.x0,s.x1) x := by",
        f"  have h := issueVerified{i} c hc",
        f"  exact {ORIGINALS}.forecast_domain c {tree} {inputs} h.1 h.2.2.1 x hx",
    ])
    _audit(lines, audits, domain)
    graph_domain = f"forecastOriginalDomain{i}"
    lines.extend([
        f"theorem {graph_domain} (c : {obj_type}) (hc : {obj} = some c) (x : ℝ) (hx : c.future.realizable true x) :",
        "    ∃ v, c.curve.originalGraph x v := by",
        f"  have h := issueVerified{i} c hc",
        f"  exact {GRAPH}.original_forecast_domain c {tree} {inputs} h.1 h.2.2.1 x hx",
    ])
    _audit(lines, audits, graph_domain)
    pred = f"issuedPhysical{i}"
    theorem = f"issuedRange{i}"
    lines.extend([
        f"def {pred} (y : ℝ) : Prop := ∃ c, {obj} = some c ∧ {GRAPH}.originalReadingPossible c y",
        f"theorem {theorem} (y : ℝ) : {pred} y {relation} {projection.MODULE}.covers y {output} := by",
        f"  cases hc : {obj} with",
        f"  | none => have h := issueCertificate{i}; simp [hc] at h",
        "  | some c =>",
        f"    obtain ⟨fit,readings,_,kind,_⟩ := issueVerified{i} c hc",
    ])
    check = (f"{GRAPH}.original_reading_exact c {tree} {inputs} fit kind y" if exact else
             f"{GRAPH}.original_reading_enclosed c {tree} {inputs} fit y")
    lines.extend([f"    have range := {check}", f"    simpa [{pred}, hc, readings] using range"])
    _audit(lines, audits, theorem)


def _baseline(lines, audits, i, dimension, report, data, law_pin, budget):
    exact = _kind(report, law_pin)
    raw = data[3]
    intervals = report["identified_target_intervals" if exact else "target_enclosure_intervals"]
    require(intervals == forward_worlds.wire_intervals(raw["conditioned_intervals"], budget), BINDING)
    tree = _branch_tree(lines, f"Baseline{i}", dimension, data, report, budget, phase="baseline")
    output = f"baselineSet{i}"
    recovered = f"recovered{i}"
    lines.append(f"def {output} : List (ℚ × ℚ) := {calibrated._bands(intervals, budget)}")
    _facts(lines, audits, "baseline", i, recovered, f"{ORIGINALS}.Case {dimension}", [
        f"{calibrated.TREE}.check {dimension} obj.base.prior obj.base.target.base obj.base.target.coefficients "
        f"obj.base.target.radius obj.base.sensors {tree} = some {output}",
        f"obj.base.exact = {str(exact).lower()}",
        f"obj.base.channels.map (fun ch => (ch.name,ch.sensor.bands)) = {_channel_bands(raw, budget)}",
    ])
    pred = f"baselinePhysical{i}"
    theorem = f"baselineRange{i}"
    relation = "↔" if exact else "→"
    lines.extend([
        f"def {pred} (y : ℝ) : Prop := ∃ c, {recovered} = some c ∧ c.base.realizable true y",
        f"theorem {theorem} (y : ℝ) : {pred} y {relation} {projection.MODULE}.covers y {output} := by",
        f"  cases hc : {recovered} with",
        f"  | none => have h := baselineCertificate{i}; simp [hc] at h",
        "  | some c =>",
        f"    obtain ⟨fit,kind,_⟩ := baselineVerified{i} c hc",
        f"    have projected : c.base.possible true y ↔ {projection.MODULE}.covers y {output} :=",
        f"      ({calibrated.TREE}.check_iff fit c.base.target_radius_nonneg y).symm",
    ])
    if exact:
        lines.append(f"    simpa [{pred}, hc] using (({calibrated.ORIGINALS}.world_exact c.base true y kind).trans projected)")
    else:
        lines.extend(["    intro h", f"    have hy : c.base.realizable true y := by simpa [{pred}, hc] using h",
                      f"    exact projected.mp ({calibrated.ORIGINALS}.world_enclosed c.base true y hy)"])
    _audit(lines, audits, theorem)
    return intervals


def _update(lines, audits, i, dimension, followup, data, issued_data, baseline_intervals, law_pin, budget):
    exact = _kind(followup, law_pin)
    _, _, channels, raw, observations, _ = data
    new = channels.keys() - issued_data[2].keys()
    require(len(new) == 1, BINDING)
    name = next(iter(new))
    j = raw["channel_order"].index(name)
    typed = "identified_target_intervals" if exact else "target_enclosure_intervals"
    require(followup["baseline_target_intervals"] == baseline_intervals
            and followup[typed] == forward_worlds.wire_intervals(raw["conditioned_intervals"], budget)
            and followup["calibration_preimage"] == forward_worlds.wire_intervals(raw["channels"][name]["preimage"], budget)
            and followup["nominal_input_bands"] == forward_worlds.wire_intervals(raw["channels"][name]["nominal_bands"], budget),
            BINDING)
    tree = _branch_tree(lines, f"Updated{i}", dimension, data, followup, budget, phase="update")
    output = f"updateSet{i}"
    recovered = f"recovered{i}"
    obj = f"updatedWorld{i}"
    check = (f"{calibrated.TREE}.check {dimension} obj.prior obj.target.base obj.target.coefficients "
             f"obj.target.radius obj.sensors {tree}")
    lines.extend([
        f"def {obj} := {recovered}.bind (fun c => c.withReading releasedValue)",
        f"def {output} : List (ℚ × ℚ) := {calibrated._bands(followup[typed], budget)}",
    ])
    age, _, _, lo, hi = observations[name]
    reading, timing = (inverse._band(pair, budget) for pair in forward_worlds.wire_intervals([(lo, hi), age], budget))
    calibration = calibrated._bands(followup["calibration_preimage"], budget)
    _facts(lines, audits, "update", i, obj, f"{calibrated.ORIGINALS}.World {dimension}", [
        f"{check} = some {output}", f"obj.exact = {str(exact).lower()}",
        f"obj.channels.map (fun ch => (ch.name,ch.sensor.bands)) = {_channel_bands(raw, budget)}",
        f"(obj.channels[{j}]?).map (fun ch => (ch.name,ch.calibration.readingBand,ch.calibration.ageBand,"
        f"ch.calibration.components)) = some ({joint._string(name)},{reading},{timing},{calibration})",
    ])
    pred = f"updatePhysical{i}"
    theorem = f"updateRange{i}"
    relation = "↔" if exact else "→"
    lines.extend([
        f"def {pred} (y : ℝ) : Prop := ∃ c w, {recovered} = some c ∧ "
        "c.withReading releasedValue = some w ∧ w.realizable true y",
        f"private theorem updatePhysicalAt{i} (c : {ORIGINALS}.Case {dimension}) (w : {calibrated.ORIGINALS}.World {dimension})",
        f"    (hc : {recovered} = some c) (hw : c.withReading releasedValue = some w) (y : ℝ) :",
        f"    {pred} y ↔ w.realizable true y := by",
        "  constructor",
        "  · rintro ⟨a,b,ha,hb,hy⟩",
        "    have ac : c = a := Option.some.inj (hc.symm.trans ha)",
        "    subst a",
        "    have bw : w = b := Option.some.inj (hw.symm.trans hb)",
        "    subst b",
        "    exact hy",
        "  · intro hy; exact ⟨c,w,hc,hw,hy⟩",
        f"theorem {theorem} (y : ℝ) : {pred} y {relation} {projection.MODULE}.covers y {output} := by",
        f"  have existsUpdate := updateCertificate{i}",
        f"  cases hc : {recovered} with",
        f"  | none => simp [{obj}, hc] at existsUpdate",
        "  | some c =>",
        "    cases hw : c.withReading releasedValue with",
        f"    | none => simp [{obj}, hc, hw] at existsUpdate",
        "    | some w =>",
        f"      have ok : {obj} = some w := by simp [{obj}, hc, hw]",
        f"      obtain ⟨fit,kind,_⟩ := updateVerified{i} w ok",
        f"      have projected : w.possible true y ↔ {projection.MODULE}.covers y {output} :=",
        f"        ({calibrated.TREE}.check_iff fit w.target_radius_nonneg y).symm",
        f"      have realized := updatePhysicalAt{i} c w hc hw y",
    ])
    if exact:
        lines.append(f"      exact realized.trans (({calibrated.ORIGINALS}.world_exact w true y kind).trans projected)")
    else:
        lines.append(f"      exact fun hy => projected.mp ({calibrated.ORIGINALS}.world_enclosed w true y (realized.mp hy))")
    _audit(lines, audits, theorem)
    subset = f"updateSubset{i}"
    lines.extend([
        f"theorem {subset} (y : ℝ) : {pred} y → baselinePhysical{i} y := by",
        "  rintro ⟨c,w,hc,hw,hy⟩",
        f"  exact ⟨c,hc,{ORIGINALS}.update_subset hw y hy⟩",
    ])
    _audit(lines, audits, subset)


def _attribution(lines, audits, i, issued, followup, release, budget):
    issue_exact = issued["result_kind"] == prospective_proxy.EXACT
    update_exact = followup["result_kind"] == prospective_proxy.EXACT
    targets = followup["identified_target_intervals" if update_exact else "target_enclosure_intervals"]
    center_status, target_status = followup["center_comparison"], followup["target_compatibility"]
    outside = center_status == "outside-predicted-support"
    require(outside or center_status == ("inside-attainable-support" if issue_exact else "inside-outer-enclosure"), BINDING)
    expected_target = ("attainable-with-shared-witness" if update_exact else "permitted-by-outer-enclosure") if targets else "excluded"
    require(target_status == expected_target, BINDING)
    center = f"releasedCenter{i}"
    bounds = inverse._band(release["observed_bounds"], budget)
    lines.extend([
        f"def {center} : ℚ := {feasibility._rational(closed_intervals.endpoint(release['observed_center']), budget)}",
        f"def releaseAttribution{i} : Option (ℚ × (ℚ × ℚ) × String × String) := do",
        f"  let c ← recovered{i}",
        "  let r ← c.readRelease releasedValue",
        f"  let w ← updatedWorld{i}",
        f"  return (r.center,r.bounds,{ORIGINALS}.centerComparison c.exact "
        f"({DISCRIMINATION}.contains r.center issuedSet{i}),{ORIGINALS}.targetCompatibility w.exact updateSet{i}.isEmpty)",
    ])
    _decision(lines, audits, f"releaseAttributionCertificate{i}",
              f"releaseAttribution{i} = some ({center},{bounds},{joint._string(center_status)},{joint._string(target_status)})")
    theorem = f"releasedCenterIffTarget{i}"
    lines.extend([
        f"theorem {theorem} : issuedPhysical{i} ({center} : ℝ) ↔ ∃ y, updatePhysical{i} y := by",
        f"  have facts := releaseAttributionCertificate{i}",
        f"  cases hc : recovered{i} with",
        f"  | none => simp [releaseAttribution{i}, hc] at facts",
        "  | some c =>",
        "    cases hr : c.readRelease releasedValue with",
        f"    | none => simp [releaseAttribution{i}, hc, hr] at facts",
        "    | some r =>",
        "      cases hw : c.withReading releasedValue with",
        f"      | none => simp [releaseAttribution{i}, updatedWorld{i}, hc, hr, hw] at facts",
        "      | some w =>",
        f"        have eq : r.center = {center} := by",
        f"          simpa [releaseAttribution{i}, updatedWorld{i}, hc, hr, hw] using congrArg (Option.map Prod.fst) facts",
        f"        have common := {GRAPH}.original_released_center_iff_target c hr hw",
        "        rw [eq] at common",
        f"        have issued : issuedPhysical{i} ({center} : ℝ) ↔ {GRAPH}.originalReadingPossible c ({center} : ℝ) := by",
        f"          simp [issuedPhysical{i}, hc]",
        f"        exact issued.trans (common.trans (exists_congr fun y => (updatePhysicalAt{i} c w hc hw y).symm))",
    ])
    _audit(lines, audits, theorem)
    checks = f"releaseSupportChecks{i}"
    witness = f"updatedTargetWitness{i}"
    if targets:
        point = feasibility._rational(closed_intervals.endpoint(targets[0][0]), budget)
        lines.append(f"def {witness} : ℚ := {point}")
        target_check = f"{DISCRIMINATION}.contains {witness} updateSet{i} = true"
    else:
        target_check = f"updateSet{i} = []"
    _decision(lines, audits, checks,
              f"{DISCRIMINATION}.contains {center} issuedSet{i} = {str(not outside).lower()} ∧ {target_check}")

    covers = projection.MODULE + ".covers"
    center_range = f"{covers} ({center} : ℝ) issuedSet{i}"
    center_physical = f"issuedPhysical{i} ({center} : ℝ)"
    theorem = f"centerComparison{i}"
    if outside:
        project = f"(issuedRange{i} _).mp hy" if issue_exact else f"issuedRange{i} _ hy"
        lines.extend([
            f"theorem {theorem} : (¬ {center_range}) ∧ ¬ {center_physical} := by",
            f"  have miss : ¬ {center_range} := by",
            f"    intro hc; have impossible := ({DISCRIMINATION}.contains_iff {center} issuedSet{i}).mpr hc",
            f"    simp [{checks}.1] at impossible",
            f"  exact ⟨miss, fun hy => miss ({project})⟩",
        ])
    elif issue_exact:
        lines.extend([
            f"theorem {theorem} : {center_range} ∧ {center_physical} := by",
            f"  have covered := {DISCRIMINATION}.contains_sound {checks}.1",
            f"  exact ⟨covered,(issuedRange{i} _).mpr covered⟩",
        ])
    else:
        lines.append(f"theorem {theorem} : {center_range} := {DISCRIMINATION}.contains_sound {checks}.1")
    _audit(lines, audits, theorem)

    if outside:
        theorem = f"releaseExcludesTarget{i}"
        lines.append(f"theorem {theorem} : ¬ ∃ y, updatePhysical{i} y := "
                     f"fun h => centerComparison{i}.2 (releasedCenterIffTarget{i}.mpr h)")
        _audit(lines, audits, theorem)
    elif issue_exact:
        theorem = f"releaseAttainsTarget{i}"
        lines.append(f"theorem {theorem} : ∃ y, updatePhysical{i} y := "
                     f"releasedCenterIffTarget{i}.mp centerComparison{i}.2")
        _audit(lines, audits, theorem)

    theorem = f"targetCompatibility{i}"
    if not targets:
        project = f"(updateRange{i} y).mp hy" if update_exact else f"updateRange{i} y hy"
        lines.extend([
            f"theorem {theorem} : (¬ ∃ y, {covers} y updateSet{i}) ∧ ¬ ∃ y, updatePhysical{i} y := by",
            f"  have empty : ¬ ∃ y, {covers} y updateSet{i} := by",
            f"    rw [{checks}.2]; rintro ⟨_,h⟩; exact h",
            f"  exact ⟨empty, fun ⟨y,hy⟩ => empty ⟨y,{project}⟩⟩",
        ])
    elif update_exact:
        lines.extend([
            f"theorem {theorem} : ∃ y, {covers} y updateSet{i} ∧ updatePhysical{i} y := by",
            f"  have covered := {DISCRIMINATION}.contains_sound {checks}.2",
            f"  exact ⟨({witness} : ℝ),covered,(updateRange{i} _).mpr covered⟩",
        ])
    else:
        lines.append(f"theorem {theorem} : ∃ y, {covers} y updateSet{i} := "
                     f"⟨({witness} : ℝ),{DISCRIMINATION}.contains_sound {checks}.2⟩")
    _audit(lines, audits, theorem)


def render(lines, audits, index, world, law_pin, dimension, issued, projection_data, budget, *,
           finding, baseline, baseline_data, followup=None, update_data=None):
    """Bind each named world's forecast, and optionally its post-release target, to original bytes."""
    require(type(index) is int and index >= 0 and type(dimension) is int and dimension > 0
            and type(world) is str and (followup is None) == (update_data is None), BINDING)
    _registration(lines, audits, index, finding, budget)
    intervals = _baseline(lines, audits, index, dimension, baseline, baseline_data, law_pin, budget)
    _issue(lines, audits, index, dimension, issued, projection_data, law_pin, budget)
    if followup is not None:
        _update(lines, audits, index, dimension, followup, update_data, projection_data, intervals, law_pin, budget)
        _attribution(lines, audits, index, issued, followup, finding["followup"], budget)
