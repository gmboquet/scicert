"""Certify individual reading witnesses and exclusion of a common coupled trajectory."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.numerics import closed_intervals
from . import joint_identification_native as joint


MODULE = "SciCert.UQ.CoupledHistoryConflict"
MODULES = ["SciCert.UQ.WindowEvent", MODULE]
METHODS = [f"{MODULE}.{name}" for name in (
    "individual_excluded", "point_band", "point_relaxed", "point_attained", "individual_point", "joint_excluded")]
ORIGINALS = "SciCert.UQ.CoupledHistoryOriginals"
PROJECTION = "SciCert.Statistics.AffineProjection"
BINDING = "COUPLED_HISTORY_CONFLICT_BINDING"


def _channel_source(src, i, j, name, published, recorded, sensor):
    budget = src.budget
    status = published["status"]
    expected = {"status", "nominal_input_range"}
    if status != "incompatible":
        expected.update(("point", "nominal_input", "band_index"))
    require(status in ("incompatible", "attainable", "relaxation-only")
            and set(published) == set(recorded) == expected and recorded["status"] == status, BINDING)
    extent = tuple(map(closed_intervals.endpoint, published["nominal_input_range"]))
    extrema = sensor["prior_projection"]
    require(extent == tuple(recorded["nominal_input_range"]) == (extrema["lower"][0], extrema["upper"][0]), BINDING)
    tag = f"{i}_{j}"
    tree = f"sensorTree{tag}"
    range_name = f"readingExtent{tag}"
    channel = joint._string(name)
    q = lambda v: feasibility._rational(v, budget)
    src.lines.append(f"def {range_name} : ℚ × ℚ := ({q(extent[0])},{q(extent[1])})")
    nominal = f"{MODULE}.nominalPrior w c {tree} = some [{range_name}]"
    checked = [f"c.name = {channel}", nominal]
    if status == "incompatible":
        checked.append(f"{MODULE}.disjoint {range_name} c.sensor.bands = true")
        fact_names = ["name", "projection", "disjoint"]
        conclusions = [*checked, f"¬ {MODULE}.individual w c"]
        proofs = [*fact_names, f"{MODULE}.individual_excluded w c {tree} {range_name} projection disjoint"]
    else:
        reading = closed_intervals.endpoint(published["nominal_input"])
        require(set(published["point"]) == set(src.axes), BINDING)
        coords = tuple(closed_intervals.endpoint(published["point"][axis]) for axis in src.axes)
        index = published["band_index"]
        require(type(index) is int and 0 <= index < len(sensor["nominal_bands"])
                and type(recorded["band_index"]) is int and index == recorded["band_index"]
                and reading == recorded["nominal_input"] and coords == tuple(recorded["point"])
                and extent[0] <= reading <= extent[1], BINDING)
        lower, upper = sensor["nominal_bands"][index]
        require(lower <= reading <= upper, BINDING)
        selected_band = f"({q(lower)},{q(upper)})"
        point, value = f"readingPoint{tag}", f"nominalInput{tag}"
        src.lines.extend([f"def {point} : List ℚ := {feasibility._numbers(coords, budget)}",
                          f"def {value} : ℚ := {q(reading)}"])
        z = f"({MODULE}.assignment {len(src.axes)} {point})"
        checked.extend([f"{MODULE}.pointWitness w c {point} {index} {value} = true",
                        f"{MODULE}.individualExact w c = {str(status == 'attainable').lower()}",
                        f"c.sensor.bands[{index}]? = some {selected_band}"])
        fact_names = ["name", "projection", "pointOK", "kind", "chosen"]
        conclusions = [*checked, f"{MODULE}.nominalAt w c {z}",
                       f"{PROJECTION}.value {len(src.axes)} c.response.base c.response.coefficients {z} = ({value} : ℝ)",
                       f"(∃ b, c.sensor.bands[{index}]? = some b ∧ SciCert.UQ.ProxyCalibration.inside b ({value} : ℝ))"]
        relaxed = f"{MODULE}.point_relaxed w c {point} {index} {value} pointOK"
        proofs = [*fact_names, f"({relaxed}).1", f"({relaxed}).2",
                  f"{MODULE}.point_band w c {point} {index} {value} pointOK"]
        if status == "attainable":
            conclusions += [f"(∃ Y, {feasibility.MODULE}.Fits {len(src.axes)} w.prior {z} ∧ "
                            f"w.law.Physical w.h w.steps {z} Y ∧ c.compatible {z} Y)", f"{MODULE}.individual w c"]
            args = f"w c {point} {index} {value} pointOK kind"
            proofs.extend([f"{MODULE}.point_attained {args}", f"{MODULE}.individual_point {args}"])

    wtype = f"{ORIGINALS}.World {len(src.axes)}"
    ctype = f"{ORIGINALS}.Channel w.law w.box w.start w.h w.steps"
    test = " ∧ ".join(checked)
    term = " ∧ ".join(conclusions)
    src.lines.extend([f"def readingCheck{tag} : Option Bool := do",
                      f"  let w ← checkedWorld{i}", f"  let c ← w.channels[{j}]?", f"  return decide ({test})",
                      f"def readingClaim{tag} (w : {wtype}) (c : {ctype}) : Prop := {term}"])
    src.checked(f"readingEvidence{tag}", f"readingCheck{tag} = some true")
    src.lines.extend([f"theorem readingResult{tag} (w : {wtype}) (hw : checkedWorld{i} = some w)",
                      f"    (c : {ctype}) (hc : w.channels[{j}]? = some c) : readingClaim{tag} w c := by",
                      f"  have data : {test} := by simpa [readingCheck{tag},hw,hc] using readingEvidence{tag}",
                      f"  obtain ⟨{','.join(fact_names)}⟩ := data", f"  exact ⟨{','.join(proofs)}⟩"])
    src.audit(f"readingResult{tag}")
    if status != "relaxation-only":
        last = f"(readingResult{tag} w hw c hc)" + ".2" * (len(conclusions) - 1)
        kind = f"{'¬ ' if status == 'incompatible' else ''}{MODULE}.individual w c"
        src.lines.extend([f"theorem readingIndividual{tag} (w : {wtype}) (hw : checkedWorld{i} = some w)",
                          f"    (c : {ctype}) (hc : w.channels[{j}]? = some c) : {kind} := {last}"])
        src.audit(f"readingIndividual{tag}")
    return f"(∀ c, w.channels[{j}]? = some c → readingClaim{tag} w c)"


def render(src, i, name, pin, raw, row):
    """Return the diagnostic propositions for inclusion in the original-byte theorem."""
    key = "projection_fit_diagnostics" if "attainment_by_world" in src.finding else "joint_fit_diagnostics"
    diagnostics = src.finding[key]
    if i == 0:
        excluded = {world for world, law in src.laws.items() if not src.raw[law][3]["conditioned_intervals"]}
        require(set(diagnostics) == excluded, BINDING)
    if raw["conditioned_intervals"]:
        require(name not in diagnostics and "joint_fit_diagnostic" not in raw, BINDING)
        return []
    require(name in diagnostics and "joint_fit_diagnostic" in raw and row["dynamics"] == pin, BINDING)
    report, recorded = diagnostics[name], raw["joint_fit_diagnostic"]
    require(set(report) == set(recorded) == {"status", "channels"}
            and set(report["channels"]) == set(recorded["channels"]) == set(raw["channels"]) == set(src.channels),
            BINDING)
    ordered = sorted(src.channels, key=lambda c: (len(raw["channels"][c]["nominal_bands"]), c))
    statuses = [report["channels"][key]["status"] for key in ordered]
    require(bool(ordered), BINDING)
    if "incompatible" in statuses:
        status = "single-reading-incompatibility"
    elif all(s == "attainable" for s in statuses):
        status = "individually-attainable-jointly-incompatible"
    else:
        status = "inconclusive-individual-attainability"
    require(status == report["status"] == recorded["status"], BINDING)

    wtype = f"{ORIGINALS}.World {len(src.axes)}"
    claims = [_channel_source(src, i, j, k, report["channels"][k], recorded["channels"][k], raw["channels"][k])
              for j, k in enumerate(ordered)]
    names = joint._list(map(joint._string, ordered))
    roster = f"w.channels.map {ORIGINALS}.Channel.name = {names}"
    src.checked(f"readingOrder{i}", f"checkedWorld{i}.map (fun w => w.channels.map {ORIGINALS}.Channel.name) = some {names}")
    classification = []
    if status == "individually-attainable-jointly-incompatible":
        classification.append(f"{MODULE}.all_individuals w")
    elif status == "single-reading-incompatibility":
        classification.append(f"(∃ c ∈ w.channels, ¬ {MODULE}.individual w c)")
    terms = [roster, f"¬ {MODULE}.coherent w", *classification, *claims]
    src.lines.extend([f"def conflictClaim{i} (w : {wtype}) : Prop := " + " ∧ ".join(terms),
                      f"theorem conflictWorld{i} (w : {wtype}) (hw : checkedWorld{i} = some w) : conflictClaim{i} w := by",
                      f"  have order : {roster} := by simpa [hw] using readingOrder{i}",
                      f"  have jointOK : w.project true fitTree{i} = some [] := by",
                      f"    simpa [fitChecked{i},fitSet{i},hw] using fitCertificate{i}",
                      f"  have excluded := {MODULE}.joint_excluded w fitTree{i} jointOK"])
    facts = ["order", "excluded"]
    if classification:
        facts.append("classification")
        src.lines.append(f"  have classification : {classification[0]} := by")
        src.lines.append(f"    have length : w.channels.length = {len(ordered)} := by simpa using congrArg List.length order")
        if status == "individually-attainable-jointly-incompatible":
            src.lines.extend(["    intro c hc", "    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc",
                              "    obtain ⟨valid,_⟩ := List.getElem?_eq_some_iff.mp hj", "    rw [length] at valid",
                              "    interval_cases j"])
            src.lines.extend(f"    · exact readingIndividual{i}_{j} w hw c hj" for j in range(len(ordered)))
        else:
            j = statuses.index("incompatible")
            src.lines.extend([f"    have valid : {j} < w.channels.length := by rw [length]; decide",
                              f"    let c := w.channels[{j}]'valid",
                              f"    have hc : w.channels[{j}]? = some c := List.getElem?_eq_some_iff.mpr ⟨valid,rfl⟩",
                              f"    exact ⟨c,List.mem_iff_getElem?.mpr ⟨{j},hc⟩,readingIndividual{i}_{j} w hw c hc⟩"])
    facts.extend(f"readingResult{i}_{j} w hw" for j in range(len(ordered)))
    src.lines.append("  exact ⟨" + ",".join(facts) + "⟩")
    src.audit(f"conflictWorld{i}")

    original = f"recoverWorld r docs {joint._string(name)} {joint._string(pin)}"
    claim = f"(∃ w, {original} = some w ∧ conflictClaim{i} w)"
    label = f"conflictOriginal{i}"
    src.lines.extend([f"theorem {label} : " + claim.replace("recoverWorld r docs", "recoverWorld requestValue originalValues") + " := by",
                      f"  cases hw : checkedWorld{i} with",
                      f"  | none => have hk := worldKind{i}; simp [hw] at hk",
                      f"  | some w => exact ⟨w,hw,conflictWorld{i} w hw⟩"])
    src.audit(label)
    return [(label, claim)]
