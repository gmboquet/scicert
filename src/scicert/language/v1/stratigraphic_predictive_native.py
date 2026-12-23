"""Bind fitted and date-updated reading forecasts to the original archive inputs."""
from scicert.core.errors import require
from scicert.numerics.rational import format_q

from . import joint_identification_native as joint
from .calibrated_posterior_native import _band, _optional, _q, _quoted_map

MODULE = "SciCert.UQ.StratigraphicPredictivePosterior"
REGIONS = "SciCert.UQ.StratigraphicPredictiveRegions"
PREDICTIVE = "SciCert.UQ.CalibratedPredictiveMeasure"
INSTRUMENTS = "SciCert.UQ.CalibratedForecastInstruments"
ENVELOPE = "SciCert.UQ.CalibratedReadingEnvelope"
ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"
COUPLED = "SciCert.UQ.CoupledStratigraphicPosterior"
BINDING = "STRATIGRAPHIC_PREDICTIVE_NATIVE_BINDING"

MODULES = (PREDICTIVE, ENVELOPE, INSTRUMENTS, REGIONS, MODULE)
METHODS = (PREDICTIVE + ".replay_sound_with_ae", ENVELOPE + ".cell_sound_ae",
           REGIONS + ".integrate_sound", MODULE + ".original", MODULE + ".world_bounds", MODULE + ".sound")


def emit(lines, audits, request, finding, budget, theorem, namespace, physical_values):
    spec = request["future_reading"]
    require(finding["future_reading"] == spec, BINDING)
    lines.append(f"def predictivePhysics : List (String × Value) := {physical_values}")
    claims = []
    by_archive = finding["archives"]

    def check(name, statement):
        theorem(lines, audits, name, statement)
        claims.append((name, statement))

    def registration(archive):
        data = archive["future_reading"]
        require(data.keys() == {*spec, "canonical_interval", "triangular_half_width", "instrument_source",
                               "calibration_digest"} and all(data[k] == v for k, v in spec.items()), BINDING)
        instrument = (joint._string(data["channel"]), _q(data["triangular_half_width"], budget),
                      _band(data["canonical_interval"], budget))
        return ("⟨⟨" + ",".join(instrument) + "⟩," + joint._string(data["instrument_source"]) +
                "," + joint._string(data["calibration_digest"]) + "⟩")

    registrations = _quoted_map(by_archive, registration)
    lines.append(f"def publishedFutureRegistrations : List (String × {MODULE}.Registration) := {registrations}")
    check("originalStratigraphicForecastRegistrations",
          f"recovered.bind ({MODULE}.registrations requestValue predictivePhysics) = some publishedFutureRegistrations")

    phases = [("fittedReadingForecast", "false", "", finding)]
    if "heldout_validation" in finding:
        phases.append(("followupReadingForecast", "true", "heldout_", finding["heldout_validation"]))
    for name, flag, prefix, report in phases:
        require(report["future_reading"] == spec, BINDING)
        by_prior = report["future_reading_probabilities_by_prior"]
        require(by_prior.keys() == report["posteriors"].keys(), BINDING)
        predictions = _quoted_map(by_prior, lambda band: _optional(band, lambda pair: _band(pair, budget)))
        expected = _optional(report["future_reading_probability_over_priors"], lambda pair: _band(pair, budget))
        rows = []
        for archive, mode in sorted(by_archive.items()):
            for world, observation in sorted(mode["world_reports"].items()):
                ident = f"({joint._string(archive)},{joint._string(world)})"
                bands = (_band(observation[prefix + key], budget)
                         for key in ("evidence", "future_reading_event_mass", "future_reading_complement_mass"))
                rows.append(f"({ident},⟨{','.join(bands)}⟩)")
        rows_term = joint._list(rows)
        lines.extend([
            f"def {name}PublishedMasses : List ({ORIGINALS}.WorldId × {PREDICTIVE}.Masses) := {rows_term}",
            f"def {name}Probabilities : List (String × Option (ℚ × ℚ)) := {predictions}",
        ])
        computed = f"({MODULE}.replays s requestValue predictivePhysics {flag})"
        check(name + "Masses", f"recovered.bind (fun s => {computed}.map (List.map "
              f"(fun r => (r.id,r.output)))) = some {name}PublishedMasses")
        check(name + "Arithmetic", f"recovered.bind (fun s => {computed}.map ({MODULE}.probabilities s)) = "
              f"some {name}Probabilities")
        check(name + "Hull", f"{MODULE}.hull {name}Probabilities = {expected}")
        kind = joint._string(report["future_reading_result_kind"])
        check(name + "Kind", f"{MODULE}.resultKind {name}Probabilities = {kind}")
        check(name + "Checked", f"recovered.bind (fun s => {computed}.map ({MODULE}.checks s)) = some true")
        theorem_name = name + "Sound"
        claim = (f"(∀ s : {ORIGINALS}.Reconstruction, ∀ rows : List {MODULE}.Replay, recovered = some s → "
                 f"{MODULE}.replays s requestValue predictivePhysics {flag} = some rows → "
                 f"{MODULE}.Sound s requestValue predictivePhysics {flag} rows)")
        lines.extend([f"theorem {theorem_name} : {claim} := by", "  intro s rows hs hr",
                      f"  have checked : {MODULE}.checks s rows = true := by",
                      f"    simpa [hs,hr] using {name}Checked",
                      f"  exact {MODULE}.sound hr checked ({COUPLED}.reconstructValues_sources hs)",
                      "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                      f"#print axioms {theorem_name}"])
        audits.append(f"{namespace}.{theorem_name}")
        claims.append((theorem_name, claim))
    return claims


SCORE = "SciCert.UQ.StratigraphicReadingScore"
DATE_PHASE = "proxyReadingAfterSelectedDates"
RELEASED_READINGS = "publishedProxyReadings"
SCORE_METHODS = (SCORE + ".hit_iff_canonical", SCORE + ".band_sound", SCORE + ".report_sound")


def emit_release(lines, audits, finding, released, budget, theorem, namespace):
    from scicert.campaign import stratigraphic_reading_validation as validation
    from scicert.core import wire_document_native
    from scicert.core.codec import raw_digest

    support_pin, support_raw, reading_pin, reading_raw, result = released
    frozen_score = {k: v for k, v in result.items() if k != validation.UPDATE_FIELD}
    after_dates = validation.CONDITIONED_DATES in result
    require(raw_digest(support_raw) == support_pin and raw_digest(reading_raw) == reading_pin
            and validation.score(support_pin, support_raw, reading_pin, reading_raw, finding,
                                 after_selected_dates=after_dates,
                                 score_joint=validation.JOINT_SCORE in result) == frozen_score, BINDING)
    for name, raw in (("proxySupport", support_raw), ("proxyReading", reading_raw)):
        budget.tick()
        code, checks = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
        lines.extend(code)
        audits.extend(f"{namespace}.{check}" for check in checks)

    event = finding["future_reading"]
    coordinates = validation.coordinates(support_pin, support_raw, reading_raw, event)
    canonical_rows = joint._list(
        f"({joint._string(name)},{_q(format_q(value), budget)})"
        for name, value in coordinates)
    labels = [joint._string(result[k]) for k in ("channel", "sample", "family", "collection")]
    values = [_q(event["lower"], budget), _q(event["upper"], budget), _q(result["observed_reading"], budget)]
    values.extend(_q(event["unit"][name], budget) for name in ("scale", "offset"))
    hit = "true" if result["event_observed"] else "false"
    pin = joint._string(support_pin)
    prior_predictions = "followupReadingForecastProbabilities" if after_dates else "fittedReadingForecastProbabilities"
    controls = joint._list(map(joint._string, result.get(validation.CONDITIONED_DATES, [])))
    lines.extend([
        f"def {DATE_PHASE} : Bool := {str(after_dates).lower()}",
        f"def publishedProxyReading : {SCORE}.Release := ⟨{','.join([*labels, *values])}⟩",
        f"def {RELEASED_READINGS} : {SCORE}.Readings := {canonical_rows}",
    ])

    def recovered_reading(support, released):
        return (f"recovered.bind (fun s => {SCORE}.readAcquisition requestValue predictivePhysics s "
                f"{pin} {support} {released}) = some (publishedProxyReading,{RELEASED_READINGS})")

    theorem(lines, audits, "proxyReadingDecoded", recovered_reading("proxySupportValue", "proxyReadingValue"))
    obligations = []

    def check(name, claim):
        theorem(lines, audits, name, claim)
        obligations.append((name, claim))

    original = ("(∃ s r, Grammar.ByteDocument proxySupportBytes s ∧ Grammar.ByteDocument proxyReadingBytes r ∧ "
                + recovered_reading("s", "r") + ")")
    lines.extend([
        f"theorem proxyReadingOriginals : {original} :=",
        "  ⟨proxySupportValue,proxyReadingValue,proxySupportValid,proxyReadingValid,proxyReadingDecoded⟩",
        "#print axioms proxyReadingOriginals",
    ])
    audits.append(f"{namespace}.proxyReadingOriginals")
    obligations.append(("proxyReadingOriginals", original))
    check("proxyReadingAdoptedDates", f"{SCORE}.adoptedDates requestValue = some {controls}")
    check("proxyReadingChronologyPhase", f"recovered.map (fun s => s.heldout) = some {DATE_PHASE}")
    check("proxyReadingEvent", f"publishedProxyReading.hit = {hit}")
    check("proxyReadingPositiveScale", "0 < publishedProxyReading.scale")
    canonical = ("(publishedProxyReading.hit = true ↔ "
                 "publishedProxyReading.canonical publishedProxyReading.lower ≤ "
                 "publishedProxyReading.canonical publishedProxyReading.observed ∧ "
                 "publishedProxyReading.canonical publishedProxyReading.observed ≤ "
                 "publishedProxyReading.canonical publishedProxyReading.upper)")
    lines.extend([f"theorem proxyReadingCanonicalEvent : {canonical} :=",
                  f"  {SCORE}.hit_iff_canonical publishedProxyReading proxyReadingPositiveScale",
                  "#print axioms proxyReadingCanonicalEvent"])
    audits.append(f"{namespace}.proxyReadingCanonicalEvent")
    obligations.append(("proxyReadingCanonicalEvent", canonical))
    obligations.extend(emit_brier(lines, audits, result, budget, theorem, namespace, prior_predictions,
                                  "publishedProxyReading.hit", "proxyReading", "publishedProxyLosses"))
    return obligations


def emit_brier(lines, audits, result, budget, theorem, namespace, predictions, hit, stem, published):
    losses = _quoted_map(result["brier_loss_by_prior"], lambda b: _optional(b, lambda p: _band(p, budget)))
    hull = _optional(result["brier_loss_over_priors"], lambda p: _band(p, budget))
    lines.append(f"def {published} : {SCORE}.Reports := {losses}")
    units_name, losses_name, sound_name = stem + "ProbabilityUnits", stem + "Losses", stem + "LossEncloses"
    obligations = [
        (units_name, f"{SCORE}.unitBands {predictions} = true"),
        (losses_name, f"{SCORE}.reports {hit} {predictions} = {published}"),
        (stem + "LossHull", f"{MODULE}.hull {published} = {hull}"),
    ]
    for name, statement in obligations:
        theorem(lines, audits, name, statement)
    score_value = f"({SCORE}.loss {hit} p)"
    sound = (f"(∀ name b, (name,some b) ∈ {predictions} → ∀ p : ℝ, ProxyCalibration.inside b p → "
             f"∃ scored, (name,some scored) ∈ {published} ∧ ProxyCalibration.inside scored {score_value} ∧ "
             f"∀ range, {MODULE}.hull {published} = some range → ProxyCalibration.inside range {score_value})")
    lines.extend([
        f"theorem {sound_name} : {sound} := by",
        "  intro name b covered p physical",
        f"  rw [← {losses_name}]",
        f"  exact {SCORE}.report_sound {units_name} covered physical",
        f"#print axioms {sound_name}",
    ])
    audits.append(f"{namespace}.{sound_name}")
    obligations.append((sound_name, sound))
    return obligations


UPDATE = "SciCert.UQ.StratigraphicReadingUpdate"
PRIOR = "SciCert.UQ.StratigraphicPriorSensitivity"
UPDATE_METHODS = (UPDATE + ".original", UPDATE + ".likelihood_factor", UPDATE + ".world_bounds", UPDATE + ".sound")


def emit_update(lines, audits, request, update, budget, theorem, namespace):
    from scicert.packages.earth_science import stratigraphic_evidence_comparison as comparison
    from scicert.packages.earth_science import stratigraphic_prior_sensitivity as prior
    from scicert.packages.earth_science import stratigraphic_reading_update as model

    batch = model.CANONICAL_READINGS in update
    require(update["law"] == (model.BATCH_LAW if batch else model.LAW), BINDING)

    def posterior(row):
        z = _band(row["normalizer"], budget)
        state = joint._string(row["status"])
        p = _optional(row["target_event_probability"], lambda pair: _band(pair, budget))
        return f"⟨{z},{state},{p}⟩"

    masses = []
    for archive, worlds in sorted(update["world_masses"].items()):
        for world, mass in sorted(worlds.items()):
            ident = f"({joint._string(archive)},{joint._string(world)})"
            e, a, b = (_band(mass[k], budget) for k in model.MASS_FIELDS)
            masses.append(f"({ident},{e},{a},{b})")
    reports = _quoted_map(update["posteriors"], posterior)
    hull = _optional(update["target_event_probability_over_priors"], lambda b: _band(b, budget))
    result_kind = joint._string(update["result_kind"])
    channel, primary = update["channel"], update["canonical_reading"]
    readings = update.get(model.CANONICAL_READINGS, {channel: primary})
    require(readings[channel] == primary and (not batch or len(readings) > 1), BINDING)
    ordered = [(channel, primary), *((name, val) for name, val in sorted(readings.items()) if name != channel)]
    values = joint._list(f"({joint._string(name)},{_q(val, budget)})" for name, val in ordered)
    lines.extend([
        f"def proxyUpdateMasses : List ({ORIGINALS}.WorldId × ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ))) := {joint._list(masses)}",
        f"def proxyUpdatePosteriors : {PRIOR}.Reports := {reports}",
    ])
    replay = f"{UPDATE}.replay s {RELEASED_READINGS} {DATE_PHASE}"
    claims = [
        ("proxyUpdateReadings", f"{RELEASED_READINGS} = {values}"),
        ("proxyUpdateWorlds", f"recovered.bind (fun s => ({replay}).map {UPDATE}.worldMasses) = some proxyUpdateMasses"),
        ("proxyUpdatePriors", f"recovered.bind (fun s => ({replay}).map ({UPDATE}.report s)) = some proxyUpdatePosteriors"),
        ("proxyUpdateHull", f"{PRIOR}.hull proxyUpdatePosteriors = {hull}"),
        ("proxyUpdateKind", f"{MODULE}.resultKind (proxyUpdatePosteriors.map (fun r => (r.1,r.2.probability))) = {result_kind}"),
        ("proxyUpdateChecked", f"recovered.bind (fun s => ({replay}).map ({UPDATE}.checks s {RELEASED_READINGS})) = some true"),
    ]
    for label, statement in claims:
        theorem(lines, audits, label, statement)

    sound = (f"(∀ s : {ORIGINALS}.Reconstruction, ∀ rs : List {UPDATE}.Replay, recovered = some s → "
             f"{replay} = some rs → {UPDATE}.Sound s {RELEASED_READINGS} {DATE_PHASE} rs)")
    lines.extend([
        f"theorem proxyUpdateSound : {sound} := by", "  intro s rs hs hr",
        f"  have checked : {UPDATE}.checks s {RELEASED_READINGS} rs = true := by",
        "    simpa [hs,hr] using proxyUpdateChecked",
        f"  exact {UPDATE}.sound hr checked ({COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        "#print axioms proxyUpdateSound",
    ])
    audits.append(f"{namespace}.proxyUpdateSound")
    claims.append(("proxyUpdateSound", sound))
    if model.ARCHIVES in update:
        claims.extend(_emit_update_modes(lines, audits, update, replay, budget, theorem, namespace))
    if prior.FIELD in update:
        claims.extend(_emit_update_family(lines, audits, request, update, budget, theorem, namespace))
    if model.DIAGNOSIS in update:
        claims.extend(_emit_batch_diagnosis(lines, audits, update[model.DIAGNOSIS], ordered, replay,
                                           budget, theorem, namespace))
    if comparison.FIELD in update:
        from . import stratigraphic_evidence_comparison_native
        claims.extend(stratigraphic_evidence_comparison_native.emit_reading(
            lines, audits, request, update[comparison.FIELD], replay, budget, theorem, namespace))
    return claims


UPDATE_MODE_METHOD = UPDATE + ".mode_sound"


def _emit_update_modes(lines, audits, update, replay, budget, theorem, namespace):
    from scicert.packages.earth_science import stratigraphic_reading_update as model
    from . import stratigraphic_calendar_native as modes

    reports = _quoted_map(update["posteriors"], lambda row: modes.mode_view(row, budget, normalizer="normalizer"))
    archives = _optional(update[model.ARCHIVES], lambda d: modes.mode_archives(d, budget))
    worlds = _optional(update[model.WORLDS], lambda d: modes.mode_worlds(d, budget))
    kind = joint._string(update["mode_result_kind"])
    lines.append(f"def proxyUpdateModes : {modes.MODES}.Views := {reports}")
    claims = [
        ("proxyUpdateModeRoster", f"recovered.bind (fun s => ({replay}).map ({UPDATE}.modeChecks s)) = some true"),
        ("proxyUpdateModeReports", f"recovered.bind (fun s => ({replay}).map ({UPDATE}.modeViews s)) = some proxyUpdateModes"),
        ("proxyUpdateArchiveHulls", f"recovered.map (fun s => {modes.MODES}.archiveHulls s proxyUpdateModes) = some ({archives})"),
        ("proxyUpdateWorldHulls", f"recovered.map (fun s => {modes.MODES}.worldHulls s proxyUpdateModes) = some ({worlds})"),
        ("proxyUpdateModeKind", f"{modes.MODES}.resultKind proxyUpdateModes = {kind}"),
    ]
    for label, claim in claims:
        theorem(lines, audits, label, claim)
    sound = (f"(∀ s : {ORIGINALS}.Reconstruction, ∀ rs : List {UPDATE}.Replay, recovered = some s → "
             f"{replay} = some rs → {UPDATE}.ModeSound s {RELEASED_READINGS} {DATE_PHASE} rs)")
    lines.extend([
        f"theorem proxyUpdateModesSound : {sound} := by", "  intro s rs hs hr",
        f"  exact {UPDATE_MODE_METHOD} hr",
        "    (by simpa [hs,hr] using proxyUpdateChecked) (by simpa [hs,hr] using proxyUpdateModeRoster)",
        f"    ({COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        "#print axioms proxyUpdateModesSound",
    ])
    audits.append(f"{namespace}.proxyUpdateModesSound")
    claims.append(("proxyUpdateModesSound", sound))
    return claims


UPDATE_FAMILY_METHODS = (UPDATE + ".family_replay_sources", UPDATE + ".family_sound", PRIOR + ".enclose_family")
UPDATE_MODE_FAMILY_METHOD = UPDATE + ".mode_family_sound"


def _emit_update_family(lines, audits, request, update, budget, theorem, namespace):
    from scicert.packages.earth_science import stratigraphic_prior_sensitivity as sensitivity
    from . import stratigraphic_prior_sensitivity_native as family

    query = sensitivity.read_query(request)
    require(query is not None, BINDING)
    terms = family.vertex_terms(update[sensitivity.FIELD], request[sensitivity.FIELD], query, budget)
    lines.append(f"def proxyUpdateFamilyVertices : {PRIOR}.Reports := {terms}")
    hull = _optional(update[sensitivity.HULL], lambda b: _band(b, budget))
    resolved = f"({PRIOR}.read requestValue).bind ({UPDATE}.familyReplay s {RELEASED_READINGS} {DATE_PHASE})"
    checks = [
        ("proxyUpdateFamilyReports", f"recovered.bind (fun s => ({resolved}).map (fun (rs,vs) => "
                                     f"{PRIOR}.reports ({UPDATE}.rowsOf rs) vs)) = some proxyUpdateFamilyVertices"),
        ("proxyUpdateFamilyWeights", f"recovered.bind (fun s => ({resolved}).map (fun (rs,vs) => "
                                     f"{PRIOR}.checks ({UPDATE}.rowsOf rs) vs)) = some true"),
        ("proxyUpdateFamilyHull", f"{PRIOR}.hull proxyUpdateFamilyVertices = {hull}"),
    ]
    for name, claim in checks:
        theorem(lines, audits, name, claim)
    original = f"{UPDATE}.familyReplay s {RELEASED_READINGS} {DATE_PHASE} q"
    sound = (f"(∀ (s : {ORIGINALS}.Reconstruction) (q : {PRIOR}.Registration) (rs : List {UPDATE}.Replay) "
             f"(vs : {PRIOR}.Vertices), recovered = some s → {PRIOR}.read requestValue = some q → "
             f"{original} = some (rs,vs) → {UPDATE}.FamilySound s {RELEASED_READINGS} {DATE_PHASE} q rs vs)")
    lines.extend([
        f"theorem proxyUpdateFamilySound : {sound} := by", "  intro s q rs vs hs hq hr",
        f"  have opened := ({UPDATE}.family_replay_sources hr).1",
        f"  exact {UPDATE}.family_sound hr",
        "    (by simpa [hs,opened] using proxyUpdateChecked)",
        "    (by simpa [hs,hq,hr] using proxyUpdateFamilyWeights)",
        f"    ({COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        "#print axioms proxyUpdateFamilySound",
    ])
    audits.append(f"{namespace}.proxyUpdateFamilySound")
    claims = [*checks, ("proxyUpdateFamilySound", sound)]
    if sensitivity.MODE_VERTICES in update:
        claims.extend(_emit_update_mode_family(lines, audits, update, query, original, budget, theorem, namespace))
    return claims


def _emit_update_mode_family(lines, audits, update, query, original, budget, theorem, namespace):
    from . import stratigraphic_prior_sensitivity_native as family

    label = "proxyUpdateFamilyModes"
    mode_replay = f"({family.MODES}.authorized requestValue).bind ({UPDATE}.familyReplay s {RELEASED_READINGS} {DATE_PHASE})"
    computed = f"recovered.bind (fun s => ({mode_replay}).map (fun (rs,vs) => {family.MODES}.reports s ({UPDATE}.rowsOf rs) vs))"
    claims = family.emit_mode_reports(lines, audits, update, label, update["world_masses"], query, computed,
                                      budget, theorem)
    name = label + "Sound"
    sound = (f"(∀ (s : {ORIGINALS}.Reconstruction) (q : {PRIOR}.Registration) (rs : List {UPDATE}.Replay) "
             f"(vs : {PRIOR}.Vertices), recovered = some s → {family.MODES}.authorized requestValue = some q → "
             f"{original} = some (rs,vs) → {UPDATE}.ModeFamilySound s {RELEASED_READINGS} {DATE_PHASE} q rs vs)")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s q rs vs hs hq hr",
        f"  have priorRead := {label}Request.symm.trans hq",
        f"  have opened := ({UPDATE}.family_replay_sources hr).1",
        f"  exact {UPDATE_MODE_FAMILY_METHOD} hr",
        "    (by simpa [hs,opened] using proxyUpdateChecked)",
        "    (by simpa [hs,priorRead,hr] using proxyUpdateFamilyWeights)",
        f"    ({COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    return [*claims, (name, sound)]


BATCH_DIAGNOSIS = "SciCert.UQ.StratigraphicBatchDiagnosis"
BATCH_METHODS = tuple(f"{BATCH_DIAGNOSIS}.{name}" for name in
                      ("comparison_original", "report_original", "sound", "published_sound", "diagnosis_sound"))


def _emit_batch_diagnosis(lines, audits, report, ordered, replay, budget, theorem, namespace):
    names = tuple(k for k, _ in ordered)

    def bands(rows):
        require(rows.keys() == set(names), BINDING)
        return joint._list(f"({joint._string(name)},{_band(rows[name], budget)})" for name in names)

    def scenario(row):
        state = joint._string(row["status"])
        evidence = _band(row["joint_evidence"], budget)
        individuals = bands(row["individual_evidence"])
        omitted = bands(row["omit_one_evidence"])
        change = "true" if row["zero_joint_evidence_with_all_single_omissions_positive"] else "false"
        return f"⟨{state},{evidence},{individuals},{omitted},{change}⟩"

    lines.append(f"def proxyBatchDiagnosis : {BATCH_DIAGNOSIS}.Reports := {_quoted_map(report, scenario)}")
    comparison = f"{BATCH_DIAGNOSIS}.comparison s {RELEASED_READINGS} {DATE_PHASE}"
    checked = (f"recovered.bind (fun s => ({comparison}).map "
               f"({BATCH_DIAGNOSIS}.checks s {RELEASED_READINGS})) = some true")
    computed = (f"recovered.bind (fun s => ({replay}).bind (fun rows => ({comparison}).bind "
                f"({BATCH_DIAGNOSIS}.reports s {RELEASED_READINGS} rows))) = some proxyBatchDiagnosis")
    claims = [("proxyBatchDiagnosisChecked", checked), ("proxyBatchDiagnosisPublished", computed)]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    sound = (f"(∀ (s : {ORIGINALS}.Reconstruction) (full : List {UPDATE}.Replay) "
             f"(cs : {BATCH_DIAGNOSIS}.Comparisons), recovered = some s → {replay} = some full → "
             f"{comparison} = some cs → "
             f"{BATCH_DIAGNOSIS}.PublishedSound s {RELEASED_READINGS} {DATE_PHASE} full cs proxyBatchDiagnosis)")
    lines.extend([
        f"theorem proxyBatchDiagnosisSound : {sound} := by", "  intro s full cs hs hr hc",
        f"  apply {BATCH_DIAGNOSIS}.published_sound",
        f"  · exact {BATCH_DIAGNOSIS}.sound hr hc",
        "      (by simpa [hs,hr] using proxyUpdateChecked) (by simpa [hs,hc] using proxyBatchDiagnosisChecked)",
        f"      ({COUPLED}.reconstructValues_sources hs)",
        "      (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        "  · simpa [hs,hr,hc] using proxyBatchDiagnosisPublished",
        "#print axioms proxyBatchDiagnosisSound",
    ])
    audits.append(f"{namespace}.proxyBatchDiagnosisSound")
    claims.append(("proxyBatchDiagnosisSound", sound))
    return claims
