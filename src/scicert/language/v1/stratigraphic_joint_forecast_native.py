"""Bind a joint reading forecast to its original calibrated archive roster."""
from scicert.core.errors import require
from scicert.packages.earth_science import stratigraphic_joint_forecast as forecast
from scicert.packages.earth_science import stratigraphic_prior_sensitivity as sensitivity

from . import joint_identification_native as joint
from . import stratigraphic_predictive_native as single
from . import stratigraphic_prior_sensitivity_native as family
from .calibrated_posterior_native import _band, _optional, _q, _quoted_map

MODULE = "SciCert.UQ.StratigraphicJointForecast"
CORE = "SciCert.UQ.CalibratedJointReadingForecast"
MODULES = (*single.MODULES, CORE, MODULE)
METHODS = (single.PREDICTIVE + ".replay_weighted_sound", single.REGIONS + ".integrate_weighted_sound",
           CORE + ".chance_noise", CORE + ".cell_sound", CORE + ".integrate_sound", MODULE + ".original", MODULE + ".world_bounds",
           MODULE + ".sound")
FAMILY_METHODS = (MODULE + ".family_sound", family.MODULE + ".enclose_family")
BINDING = "STRATIGRAPHIC_JOINT_FORECAST_NATIVE_BINDING"
SCORE = "SciCert.UQ.StratigraphicJointReadingScore"
SCORE_METHODS = (SCORE + ".events_sound",)
FAMILY_SCORE_METHOD = single.SCORE + ".transformed_loss_sound"


def emit(lines, audits, request, finding, budget, theorem, namespace, physical_values):
    spec = forecast.read(request)
    require(spec is not None, BINDING)
    lines.append(f"def jointForecastPhysics : List (String × Value) := {physical_values}")
    claims = []
    archives = finding["archives"]

    def check(name, statement):
        theorem(lines, audits, name, statement)
        claims.append((name, statement))

    def archive(row):
        registered = row[forecast.FIELD]
        require(registered.keys() == spec["channels"].keys(), BINDING)
        values = []
        for name, record in sorted(registered.items()):
            original = {"channel": name, "noise_law": spec["noise_law"], **spec["channels"][name]}
            require(record.keys() == {*original, "canonical_interval", "triangular_half_width", "instrument_source",
                                      "calibration_digest"} and all(record[k] == v for k, v in original.items()), BINDING)
            instrument = (joint._string(name), _q(record["triangular_half_width"], budget),
                          _band(record["canonical_interval"], budget))
            values.append("⟨⟨" + ",".join(instrument) + "⟩," + joint._string(record["instrument_source"]) +
                          "," + joint._string(record["calibration_digest"]) + "⟩")
        return joint._list(values)

    lines.append(f"def publishedJointRegistrations : List (String × List {single.MODULE}.Registration) := "
                 f"{_quoted_map(archives, archive)}")
    check("jointForecastOriginalRegistrations",
          f"recovered.bind ({MODULE}.registrations requestValue jointForecastPhysics) = some publishedJointRegistrations")

    phases = [("fittedJointForecast", "false", "", finding)]
    if "heldout_validation" in finding:
        phases.append(("followupJointForecast", "true", "heldout_", finding["heldout_validation"]))
    for label, flag, prefix, report in phases:
        require(report[forecast.FIELD] == spec and report[forecast.NAMED].keys() == report["posteriors"].keys(), BINDING)
        predictions = _quoted_map(report[forecast.NAMED], lambda b: _optional(b, lambda pair: _band(pair, budget)))
        expected = _optional(report[forecast.HULL], lambda pair: _band(pair, budget))
        rows = []
        for archive, histories in sorted(archives.items()):
            for world, row in sorted(histories["world_reports"].items()):
                ident = f"({joint._string(archive)},{joint._string(world)})"
                masses = (_band(row[prefix + key], budget) for key in (
                    "evidence", "joint_future_reading_event_mass", "joint_future_reading_complement_mass"))
                rows.append(f"({ident},⟨{','.join(masses)}⟩)")
        lines.extend([
            f"def {label}Masses : List ({single.ORIGINALS}.WorldId × {single.PREDICTIVE}.Masses) := {joint._list(rows)}",
            f"def {label}Probabilities : List (String × Option (ℚ × ℚ)) := {predictions}",
        ])
        replay = f"{MODULE}.replay s requestValue jointForecastPhysics {flag}"
        check(label + "Worlds", f"recovered.bind (fun s => ({replay}).map (List.map (fun r => (r.id,r.output)))) "
              f"= some {label}Masses")
        check(label + "Arithmetic", f"recovered.bind (fun s => ({replay}).map ({MODULE}.probabilities s)) "
              f"= some {label}Probabilities")
        check(label + "Hull", f"{single.MODULE}.hull {label}Probabilities = {expected}")
        check(label + "Kind", f"{single.MODULE}.resultKind {label}Probabilities = {joint._string(report[forecast.KIND])}")
        check(label + "Checked", f"recovered.bind (fun s => ({replay}).map ({MODULE}.checks s)) = some true")
        name = label + "Sound"
        claim = (f"(∀ s : {single.ORIGINALS}.Reconstruction, ∀ rows : List {MODULE}.Replay, recovered = some s → "
                 f"{replay} = some rows → {MODULE}.Sound s requestValue jointForecastPhysics {flag} rows)")
        lines.extend([
            f"theorem {name} : {claim} := by", "  intro s rows hs hr",
            f"  have checked : {MODULE}.checks s rows = true := by",
            f"    simpa [hs,hr] using {label}Checked",
            f"  exact {MODULE}.sound hr checked ({single.COUPLED}.reconstructValues_sources hs)",
            "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
            f"#print axioms {name}",
        ])
        audits.append(f"{namespace}.{name}")
        claims.append((name, claim))
        if spec.get(forecast.INCLUDE_FAMILY, False):
            claims.extend(_emit_family(lines, audits, request, report, label, flag, replay, budget, theorem, namespace))
    return claims


def _emit_family(lines, audits, request, report, label, flag, replay, budget, theorem, namespace):
    registration = request[sensitivity.FIELD]
    query = sensitivity.read_query(request)
    require(query is not None, BINDING)
    terms = family.vertex_terms(report[forecast.FAMILY], registration, query, budget,
                                probability_field=forecast.VERTEX_PROBABILITY)
    module = family.MODULE
    published = label + "FamilyPublished"
    lines.append(f"def {published} : {module}.Reports := {terms}")
    expected = _optional(report[forecast.FAMILY_HULL], lambda b: _band(b, budget))
    kind = joint._string(report[forecast.FAMILY_KIND])
    vertices = f"{MODULE}.familyVertices s requestValue"
    opened = f"recovered.bind (fun s => ({replay}).bind (fun rs => ({vertices}).map"
    views = f"(rs.map {MODULE}.Replay.row)"
    claims = [
        (label + "FamilyVertices", f"{opened} ({module}.reports {views}))) = some {published}"),
        (label + "FamilyWeights", f"{opened} ({module}.checks {views}))) = some true"),
        (label + "FamilyHull", f"{module}.hull {published} = {expected}"),
        (label + "FamilyKind", f"{single.MODULE}.resultKind ({MODULE}.familyProbabilities {published}) = {kind}"),
    ]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    name = label + "FamilySound"
    sound = (f"(∀ (s : {single.ORIGINALS}.Reconstruction) (rs : List {MODULE}.Replay) (vs : {module}.Vertices), "
             f"recovered = some s → {replay} = some rs → {vertices} = some vs → "
             f"{MODULE}.FamilySound s requestValue jointForecastPhysics {flag} rs vs)")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s rs vs hs hr hv",
        f"  exact {MODULE}.family_sound hr hv",
        f"    (by simpa [hs,hr] using {label}Checked) (by simpa [hs,hr,hv] using {label}FamilyWeights)",
        f"    ({single.COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    claims.append((name, sound))
    return claims


def emit_release_score(lines, audits, assessment, budget, theorem, namespace):
    from scicert.campaign import stratigraphic_reading_validation as validation

    result = assessment[validation.JOINT_SCORE]
    after_dates = validation.CONDITIONED_DATES in assessment
    phase = "followupJointForecast" if after_dates else "fittedJointForecast"
    predictions = f"{phase}Probabilities"
    events = "publishedJointProxyEvents"
    args = f"publishedJointRegistrations {single.RELEASED_READINGS} {events}"
    rows = _quoted_map(result["channel_events"], lambda hit: str(hit).lower())
    lines.append(f"def {events} : {SCORE}.Events := {rows}")
    hit = f"({events}.all Prod.snd)"
    claims = [
        ("proxyJointReadingEvents",
         f"{SCORE}.events publishedJointRegistrations {single.RELEASED_READINGS} = some {events}"),
        ("proxyJointReadingEvent", f"{hit} = {str(result['event_observed']).lower()}"),
        ("proxyJointReadingResultKind",
         f"{single.MODULE}.resultKind {predictions} = {joint._string(result['result_kind'])}"),
    ]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    sound = f"{SCORE}.Sound {args}"
    lines.extend([
        f"theorem proxyJointReadingEventsSound : {sound} :=",
        f"  {SCORE}.events_sound proxyJointReadingEvents",
        "#print axioms proxyJointReadingEventsSound",
    ])
    audits.append(f"{namespace}.proxyJointReadingEventsSound")
    claims.append(("proxyJointReadingEventsSound", sound))
    claims.extend(single.emit_brier(lines, audits, result, budget, theorem, namespace, predictions,
                                    hit, "proxyJointReading", "publishedJointProxyLosses"))
    if validation.FAMILY_SCORE in result:
        claims.extend(_emit_family_score(lines, audits, result[validation.FAMILY_SCORE], phase, hit,
                                         budget, theorem, namespace))
    return claims


def _emit_family_score(lines, audits, result, phase, hit, budget, theorem, namespace):
    published = phase + "FamilyPublished"
    predictions = f"({MODULE}.familyProbabilities {published})"
    claims = [
        ("proxyJointFamilyResultKind",
         f"{single.MODULE}.resultKind {predictions} = {joint._string(result['result_kind'])}"),
    ]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    claims.extend(single.emit_brier(lines, audits, result, budget, theorem, namespace, predictions,
                                    hit, "proxyJointFamily", "publishedJointFamilyLosses"))
    probability = f"({family.MODULE}.hull {published})"
    loss_hull = f"({single.MODULE}.hull publishedJointFamilyLosses)"
    checks = [
        ("proxyJointFamilyHullUnit", f'{single.SCORE}.unitBands [("",{probability})] = true'),
        ("proxyJointFamilyHullTransform", f"({probability}).map ({single.SCORE}.band {hit}) = {loss_hull}"),
    ]
    for name, claim in checks:
        theorem(lines, audits, name, claim)
    claims.extend(checks)
    name = "proxyJointFamilyLossEnclosesAll"
    sound = (f"(∀ b : ℚ × ℚ, ∀ p : ℝ, {probability} = some b → ProxyCalibration.inside b p → "
             f"∃ loss, {loss_hull} = some loss ∧ ProxyCalibration.inside loss ({single.SCORE}.loss {hit} p))")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro b p covered physical",
        f"  exact {FAMILY_SCORE_METHOD} proxyJointFamilyHullUnit proxyJointFamilyHullTransform covered physical",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    claims.append((name, sound))
    return claims
