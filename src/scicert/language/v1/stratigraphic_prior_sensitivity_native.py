"""Replay adopted prior-sensitivity vertices and their continuous family theorem."""
from scicert.core.errors import require
from scicert.packages.earth_science import stratigraphic_prior_sensitivity as sensitivity

from . import joint_identification_native as joint
from .calibrated_posterior_native import _band, _optional, _q, _quoted_map

MODULE = "SciCert.UQ.StratigraphicPriorSensitivity"
MODES = "SciCert.UQ.StratigraphicPriorModeSensitivity"
MODE_METHODS = (MODES + ".sound", MODES + ".modes_from_evidence", MODULE + ".enclose_family")
ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"
COUPLED = "SciCert.UQ.CoupledStratigraphicPosterior"
METHODS = [f"{MODULE}.{name}" for name in ("world_bounds", "vertex_probability", "mixedMass_as_weights", "mixed_prior", "sound")]
BINDING = "STRATIGRAPHIC_PRIOR_SENSITIVITY_NATIVE_BINDING"


def vertex_terms(report, raw, query, budget, *, probability_field="target_event_probability"):
    baseline, fraction, alternatives = query
    names = [baseline, *alternatives] if fraction else [baseline]
    require(report.keys() == {"law", "registration", "vertices"} and report["law"] == sensitivity.LAW
            and report["registration"] == raw and report["vertices"].keys() == set(names), BINDING)

    def value(name):
        row = report["vertices"][name]
        require(row.keys() == {"status", "normalizer", probability_field}, BINDING)
        normalizer = _band(row["normalizer"], budget)
        status = joint._string(row["status"])
        probability = _optional(row[probability_field], lambda bound: _band(bound, budget))
        return f"({joint._string(name)},⟨{normalizer},{status},{probability}⟩)"

    return joint._list(map(value, names))


def emit_mode_reports(lines, audits, phase, label, roster, query, computed, budget, theorem):
    baseline, fraction, alternatives = query
    names = [baseline, *alternatives] if fraction else [baseline]
    reports = phase[sensitivity.MODE_VERTICES]
    require(reports.keys() == set(names), BINDING)
    worlds = tuple((archive, world) for archive, rows in sorted(roster.items()) for world in sorted(rows))
    for row in reports.values():
        require(row.keys() == {"status", "normalizer", "archive_probabilities", "archive_and_world_probabilities"},
                BINDING)
        archives, by_world = row["archive_probabilities"], row["archive_and_world_probabilities"]
        if row["status"] == "BOUNDED":
            require(archives.keys() == by_world.keys() == roster.keys()
                    and all(by_world[a].keys() == roster[a].keys() for a in roster), BINDING)
        else:
            require(archives is None and by_world is None, BINDING)

    def values(archive, world=None):
        entries = []
        for name in names:
            row = reports[name]
            band = None
            if row["status"] == "BOUNDED":
                band = (row["archive_probabilities"][archive] if world is None
                        else row["archive_and_world_probabilities"][archive][world])
            normalizer = _band(row["normalizer"], budget)
            status = joint._string(row["status"])
            probability = _optional(band, lambda b: _band(b, budget))
            entries.append(f"({joint._string(name)},⟨{normalizer},{status},{probability}⟩)")
        return joint._list(entries)

    archive_terms = joint._list(f"({joint._string(a)},{values(a)})" for a in sorted(roster))
    world_terms = joint._list(f"(({joint._string(a)},{joint._string(w)}),{values(a,w)})" for a, w in worlds)
    published = label + "Published"
    lines.append(f"def {published} : {MODES}.Published := ⟨{archive_terms},{world_terms}⟩")
    archives = _optional(phase[sensitivity.ARCHIVES], lambda m: _quoted_map(m, lambda b: _band(b, budget)))
    world_hulls = _optional(phase[sensitivity.WORLDS], lambda m: joint._list(
        f"(({joint._string(a)},{joint._string(w)}),{_band(band, budget)})"
        for a, rows in sorted(m.items()) for w, band in sorted(rows.items())))
    claims = [
        (label + "Request", f"{MODES}.authorized requestValue = {MODULE}.read requestValue"),
        (label + "Vertices", f"{computed} = some {published}"),
        (label + "Archives", f"{MODES}.archiveHulls {published} = {archives}"),
        (label + "Worlds", f"{MODES}.worldHulls {published} = {world_hulls}"),
        (label + "Kind", f"{MODES}.resultKind {published} = {joint._string(phase[sensitivity.MODE_KIND])}"),
    ]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    return claims


def emit(lines, audits, request, finding, budget, theorem, namespace):
    query = sensitivity.read_query(request)
    require(query is not None, BINDING)
    baseline, _, alternatives = query
    raw = request[sensitivity.FIELD]
    claim = (f"{MODULE}.read requestValue = some ⟨{joint._string(baseline)},{_q(raw['contamination'], budget)},"
             f"{joint._list(map(joint._string, alternatives))}⟩")
    theorem(lines, audits, "priorSensitivityAdopted", claim)
    claims = [("priorSensitivityAdopted", claim)]
    phases = [("fittedFamily", "false", finding)]
    if "heldout_validation" in finding:
        phases.append(("followupFamily", "true", finding["heldout_validation"]))
    for label, flag, phase in phases:
        terms = vertex_terms(phase[sensitivity.FIELD], raw, query, budget)
        lines.append(f"def {label}Published : {MODULE}.Reports := {terms}")
        replay = f"({MODULE}.replay recovered requestValue {flag})"
        expected = _optional(phase[sensitivity.HULL], lambda band: _band(band, budget))
        checks = [
            (label + "Vertices", f"{replay}.map (fun (rows,vs) => {MODULE}.reports rows vs) = some {label}Published"),
            (label + "Hull", f"{MODULE}.hull {label}Published = {expected}"),
            (label + "Weights", f"{replay}.map (fun (rows,vs) => {MODULE}.checks rows vs) = some true"),
            (label + "Masses", f"{replay}.map (fun (rows,_) => {MODULE}.nonnegative rows) = some true"),
        ]
        for name, check in checks:
            theorem(lines, audits, name, check)
        name = label + "Sound"
        sound = (f"(∀ (s : {ORIGINALS}.Reconstruction) (q : {MODULE}.Registration), recovered = some s → "
                 f"{MODULE}.read requestValue = some q → {MODULE}.Sound s q {flag})")
        lines.extend([f"theorem {name} : {sound} := by", "  intro s q hs hq",
                      f"  refine {MODULE}.sound s q {flag} ({COUPLED}.reconstructValues_sources hs)",
                      "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation) ?_",
                      "  intro rows vs hrows hvs",
                      "  constructor",
                      f"  · simpa [{MODULE}.replay,hs,hq,hrows,hvs] using {label}Masses",
                      f"  · simpa [{MODULE}.replay,hs,hq,hrows,hvs] using {label}Weights",
                      f"#print axioms {name}"])
        audits.append(f"{namespace}.{name}")
        claims.extend([*checks, (name, sound)])
        if sensitivity.MODE_VERTICES in phase:
            roster = {a: row["world_reports"] for a, row in finding["archives"].items()}
            claims.extend(_emit_modes(lines, audits, phase, label, flag, roster, query, budget, theorem, namespace))
    return claims


def _emit_modes(lines, audits, phase, family_label, flag, roster, query, budget, theorem, namespace):
    label = family_label + "Modes"
    computed = f"recovered.bind (fun s => {MODES}.replay s requestValue {flag})"
    claims = emit_mode_reports(lines, audits, phase, label, roster, query, computed, budget, theorem)
    name = label + "Sound"
    sound = (f"(∀ (s : {ORIGINALS}.Reconstruction) (q : {MODULE}.Registration), recovered = some s → "
             f"{MODES}.authorized requestValue = some q → {MODES}.Sound s q {flag})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s q hs hq",
        f"  have priorRead := {label}Request.symm.trans hq",
        f"  refine {MODES}.sound s q {flag} ({COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation) ?_",
        "  intro rows vs hrows hvs",
        "  constructor",
        f"  · simpa [{MODULE}.replay,hs,priorRead,hrows,hvs] using {family_label}Masses",
        f"  · simpa [{MODULE}.replay,hs,priorRead,hrows,hvs] using {family_label}Weights",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    claims.append((name, sound))
    return claims
