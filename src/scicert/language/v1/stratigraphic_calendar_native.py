"""Certify the calendar-age interval against the original physical posterior inputs."""
from scicert.core.errors import require
from scicert.packages.earth_science import stratigraphic_calendar as calendar

from . import joint_identification_native as joint
from .calibrated_posterior_native import _band, _optional, _quoted_map

MODULE = "SciCert.UQ.StratigraphicCalendarPosterior"
TARGET = "SciCert.UQ.StratigraphicCalendarTarget"
MODES = "SciCert.UQ.StratigraphicCalendarModes"
MODE_METHOD = MODES + ".physical_mode_weights"
ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"
MEASURE = "SciCert.UQ.StratigraphicPosteriorMeasure"
REPORTS = "SciCert.UQ.StratigraphicPosteriorReports"
METHODS = [f"{MODULE}.{name}" for name in ("age_value", "window_iff", "realized_window", "reconstructed_sources",
                                          "reconstructed_originals")]
TARGET_METHODS = [f"{TARGET}.{name}" for name in ("original_clock", "restricted_support", "physical_bounds",
                                                   "scenario_sound", "sound")]
BINDING = "STRATIGRAPHIC_CALENDAR_NATIVE_BINDING"


def emit(lines, audits, request, finding, budget, theorem, namespace):
    window = request[calendar.FIELD]
    require(finding[calendar.FIELD] == window, BINDING)
    event = joint._string(window["event"])
    interval = _band(window["years_bp"], budget)
    recovered = f"({MODULE}.reconstruct requestValue originalFlow)"
    obligations = []

    def check(name, claim):
        theorem(lines, audits, name, claim)
        obligations.append((name, claim))

    include_target = window.get("include_target", False)
    retain_modes = window.get("retain_modes", False)
    flags = ",".join(str(flag).lower() for flag in (include_target, retain_modes))
    check("calendarWindowAdopted", f"{MODULE}.readWindow requestValue = some ⟨{event},{interval},{flags}⟩")
    check("calendarGeometry", f"{recovered}.map {ORIGINALS}.Reconstruction.geometry = some true")
    check("calendarDateSeparation", f"{recovered}.map {ORIGINALS}.Reconstruction.datesSeparated = some true")
    check("calendarPriors", f"{recovered}.map (·.priors) = recovered.map (·.priors)")
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, {recovered} = some s → "
             f"{MODULE}.BoundToOriginals requestValue originalFlow s)")
    name = "calendarWindowOriginals"
    lines.extend([f"theorem {name} : {claim} := fun _ h => {MODULE}.reconstructed_originals h",
                  f"#print axioms {name}"])
    audits.append(f"{namespace}.{name}")
    obligations.append((name, claim))
    phases = [("calendarFitted", "false", finding)]
    if "heldout_validation" in finding:
        phases.append(("calendarFollowup", "true", finding["heldout_validation"]))
    for phase, flag, report in phases:
        require(report[calendar.FIELD] == window and report[calendar.NAMED].keys() == report["posteriors"].keys()
                and all((band is None) == (report["posteriors"][label]["status"] != "BOUNDED")
                        for label, band in report[calendar.NAMED].items()), BINDING)
        bands = _quoted_map(report[calendar.NAMED], lambda b: _optional(b, lambda x: _band(x, budget)))
        hull = _optional(report[calendar.PROBABILITY], lambda b: _band(b, budget))
        check(phase + "Named", f"{recovered}.bind (fun s => {MODULE}.probabilities s {flag}) = some {bands}")
        check(phase + "Hull", f"{recovered}.bind (fun s => {MODULE}.probabilityHull s {flag}) = some ({hull})")
        evidence = f"(fun s => {MODULE}.evidence s {flag})"
        check(phase + "Evidence", f"{recovered}.bind {evidence} = recovered.bind {evidence}")
        check(phase + "Weights", f"{recovered}.bind (fun s => (s.phaseIntegrals {flag}).map "
              f"({REPORTS}.weightsOK s)) = some true")
        check(phase + "Masses", f"{recovered}.bind (fun s => (s.phaseIntegrals {flag}).map "
              f"{MEASURE}.nonnegativeTargetMasses) = some true")
        for suffix, proposition, method in (
                ("NamedPhysical", "PhysicalNamedTargetEncloses", "phase_physical_named"),
                ("HullPhysical", "PhysicalTargetEncloses", "phase_physical_encloses")):
            name = phase + suffix
            claim = (f"(∀ s : {ORIGINALS}.Reconstruction, {recovered} = some s → "
                     f"{MEASURE}.{proposition} s {flag})")
            lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                          f"  exact {MEASURE}.{method} s {flag} ({MODULE}.reconstructed_sources hs)",
                          "    (by simpa [hs] using calendarGeometry) (by simpa [hs] using calendarDateSeparation)",
                          f"    (by simpa [hs] using {phase}Weights) (by simpa [hs] using {phase}Masses)",
                          f"#print axioms {name}"])
            audits.append(f"{namespace}.{name}")
            obligations.append((name, claim))
        if include_target:
            obligations.extend(_emit_target(lines, audits, phase + "Target", flag, report, budget, theorem, namespace))
        if retain_modes:
            obligations.extend(_emit_modes(lines, audits, phase, flag, report, budget, theorem, namespace))
    return obligations


def _emit_target(lines, audits, phase, flag, report, budget, theorem, namespace):
    records = report[calendar.TARGET_NAMED]
    require(records.keys() == report["posteriors"].keys(), BINDING)

    def option(value):
        return _optional(value, lambda pair: _band(pair, budget))

    def render(record):
        require(record.keys() == {"window_evidence", "joint_target_and_window_probability",
                                  "target_probability_given_window"}, BINDING)
        return "⟨" + ",".join((_band(record["window_evidence"], budget),
                               option(record["joint_target_and_window_probability"]),
                               option(record["target_probability_given_window"]))) + "⟩"

    lines.append(f"def {phase}Published : List (String × {TARGET}.Report) := {_quoted_map(records, render)}")
    context = f"recovered originalFlow requestValue {flag}"
    computed = f"({TARGET}.replayReports {context})"
    checks = [
        (phase + "Checked", f"{TARGET}.replayChecks {context} = some true"),
        (phase + "Reports", f"{computed} = some {phase}Published"),
        (phase + "Joint", f"{computed}.map ({TARGET}.hull {TARGET}.Report.joint) = some ({option(report[calendar.JOINT])})"),
        (phase + "Conditional", f"{computed}.map ({TARGET}.hull {TARGET}.Report.conditional) = "
                                 f"some ({option(report[calendar.CONDITIONAL])})"),
    ]
    for name, claim in checks:
        theorem(lines, audits, name, claim)
    name = phase + "Sound"
    claim = (f"(∀ (s : {ORIGINALS}.Reconstruction) (f : {MODULE}.Flow) (q : {MODULE}.Window) "
             f"(rows : List {TARGET}.Replay), recovered = some s → originalFlow = some f → "
             f"{MODULE}.readWindow requestValue = some q → q.includeTarget = true → "
             f"{TARGET}.replays s f q {flag} = some rows → {TARGET}.Sound s f q {flag} rows)")
    lines.extend([f"theorem {name} : {claim} := by",
                  "  intro s f q rows hs hf hq enabled hr",
                  f"  have verified : {TARGET}.checks s rows = true := by",
                  f"    simpa [{TARGET}.replayChecks,{TARGET}.readReplays,hs,hf,hq,enabled,hr] using {phase}Checked",
                  f"  exact {TARGET}.sound hr verified",
                  "    (SciCert.UQ.CoupledStratigraphicPosterior.reconstructValues_sources hs)",
                  "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                  f"#print axioms {name}"])
    audits.append(f"{namespace}.{name}")
    return [*checks, (name, claim)]


def mode_archives(values, budget):
    return _quoted_map(values, lambda pair: _band(pair, budget))


def mode_worlds(values, budget):
    return joint._list(
        f"(({joint._string(archive)},{joint._string(world)}),{_band(pair, budget)})"
        for archive, rows in sorted(values.items()) for world, pair in sorted(rows.items()))


def mode_view(record, budget, *, normalizer):
    archives, worlds = record["archive_probabilities"], record["archive_and_world_probabilities"]
    require((archives is None) == (worlds is None) == (record["status"] != "BOUNDED"), BINDING)
    conditional = "none" if archives is None else f"some ⟨{mode_archives(archives, budget)},{mode_worlds(worlds, budget)}⟩"
    return f"⟨{_band(record[normalizer], budget)},{joint._string(record['status'])},{conditional}⟩"


def _emit_modes(lines, audits, phase, flag, report, budget, theorem, namespace):
    recovered = f"({MODULE}.reconstruct requestValue originalFlow)"
    records = report[calendar.MODE_NAMED]
    require(records.keys() == report["posteriors"].keys(), BINDING)

    def render(record):
        require(record.keys() == {"status", "window_evidence", "archive_probabilities", "archive_and_world_probabilities"},
                BINDING)
        return mode_view(record, budget, normalizer="window_evidence")

    label = phase + "Modes"
    lines.append(f"def {label}Published : {MODES}.Views := {_quoted_map(records, render)}")
    checks = [
        (label + "Roster", f"{recovered}.bind (fun s => (s.phaseIntegrals {flag}).map ({MODES}.checks s)) = some true"),
        (label + "Reports", f"{recovered}.bind (fun s => {MODES}.reports s {flag}) = some {label}Published"),
        (label + "Archives", f"{recovered}.map (fun s => {MODES}.archiveHulls s {label}Published) = "
                              f"some ({_optional(report[calendar.ARCHIVE_MODES], lambda axes: mode_archives(axes, budget))})"),
        (label + "Worlds", f"{recovered}.map (fun s => {MODES}.worldHulls s {label}Published) = "
                            f"some ({_optional(report[calendar.WORLD_MODES], lambda axes: mode_worlds(axes, budget))})"),
    ]
    for name, claim in checks:
        theorem(lines, audits, name, claim)
    name = label + "Sound"
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, {recovered} = some s → {MODES}.PhysicalModeWeights s {flag})")
    lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                  f"  exact {MODE_METHOD} s {flag} ({MODULE}.reconstructed_sources hs)",
                  "    (by simpa [hs] using calendarGeometry) (by simpa [hs] using calendarDateSeparation)",
                  f"    (by simpa [hs] using {phase}Weights) (by simpa [hs] using {phase}Masses)",
                  f"    (by simpa [hs] using {label}Roster)",
                  f"#print axioms {name}"])
    audits.append(f"{namespace}.{name}")
    return [*checks, (name, claim)]
