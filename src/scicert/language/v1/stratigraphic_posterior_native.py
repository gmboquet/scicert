"""Replay calibrated posterior arithmetic from original inputs in GeoLean."""
from pathlib import Path

from scicert.core import lean_imports, wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, digest, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.core.owned_library import ordered_imports
from scicert.evidence import (affine_history_integrals, bounded_affine_history_integrals, calibrated_proxy_integrals,
                             chronology_proxy, continuous_history, joint_chronology, physical_history_posterior)
from scicert.numerics import affine_polygon, closed_intervals, triangular_envelopes
from scicert.packages.earth_science import stratigraphic_calendar, stratigraphic_posterior, stratigraphic_prior_sensitivity
from scicert.packages.earth_science import stratigraphic_evidence_comparison
from scicert.packages.earth_science import stratigraphic_closed_reading_support as closed_support
from scicert.packages.earth_science import (stratigraphic_joint_forecast, stratigraphic_mode_weights,
                                               stratigraphic_reading_update)
from scicert.packages.evidence import original_bytes

from . import calibrated_projection_native, calibrated_stratigraphic_native, joint_identification_native as joint
from . import stratigraphic_identification_native as affine
from . import calibrated_posterior_native as polygon
from .calibrated_posterior_native import INTEGRALS, _band, _optional, _q, _quoted_map
from .scientific import bind_source

FORMAT = "scicert-native-stratigraphic-posterior-arithmetic/1"
COUPLED_FORMAT = "scicert-native-stratigraphic-posterior-arithmetic/2"
COUPLED = "SciCert.UQ.CoupledStratigraphicPosterior"
COUPLED_FLOW = "SciCert.UQ.CoupledStratigraphicOriginals"
COUPLED_SIGNALS = "SciCert.UQ.CoupledStratigraphicSignals"
CALIBRATED_SIGNALS = "SciCert.UQ.CalibratedStratigraphicSignals"
CANONICAL_SIGNALS = "SciCert.UQ.StratigraphicCanonicalSignals"
REPORTS = "SciCert.UQ.StratigraphicPosteriorReports"
MEASURE = "SciCert.UQ.StratigraphicPosteriorMeasure"
DATE_MEASURE = "SciCert.UQ.StratigraphicDateMeasure"
MOMENT_MEASURE = "SciCert.UQ.StratigraphicMomentMeasure"
MOMENT_CORE = "SciCert.UQ.CalibratedMomentMeasure"
ORDER_MEASURE = "SciCert.UQ.StratigraphicOrderMeasure"
ORDER_CORE = "SciCert.UQ.CalibratedOrderMeasure"
WORLD_WEIGHTS = "SciCert.UQ.StratigraphicWorldWeights"
JOINT_MEASURE = "SciCert.UQ.StratigraphicJointMeasure"
MIXTURE_MEASURE = "SciCert.UQ.LikelihoodMixtureMeasure"
POSTERIOR_LAW = "SciCert.UQ.StratigraphicPosteriorLaw"
NAMESPACE = "SciCertStratigraphicPosterior"
ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"
MIXTURE = "SciCert.UQ.StratigraphicPosteriorMixture"
MODULES = tuple(dict.fromkeys([
    *calibrated_projection_native.MODULES, affine.CELLS, affine.DATES, affine.ORIGINALS,
    calibrated_stratigraphic_native.ORIGINALS, *polygon.MODULES, "SciCert.UQ.CalibratedPosteriorStudy",
    ORIGINALS, MIXTURE, "SciCert.UQ.CalibratedPosteriorBounds",
    "SciCert.UQ.CalibratedPosteriorStudyBounds", REPORTS, MEASURE, DATE_MEASURE,
    "SciCert.UQ.CalibratedMomentBounds", MOMENT_CORE, MOMENT_MEASURE, WORLD_WEIGHTS,
    ORDER_CORE, ORDER_MEASURE, JOINT_MEASURE, MIXTURE_MEASURE, POSTERIOR_LAW, CANONICAL_SIGNALS,
]))
METHODS = (wire_document_native.METHOD, affine.DATES + ".reconstruct_sound",
           calibrated_stratigraphic_native.ORIGINALS + ".restrict_fits_iff",
           *polygon.METHODS, ORIGINALS + ".original_sensor_error", ORIGINALS + ".reconstructValues_sources",
           MEASURE + ".phase_physical_named", MEASURE + ".phase_physical_encloses",
           DATE_MEASURE + ".physical_date_predictions", MOMENT_CORE + ".verify_regions_sound",
           MOMENT_MEASURE + ".physical_means_enclose", WORLD_WEIGHTS + ".physical_weights_enclose",
           ORIGINALS + ".physicalDomain_fits", ORIGINALS + ".ArchiveIntegrals.Original.dated_support_iff",
           JOINT_MEASURE + ".phase_sound", JOINT_MEASURE + ".date_sound",
           POSTERIOR_LAW + ".phase_law", POSTERIOR_LAW + ".date_law",
           POSTERIOR_LAW + ".phase_update_law")


def _scenario(report, budget):
    normalizer = _band(report["normalizer"], budget)
    lo, hi = closed_intervals.components([report["normalizer"]])[0]
    status = "BOUNDED" if lo > 0 else "ZERO_EVIDENCE" if hi == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
    require(report["status"] == status, "STRATIGRAPHIC_POSTERIOR_NATIVE_STATUS")
    if status != "BOUNDED":
        require(all(report[key] is None for key in ("archive_probabilities", "archive_and_world_probabilities",
                                                   "target_event_probability", "target_posterior_mean")),
                "STRATIGRAPHIC_POSTERIOR_NATIVE_STATUS")
        return f"⟨{normalizer},none⟩"
    worlds = joint._list(
        f"(({joint._string(a)},{joint._string(w)}),{_band(probability, budget)})"
        for a, rows in sorted(report["archive_and_world_probabilities"].items()) for w, probability in sorted(rows.items()))
    archives = _quoted_map(report["archive_probabilities"], lambda p: _band(p, budget))
    orders = joint._list(_band(report[k], budget) for k in
                         ("temporal_order_probability", "reverse_temporal_order_probability", "temporal_tie_probability")
                         if k in report)
    predictions = _quoted_map(report.get("withheld_prediction_means", {}), lambda p: _band(p, budget))
    event = _band(report["target_event_probability"], budget)
    mean = _band(report["target_posterior_mean"], budget)
    return f"⟨{normalizer},some ⟨{worlds},{archives},{event},{mean},{orders},{predictions}⟩⟩"


def _theorem(lines, audits, name, proposition):
    lines.extend([f"theorem {name} : {proposition} := " +
                  kernel_decision(proposition, "STRATIGRAPHIC_POSTERIOR_ARITHMETIC_MISMATCH"),
                  f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")


def _emit_archives(lines, audits, finding, budget):
    archived, world_rows = [], []
    for name, archive in sorted(finding["archives"].items()):
        dates = []
        for cell in archive["dated_cells"]:
            fit = _q(cell["prior_mass_with_fit_dates"], budget)
            validation = _optional(cell.get("prior_mass_with_heldout_dates"), lambda p: f"({_q(p, budget)})")
            dates.append(f"⟨{cell['calibration_cell']},{fit},{validation}⟩")
        archived.append(f"({joint._string(name)},({_q(archive['physical_prior_area'], budget)},{joint._list(dates)}))")
        for world, record in sorted(archive["world_reports"].items()):
            fit = _band(record["evidence"], budget)
            validation = _optional(record.get("heldout_evidence"), lambda p: _band(p, budget))
            exact = str("target_support_closure" in record).lower()
            world_rows.append(f"(({joint._string(name)},{joint._string(world)}),({fit},{validation},{exact}))")

    lines.append(f"def publishedAreas : List (String × (ℚ × List {ORIGINALS}.CellAreas)) := {joint._list(archived)}")
    lines.append(f"def publishedEvidence : List ((String × String) × ((ℚ × ℚ) × Option (ℚ × ℚ) × Bool)) := "
                 f"{joint._list(world_rows)}")
    lines.extend([
        f"def areas (s : {ORIGINALS}.Reconstruction) := s.archives.map (fun a => (a.name,(a.area,a.cells)))",
        f"def evidence (s : {ORIGINALS}.Reconstruction) := s.archives.flatMap fun a => a.worlds.map fun w =>",
        "  ((a.name,w.name),(w.fit.masses.evidence,w.followup.map (fun r => r.masses.evidence),w.fit.exact && w.zeroDefect))",
    ])
    return [
        ("originalAreas", "recovered.map areas = some publishedAreas"),
        ("originalEvidence", "recovered.map evidence = some publishedEvidence"),
    ]


def _emit_errors(lines, finding, budget):
    rows = []
    for archive, archive_report in sorted(finding["archives"].items()):
        for world, record in sorted(archive_report["world_reports"].items()):
            target = f"({_q(record['target_reduction_error'], budget)},"
            target += f"{_q(record['target_structural_discrepancy'], budget)})"
            inputs, outputs = [], []
            for name, channel in sorted(record["channels"].items()):
                values = (_q(channel[k], budget) for k in (
                    "physical_input_reduction_error", "physical_input_structural_discrepancy",
                    "calibration_output_discrepancy"))
                inputs.append(f"({joint._string(name)},({','.join(values)}))")
                on_support = channel["on_dated_support"]
                if on_support:
                    values = (_q(on_support[k], budget) for k in (
                        "max_abs_slope", "reduction_error", "structural_error", "calibration_discrepancy"))
                    outputs.append(f"({joint._string(name)},⟨{','.join(values)}⟩)")
            key = f"({joint._string(archive)},{joint._string(world)})"
            rows.append(f"({key},({target},{joint._list(inputs)},{joint._list(outputs)}))")
    lines.extend([
        f"def publishedErrors : List ((String × String) × ((ℚ × ℚ) × List (String × (ℚ × ℚ × ℚ)) × "
        f"List (String × {INTEGRALS}.SensorErrors))) := {joint._list(rows)}",
        f"def errors (s : {ORIGINALS}.Reconstruction) := s.archives.flatMap fun a => a.worlds.map fun w =>",
        "  ((a.name,w.name),((w.target.reduction,w.target.structural),",
        "    w.sensors.map (fun (name,response,discrepancy) => (name,(response.reduction,response.structural,discrepancy))),",
        "    w.fit.errors))",
    ])
    return "originalErrors", "recovered.map errors = some publishedErrors"


def _emit_report(lines, phase, report, budget):
    records = _quoted_map(report["posteriors"], lambda item: _scenario(item, budget))
    logic = "false" if phase == "fitted" else "true"
    lines.extend([
        f"def {phase}Published : List (String × {MIXTURE}.ScenarioReport) := {records}",
        f"def {phase}Report (s : {ORIGINALS}.Reconstruction) := {MIXTURE}.scenarios s {logic}",
        f"def {phase}Kind (s : {ORIGINALS}.Reconstruction) := {MIXTURE}.phaseKind s {logic}",
    ])
    return [
        (phase + "Arithmetic", f"recovered.bind {phase}Report = some {phase}Published"),
        (phase + "ResultKind", f"recovered.bind {phase}Kind = some {joint._string(report['result_kind'])}"),
    ]


def _emit_physical_order(lines, audits, phase, followup, ordering, source_module):
    first, second = (joint._string(ordering[k]) for k in ("first", "second"))
    checked = phase + "PhysicalOrderChecks"
    check_claim = (f"recovered.map (fun s => {ORDER_MEASURE}.orderChecks s "
                   f"{followup} {first} {second}) = some true")
    _theorem(lines, audits, checked, check_claim)
    name = phase + "PhysicalOrder"
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
             f"{ORDER_MEASURE}.PhysicalOrderEncloses s {followup} ∧ "
             f"{ORDER_MEASURE}.PhysicalOrderRelation s {followup})")
    lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                  f"  have enabled : {ORDER_MEASURE}.orderChecks s {followup} {first} {second} = true := by",
                  f"    simpa [hs] using {checked}",
                  f"  have sound := {ORDER_MEASURE}.physical_order_encloses s {followup} enabled",
                  f"    ({source_module}.reconstructValues_sources hs)",
                  "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                  f"    (by simpa [hs] using {phase}WeightsOK)",
                  f"  exact ⟨sound, {ORDER_MEASURE}.physical_order_relation s {followup} sound⟩",
                  f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")
    return [(checked, check_claim), (name, claim)]


def _emit_physical_means(lines, audits, phase, followup, source_module):
    worlds = phase + "WorldMoments"
    mixture = phase + "MeanMixtures"
    _theorem(lines, audits, worlds,
             f"recovered.map (fun s => {MOMENT_MEASURE}.worldChecks s {followup}) = some true")
    _theorem(lines, audits, mixture, f"recovered.bind (fun s => (s.phaseIntegrals {followup}).map "
             f"({MOMENT_MEASURE}.meansChecks s)) = some true")
    name = phase + "PhysicalMeans"
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
             f"{MOMENT_MEASURE}.PhysicalMeansEnclose s {followup})")
    lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                  f"  exact {MOMENT_MEASURE}.physical_means_enclose s {followup}",
                  f"    (by simpa [hs] using {worlds}) (by simpa [hs] using {mixture})",
                  f"    ({source_module}.reconstructValues_sources hs)",
                  "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                  f"    (by simpa [hs] using {phase}WeightsOK)",
                  f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")
    return name, claim


def _emit_physical_weights(lines, audits, phase, followup, source_module):
    checked = phase + "WorldRosterAndEvidence"
    _theorem(lines, audits, checked, f"recovered.bind (fun s => (s.phaseIntegrals {followup}).map "
             f"({WORLD_WEIGHTS}.phaseChecks s)) = some true")
    name = phase + "PhysicalWeights"
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
             f"{WORLD_WEIGHTS}.PhysicalWeightsEnclose s {followup})")
    lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                  f"  exact {WORLD_WEIGHTS}.physical_weights_enclose s {followup}",
                  f"    ({source_module}.reconstructValues_sources hs)",
                  "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                  f"    (by simpa [hs] using {phase}WeightsOK) (by simpa [hs] using {checked})",
                  f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")
    return name, claim


def _emit_original_signals(lines, audits, *, coupled, has_followup):
    if coupled:
        name, module, originals, retained, mode = (
            "originalCoupledSignals", COUPLED_SIGNALS, COUPLED_FLOW, "originalFlow", "true")
    else:
        name, module, originals, retained, mode = (
            "originalCalibratedSignals", CALIBRATED_SIGNALS, calibrated_stratigraphic_native.ORIGINALS,
            "originalProfiles", "false")
    claim = (f"(∀ s : {ORIGINALS}.Reconstruction, ∀ physical : {originals}.Reconstruction, "
             f"recovered = some s → {retained} = some physical → ∃ q, "
             f"{ORIGINALS}.readRequest requestValue {mode} = some q ∧ {module}.OriginalSignals s physical q)")
    lines.extend([f"theorem {name} : {claim} := by", "  intro s physical hs hp",
                  f"  exact {module}.reconstructed_signals hs hp", f"#print axioms {name}"])
    audits.append(f"{NAMESPACE}.{name}")
    channel_names = "originalCanonicalChannelNames"
    names_claim = f"{retained}.map {module}.canonicalNames = some true"
    _theorem(lines, audits, channel_names, names_claim)
    canonical_name = "originalCanonicalPosterior"
    parts = [f"{module}.CanonicalFamily s physical q signals", f"{POSTERIOR_LAW}.PhaseLawFor s false signals"]
    proof = ["canonical", "fittedPhysicalPosteriorLaw s hs signals"]
    if has_followup:
        parts.extend([f"{POSTERIOR_LAW}.PhaseLawFor s true signals", f"{POSTERIOR_LAW}.DateLawFor s signals",
                      f"{POSTERIOR_LAW}.PhaseUpdateLawFor s signals"])
        proof.extend(["followupPhysicalPosteriorLaw s hs signals", "fittedLawDatePrediction s hs signals",
                      "heldoutLawConditionsFitted s hs signals"])
    canonical_claim = (f"(∀ s : {ORIGINALS}.Reconstruction, ∀ physical : {originals}.Reconstruction, "
                       f"recovered = some s → {retained} = some physical → ∃ q, "
                       f"{ORIGINALS}.readRequest requestValue {mode} = some q ∧ "
                       f"∃ signals : {JOINT_MEASURE}.SignalFamily s, " + " ∧ ".join(parts) + ")")
    lines.extend([
        f"theorem {canonical_name} : {canonical_claim} := by", "  intro s physical hs hp",
        f"  obtain ⟨q, read, signals, canonical⟩ := {module}.reconstructed_canonical_family hs hp",
        "    (by simpa [hs] using originalGeometry) (by simpa [hp] using originalCanonicalChannelNames)",
        "  exact ⟨q, read, signals, " + ", ".join(proof) + "⟩",
        f"#print axioms {canonical_name}",
    ])
    audits.append(f"{NAMESPACE}.{canonical_name}")
    return ((name, claim), (channel_names, names_claim), (canonical_name, canonical_claim))


def _emit_joint_phase(lines, audits, phase, followup, ordering, source_module):
    available = phase + "OriginalSupportAvailable"
    _theorem(lines, audits, available,
             f"recovered.map (fun s => {JOINT_MEASURE}.available s {followup}) = some true")
    name = phase + "JointPhysicalReport"
    claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {JOINT_MEASURE}.PhaseSound s {followup})"
    lines.extend([
        f"theorem {name} : {claim} := by", "  intro s hs",
        f"  refine {JOINT_MEASURE}.phase_sound s {followup} ({source_module}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"    (by simpa [hs] using {available}) (by simpa [hs] using originalPriorNamesDistinct)",
        f"    (by simpa [hs] using {phase}WorldRosterAndEvidence)",
        f"    ({phase}PhysicalWeights s hs) ({phase}PhysicalMeans s hs)",
        f"    ({phase}PhysicalNamedTargets s hs) ({phase}PhysicalTargetRange s hs) ?_",
    ])
    if ordering is None:
        lines.extend(["  intro enabled", "  have disabled : s.order = false := by simpa [hs] using originalOrderDisabled",
                      "  rw [disabled] at enabled", "  cases enabled"])
    else:
        first, second = (joint._string(ordering[k]) for k in ("first", "second"))
        lines.extend(["  intro _",
                      f"  have checked : {ORDER_MEASURE}.orderChecks s {followup} {first} {second} = true := by",
                      f"    simpa [hs] using {phase}PhysicalOrderChecks",
                      f"  exact ⟨fun a ha => {ORDER_MEASURE}.order_clock checked a ha, ({phase}PhysicalOrder s hs).1⟩"])
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")
    return name, claim


def _emit_phase_law(lines, audits, phase, followup, source_module):
    name = phase + "PhysicalPosteriorLaw"
    claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {POSTERIOR_LAW}.PhaseLaw s {followup})"
    lines.extend([
        f"theorem {name} : {claim} := by", "  intro s hs",
        f"  exact {POSTERIOR_LAW}.phase_law s {followup} ({source_module}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"    (by simpa [hs] using {phase}OriginalSupportAvailable) (by simpa [hs] using {phase}WorldMoments)",
        f"    (by simpa [hs] using {phase}WeightsOK) (by simpa [hs] using {phase}WorldRosterAndEvidence)",
        f"    ({phase}JointPhysicalReport s hs)",
        f"#print axioms {name}",
    ])
    audits.append(f"{NAMESPACE}.{name}")
    return name, claim


def _emit_original_claim(lines, audits, inputs, obligations, *, coupled, future_reading=False, joint_forecast=False):
    data, models, date_proof, physical_proof = inputs
    claims = " ∧\n      ".join(claim for _, claim in obligations)
    # Local definitions bind proof expressions without rewriting quoted scientific identifiers.
    bindings = ["let recovered := study r c ds ps", "let requestValue := r"]
    if future_reading:
        bindings.append("let predictivePhysics := ps")
    if joint_forecast:
        bindings.append("let jointForecastPhysics := ps")
    if coupled:
        bindings.append("let originalFlow := flowStudy r c ds ps")
    else:
        bindings.append("let originalProfiles := profileStudy r c ds ps")
    proofs = ", ".join(name for name, _ in obligations)
    lines.extend([
        "def documentsMatch := List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) =>",
        "  f.1 = v.1 ∧ Grammar.ByteDocument f.2 v.2)",
        "theorem original_posterior_arithmetic : ∃ r c ds ps,",
        "    Grammar.ByteDocument requestBytes r ∧ Grammar.ByteDocument chronoBytes c ∧",
        "    documentsMatch dating ds ∧ documentsMatch physics ps ∧",
        "    (" + "\n     ".join(bindings) + "\n     " + claims + ") := by",
        f"  refine ⟨requestValue,chronoValue,{data},{models},requestValid,chronoValid,?_,?_,?_⟩",
        "  · " + date_proof, "  · " + physical_proof,
        f"  · exact ⟨{proofs}⟩",
        "#print axioms original_posterior_arithmetic",
    ])
    audits.append(f"{NAMESPACE}.original_posterior_arithmetic")


def render(source, request, *, binding, adopted_digest, attachments, budget, dependencies=(),
           released_control=None, reading_release=None):
    require(type(source) is bytes and type(request) is bytes and raw_digest(request) == adopted_digest,
            "STRATIGRAPHIC_POSTERIOR_NATIVE_REQUEST_DIGEST")
    selected = bind_source(source, dependencies=dependencies).binding(binding)
    require(selected.category == "inference" and selected.profile == "earth_science.stratigraphic_history_posterior",
            "STRATIGRAPHIC_POSTERIOR_NATIVE_SOURCE")
    q = decode(request, joint_chronology.LIMITS)
    coordinates = None
    published_update = None
    retain_modes = False
    retain_prior_family = False
    reading_after_dates = False
    diagnose_batch = False
    check_support = False
    project_target = False
    compare_target = False
    support_certificates = {}
    score_joint = False
    if reading_release is not None:
        from scicert.campaign import stratigraphic_reading_validation as validation
        support, support_raw, _, reading, assessment = reading_release
        reading_after_dates = validation.CONDITIONED_DATES in assessment
        score_joint = validation.JOINT_SCORE in assessment
        require(q.get("format") == stratigraphic_posterior.COUPLED_REQUEST and "future_reading" in q
                and ("heldout_controls" in q) == reading_after_dates and released_control is None
                and (not score_joint or stratigraphic_joint_forecast.FIELD in q)
                and (not reading_after_dates or q["heldout_controls"] == assessment[validation.CONDITIONED_DATES]),
                "STRATIGRAPHIC_READING_RELEASE_REQUEST")
        published_update = assessment.get(validation.UPDATE_FIELD)
        if published_update is not None and "world_masses" in published_update:
            coordinates = validation.coordinates(support, support_raw, reading, q["future_reading"])
            retain_modes = stratigraphic_reading_update.ARCHIVES in published_update
            retain_prior_family = stratigraphic_prior_sensitivity.FIELD in published_update
            diagnose_batch = stratigraphic_reading_update.DIAGNOSIS in published_update
            check_support = closed_support.FIELD in published_update
            project_target = check_support and closed_support.TARGET in published_update[closed_support.FIELD]
            compare_target = check_support and closed_support.NARROWING in published_update[closed_support.FIELD]
    finding = stratigraphic_posterior.evaluate_source(selected.value, attachments, request, budget=budget,
                                                      released_control=released_control, released_reading=coordinates,
                                                      retain_reading_modes=retain_modes,
                                                      retain_reading_prior_sensitivity=retain_prior_family,
                                                      reading_after_selected_dates=reading_after_dates and coordinates is not None,
                                                      diagnose_batch_conflict=diagnose_batch,
                                                      check_closed_support=check_support,
                                                      project_closed_target=project_target,
                                                      compare_closed_target=compare_target,
                                                      closed_support_certificates=support_certificates if check_support else None)
    formats = (stratigraphic_posterior.RESULT, stratigraphic_posterior.COUPLED_RESULT)
    if finding["status"] != "OPEN" or finding["posteriors"] is None:
        affine._require_resolved(finding, formats)
    require(finding["format"] in formats and type(finding["posteriors"]) is dict,
            "STRATIGRAPHIC_POSTERIOR_NATIVE_FINDING")
    coupled = finding["format"] == stratigraphic_posterior.COUPLED_RESULT
    ordering = finding.get("temporal_order")

    def original(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code="STRATIGRAPHIC_POSTERIOR_NATIVE_ORIGINAL")

    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {wire_document_native.MODULE}", f"import {MIXTURE}", f"import {MEASURE}",
                  f"import {MOMENT_MEASURE}", f"import {WORLD_WEIGHTS}", f"import {POSTERIOR_LAW}"])
    if "heldout_validation" in finding:
        lines.append(f"import {DATE_MEASURE}")
    if ordering is not None:
        lines.append(f"import {ORDER_MEASURE}")
    if stratigraphic_calendar.FIELD in finding:
        from . import stratigraphic_calendar_native
        lines.append(f"import {stratigraphic_calendar_native.MODULE}")
        if stratigraphic_calendar.TARGET_NAMED in finding:
            lines.append(f"import {stratigraphic_calendar_native.TARGET}")
        if stratigraphic_calendar.MODE_NAMED in finding:
            lines.append(f"import {stratigraphic_calendar_native.MODES}")
    if stratigraphic_prior_sensitivity.FIELD in finding:
        from . import stratigraphic_prior_sensitivity_native
        lines.append(f"import {stratigraphic_prior_sensitivity_native.MODULE}")
        if stratigraphic_prior_sensitivity.MODE_VERTICES in finding:
            lines.append(f"import {stratigraphic_prior_sensitivity_native.MODES}")
    if stratigraphic_evidence_comparison.FIELD in finding:
        from . import stratigraphic_evidence_comparison_native
        lines.append(f"import {stratigraphic_evidence_comparison_native.MODULE}")
    if "future_reading" in finding:
        from . import stratigraphic_predictive_native
        lines.append(f"import {stratigraphic_predictive_native.MODULE}")
    if stratigraphic_joint_forecast.FIELD in finding:
        from . import stratigraphic_joint_forecast_native
        lines.append(f"import {stratigraphic_joint_forecast_native.MODULE}")
        if score_joint:
            lines.append(f"import {stratigraphic_joint_forecast_native.SCORE}")
    if reading_release is not None:
        lines.append(f"import {stratigraphic_predictive_native.SCORE}")
    if coordinates is not None:
        require(finding[stratigraphic_reading_update.FIELD] == published_update, "STRATIGRAPHIC_READING_UPDATE")
        lines.append(f"import {stratigraphic_predictive_native.UPDATE}")
        if diagnose_batch:
            lines.append(f"import {stratigraphic_predictive_native.BATCH_DIAGNOSIS}")
        if check_support:
            from . import stratigraphic_closed_reading_support_native
            lines.append(f"import {stratigraphic_closed_reading_support_native.MODULE}")
            if project_target:
                lines.append(f"import {stratigraphic_closed_reading_support_native.TARGET}")
            if compare_target:
                lines.append(f"import {stratigraphic_closed_reading_support_native.NARROWING}")
    if coupled:
        from . import coupled_stratigraphic_posterior_native, coupled_history_native, stratigraphic_clock_order_native
        lines.extend([f"import {COUPLED}", f"import {COUPLED_SIGNALS}", f"import {REPORTS}",
                      f"import {coupled_history_native.MEAN_RATE}",
                      f"import {coupled_history_native.SIGNALS}", f"import {coupled_history_native.TREND_ORIGINALS}",
                      *coupled_history_native.product_imports(a["ode_traces"] for a in finding["archives"].values()),
                      f"import {stratigraphic_clock_order_native.MODULE}"])
    else:
        lines.append(f"import {CALIBRATED_SIGNALS}")
    lines.extend(["set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000",
                  f"namespace {NAMESPACE}", "open SciCert.Wire"])
    audits = []
    original_recovery = (("flowStudy", "originalFlow", COUPLED + ".recoverFlow") if coupled else
                         ("profileStudy", "originalProfiles", ORIGINALS + ".recoverProfiles"))
    inputs = affine._emit_context(lines, audits, request, q, finding, original, released_control,
                                  module=COUPLED if coupled else ORIGINALS, namespace=NAMESPACE,
                                  extra_recovery=original_recovery)
    obligations = _emit_archives(lines, audits, finding, budget)
    obligations.append(_emit_errors(lines, finding, budget))
    obligations.append(("originalGeometry", f"recovered.map {ORIGINALS}.Reconstruction.geometry = some true"))
    obligations.append(("originalDateSeparation",
                        f"recovered.map {ORIGINALS}.Reconstruction.datesSeparated = some true"))
    priors = _quoted_map(finding["posteriors"], lambda report: joint._list(
        f"(({joint._string(a)},{joint._string(w)}),{_q(weight, budget)})"
        for a, worlds in sorted(report["prior"].items()) for w, weight in sorted(worlds.items())))
    lines.append(f"def publishedPriors : List (String × {ORIGINALS}.Prior) := {priors}")
    obligations.append(("originalPriors", f"recovered.map {ORIGINALS}.Reconstruction.priors = some publishedPriors"))
    obligations.append(("originalPriorNamesDistinct", f"recovered.map {JOINT_MEASURE}.distinctPriors = some true"))
    obligations.extend(_emit_report(lines, "fitted", finding, budget))
    if ordering is not None:
        first, second = (joint._string(ordering[k]) for k in ("first", "second"))
        order_request = "true" if coupled else "false"
        obligations.append(("originalOrderNames", f"({ORIGINALS}.readRequest requestValue {order_request}).bind "
                            f"(·.order) = some ({first},{second})"))
        if not coupled:
            relation = _optional(ordering["almost_sure_relation"], joint._string)
            established = "true" if ordering["direction_established"] else "false"
            obligations.append(("fittedOrderRelation", f"recovered.bind (fun s => (fittedReport s).map "
                                f"(fun rs => let rel := {REPORTS}.relation rs; (rel,rel == some \"first-before-second\" || "
                                f"rel == some \"second-before-first\"))) = some ({relation},{established})"))
    else:
        obligations.append(("originalOrderDisabled", "recovered.map (fun s => s.order) = some false"))
    if "heldout_validation" in finding:
        followup = finding["heldout_validation"]
        require({k: r["prior"] for k, r in followup["posteriors"].items()} ==
                {k: r["prior"] for k, r in finding["posteriors"].items()}, "STRATIGRAPHIC_POSTERIOR_NATIVE_PRIORS")
        obligations.extend(_emit_report(lines, "followup", followup, budget))
        ratios = _quoted_map(followup["posteriors"], lambda p: _optional(
            p["joint_heldout_date_band_probability_under_fit"], lambda pair: _band(pair, budget)))
        lines.append(f"def publishedFollowupProbabilities : List (String × Option (ℚ × ℚ)) := {ratios}")
        obligations.append(("followupPrediction", f"recovered.bind {MIXTURE}.followupProbabilities = "
                            "some publishedFollowupProbabilities"))
        if coupled:
            hull = _optional(followup["joint_heldout_date_band_probability_over_priors"], lambda pair: _band(pair, budget))
            obligations.append(("acrossPriorDatePrediction", f"recovered.bind {REPORTS}.followupHull = some ({hull})"))
    if released_control is not None:
        name, pin = released_control
        require(finding.get("heldout_validation", {}).get("controls") == [name]
                and finding["dated_controls"].get(name, {}).get("source") == pin,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_SELECTION")
        original_study = original_recovery[1]
        obligations.append(("releasedOriginalControl",
                            f"{original_study}.map (·.heldout) = some [{joint._string(name)}]"))
    if coupled:
        flow_checks, flow_theorems = coupled_stratigraphic_posterior_native.emit(
            lines, audits, finding, budget, "originalFlow", NAMESPACE)
        obligations.extend(flow_checks)
    for name, claim in obligations:
        _theorem(lines, audits, name, claim)
    phases = [("fitted", "false")]
    if "heldout_validation" in finding:
        phases.append(("followup", "true"))
    if coupled:
        obligations.extend(flow_theorems)
        obligations.extend(stratigraphic_clock_order_native.emit(lines, audits, finding, budget, original, NAMESPACE))
        if "heldout_validation" in finding:
            date_claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {REPORTS}.PredictsDates s)"
            lines.extend([f"theorem predictionEncloses : {date_claim} := fun s _ => {REPORTS}.followup_hull_encloses s",
                          "#print axioms predictionEncloses"])
            audits.append(NAMESPACE + ".predictionEncloses")
            obligations.append(("predictionEncloses", date_claim))
    source_module = COUPLED if coupled else ORIGINALS
    for phase, followup in phases:
        ok = phase + "WeightsOK"
        nonnegative = phase + "TargetMassesNonnegative"
        _theorem(lines, audits, ok, f"recovered.bind (fun s => (s.phaseIntegrals {followup}).map "
                 f"({REPORTS}.weightsOK s)) = some true")
        obligations.append(_emit_physical_weights(lines, audits, phase, followup, source_module))
        obligations.append(_emit_physical_means(lines, audits, phase, followup, source_module))
        if ordering is not None:
            obligations.extend(_emit_physical_order(lines, audits, phase, followup, ordering, source_module))
        _theorem(lines, audits, nonnegative, f"recovered.bind (fun s => (s.phaseIntegrals {followup}).map "
                 f"{MEASURE}.nonnegativeTargetMasses) = some true")
        for suffix, proposition, method in (
                ("PhysicalNamedTargets", "PhysicalNamedTargetEncloses", "phase_physical_named"),
                ("PhysicalTargetRange", "PhysicalTargetEncloses", "phase_physical_encloses")):
            name = phase + suffix
            claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {MEASURE}.{proposition} s {followup})"
            lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                          f"  exact {MEASURE}.{method} s {followup} ({source_module}.reconstructValues_sources hs)",
                          "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                          f"    (by simpa [hs] using {ok}) (by simpa [hs] using {nonnegative})",
                          f"#print axioms {name}"])
            audits.append(f"{NAMESPACE}.{name}")
            obligations.append((name, claim))
        obligations.append(_emit_joint_phase(lines, audits, phase, followup, ordering, source_module))
        obligations.append(_emit_phase_law(lines, audits, phase, followup, source_module))
        if coupled:
            name = phase + "Encloses"
            claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {REPORTS}.Encloses s {followup})"
            lines.extend([f"theorem {name} : {claim} := by", "  intro s hs",
                          f"  exact {REPORTS}.phase_encloses s {followup} (by simpa [hs] using {ok})",
                          f"#print axioms {name}"])
            audits.append(f"{NAMESPACE}.{name}")
            obligations.append((name, claim))
    if "heldout_validation" in finding:
        for phase, followup in phases:
            _theorem(lines, audits, phase + "EvidenceNonnegative",
                     f"recovered.bind (fun s => (s.phaseIntegrals {followup}).map "
                     f"{DATE_MEASURE}.nonnegativeEvidence) = some true")
        claim = (f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
                 f"{DATE_MEASURE}.PhysicalDatePredictions s)")
        lines.extend([f"theorem physicalDatePredictions : {claim} := by", "  intro s hs",
                      f"  exact {DATE_MEASURE}.physical_date_predictions s ({source_module}.reconstructValues_sources hs)",
                      "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
                      "    (by simpa [hs] using fittedWeightsOK) (by simpa [hs] using followupWeightsOK)",
                      "    (by simpa [hs] using fittedEvidenceNonnegative) (by simpa [hs] using followupEvidenceNonnegative)",
                      "#print axioms physicalDatePredictions"])
        audits.append(f"{NAMESPACE}.physicalDatePredictions")
        obligations.append(("physicalDatePredictions", claim))
        joint_claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {JOINT_MEASURE}.DateSound s)"
        lines.extend([f"theorem jointDatePrediction : {joint_claim} := by", "  intro s hs",
                      f"  exact {JOINT_MEASURE}.date_sound s (by simpa [hs] using fittedWorldRosterAndEvidence)",
                      "    (by simpa [hs] using followupOriginalSupportAvailable) (physicalDatePredictions s hs)",
                      "#print axioms jointDatePrediction"])
        audits.append(f"{NAMESPACE}.jointDatePrediction")
        obligations.append(("jointDatePrediction", joint_claim))
        law_claim = f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → {POSTERIOR_LAW}.DateLaw s)"
        lines.extend([
            f"theorem fittedLawDatePrediction : {law_claim} := by", "  intro s hs",
            f"  exact {POSTERIOR_LAW}.date_law s ({source_module}.reconstructValues_sources hs)",
            "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
            "    (by simpa [hs] using fittedOriginalSupportAvailable)",
            "    (by simpa [hs] using followupOriginalSupportAvailable)",
            "    (by simpa [hs] using fittedWorldMoments) (by simpa [hs] using fittedWeightsOK)",
            "    (by simpa [hs] using fittedWorldRosterAndEvidence) (jointDatePrediction s hs)",
            "#print axioms fittedLawDatePrediction",
        ])
        audits.append(f"{NAMESPACE}.fittedLawDatePrediction")
        obligations.append(("fittedLawDatePrediction", law_claim))
        update_claim = (f"(∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
                        f"{POSTERIOR_LAW}.PhaseUpdateLaw s)")
        lines.extend([
            f"theorem heldoutLawConditionsFitted : {update_claim} := by", "  intro s hs",
            f"  exact {POSTERIOR_LAW}.phase_update_law s ({source_module}.reconstructValues_sources hs)",
            "    (by simpa [hs] using followupOriginalSupportAvailable)",
            "    (by simpa [hs] using fittedWorldRosterAndEvidence)",
            "#print axioms heldoutLawConditionsFitted",
        ])
        audits.append(f"{NAMESPACE}.heldoutLawConditionsFitted")
        obligations.append(("heldoutLawConditionsFitted", update_claim))
    obligations.extend(_emit_original_signals(lines, audits, coupled=coupled,
                                             has_followup="heldout_validation" in finding))
    if stratigraphic_calendar.FIELD in finding:
        obligations.extend(stratigraphic_calendar_native.emit(lines, audits, q, finding, budget, _theorem, NAMESPACE))
    if stratigraphic_prior_sensitivity.FIELD in finding:
        obligations.extend(stratigraphic_prior_sensitivity_native.emit(lines, audits, q, finding, budget, _theorem, NAMESPACE))
    if stratigraphic_evidence_comparison.FIELD in finding:
        obligations.extend(stratigraphic_evidence_comparison_native.emit(
            lines, audits, q, finding, budget, _theorem, NAMESPACE))
    if "future_reading" in finding:
        obligations.extend(stratigraphic_predictive_native.emit(lines, audits, q, finding, budget, _theorem,
                                                                 NAMESPACE, inputs[1]))
    if stratigraphic_joint_forecast.FIELD in finding:
        obligations.extend(stratigraphic_joint_forecast_native.emit(lines, audits, q, finding, budget,
                                                                     _theorem, NAMESPACE, inputs[1]))
    if reading_release is not None:
        obligations.extend(stratigraphic_predictive_native.emit_release(lines, audits, finding, reading_release,
                                                                         budget, _theorem, NAMESPACE))
        if score_joint:
            obligations.extend(stratigraphic_joint_forecast_native.emit_release_score(
                lines, audits, assessment, budget, _theorem, NAMESPACE))
    if coordinates is not None:
        obligations.extend(stratigraphic_predictive_native.emit_update(lines, audits, q, published_update,
                                                                        budget, _theorem, NAMESPACE))
        if check_support:
            obligations.extend(stratigraphic_closed_reading_support_native.emit(
                lines, audits, published_update[closed_support.FIELD], support_certificates,
                published_update["world_masses"], budget, _theorem, NAMESPACE))
    _emit_original_claim(lines, audits, inputs, obligations, coupled=coupled, future_reading="future_reading" in finding,
                         joint_forecast=stratigraphic_joint_forecast.FIELD in finding)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify(source, request, *, binding, adopted_digest, attachments, installation, proof_path,
            dependencies=(), budget=None, released_control=None, reading_release=None):
    """Check original values, including any separately authenticated release supplied by the caller."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
    code, audits, finding, lock = render(source, request, binding=binding, adopted_digest=adopted_digest,
                                         attachments=attachments, dependencies=dependencies, budget=budget,
                                         released_control=released_control, reading_release=reading_release)
    helpers = (polygon, affine, affine.field, affine.forward, joint, calibrated_projection_native, calibrated_stratigraphic_native,
               stratigraphic_posterior, affine_history_integrals, bounded_affine_history_integrals,
               calibrated_proxy_integrals, physical_history_posterior, chronology_proxy, joint_chronology,
               affine_polygon, triangular_envelopes, continuous_history, wire_document_native)
    coupled = finding["format"] == stratigraphic_posterior.COUPLED_RESULT
    modules, methods = MODULES, METHODS
    ordered = "temporal_order" in finding
    if ordered:
        methods = (*methods, ORDER_CORE + ".integrate_uniform_order_regions",
                   ORDER_MEASURE + ".physical_order_encloses", ORDER_MEASURE + ".physical_order_relation")
    if coupled:
        from . import coupled_posterior_native as posterior, coupled_stratigraphic_native as field_flow
        from . import coupled_stratigraphic_posterior_native, stratigraphic_clock_order_native
        modules = list(dict.fromkeys([*modules, *field_flow.MODULES, posterior.STUDY, posterior.window.RATIOS,
                                      posterior.STUDY_BOUNDS, posterior.ORIGINALS, posterior.DOMAIN, posterior.PRIOR,
                                      posterior.MEASURE, COUPLED, COUPLED_SIGNALS, REPORTS,
                                      stratigraphic_clock_order_native.MODULE]))
        methods = list(dict.fromkeys([*methods, *field_flow.METHODS, REPORTS + ".phase_encloses",
                                      REPORTS + ".followup_probability_encloses", REPORTS + ".followup_hull_encloses",
                                      COUPLED_SIGNALS + ".reconstructed_signals", COUPLED_SIGNALS + ".reconstructed_canonical_family",
                                      ORIGINALS + ".Reconstruction.phase_exact_iff", *stratigraphic_clock_order_native.METHODS,
                                      *(COUPLED + "." + n for n in ("original_flow_integrals", "original_target_error",
                                        "original_sensor_error", "original_sensor_split", "original_flow_exists",
                                        "reconstructValues_sources"))]))
        dynamics = field_flow.dynamics_receipt(finding, posterior=True)
        modules, methods = posterior.flow.with_product_proofs(modules, methods, dynamics)
        helpers += (field_flow, posterior.flow, *posterior.flow.HELPERS, field_flow.calibrated_stratigraphic_history,
                    coupled_stratigraphic_posterior_native, stratigraphic_clock_order_native)
    else:
        modules = (*modules, CALIBRATED_SIGNALS)
        methods = (*methods, CALIBRATED_SIGNALS + ".reconstructed_signals",
                   CALIBRATED_SIGNALS + ".reconstructed_canonical_family")
    calendar_claims = {}
    if stratigraphic_calendar.FIELD in finding:
        from . import stratigraphic_calendar_native
        modules = (*modules, stratigraphic_calendar_native.MODULE)
        methods = (*methods, *stratigraphic_calendar_native.METHODS)
        helpers = (*helpers, stratigraphic_calendar, stratigraphic_calendar_native)
        calendar_claims["original_fitted_calendar_age_probabilities_kernel_checked"] = True
        if "heldout_validation" in finding:
            calendar_claims["original_heldout_calendar_age_probabilities_kernel_checked"] = True
        if stratigraphic_calendar.TARGET_NAMED in finding:
            modules = (*modules, stratigraphic_calendar_native.TARGET)
            methods = (*methods, *stratigraphic_calendar_native.TARGET_METHODS)
            calendar_claims["original_fitted_calendar_target_probabilities_kernel_checked"] = True
            if "heldout_validation" in finding:
                calendar_claims["original_heldout_calendar_target_probabilities_kernel_checked"] = True
        if stratigraphic_calendar.MODE_NAMED in finding:
            modules = (*modules, stratigraphic_calendar_native.MODES)
            methods = (*methods, stratigraphic_calendar_native.MODE_METHOD)
            helpers = (*helpers, stratigraphic_mode_weights)
            calendar_claims["original_fitted_calendar_mode_probabilities_kernel_checked"] = True
            if "heldout_validation" in finding:
                calendar_claims["original_heldout_calendar_mode_probabilities_kernel_checked"] = True
    prior_claims = {}
    if stratigraphic_prior_sensitivity.FIELD in finding:
        from . import stratigraphic_prior_sensitivity_native
        modules = (*modules, stratigraphic_prior_sensitivity_native.MODULE)
        methods = (*methods, *stratigraphic_prior_sensitivity_native.METHODS)
        helpers = (*helpers, stratigraphic_prior_sensitivity, stratigraphic_prior_sensitivity_native)
        prior_claims["original_fitted_prior_family_probabilities_kernel_checked"] = True
        if "heldout_validation" in finding:
            prior_claims["original_heldout_prior_family_probabilities_kernel_checked"] = True
        if stratigraphic_prior_sensitivity.MODE_VERTICES in finding:
            modules = (*modules, stratigraphic_prior_sensitivity_native.MODES)
            methods = (*methods, *stratigraphic_prior_sensitivity_native.MODE_METHODS)
            helpers = (*helpers, stratigraphic_mode_weights)
            prior_claims["original_fitted_prior_family_mode_probabilities_kernel_checked"] = True
            if "heldout_validation" in finding:
                prior_claims["original_heldout_prior_family_mode_probabilities_kernel_checked"] = True
    forecast_claims = {}
    if stratigraphic_evidence_comparison.FIELD in finding:
        from . import stratigraphic_evidence_comparison_native
        comparison = stratigraphic_evidence_comparison_native
        modules = (*modules, comparison.MODULE)
        helpers = (*helpers, stratigraphic_evidence_comparison, comparison)
        methods = (*methods, *comparison.METHODS)
        forecast_claims["original_history_evidence_pair_kernel_checked"] = True
        if "heldout_validation" in finding:
            methods = (*methods, comparison.DATE_METHOD)
            forecast_claims["original_heldout_history_evidence_comparison_kernel_checked"] = True
        if stratigraphic_evidence_comparison.FIELD in finding.get(stratigraphic_reading_update.FIELD, {}):
            methods = (*methods, comparison.READING_METHOD)
            forecast_claims["original_released_reading_history_evidence_comparison_kernel_checked"] = True
    if "future_reading" in finding:
        from scicert.evidence import calibrated_proxy_posterior
        from scicert.numerics import triangular_prediction_integrals
        from . import stratigraphic_predictive_native
        modules = tuple(dict.fromkeys([*modules, *stratigraphic_predictive_native.MODULES]))
        methods = (*methods, *stratigraphic_predictive_native.METHODS)
        helpers = (*helpers, stratigraphic_predictive_native, calibrated_proxy_posterior, triangular_prediction_integrals)
        forecast_claims["original_fitted_future_reading_probabilities_kernel_checked"] = True
        if "heldout_validation" in finding:
            forecast_claims["original_heldout_future_reading_probabilities_kernel_checked"] = True
    if reading_release is not None:
        from scicert.campaign import stratigraphic_reading_validation
        modules = (*modules, stratigraphic_predictive_native.SCORE)
        methods = (*methods, *stratigraphic_predictive_native.SCORE_METHODS)
        helpers = (*helpers, stratigraphic_reading_validation)
        support, _, acquisition, _, score = reading_release
        forecast_claims.update(original_released_reading_forecast_loss_kernel_checked=True,
                               original_released_reading_date_phase_kernel_checked=True,
                               reading_release={"support": support, "acquisition": acquisition, "score": digest(score)})
        if stratigraphic_reading_validation.ADDITIONAL in score:
            forecast_claims["original_released_reading_roster_kernel_checked"] = True
    if stratigraphic_reading_update.FIELD in finding:
        modules = (*modules, stratigraphic_predictive_native.UPDATE)
        methods = (*methods, *stratigraphic_predictive_native.UPDATE_METHODS, MEASURE + ".registeredLikelihood_extend")
        helpers = (*helpers, stratigraphic_reading_update)
        forecast_claims["original_released_reading_posterior_kernel_checked"] = True
        if closed_support.FIELD in finding[stratigraphic_reading_update.FIELD]:
            from . import stratigraphic_closed_reading_support_native
            modules = (*modules, stratigraphic_closed_reading_support_native.MODULE)
            methods = (*methods, *stratigraphic_closed_reading_support_native.METHODS)
            helpers = (*helpers, closed_support, stratigraphic_closed_reading_support_native)
            forecast_claims["original_released_reading_closed_support_kernel_checked"] = True
            if closed_support.TARGET in finding[stratigraphic_reading_update.FIELD][closed_support.FIELD]:
                modules = (*modules, stratigraphic_closed_reading_support_native.TARGET)
                methods = (*methods, *stratigraphic_closed_reading_support_native.TARGET_METHODS)
                forecast_claims["original_released_reading_closed_target_kernel_checked"] = True
            if closed_support.NARROWING in finding[stratigraphic_reading_update.FIELD][closed_support.FIELD]:
                modules = (*modules, stratigraphic_closed_reading_support_native.NARROWING)
                methods = (*methods, *stratigraphic_closed_reading_support_native.NARROWING_METHODS)
                forecast_claims["original_released_reading_target_narrowing_kernel_checked"] = True
        if stratigraphic_reading_update.ARCHIVES in finding[stratigraphic_reading_update.FIELD]:
            from . import stratigraphic_calendar_native as mode_native
            modules = tuple(dict.fromkeys([*modules, mode_native.MODES]))
            methods = (*methods, stratigraphic_predictive_native.UPDATE_MODE_METHOD,
                       mode_native.MODES + ".mode_weights_from_bounds")
            helpers = tuple(dict.fromkeys([*helpers, mode_native, stratigraphic_mode_weights]))
            forecast_claims["original_released_reading_mode_probabilities_kernel_checked"] = True
        if stratigraphic_prior_sensitivity.FIELD in finding[stratigraphic_reading_update.FIELD]:
            methods = tuple(dict.fromkeys([*methods, *stratigraphic_predictive_native.UPDATE_FAMILY_METHODS]))
            forecast_claims["original_released_reading_prior_family_probabilities_kernel_checked"] = True
            if stratigraphic_prior_sensitivity.MODE_VERTICES in finding[stratigraphic_reading_update.FIELD]:
                methods = (*methods, stratigraphic_predictive_native.UPDATE_MODE_FAMILY_METHOD)
                forecast_claims["original_released_reading_prior_family_mode_probabilities_kernel_checked"] = True
        if stratigraphic_reading_update.DIAGNOSIS in finding[stratigraphic_reading_update.FIELD]:
            modules = (*modules, stratigraphic_predictive_native.BATCH_DIAGNOSIS)
            methods = (*methods, *stratigraphic_predictive_native.BATCH_METHODS)
            forecast_claims["original_released_reading_batch_diagnosis_kernel_checked"] = True
    if stratigraphic_joint_forecast.FIELD in finding:
        from . import stratigraphic_joint_forecast_native
        modules = tuple(dict.fromkeys([*modules, *stratigraphic_joint_forecast_native.MODULES]))
        methods = (*methods, *stratigraphic_joint_forecast_native.METHODS)
        helpers = (*helpers, stratigraphic_joint_forecast, stratigraphic_joint_forecast_native)
        forecast_claims["original_fitted_joint_future_reading_probabilities_kernel_checked"] = True
        if "heldout_validation" in finding:
            forecast_claims["original_heldout_joint_future_reading_probabilities_kernel_checked"] = True
        if stratigraphic_joint_forecast.FAMILY in finding:
            methods = tuple(dict.fromkeys([*methods, *stratigraphic_joint_forecast_native.FAMILY_METHODS]))
            forecast_claims["original_fitted_joint_future_reading_prior_family_kernel_checked"] = True
            if "heldout_validation" in finding:
                forecast_claims["original_heldout_joint_future_reading_prior_family_kernel_checked"] = True
        if reading_release is not None and stratigraphic_reading_validation.JOINT_SCORE in score:
            modules = (*modules, stratigraphic_joint_forecast_native.SCORE)
            methods = (*methods, *stratigraphic_joint_forecast_native.SCORE_METHODS)
            forecast_claims["original_released_joint_reading_forecast_loss_kernel_checked"] = True
            if stratigraphic_reading_validation.FAMILY_SCORE in score[stratigraphic_reading_validation.JOINT_SCORE]:
                methods = (*methods, stratigraphic_joint_forecast_native.FAMILY_SCORE_METHOD)
                forecast_claims["original_released_joint_reading_prior_family_loss_kernel_checked"] = True
    modules = ordered_imports(installation, modules, budget)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), Path(lean_imports.__file__), *(Path(m.__file__) for m in helpers)],
                                source_limit=budget.limits.bytes)
    return {"format": COUPLED_FORMAT if coupled else FORMAT, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "binding": binding, "adopted_request_sha256": adopted_digest, "finding": finding,
            **({"released_control": {"id": released_control[0], "source": released_control[1]}}
               if released_control is not None else {}),
            "original_inputs_kernel_checked": True, "rational_polygon_integration_kernel_replayed": True,
            "reported_posterior_arithmetic_kernel_checked": True,
            **({"original_coupled_mesh_and_dated_probes_kernel_checked": True,
                "original_coupled_trajectory_and_dated_signals_bound_jointly": True,
                "phase_event_and_order_masses_kernel_checked": True,
                "all_prior_probabilities_conditional_on_mass_bounds_kernel_checked": True,
                **dynamics} if coupled else
               {"original_calibrated_profiles_and_dated_signals_bound_jointly": True}),
            "original_physical_priors_and_dated_supports_bound": True,
            "stratigraphic_report_jointly_enclosed_on_shared_physical_signals": True,
            "stratigraphic_phase_report_probability_measure_correspondence_established": True,
            "original_measurable_signal_family_binds_all_stratigraphic_posterior_laws": True,
            "physical_triangle_integral_correspondence_established": True,
            "clipped_region_integral_correspondence_established": True,
            "triangular_density_piece_correspondence_established": True,
            "calibrated_sensor_error_transport_established": True,
            "nominal_calibration_branch_coverage_established": True,
            "local_likelihood_evidence_correspondence_established": True,
            "physical_target_probabilities_enclosed_for_admissible_responses": True,
            **calendar_claims, **prior_claims, **forecast_claims,
            "physical_archive_and_world_probabilities_enclosed_for_admissible_responses": True,
            "physical_target_and_withheld_means_enclosed_for_admissible_responses": True,
            **({"physical_clock_order_probabilities_enclosed_for_admissible_responses": True} if ordered else {}),
            **({"heldout_date_probabilities_enclosed_for_admissible_fitted_responses": True,
                "heldout_dates_interpreted_under_fitted_probability_measure": True,
                "updated_probability_measure_is_conditioned_fitted_measure": True}
               if "heldout_validation" in finding else {}),
            "complete_posterior_measure_correspondence_established": False,
            "empirical_prior_or_likelihood_validity_established": False,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "native": native}
