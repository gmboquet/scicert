"""Native target-set proof for the original staged finite-world profile."""
from pathlib import Path

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines, byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native, affine_worlds, finite_world_measurements
from scicert.evidence import forward_worlds, staged_continuous_worlds, staged_history_publication
from scicert.numerics import affine_projection, closed_intervals, staged_continuous_forward
from scicert.packages import measurement_inference
from scicert.packages.evidence import original_bytes

from . import joint_identification_native as joint


FORMAT = "scicert-native-staged-continuous-identification/1"
STATS = "SciCert.Statistics"
ARCHIVE = STATS + ".StagedContinuousArchive"
FORECAST_ARCHIVE = STATS + ".StagedContinuousForecastArchive"
NAMESPACE = "SciCertStagedStudy"
MODULES = [
    *joint.WIRE, *joint.MEASURES, joint.ORIGINALS,
    *(f"{STATS}.{name}" for name in ("AffineFeasibility", "AffineProjection", "ContinuousForwardOriginals")),
    *(f"{STATS}.StagedContinuous{name}" for name in (
        "Bounds", "Originals", "Study", "Cell", "Phases", "Projection", "Candidate", "History",
        "Coordinates", "Physical", "Attainment", "Trace", "PublicDetails", "Archive",
    )),
]
METHODS = [
    STATS + ".StagedContinuousStudy.reconstruct_sound",
    STATS + ".StagedContinuousOriginals.Trajectory.value_unique",
    STATS + ".StagedContinuousTrace.world_encloses",
    STATS + ".StagedContinuousTrace.world_attains_exactly",
    ARCHIVE + ".exact_targets",
    ARCHIVE + ".enclosed_targets",
]
FORECAST_MODULES = [
    STATS + ".StagedContinuousForecast",
    STATS + ".StagedContinuousForecastReplay",
    FORECAST_ARCHIVE,
]
FORECAST_METHODS = [
    STATS + ".StagedContinuousForecast.branch_encloses",
    STATS + ".StagedContinuousForecastReplay.Forecast.encloses",
    FORECAST_ARCHIVE + ".enclosed_readings",
]


def _target_fields(exact):
    if exact:
        return "prior_target_intervals", "identified_target_intervals"
    return "prior_target_enclosure_intervals", "target_enclosure_intervals"


def _lean_bands(wire, budget):
    bands = []
    for pair in wire:
        lower, upper = map(closed_intervals.endpoint, pair)
        lo = affine_feasibility_native._rational(lower, budget)
        hi = affine_feasibility_native._rational(upper, budget)
        bands.append(f"({lo},{hi})")
    return joint._list(bands)


def _resolved_forecasts(finding):
    return finding.get("planned_observation_forecasts", {}).get("status") == "CONDITIONAL_ENCLOSURES"


def _lean_forecasts(finding, budget):
    result = []
    for world, roster in sorted(finding["planned_observation_forecasts"]["worlds"].items()):
        instruments = []
        for name, forecast in sorted(roster.items()):
            status = joint._string(forecast["status"])
            enclosure = _lean_bands(forecast["reading_enclosure"], budget)
            instruments.append(f"({joint._string(name)},{status},{enclosure})")
        result.append(f"({joint._string(world)},{joint._list(instruments)})")
    return joint._list(result)


def _render_forecasts(lines, finding, budget):
    projected = _lean_forecasts(finding, budget)
    lines.extend([
        f"def forecastArchive := {FORECAST_ARCHIVE}.reconstruct recovered findingBytes witnessBytes",
        f"def forecastReport : {FORECAST_ARCHIVE}.Summary := {projected}",
    ])
    agreement = f"{FORECAST_ARCHIVE}.summaries forecastArchive = some forecastReport"
    lines.append(f"theorem originalForecastArchive : {agreement} := " +
                 kernel_decision(agreement, "STAGED_FORECAST_ARCHIVE_MISMATCH"))
    lines.extend([
        "theorem originalForecasts :",
        f"    ∃ study (r : {FORECAST_ARCHIVE}.ForecastReadout study), forecastArchive = some ⟨study, r⟩ ∧",
        "      ∀ history ∈ study.worlds, ∀ sensor ∈ history.2.planned, ∀ y,",
        f"        {STATS}.StagedContinuousForecastReplay.ForecastPossible history.2 study.prior sensor.2 y →",
        f"        {FORECAST_ARCHIVE}.Covers forecastReport history.1 sensor.1 y :=",
        f"  {FORECAST_ARCHIVE}.enclosed_readings originalForecastArchive",
    ])
    return ("originalForecastArchive", "originalForecasts")


def _lean_originals(lines, prefix, pins, attachments, budget):
    captured = []
    for index, pin in enumerate(pins):
        budget.tick()
        raw = original_bytes(attachments, pin, error_code="STAGED_IDENTIFICATION_ORIGINAL")
        name = f"{prefix}{index}"
        lines.append(f"def {name} : List UInt8 := {byte_source(raw)}")
        captured.append(f"({joint._string(pin)},{name})")
    return joint._list(captured)


def render_study(request, attachments, selected, finding, worlds, budget):
    """Generate the proof from original bytes and independently checked named witnesses."""
    model_pin = finding["model_digest"]
    request_pin = raw_digest(request)
    kind = finding["result_kind"]
    require(kind in ("exact-attainable-set", "outer-enclosure"), "UNRESOLVED_OBLIGATION")
    exact = kind == "exact-attainable-set"
    model_raw = original_bytes(attachments, model_pin, error_code="STAGED_IDENTIFICATION_ORIGINAL")
    model = decode(model_raw, budget.limits)
    finding_raw = canonical(finding, budget.limits)
    witnesses = staged_history_publication.affine_witness_bytes(model_pin, request_pin, finding, worlds, budget=budget)
    observations = sorted([*finding["measurement_digests"], *finding.get("planned_instrument_digests", ())])
    dynamics = finding["simulation_digests"]
    prior_field, fitted_field = _target_fields(exact)
    prior = _lean_bands(finding[prior_field], budget)
    fitted = _lean_bands(finding[fitted_field], budget)
    lines = SourceLines(budget.limits.bytes)
    forecasting = _resolved_forecasts(finding)
    lines.extend([f"import {FORECAST_ARCHIVE if forecasting else ARCHIVE}", f"namespace {NAMESPACE}",
                  "set_option maxHeartbeats 10000000"])
    for name, raw in (("model", model_raw), ("request", request), ("finding", finding_raw), ("witness", witnesses)):
        lines.append(f"def {name}Bytes : List UInt8 := {byte_source(raw)}")
    observed_bytes = _lean_originals(lines, "observation", observations, attachments, budget)
    dynamics_bytes = _lean_originals(lines, "dynamics", dynamics, attachments, budget)
    inventory = [
        joint._list(map(joint._string, sorted(model[name])))
        for name in ("nuisance_bounds", "nuisance_constraints", "channels", "worlds")
    ]
    names = " ".join(map(joint._string, (model_pin, request_pin, finding["target_id"])))
    lines.extend([
        f"def roster : {STATS}.StagedContinuousStudy.Roster := ⟨{', '.join(inventory)}⟩",
        f"def recovered := {ARCHIVE}.reconstruct roster {names} modelBytes requestBytes findingBytes witnessBytes "
        f"{observed_bytes} {dynamics_bytes}",
        f"def reported : {ARCHIVE}.TargetReport := ⟨{'true' if exact else 'false'}, {prior}, {fitted}⟩",
    ])
    agreement = f"{ARCHIVE}.targets recovered = some reported"
    lines.append(f"theorem originalArchive : {agreement} := " +
                 kernel_decision(agreement, "STAGED_IDENTIFICATION_ARCHIVE_MISMATCH"))
    physical = f"{ARCHIVE}.PhysicalPossible study conditioned y"
    covered = f"{STATS}.AffineProjection.covers y (reported.bands conditioned)"
    if exact:
        relation = f"{covered} ↔ {physical}"
        proof = f"{ARCHIVE}.exact_targets originalArchive (by rfl)"
    else:
        relation = f"{physical} → {covered}"
        proof = f"{ARCHIVE}.enclosed_targets originalArchive"
    lines.extend([
        "theorem originalTarget :",
        f"    ∃ study (r : {ARCHIVE}.Readout study), recovered = some ⟨study, r⟩ ∧",
        f"      ∀ conditioned y, {relation} :=",
        f"  {proof}",
    ])
    names = ["originalArchive", "originalTarget"]
    if forecasting:
        names.extend(_render_forecasts(lines, finding, budget))
    lines.extend([*(f"#print axioms {name}" for name in names), f"end {NAMESPACE}"])
    audits = [f"{NAMESPACE}.{name}" for name in names]
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    helpers = [
        Path(module.__file__)
        for module in (joint, measurement_inference, finite_world_measurements, affine_worlds, forward_worlds,
                       staged_continuous_worlds, staged_continuous_forward, staged_history_publication,
                       affine_feasibility_native, affine_projection, closed_intervals)
    ]
    forecasting = _resolved_forecasts(finding)
    modules = [*MODULES, *FORECAST_MODULES] if forecasting else MODULES
    methods = [*METHODS, *FORECAST_METHODS] if forecasting else METHODS
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *helpers], source_limit=budget.limits.bytes)
    exact = finding["result_kind"] == "exact-attainable-set"
    return {
        "format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
        "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest, "finding": finding,
        "original_measurement_rows_kernel_checked": True, "real_nuisance_feasibility_kernel_checked": True,
        "published_responses_kernel_checked": True, "published_dependencies_kernel_checked": True,
        "prior_target_set_kernel_checked": exact, "identified_target_set_kernel_checked": exact,
        "target_enclosure_kernel_checked": not exact, "target_fields_kernel_checked": list(_target_fields(exact)),
        "planned_observation_enclosures_kernel_checked": forecasting,
        "minimal_exclusion_selection": "host subset feasibility checks",
        "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
        "independent_acquisition_established": False, "scientific_qualification_established": False,
        "native": native,
    }
