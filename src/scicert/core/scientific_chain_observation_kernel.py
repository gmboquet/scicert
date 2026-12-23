"""Fresh owned proof of original measurement links, remaps and forcing readouts."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import wire_document_native
from .codec import decode, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .lean_source import SourceLines, byte_source
from .multirate_kernel import WIRE_MODULES
from .owned_kernel import check_owned_source
from ..evidence.scientific_chain_forcing import CONTINUOUS_METHOD, JOINT_METHOD
from ..numerics.rational import format_q, rational


PROFILE = "scientific-chain-original-observation-links/v1"
MODULE = "SciCert.Statistics.ScientificChainObservations"
FOSSIL_MODULE = "SciCert.Statistics.ScientificChainFossil"
AFFINE_FLOW_MODULE = "SciCert.Dynamics.AffineFlow"
SCHEDULE_MODULE = "SciCert.Dynamics.AffineMultirateSchedule"
FORCING_MODULE = "SciCert.Statistics.ScientificChainForcing"
HISTORY_MODULE = "SciCert.Dynamics.ForcedMultirateHistory"
TARGET_MODULE = "SciCert.Statistics.ScientificChainTarget"
PROJECTION_MODULE = "SciCert.Statistics.AffineProjection"
CONTINUOUS_AGE_MODULE = "SciCert.Statistics.ScientificChainContinuousAge"
DISCRIMINATOR_MODULE = "SciCert.Statistics.ScientificChainDiscriminators"
MODULES = [*WIRE_MODULES, "SciCert.Wire.GrammarAscii", wire_document_native.MODULE, "SciCert.Wire.StableSort",
           "SciCert.Units", "SciCert.Scientific.Measures",
           "SciCert.Scientific.MeasureCalculation", "SciCert.Scientific.MeasureSource", MODULE, FOSSIL_MODULE,
           "SciCert.Nonlinear.RationalGronwall", HISTORY_MODULE, "SciCert.Dynamics.ForcedMultirateContinuous",
           AFFINE_FLOW_MODULE, SCHEDULE_MODULE, FORCING_MODULE,
           "SciCert.Statistics.AffineFeasibility", PROJECTION_MODULE, "SciCert.UQ.HistoricalUQ",
           CONTINUOUS_AGE_MODULE, DISCRIMINATOR_MODULE, TARGET_MODULE]
NAMESPACE = "SciCert.ScientificChainObservationInput"
THEOREM = NAMESPACE + ".originalScientificReadouts"
CLIMATE_PROXY_THEOREM = NAMESPACE + ".originalClimateProxyCorrespondence"
CONTINUOUS_THEOREM = NAMESPACE + ".originalContinuousTrajectory"
TARGET_THEOREM = NAMESPACE + ".originalConditionalTarget"
TARGET_SCOPE = "original-shared-affine-history-outer-enclosure/v1"
METHODS = [MODULE + "." + name for name in (
    "allowedShift_iff", "commonBand_iff", "commonBand_feasible_iff", "mapBand_contains_iff",
    "linked_chronology_source_decoded",
)] + [
    FOSSIL_MODULE + ".positive_count_below_limit", FOSSIL_MODULE + ".source_decoded",
    HISTORY_MODULE + ".micro_defect_bound", HISTORY_MODULE + ".checkChain_encloses",
    AFFINE_FLOW_MODULE + ".exists_affine_solution", SCHEDULE_MODULE + ".OriginalSchedule.exists_solution",
    SCHEDULE_MODULE + ".decoded_schedule_encloses", FORCING_MODULE + ".clipped_fast_band_encloses",
    FORCING_MODULE + ".ForcingReadout.gain_error",
    FORCING_MODULE + ".reconstructForcing_trajectory", FORCING_MODULE + ".OriginalTrajectory.contains_readings",
    FORCING_MODULE + ".source_decoded",
    PROJECTION_MODULE + ".covers_normalize", TARGET_MODULE + ".sharedProxyBand_necessary",
    TARGET_MODULE + ".shared_state_projection_necessary", TARGET_MODULE + ".jointReadout_real_sound",
    TARGET_MODULE + ".transportBounds_numerical_sound", TARGET_MODULE + ".transportBounds_shared_sound",
    TARGET_MODULE + ".worldReadout_shared_sound", TARGET_MODULE + ".componentReadout_shared_sound",
    TARGET_MODULE + ".continuousTarget_union_preserves", TARGET_MODULE + ".source_decoded",
    TARGET_MODULE + ".replay_trajectory_sound", TARGET_MODULE + ".reconstructTarget_shared_sound",
    TARGET_MODULE + ".replay_target_sound", TARGET_MODULE + ".reconstruct_trajectory_sound",
    TARGET_MODULE + ".reconstruct_target_sound", wire_document_native.COMPOSITIONAL_BYTE_METHOD,
    "List.stableSort_eq_mergeSort",
    CONTINUOUS_AGE_MODULE + ".affine_density_mass_integral",
    DISCRIMINATOR_MODULE + ".response_compatibility_necessary",
    DISCRIMINATOR_MODULE + ".affine_preimage_necessary", DISCRIMINATOR_MODULE + ".condition_preserves",
]
SOURCE_LIMIT = 512_000
ROLES = {"dated-chronology", "fossil-observations", "climate-proxy"}


def _lean_rational(value, limits):
    q = rational(value, max_bits=limits.arithmetic_bits)
    numerator, denominator = format_q(q).split("/")
    return f"({numerator} / {denominator} : ℚ)"


def _lean_band(interval, limits):
    return "(" + ", ".join(_lean_rational(interval[name], limits) for name in ("lower", "upper")) + ")"


def _lean_optional(value, render, limits):
    return "none" if value is None else "(some " + render(value, limits) + ")"


def _lean_text(value):
    if all(" " <= char <= "~" for char in value):
        return json.dumps(value)
    chars = ", ".join(f"Char.ofNat {ord(char)}" for char in value)
    return f"(String.ofList [{chars}])"


def _lean_forcing_point(point, limits):
    return "⟨" + ", ".join((
        str(point["stage_index"]), str(point["micro_state_index"]),
        _lean_rational(point["fast_state"], limits), _lean_rational(point["mapped_forcing"], limits),
        _lean_optional(point.get("state_time"), _lean_rational, limits),
        _lean_optional(point.get("forcing_error_upper"), _lean_rational, limits),
        _lean_optional(point.get("forcing_enclosure"), _lean_band, limits),
    )) + "⟩"


def _lean_forcing_window(window, limits):
    return "⟨" + ", ".join((
        _lean_band(window["time_window"], limits),
        _lean_band(window["nominal_forcing_over_window"], limits),
        _lean_rational(window["forcing_time_variation_upper"], limits),
        _lean_rational(window["numerical_forcing_error_upper"], limits),
    )) + "⟩"


def _lean_list(items):
    return "[" + ", ".join(items) + "]"


def _lean_intervals(intervals, limits):
    return _lean_list(f"({_lean_rational(lo, limits)}, {_lean_rational(hi, limits)})" for lo, hi in intervals)


def _lean_propagated_bounds(row, limits):
    return "⟨" + ", ".join((
        _lean_band(row["inverse_enclosure"], limits), _lean_band(row["prediction_enclosure"], limits),
        _lean_band(row["prediction_parameter_shift"], limits), _lean_rational(row["inverse_forcing_error"], limits),
        _lean_rational(row["prediction_forcing_error"], limits),
        _lean_optional(row.get("joint_inverse_and_proxy_enclosure"), _lean_band, limits),
    )) + "⟩"


def _lean_component_projection(row, limits):
    return "⟨" + ", ".join((
        _lean_text(row["age_mode_id"]), _lean_band(row["age_support"], limits),
        _lean_band(row["state_enclosure"], limits), _lean_rational(row["posterior_weight"], limits),
        _lean_optional(row["target_enclosure"], _lean_band, limits),
    )) + "⟩"


def _lean_conditioning(row, limits):
    if "discriminators_compatible" not in row:
        return "none"
    checks = _lean_list("⟨" + ", ".join((
        _lean_text(check["observation_id"]), _lean_band(check["predicted_enclosure"], limits),
        _lean_optional(check["permitted_parameter_enclosure"], _lean_band, limits),
    )) + "⟩" for check in row.get("discriminator_checks", ()))
    return "(some ⟨" + ", ".join((
        checks, _lean_optional(row["discriminator_conditioned_parameter_enclosure"], _lean_band, limits),
        json.dumps(row["discriminators_compatible"]),
    )) + "⟩)"


def _lean_target(code, target, limits):
    if target is None:
        return "none"
    code.append(f"def expectedWorlds : List {TARGET_MODULE}.WorldReadout := [")
    for row in target["worlds"]:
        values = [
            _lean_text(row["world_id"]), _lean_text(row["history_id"]),
            _lean_propagated_bounds(row, limits),
            json.dumps(row["held_out_proxy_compatible"]), _lean_optional(row["target_enclosure"], _lean_band, limits),
            _lean_list(map(_lean_text, row["nominal_discriminator_exclusions"])),
            _lean_optional(row.get("target_enclosure_intervals"), _lean_intervals, limits),
            _lean_conditioning(row, limits),
        ]
        code.append("  ⟨" + ", ".join(values) + "⟩,")
    code.append("]")
    code.append(f"def expectedComponents : List {TARGET_MODULE}.ComponentReadout := [")
    for row in target["continuous_components"]:
        projected = row if "age_mode_id" in row else None
        values = [
            _lean_text(row["component_id"]), _lean_text(row["history_id"]),
            _lean_band(row["age_enclosure"], limits), _lean_rational(row["unnormalized_mass"], limits),
            _lean_propagated_bounds(row, limits), _lean_optional(projected, _lean_component_projection, limits),
            _lean_conditioning(row, limits),
        ]
        code.append("  ⟨" + ", ".join(values) + "⟩,")
    code.extend([
        "]",
        f"def expectedTarget : {TARGET_MODULE}.TargetReadout := ⟨",
        "  " + _lean_text(target["target_id"]) + ", " + _lean_text(target["method"]) + ",",
        "  expectedWorlds, expectedComponents,",
        "  " + _lean_list(map(_lean_text, target["possibly_retained_worlds"])) + ",",
        "  " + _lean_intervals(target["target_enclosure_intervals"], limits) + ",",
        "  " + _lean_optional(target["target_enclosure"], _lean_band, limits) + ",",
        "  " + json.dumps(target["task_useful_accuracy_met"]) + ",",
        "  " + _lean_list(map(_lean_text, target["nominal_discriminators_requiring_robust_bounds"])) + ",",
        "  " + _lean_optional(target.get("discriminator_method"), lambda name, _: _lean_text(name), limits) + "⟩",
    ])
    return "(some expectedTarget)"


def render_observation_certificate(source, materials, links, limits, chronology, calibration, fossil, forcing, target):
    code = SourceLines(SOURCE_LIMIT)
    code.extend([
        f"import {TARGET_MODULE}",
        f"import {wire_document_native.MODULE}",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 6000000",
        f"namespace {NAMESPACE}",
        f"open {MODULE}",
    ])
    # Prove the large source document compositionally so the result check can
    # reduce the decoded value without running the whole byte parser again.
    document, _ = wire_document_native.render_document(
        "source", source, source_limit=code.remaining, compositional=True, prove_byte_length=True,
    )
    code.extend(document)
    code.append("def originals : Materials := [")
    for pin, raw in sorted(materials.items()):
        code.append(f"  ({json.dumps(pin)}, {byte_source(raw)}),")
    code.extend([
        "]",
        "def limits : SciCert.Wire.Limits := { "
        f"bytes := {limits.bytes}, depth := {limits.depth}, nodes := {limits.nodes}, "
        f"stringChars := {limits.string_chars} " + "}",
        "theorem sourceResources : SciCert.Wire.Grammar.Admissible limits sourceBytes sourceValue := by",
        "  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,",
        f"    by rw [sourceByteLength]; decide +kernel, _, _, _, "
        f"({wire_document_native.render_shape(decode(source, limits))}), ?_, ?_, ?_⟩",
        "  all_goals decide +kernel",
        "def expected : List Link := [",
    ])
    for record in links:
        values = (record["role"], record["record_id"], record["partition"], record["sha256"])
        code.append("  ⟨" + ", ".join(map(_lean_text, values)) + "⟩,")
    code.append("]")
    proxies = [link for link in links if link["role"] == "climate-proxy"]
    require(len(proxies) == 1, "SCIENTIFIC_REPLAY_NATIVE_MEASUREMENT_LINKS")
    proxy = proxies[0]
    values = (proxy["role"], proxy["record_id"], proxy["partition"], proxy["sha256"])
    code.append("def expectedClimateProxy : Link := ⟨" + ", ".join(map(_lean_text, values)) + "⟩")
    calibration_expression = "none"
    if calibration is not None:
        code.extend([
            "def expectedCalibration : MappedCalibrationReport := ⟨",
            "  ⟨" + _lean_band(calibration["prior"], limits) + ",",
            "   " + _lean_optional(calibration["calibration_only"], _lean_band, limits) + ",",
            "   " + _lean_optional(calibration["all_controls"], _lean_band, limits) + "⟩,",
            "  " + _lean_optional(chronology["mapped_calibration_only_prediction"], _lean_band, limits) + ",",
            "  " + json.dumps(chronology["inference_age_mean_supported_by_calibration"]) + "⟩",
        ])
        calibration_expression = "(some expectedCalibration)"
    code.extend([
        "def expectedChronology : ChronologyReport := ⟨",
        "  " + _lean_text(chronology["dated_control_id"]) + ",",
        "  " + _lean_text(chronology["inference_date_id"]) + ",",
        "  " + _lean_band(chronology["mapped_observed_interval"], limits) + ",",
        "  " + _lean_band(chronology["inference_age_mean_enclosure"], limits) + ",",
        "  " + calibration_expression + "⟩",
        f"def expectedFossil : {FOSSIL_MODULE}.FossilRemap := ⟨",
        "  " + _lean_text(fossil["fossil_observation_id"]) + ",",
        "  " + _lean_text(fossil["identification_observation_id"]) + ",",
        "  " + _lean_band(fossil["mapped_observed_interval"], limits) + "⟩",
        f"def expectedForcing : {FORCING_MODULE}.ForcingReport := ⟨",
        "  " + _lean_rational(forcing["trajectory_error"], limits) + ",",
        "  " + json.dumps(forcing["trajectory_accuracy_met"]) + ",",
        "  " + _lean_forcing_point(forcing["inverse_state"], limits) + ",",
        "  " + _lean_forcing_point(forcing["held_out_state"], limits) + ",",
        "  " + _lean_optional(forcing.get("window"), _lean_forcing_window, limits) + "⟩",
    ])
    target_expression = _lean_target(code, target, limits)
    code.extend([
        f"def expectedReport : {TARGET_MODULE}.Report :=",
        f"  ⟨⟨⟨expected, expectedChronology, expectedFossil⟩, expectedForcing⟩, {target_expression}⟩",
        "private theorem checkedReadout :",
        f"    {TARGET_MODULE}.reconstruct sourceValue originals limits = some expectedReport := by",
        "  decide +kernel",
        "theorem originalScientificReadouts :",
        "    ∃ value, SciCert.Wire.Grammar.ByteDocument sourceBytes value ∧",
        "      SciCert.Wire.Grammar.Admissible limits sourceBytes value ∧",
        f"      {TARGET_MODULE}.reconstruct value originals limits = some expectedReport :=",
        "  ⟨sourceValue, sourceValid, sourceResources, checkedReadout⟩",
        "theorem originalClimateProxyCorrespondence :",
        "    ∃ value, SciCert.Wire.Grammar.ByteDocument sourceBytes value ∧",
        "      SciCert.Wire.Grammar.Admissible limits sourceBytes value ∧",
        f"      ({TARGET_MODULE}.reconstruct value originals limits).bind",
        '        (fun report => report.input.observations.links.find? (fun link => link.role == "climate-proxy"))',
        "        = some expectedClimateProxy := by",
        "  refine ⟨sourceValue, sourceValid, sourceResources, ?_⟩",
        "  rw [checkedReadout]; decide +kernel",
        "theorem originalContinuousTrajectory :",
        f"    {TARGET_MODULE}.OriginalTrajectoryEvidence sourceBytes limits expectedReport :=",
        f"  {TARGET_MODULE}.reconstruct_trajectory_sound sourceValid sourceResources checkedReadout",
        "theorem originalConditionalTarget :",
        f"    {TARGET_MODULE}.OriginalTargetEvidence sourceBytes limits expectedReport :=",
        f"  {TARGET_MODULE}.reconstruct_target_sound sourceValid sourceResources checkedReadout",
        "#print axioms originalScientificReadouts",
        "#print axioms originalClimateProxyCorrespondence",
        "#print axioms originalContinuousTrajectory",
        "#print axioms originalConditionalTarget",
        f"end {NAMESPACE}",
    ])
    return code.source()


def _project_forcing(host_result):
    report = {
        "trajectory_error": host_result["numerical_error_upper"],
        "trajectory_accuracy_met": "coupled_physics_accuracy" not in host_result["unmet_obligations"],
    }
    names = ("stage_index", "micro_state_index", "fast_state", "mapped_forcing", "state_time",
             "forcing_error_upper", "forcing_enclosure")
    for role in ("inverse_state", "held_out_state"):
        point = host_result["forcing_map"][role]
        report[role] = {name: point[name] for name in names if name in point}
    held = host_result["forcing_map"]["held_out_state"]
    if "time_window" in held:
        report["window"] = {name: held[name] for name in (
            "time_window", "nominal_forcing_over_window", "forcing_time_variation_upper", "numerical_forcing_error_upper",
        )}
    return report


def project_target_readout(host_result):
    propagated = host_result.get("propagated_forcing_target")
    if propagated is None:
        return None
    require(propagated["result_kind"] == "outer-enclosure", "SCIENTIFIC_REPLAY_NATIVE_TARGET_KIND")
    return {
        "target_id": propagated["target_map"]["target_id"],
        "method": propagated["method"],
        "result_kind": propagated["result_kind"],
        "worlds": [{"world_id": name, **propagated["worlds"][name]} for name in sorted(propagated["worlds"])],
        "continuous_components": [{"component_id": name, **row}
                                  for name, row in sorted(propagated["continuous_components"].items())],
        "possibly_retained_worlds": propagated["possibly_retained_worlds"],
        "target_enclosure_intervals": propagated["target_enclosure_intervals"],
        "target_enclosure": propagated["target_enclosure"],
        "task_useful_accuracy_met": host_result["task_useful_accuracy_met"],
        "nominal_discriminators_requiring_robust_bounds": propagated["nominal_discriminators_requiring_robust_bounds"],
        **({"discriminator_method": propagated["discriminator_method"]} if "discriminator_method" in propagated else {}),
    }


def conditional_target_proof(target):
    if target is None or target["method"] not in {JOINT_METHOD, CONTINUOUS_METHOD}:
        return None
    premises = [
        "original_affine_ode", "declared_initial_error", "registered_chronology_support",
        "declared_reading_residuals",
    ]
    if "discriminator_method" in target:
        premises.append("declared_discriminator_residuals")
    return {"scope": TARGET_SCOPE, "theorem": TARGET_THEOREM, "premises": premises}


def replay_observation_links(source, originals, host_result, installation, budget):
    """Verify original observations and the selected remaps into historical inference."""
    require(isinstance(installation, LeanInstallation), "SCIENTIFIC_REPLAY_NATIVE_ENVIRONMENT_REQUIRED")
    records = host_result.get("verified_acquisition_records")
    require(type(records) is list and {row["role"] for row in records} == ROLES
            and all(row.get("measurement_values_replayed") is True for row in records),
            "SCIENTIFIC_REPLAY_NATIVE_MEASUREMENT_LINKS_REQUIRED")
    materials, links = {}, []
    for record in records:
        budget.tick()
        pin = record["content_digests"][0]
        raw = originals.get(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, "SCIENTIFIC_REPLAY_NATIVE_MEASUREMENT_LINKS")
        materials[pin] = raw
        links.append({"role": record["role"], "record_id": record["record_id"],
                      "partition": record["partition"], "sha256": pin})
    remap = host_result["chronology_remap"]
    chronology = {name: remap[name] for name in ("dated_control_id", "inference_date_id", "mapped_observed_interval")}
    chronology["inference_age_mean_enclosure"] = remap["inference_age_enclosure"]
    calibration = remap.get("canonical_year_offset_support")
    if calibration is not None:
        chronology["mapped_calibration_only_prediction"] = remap["mapped_calibration_only_prediction"]
        chronology["inference_age_mean_supported_by_calibration"] = remap["inference_age_supported_by_calibration"]
    fossil = host_result["fossil_remap"]
    forcing = _project_forcing(host_result)
    target = project_target_readout(host_result)
    generated = render_observation_certificate(
        source, materials, links, budget.limits, chronology, calibration, fossil, forcing, target,
    )
    with TemporaryDirectory(prefix="scicert-native-scientific-observations-") as directory:
        evidence = check_owned_source(
            installation, MODULES, METHODS, [THEOREM, CLIMATE_PROXY_THEOREM, CONTINUOUS_THEOREM, TARGET_THEOREM],
            generated, Path(directory) / "ObservationLinks.lean", budget,
            helpers=[Path(__file__), Path(byte_source.__code__.co_filename), Path(wire_document_native.__file__)],
            source_limit=SOURCE_LIMIT,
        )
    forcing_coverage = []
    if forcing["inverse_state"].get("forcing_enclosure") is not None:
        forcing_coverage.append("inverse_anchor")
    if forcing["held_out_state"].get("forcing_enclosure") is not None:
        forcing_coverage.append("held_out_window" if "window" in forcing else "held_out_anchor")
    proof = conditional_target_proof(target)
    if proof is not None:
        target["conditional_enclosure_proof"] = proof
    return {
        "native_profile": PROFILE, "original_source_sha256": raw_digest(source),
        "measurements": links, "host_raw_sha256_binding_in_tcb": True, "kernel_evidence": evidence,
        "chronology_age_mean_remap": chronology,
        "fossil_count_remap": {**fossil, "registered_count_likelihood_positive": True},
        "coupled_forcing_readout": {
            **forcing,
            "continuous_trajectory_enclosure": {
                "scope": "conditional-original-affine-ode-microsegments/v1",
                "theorem": CONTINUOUS_THEOREM,
                "premises": ["original_affine_ode", "declared_initial_error"],
                "forcing_coverage": forcing_coverage,
            },
        },
        **({"propagated_target_readout": target} if target is not None else {}),
        **({"chronology_common_offset_support": calibration} if calibration is not None else {}),
    }
