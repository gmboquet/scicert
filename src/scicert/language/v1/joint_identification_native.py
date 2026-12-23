"""Prove a finite identified set by replaying the original joint affine measurements."""
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core import wire_document_native
from scicert.core.lean_source import kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.evidence import calibration_chronology_conflict, calibration_chronology_refinement
from scicert.evidence import calibration_mixture_posterior as mixture
from scicert.evidence import calibrated_history_sensitivity, coupled_guarded_epoch, coupled_guarded_observations
from scicert.evidence import coupled_guarded_response, coupled_horizon_mean
from scicert.evidence import coupled_mesh_refinement, coupled_posterior_refinement, coupled_threshold_passage
from scicert.evidence import dissipative_mean_criterion, dissipative_window_mean
from scicert.evidence import affine_worlds, calibrated_proxy_history, coupled_history, finite_world_measurements, prospective_proxy
from scicert.numerics.rational import format_q
from scicert.packages import measurement_inference
from .physical_field_native import WIRE
from .scientific import bind_source

ORIGINALS = "SciCert.Statistics.AffineMeasurementOriginals"
OVERLAP = "SciCert.Statistics.AffineMeasurementOverlap"
MEASURES = ["SciCert.Units", "SciCert.Scientific.Measures", "SciCert.Scientific.MeasureCalculation",
            "SciCert.Scientific.MeasureSource"]
NAMESPACE = "SciCertMeasurementStudy"


def _string(s):
    # The wire grammar admits printable ASCII. Neither a label nor a file can supply Lean syntax.
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def _list(values):
    return "[" + ",".join(values) + "]"


def calibration_mixture_driver(wire_format):
    if wire_format in (mixture.CHRONOLOGY_REQUEST, mixture.CHRONOLOGY_RESULT,
                       mixture.CHRONOLOGY_JOINT_REQUEST, mixture.CHRONOLOGY_JOINT_RESULT):
        from . import calibration_chronology_native as driver
    elif wire_format in (calibration_chronology_conflict.REQUEST, calibration_chronology_conflict.RESULT):
        from . import calibration_chronology_conflict_native as driver
    elif wire_format in (calibration_chronology_refinement.REQUEST, calibration_chronology_refinement.RESULT):
        from . import calibration_chronology_refinement_native as driver
    elif wire_format in (mixture.RANGE_REQUEST, mixture.RANGE_RESULT):
        from . import calibration_mixture_attainment_native as driver
    elif wire_format in (mixture.FAMILY_REQUEST, mixture.FAMILY_RESULT):
        from . import calibration_mixture_family_native as driver
    else:
        require(wire_format in (mixture.REQUEST, mixture.RESULT), "CALIBRATION_MIXTURE_REQUEST")
        from . import calibration_mixture_native as driver
    return driver


def window_mean_driver(wire_format):
    if wire_format in (*dissipative_mean_criterion.REQUESTS, *dissipative_mean_criterion.RESULTS):
        from . import dissipative_criterion_native as driver
    else:
        require(wire_format in (*dissipative_window_mean.REQUESTS, *dissipative_window_mean.RESULTS),
                "DISSIPATIVE_WINDOW_REQUEST")
        from . import dissipative_window_native as driver
    return driver


def render(source, request, *, binding, adopted_digest, attachments, budget, dependencies=(), decision=None):
    require(type(source) is bytes and type(request) is bytes and raw_digest(request) == adopted_digest,
            "JOINT_IDENTIFICATION_REQUEST_DIGEST")
    selected = bind_source(source, dependencies=dependencies).binding(binding)
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_history_set":
        from .coupled_history_native import render_study
        return render_study(selected, request, adopted_digest, attachments, budget, decision=decision)
    if selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior":
        document = decode(request, budget.limits)
        require(type(document) is dict, "CALIBRATION_MIXTURE_REQUEST")
        driver = calibration_mixture_driver(document.get("format"))
        require(decision is None or document["format"] in (mixture.RANGE_REQUEST, mixture.CHRONOLOGY_REQUEST,
                                                          calibration_chronology_refinement.REQUEST),
                "PROBABILITY_DECISION_SOURCE_BINDING")
        return driver.render_study(selected, request, adopted_digest, attachments, budget,
                                   **({"decision": decision} if decision is not None else {}))
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_threshold_passage":
        from . import coupled_threshold_native
        return coupled_threshold_native.render_study(selected, request, adopted_digest, attachments, budget, decision=decision)
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_response":
        from . import coupled_guarded_response_native
        return coupled_guarded_response_native.render_study(selected, request, adopted_digest, attachments, budget, decision=decision)
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_epoch":
        from . import coupled_guarded_epoch_native
        return coupled_guarded_epoch_native.render_study(selected, request, adopted_digest, attachments, budget, decision=decision)
    require(decision is None, "READING_DECISION_SOURCE_BINDING")
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_observations":
        from . import coupled_guarded_observations_native
        return coupled_guarded_observations_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_horizon_mean":
        from . import coupled_horizon_mean_native
        return coupled_horizon_mean_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.refined_coupled_history_set":
        from . import coupled_mesh_refinement_native
        return coupled_mesh_refinement_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference." + coupled_posterior_refinement.OPERATOR:
        from . import coupled_posterior_refinement_native
        return coupled_posterior_refinement_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.coupled_history_posterior":
        from .coupled_posterior_native import render_study
        return render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.dissipative_window_mean":
        document = decode(request, budget.limits)
        require(type(document) is dict, "DISSIPATIVE_WINDOW_REQUEST")
        return window_mean_driver(document.get("format")).render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.window_history_set":
        from . import window_history_native
        return window_history_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.window_history_posterior":
        from . import window_posterior_native
        return window_posterior_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.calibrated_history_sensitivity":
        from . import calibrated_sensitivity_native
        return calibrated_sensitivity_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.prospective_proxy":
        from . import prospective_proxy_native
        return prospective_proxy_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile == "measurement_inference.calibrated_history_set":
        from . import calibrated_projection_native
        return calibrated_projection_native.render_study(selected, request, adopted_digest, attachments, budget)
    if selected.category == "inference" and selected.profile in (
            "earth_science.stratigraphic_identification", "earth_science.stratigraphic_history_set"):
        from . import stratigraphic_identification_native
        return stratigraphic_identification_native.render_study(request, attachments, selected, budget)
    require(selected.category == "inference" and selected.profile == "measurement_inference.joint_identification",
            "JOINT_IDENTIFICATION_SOURCE")
    finding, fact, worlds = measurement_inference.reconstruct(selected.value, attachments, request)
    if finding["model_format"] == finite_world_measurements.STAGED_CONTINUOUS_FORMAT:
        from . import staged_identification_native
        return staged_identification_native.render_study(request, attachments, selected, finding, worlds, budget)
    if finding["model_format"] in finite_world_measurements.FORWARD_FORMATS:
        from . import forward_identification_native
        return forward_identification_native.render_study(request, attachments, selected, finding, fact, worlds, budget)
    require(finding["model_format"] == finite_world_measurements.AFFINE_FORMAT, "JOINT_IDENTIFICATION_NATIVE_FORMAT")
    model_digest = finding["model_digest"]
    model_raw = attachments[model_digest]
    model = decode(model_raw)
    world_ids = sorted(worlds)
    first = worlds[world_ids[0]]
    axes = first["variables"]
    retained = [w for w in world_ids if "point" in worlds[w]["certificate"]]
    targets = sorted({worlds[w]["target_value"] for w in retained})
    require(finding["retained_worlds"] == retained and finding["identified_target_values"] == [format_q(q) for q in targets]
            and finding["prior_feasible_point"] == fact["prior_feasible_point"]
            and finding["measurement_witnesses"] == fact["measurement_witnesses"], "JOINT_IDENTIFICATION_FINDING")
    prior = [row for label, row in first["affine_rows"].items() if label[0] != "channel"]
    systems = [(prior, len(axes), first["prior_certificate"])]
    systems.extend((tuple(worlds[w]["affine_rows"].values()), len(axes), worlds[w]["certificate"]) for w in world_ids)
    generic, audits = feasibility.render(systems, budget)
    input_namespace = feasibility.NAMESPACE
    pins = finding["measurement_digests"]
    documents = [("model", model_raw), ("request", request),
                 *((f"reading{i}", attachments[k]) for i, k in enumerate(pins))]
    parsed = _list(f"({_string(k)},reading{i}Value)" for i, k in enumerate(pins))
    originals = _list(f"({_string(k)},reading{i}Bytes)" for i, k in enumerate(pins))
    inventories = " ".join(_list(map(_string, keys)) for keys in
                           (axes, sorted(model["nuisance_constraints"]), sorted(model["channels"]), world_ids))
    target_rows = _list(f"({feasibility._rational(worlds[w]['target_value'], budget)},rows{i})"
                        for i, w in enumerate(world_ids, 1))
    target_values = "(" + feasibility._numbers(targets, budget) + " : List ℚ).map (fun v => (v : ℝ))"
    lines = [f"import {wire_document_native.MODULE}", f"import {ORIGINALS}", generic, f"namespace {NAMESPACE}",
             f"open {input_namespace} {feasibility.MODULE} SciCert.Wire", "set_option maxHeartbeats 10000000"]
    for name, raw in documents:
        code, names = wire_document_native.render_document(name, raw)
        lines.extend(code)
        audits.extend(NAMESPACE + "." + n for n in names)
    lines.extend([f"def materials : List (String × List UInt8) := {originals}",
                  f"def study (m : Value) (os : List (String × Value)) (r : Value) := {ORIGINALS}.reconstructValues "
                  f"m os r {_string(model_digest)} {_string(finding['target_id'])} {inventories}",
                  f"def recovered := study modelValue {parsed} requestValue"])
    expected = f"recovered = some (rows0, {target_rows})"
    lines.append(f"theorem original_systems : {expected} := " + kernel_decision(expected, "MEASUREMENT_ORIGINALS_MISMATCH"))
    dimension = len(axes)
    truths = []
    for index, w in enumerate(world_ids, 1):
        suffix = f" (x : Fin {dimension} → ℝ), Fits {dimension} rows{index} x"
        statement = "∃" + suffix
        if worlds[w]["feasible"]:
            proof = f"⟨_, conclusion{index}⟩"
        else:
            statement, proof = "¬ " + statement, f"conclusion{index}"
        lines.append(f"theorem world{index} : {statement} := {proof}")
        truths.append(f"world{index}")
    lines.extend(["def attained (q : ℝ) : List (ℚ × List Row) → Prop",
                  "  | [] => False",
                  f"  | (v,r)::tail => (q = (v : ℝ) ∧ ∃ x, Fits {dimension} r x) ∨ attained q tail",
                  "def possible (q : ℝ) (projection : Option (List Row × List (ℚ × List Row))) := match projection with",
                  "    | none => False",
                  "    | some (_, pairs) => attained q pairs",
                  f"theorem projection (q : ℝ) : possible q recovered ↔ q ∈ {target_values} := by",
                  "  rw [original_systems]", f"  simp [possible, attained, {', '.join(truths)}] <;> tauto",
                  "theorem original_target_set : ∃ m r os, Grammar.ByteDocument modelBytes m ∧ "
                  "Grammar.ByteDocument requestBytes r ∧",
                  "    List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => "
                  "f.1 = v.1 ∧ Grammar.ByteDocument f.2 v.2) materials os ∧",
                  f"    ∀ q : ℝ, possible q (study m os r) ↔ q ∈ {target_values} := by",
                  f"  refine ⟨modelValue, requestValue, {parsed}, modelValid, requestValid, ?_, projection⟩",
                  "  " + "".join(f"apply List.Forall₂.cons ⟨rfl, reading{i}Valid⟩; " for i in range(len(pins))) +
                  "exact List.Forall₂.nil",
                  "#print axioms original_systems", "#print axioms original_target_set", f"end {NAMESPACE}"])
    audits += [NAMESPACE + ".original_systems", NAMESPACE + ".original_target_set"]
    return "\n".join(lines) + "\n", audits, finding, selected.module_lock_sha256


def certify(source, request, *, binding, adopted_digest, attachments, installation, proof_path, dependencies=(),
            budget=None, decision=None):
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout))
    code, audits, finding, lock = render(source, request, binding=binding, adopted_digest=adopted_digest,
                                         attachments=attachments, dependencies=dependencies, budget=budget, decision=decision)
    coupled_set = finding["format"] in (coupled_history.SET_RESULT, coupled_history.SET_BOUNDS_RESULT)
    mean = finding["format"] in (coupled_horizon_mean.RESULT, coupled_horizon_mean.SUBWINDOW_RESULT)
    if finding["format"] in (coupled_threshold_passage.RESULT, coupled_guarded_response.RESULT):
        if finding["format"] == coupled_guarded_response.RESULT:
            from . import coupled_guarded_response_native as driver
        else:
            from . import coupled_threshold_native as driver
        return driver.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock, decision=decision)
    if finding["format"] in coupled_guarded_epoch.RESULTS:
        from . import coupled_guarded_epoch_native as driver
        return driver.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock, decision=decision)
    if mean or finding["format"] in (coupled_mesh_refinement.RESULT, coupled_guarded_observations.RESULT,
                                    coupled_posterior_refinement.RESULT):
        if finding["format"] == coupled_guarded_observations.RESULT:
            from . import coupled_guarded_observations_native as driver
        elif mean:
            from . import coupled_horizon_mean_native as driver
        elif finding["format"] == coupled_posterior_refinement.RESULT:
            from . import coupled_posterior_refinement_native as driver
        else:
            from . import coupled_mesh_refinement_native as driver
        return driver.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if coupled_set or finding["format"] in coupled_history.POSTERIOR_VERSIONS:
        if coupled_set:
            from .coupled_history_native import certify_rendered
        else:
            from .coupled_posterior_native import certify_rendered
        return certify_rendered(source, binding=binding, adopted_digest=adopted_digest, installation=installation,
                                proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock,
                                **({"decision": decision} if decision is not None else {}))
    if finding["format"] in ("scicert-window-history-set-result/1", "scicert-window-history-posterior-result/1"):
        if finding["format"] == "scicert-window-history-set-result/1":
            from .window_history_native import certify_rendered
        else:
            from .window_posterior_native import certify_rendered
        return certify_rendered(source, binding=binding, adopted_digest=adopted_digest, installation=installation,
                                proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["format"] in (*dissipative_window_mean.RESULTS, *dissipative_mean_criterion.RESULTS):
        return window_mean_driver(finding["format"]).certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["format"] in (mixture.RESULT, mixture.FAMILY_RESULT, mixture.RANGE_RESULT, mixture.CHRONOLOGY_RESULT,
                             mixture.CHRONOLOGY_JOINT_RESULT, calibration_chronology_conflict.RESULT, calibration_chronology_refinement.RESULT):
        return calibration_mixture_driver(finding["format"]).certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock,
            **({"decision": decision} if decision is not None else {}))
    if finding["format"] in (calibrated_history_sensitivity.RESULT, calibrated_history_sensitivity.COUPLED_RESULT):
        from . import calibrated_sensitivity_native
        return calibrated_sensitivity_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["format"] == prospective_proxy.RESULT:
        from . import prospective_proxy_native
        return prospective_proxy_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["format"] == calibrated_proxy_history.RESULT:
        from . import calibrated_projection_native
        return calibrated_projection_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    from scicert.packages.earth_science import stratigraphic_identification as dated
    if finding["format"] in (dated.AFFINE_RESULT, dated.AFFINE_HISTORY_SET_RESULT, dated.CALIBRATED_RESULT,
                             dated.CALIBRATED_HISTORY_SET_RESULT, *dated.COUPLED_RESULTS):
        from . import stratigraphic_identification_native
        return stratigraphic_identification_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["model_format"] == finite_world_measurements.CONTINUOUS_FORMAT:
        from . import continuous_identification_native
        return continuous_identification_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["model_format"] == finite_world_measurements.STAGED_CONTINUOUS_FORMAT:
        from . import staged_identification_native
        return staged_identification_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["model_format"] == finite_world_measurements.FORWARD_FORMAT:
        from . import forward_identification_native
        return forward_identification_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation,
            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    methods = [wire_document_native.METHOD, ORIGINALS + ".reconstruct_sound",
               OVERLAP + ".channel_rows_iff_common_reading", *feasibility.METHODS]
    modules = [*WIRE, wire_document_native.MODULE, *MEASURES, feasibility.MODULE, ORIGINALS, OVERLAP]
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(module.__file__) for module in
                                         (measurement_inference, finite_world_measurements, affine_worlds, feasibility,
                                          wire_document_native)]
                                + [Path(__file__)])
    return {"format": "scicert-native-joint-identification/1", "binding": binding, "source_sha256": raw_digest(source),
            "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest, "finding": finding,
            "original_measurement_rows_kernel_checked": True, "real_nuisance_feasibility_kernel_checked": True,
            "identified_target_set_kernel_checked": True, "digest_computation": "host SHA-256",
            "source_binding": "host scientific language admission", "independent_acquisition_established": False,
            "scientific_qualification_established": False, "native": native}
