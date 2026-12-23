"""Run and retain one original, typed moving-box ensemble study."""

from collections.abc import Mapping
from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.identity import build_identity, registry_identity
from scicert.core.store import ContentStore
from scicert.evidence.published_originals import (
    PublishedOriginals, open_publication, validate_file_inventory, write_publication,
)
from scicert.numerics.moving_box_ensemble import produce_moving_box_ensemble_from_models

from .api import run_workflow
from .compiler import canonical as workflow_bytes
from .scientific import bind_source


MANIFEST = "moving-box-ensemble-publication.json"
FORMAT = "scicert-moving-box-ensemble-publication/1"
REVIEW = "scicert-moving-box-ensemble-publication-review/1"
OBSERVED_REVIEW = "scicert-moving-box-ensemble-observed-publication-review/1"
PROOF_INPUTS_MANIFEST = "moving-box-ensemble-proof-inputs.json"
PROOF_INPUTS = "scicert-moving-box-ensemble-proof-inputs/1"
PROOF_REQUEST = "scicert-moving-box-ensemble-proof-request/1"
PROOF_INPUTS_REVIEW = "scicert-moving-box-ensemble-proof-inputs-review/1"
HISTORY_CORRESPONDENCE = "scicert-moving-box-history-correspondence-selection/1"
NATIVE_HISTORY_CORRESPONDENCE = "scicert-moving-box-native-history-correspondence/1"
_PREFIX = "MOVING_BOX_ENSEMBLE_PUBLICATION"
_EXECUTION_FIELDS = ("packet_sha256", "workflow_sha256", "sampling_request_sha256", "production_work")


def _build_publication(source, request, *, adopted_source_sha256, adopted_request_sha256,
                       binding, attachments, limits):
    require(type(source) is bytes and raw_digest(source) == adopted_source_sha256, _PREFIX + "_SOURCE_PIN")
    require(type(request) is bytes and raw_digest(request) == adopted_request_sha256, _PREFIX + "_REQUEST_PIN")
    admitted = bind_source(source).binding(binding)
    require(admitted.profile == "dynamics.moving_box_ensemble", _PREFIX + "_PROFILE")
    require(admitted.value["request_digest"] == adopted_request_sha256, _PREFIX + "_REQUEST_PIN")
    checker, registry = build_identity(), registry_identity()

    packet, histories, originals, work = produce_moving_box_ensemble_from_models(
        request, adopted_digest=adopted_request_sha256, attachments=attachments, limits=limits,
    )
    packet_sha256 = raw_digest(packet)
    require(packet_sha256 == admitted.value["packet_digest"], _PREFIX + "_GENERATED_PACKET_PIN")
    evidence = {**originals, packet_sha256: packet}
    workflow = run_workflow(source, requests={binding: request}, attachments=evidence)
    layers = workflow["layers"]
    for name, expected in (("execute", "SUCCESS"), ("verify", "VERIFICATION_COMPLETED"), ("replay", "REPLAYED")):
        layer = layers[name]
        require(layer["status"] == expected, _PREFIX + "_WORKFLOW", f"{name}: {layer['status']}")
    verified = workflow["evidence"]["verification"]["results"][binding]["moving_box_ensemble"]
    require(verified["request_digest"] == adopted_request_sha256 and verified["packet_digest"] == packet_sha256,
            _PREFIX + "_WORKFLOW_PIN")
    require(build_identity() == checker and registry_identity() == registry, _PREFIX + "_CHECKER_CHANGED")

    workflow_raw = workflow_bytes(workflow)
    workflow_sha256 = raw_digest(workflow_raw)
    objects = {
        **evidence, adopted_source_sha256: source, adopted_request_sha256: request,
        workflow_sha256: workflow_raw,
    }
    files = {
        pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)}
        for pin, raw in sorted(objects.items())
    }
    validate_file_inventory(
        files, max_files=limits.objects, max_file_bytes=limits.bytes,
        total_limit=limits.bytes, diagnostic_prefix=_PREFIX,
    )
    sampling = verified["sampling"]
    manifest = {
        "format": FORMAT,
        "source_sha256": adopted_source_sha256,
        "binding": binding,
        "request_sha256": adopted_request_sha256,
        "packet_sha256": packet_sha256,
        "workflow_sha256": workflow_sha256,
        "sampling_request_sha256": verified["sampling_request_digest"],
        "generated_history_reports": histories,
        "sampling_status": sampling["status"],
        "stop_reason": sampling["stop_reason"],
        "nominal_event_probability_enclosure": verified["nominal_event_probability_enclosure"],
        "production_work": {**verified["work"], "logical_budget": work},
        "checker_build": checker,
        "registry_digest": registry,
        "files": files,
        "native_kernel_checked": False,
        "empirical_qualification_established": False,
    }
    return manifest, objects


def publish_moving_box_ensemble(
    source: bytes, request: bytes, *, adopted_source_sha256: str, adopted_request_sha256: str,
    binding: str, attachments: Mapping[str, bytes], output, limits: Limits | None = None,
):
    """Generate the exact selected packets and publish evidence after typed consumption."""
    limits = limits or Limits()
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _PREFIX + "_OUTPUT_EXISTS")
    manifest, objects = _build_publication(
        source, request, adopted_source_sha256=adopted_source_sha256, adopted_request_sha256=adopted_request_sha256,
        binding=binding, attachments=attachments, limits=limits,
    )
    write_publication(output, MANIFEST, canonical(manifest, limits), objects, manifest["files"])
    return manifest


def _selected_publication(raw, *, adopted_manifest_sha256, adopted_source_sha256, adopted_request_sha256,
                          binding, limits, expected_execution, restricted):
    require(raw_digest(raw) == adopted_manifest_sha256, _PREFIX + "_MANIFEST_PIN")
    manifest = decode(raw, limits)
    require(type(manifest) is dict and manifest.get("format") == FORMAT, _PREFIX + "_MANIFEST")
    require(manifest.get("source_sha256") == adopted_source_sha256
            and manifest.get("request_sha256") == adopted_request_sha256
            and manifest.get("binding") == binding, _PREFIX + "_SELECTION")
    require(manifest.get("checker_build") == build_identity()
            and manifest.get("registry_digest") == registry_identity(), _PREFIX + "_CHECKER")
    if expected_execution is not None:
        require(type(expected_execution) is dict and expected_execution.keys() == set(_EXECUTION_FIELDS)
                and all(manifest.get(key) == expected_execution[key] for key in _EXECUTION_FIELDS),
                _PREFIX + "_EXECUTION")
    files = manifest.get("files")
    validate_file_inventory(files, max_files=limits.objects, max_file_bytes=limits.bytes,
                            total_limit=limits.bytes, diagnostic_prefix=_PREFIX)
    require(restricted.isdisjoint({adopted_manifest_sha256, manifest["checker_build"], manifest["registry_digest"],
                                  "dynamics.moving_box_ensemble", "profile:dynamics.moving_box_ensemble", *files}),
            _PREFIX + "_RESTRICTED")
    histories = manifest.get("generated_history_reports")
    require(type(histories) is dict and histories, _PREFIX + "_MANIFEST")
    generated = [manifest.get("packet_sha256"), manifest.get("workflow_sha256"), *histories.values()]
    require(all(type(pin) is str and pin in files for pin in generated), _PREFIX + "_FILES")
    require({adopted_source_sha256, adopted_request_sha256} <= files.keys() - set(generated), _PREFIX + "_SELECTION")
    if expected_execution is not None:
        sampling_pin = expected_execution["sampling_request_sha256"]
        require(type(sampling_pin) is str and sampling_pin in files and sampling_pin not in generated,
                _PREFIX + "_EXECUTION")
    return manifest, set(generated)


def _rebuild_publication(raw, manifest, generated, originals, limits):
    source_pin, request_pin = manifest["source_sha256"], manifest["request_sha256"]
    inputs = {pin: originals[pin] for pin in manifest["files"].keys() - generated}
    rebuilt, objects = _build_publication(
        inputs[source_pin], inputs[request_pin],
        adopted_source_sha256=source_pin, adopted_request_sha256=request_pin,
        binding=manifest["binding"], attachments=inputs, limits=limits,
    )
    require(canonical(rebuilt, limits) == raw, _PREFIX + "_MISMATCH")
    return rebuilt, objects


def _reopen_publication(
    path, *, adopted_manifest_sha256: str, adopted_source_sha256: str,
    adopted_request_sha256: str, binding: str, limits: Limits | None = None,
    expected_execution: dict | None = None, restricted=frozenset(),
):
    limits = limits or Limits()
    with open_publication(path, MANIFEST, manifest_limit=limits.bytes, diagnostic_prefix=_PREFIX) as (raw, directory):
        manifest, generated = _selected_publication(
            raw, adopted_manifest_sha256=adopted_manifest_sha256, adopted_source_sha256=adopted_source_sha256,
            adopted_request_sha256=adopted_request_sha256, binding=binding, limits=limits,
            expected_execution=expected_execution, restricted=restricted,
        )
        files = manifest["files"]
        originals = PublishedOriginals(directory, files, max_file_bytes=limits.bytes, diagnostic_prefix=_PREFIX)
        rebuilt, objects = _rebuild_publication(raw, manifest, generated, originals, limits)
        originals.verify_remaining()
    return rebuilt, objects, raw


def _publication_review(rebuilt, objects, manifest_sha256, binding, limits, observed):
    review = {"format": REVIEW, "status": "REPRODUCED", "manifest_sha256": manifest_sha256,
              **{key: rebuilt[key] for key in ("source_sha256", "request_sha256", "packet_sha256", "workflow_sha256",
                                               "checker_build", "registry_digest", "sampling_status", "stop_reason",
                                               "nominal_event_probability_enclosure", "production_work",
                                               "native_kernel_checked", "empirical_qualification_established")}}
    if observed:
        workflow = decode(objects[rebuilt["workflow_sha256"]], limits)
        checked = workflow["evidence"]["verification"]["results"][binding]["moving_box_ensemble"]
        review.update(format=OBSERVED_REVIEW, sampling_request_sha256=rebuilt["sampling_request_sha256"],
                      history_reports=rebuilt["generated_history_reports"], event_target=checked["event_target"],
                      sampling=checked["sampling"], selected_case_outcomes=checked["selected_case_outcomes"],
                      statistical_independence_established=checked["statistical_independence_established"],
                      population_coverage_established=checked["population_coverage_established"])
    return review


def review_moving_box_ensemble_publication(
    path, *, adopted_manifest_sha256: str, adopted_source_sha256: str,
    adopted_request_sha256: str, binding: str, limits: Limits | None = None,
    expected_execution: dict | None = None, restricted=frozenset(),
):
    """Rebuild the independently selected publication under the current checker and registry."""
    limits = limits or Limits()
    rebuilt, objects, _ = _reopen_publication(
        path, adopted_manifest_sha256=adopted_manifest_sha256, adopted_source_sha256=adopted_source_sha256,
        adopted_request_sha256=adopted_request_sha256, binding=binding, limits=limits,
        expected_execution=expected_execution, restricted=restricted,
    )
    return _publication_review(rebuilt, objects, adopted_manifest_sha256, binding, limits,
                               observed=expected_execution is not None)


def _build_proof_inputs(manifest, retained, manifest_raw, case_sources, history_binding, limits):
    adopted_manifest_sha256, binding = raw_digest(manifest_raw), manifest["binding"]
    workflow = decode(retained[manifest["workflow_sha256"]], limits)
    checked = workflow["evidence"]["verification"]["results"][binding]["moving_box_ensemble"]
    cases = checked["conditional_cases"]
    require(isinstance(case_sources, Mapping) and case_sources.keys() == {case["id"] for case in cases},
            _PREFIX + "_CASE_SOURCE_ROSTER")
    originals = {**retained, adopted_manifest_sha256: manifest_raw}
    case_roles = []
    for case in cases:
        name = case["id"]
        supplied = case_sources[name]
        require(type(supplied) is tuple and len(supplied) == 2, _PREFIX + "_CASE_SOURCE_PIN", name)
        source, pin = supplied
        require(type(source) is bytes and 0 < len(source) <= limits.bytes and raw_digest(source) == pin,
                _PREFIX + "_CASE_SOURCE_PIN", name)
        bound = bind_source(source).binding(history_binding)
        expected = {"format": "scicert-language-moving-box-history/1",
                    "request_digest": case["history_request_digest"], "packet_digest": case["history_report_digest"],
                    "geometry_request_digest": case["geometry_request_digest"], "model_digest": case["model_digest"]}
        require(bound.profile == "dynamics.moving_box_history" and bound.value == expected,
                _PREFIX + "_CASE_SOURCE_BINDING", name)
        geometry = decode(retained[case["geometry_request_digest"]], limits)
        originals[pin] = source
        case_roles.append({
            "id": name, "source_sha256": pin, "binding": history_binding,
            "history_request_sha256": case["history_request_digest"], "history_report_sha256": case["history_report_digest"],
            "model_sha256": case["model_digest"], "schedule_sha256": case["geometry_request_digest"],
            "donor_grid_sha256": geometry["source_grid"], "receiver_grid_sha256": geometry["destination_grid"],
            "target": case["history_target"], "history_status": case["history_status"],
            "event_status": case["event_status"], "law_mass": case["mass"],
        })
    request = {
        "format": PROOF_REQUEST, "check": "W43-LANG01", "intake": "GEOLEAN-IN-W43-LANG01",
        "producer": "GL-W43-LANG01-HANDOFF", "related_statistical_intake": "GEOLEAN-IN-W44-LANG01",
        "candidate": {key: manifest[key] for key in ("checker_build", "registry_digest")},
        "ensemble_manifest_sha256": adopted_manifest_sha256, "ensemble_binding": binding,
        "ensemble_originals": {key: manifest[key] for key in (
            "source_sha256", "request_sha256", "packet_sha256", "sampling_request_sha256", "workflow_sha256",
        )},
        "cases": case_roles, "event_target": checked["event_target"],
        "nominal_event_probability_enclosure": checked["nominal_event_probability_enclosure"],
        "sampling_status": checked["sampling"]["status"], "stop_reason": checked["sampling"]["stop_reason"],
        "work": checked["work"],
        "proof_obligations": [
            "Reopen each original typed history and check the selected geometry, two directed transfer laws, timed events, inventory conservation and original endpoint error enclosure.",
            "Match the single selected receiver, physical time, box and threshold across every case; derive the finite-law enclosure with unresolved mass preserved.",
            "For statistical replay, use the same exact law, stream, limits and attempted draws, including rejected draws and the original stop reason.",
        ],
        "pending_premises": [
            "Select same-case solver and quantity-of-interest proof inputs for GL-W41-A01-HANDOFF and GL-W42-A03-HANDOFF.",
            "Separately justify physical geometry, transfers, applicability and sampling law under the intended-use scope.",
        ],
        "kernel_checked": False, "statistical_independence_established": False,
        "empirical_qualification_established": False,
    }
    request_raw = canonical(request, limits)
    request_pin = raw_digest(request_raw)
    require(request_pin not in originals, _PREFIX + "_ORIGINAL_ALIAS")
    originals[request_pin] = request_raw
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)}
             for pin, raw in sorted(originals.items())}
    validate_file_inventory(files, max_files=limits.objects, max_file_bytes=limits.bytes,
                            total_limit=limits.bytes, diagnostic_prefix=_PREFIX)
    proof_manifest = {"format": PROOF_INPUTS, "ensemble_manifest_sha256": adopted_manifest_sha256,
                      "proof_request_sha256": request_pin, "files": files, "kernel_checked": False}
    return proof_manifest, request, originals


def publish_moving_box_ensemble_proof_inputs(
    path, *, adopted_manifest_sha256, adopted_source_sha256, adopted_request_sha256,
    binding, case_sources, history_binding, output, limits=None,
):
    """Join each independently selected history source to its exact ensemble case."""
    limits = limits or Limits()
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _PREFIX + "_OUTPUT_EXISTS")
    manifest, retained, manifest_raw = _reopen_publication(
        path, adopted_manifest_sha256=adopted_manifest_sha256, adopted_source_sha256=adopted_source_sha256,
        adopted_request_sha256=adopted_request_sha256, binding=binding, limits=limits,
    )
    proof_manifest, _, originals = _build_proof_inputs(
        manifest, retained, manifest_raw, case_sources, history_binding, limits,
    )
    write_publication(output, PROOF_INPUTS_MANIFEST, canonical(proof_manifest, limits), originals,
                      proof_manifest["files"])
    return proof_manifest


def _history_correspondence(request, manifest_pin, request_pin, retained, limits):
    """Identify the exact solver and observable support for each selected history."""
    cases = []
    for case in request["cases"]:
        geometry = decode(retained[case["schedule_sha256"]], limits)
        history = decode(retained[case["history_report_sha256"]], limits)
        receiver = decode(retained[case["receiver_grid_sha256"]], limits)
        target = case["target"]
        cases.append({
            "case": case["id"],
            "source_sha256": case["source_sha256"],
            "binding": case["binding"],
            "history_request_sha256": case["history_request_sha256"],
            "history_report_sha256": case["history_report_sha256"],
            "model_sha256": case["model_sha256"],
            "schedule_sha256": case["schedule_sha256"],
            "donor_grid_sha256": case["donor_grid_sha256"],
            "receiver_grid_sha256": case["receiver_grid_sha256"],
            "solver_input_scope": {
                "producer_task": "GL-W41-A01-HANDOFF",
                "time_datum": receiver["time_datum"],
                "macro_knots_seconds": geometry["macro_knots_s"],
                "ordered_stage_intervals_seconds": [row["interval_s"] for row in history["stages"]],
            },
            "observable_input_scope": {
                "producer_task": "GL-W42-A03-HANDOFF",
                "box": target["box"],
                "time_seconds": target["time_s"],
                "unit": "kg",
                "maximum_absolute_error_kg": target["maximum_absolute_error_kg"],
                "finite_history_bound": {
                    "status": case["history_status"],
                    "center_kg": target["value_kg"],
                    "radius_kg": target["bound_kg"],
                    "enclosure_kg": target["enclosure_kg"],
                },
            },
        })
    return {
        "format": HISTORY_CORRESPONDENCE,
        "status": "SAME_CASE_INPUTS_PREPARED",
        "proof_manifest_sha256": manifest_pin,
        "proof_request_sha256": request_pin,
        "candidate": request["candidate"],
        "cases": cases,
        "solver_correspondence_established": False,
        "quantity_of_interest_correspondence_established": False,
        "continuum_correspondence_established": False,
        "empirical_qualification_established": False,
    }


def _native_history_correspondence(request, selected, originals, installation, limits, restricted):
    """Recheck the exact two-box finite histories selected by the ensemble."""
    from .moving_box_history_native import certify_moving_box_history

    code = _PREFIX + "_NATIVE_HISTORY"
    environment = installation.proof_environment.identity
    require(installation.artifact_directory is not None
            and restricted.isdisjoint((*request["candidate"].values(), environment)), code + "_APPROVAL")
    budget = Budget(replace(limits, seconds=installation.timeout * len(request["cases"])))
    store = ContentStore(installation.artifact_directory)
    reviewed = []
    ensemble_request = request["ensemble_originals"]["request_sha256"]
    with TemporaryDirectory(prefix="scicert-df04-original-history-") as directory:
        for index, (case, projection) in enumerate(zip(request["cases"], selected["cases"], strict=True)):
            pins = {"request": case["history_request_sha256"], "packet": case["history_report_sha256"],
                    "schedule": case["schedule_sha256"], "model": case["model_sha256"],
                    "donor": case["donor_grid_sha256"], "receiver": case["receiver_grid_sha256"]}
            checked = certify_moving_box_history(
                originals[case["source_sha256"]], originals[pins["request"]], adopted_digest=pins["request"],
                attachments=originals, binding=case["binding"], installation=installation, budget=budget,
                proof_path=Path(directory) / f"MovingBoxHistory{index}.lean",
                ensemble=(ensemble_request, case["id"]),
            )
            history, event, native = checked["history"], checked["event"], checked["native"]
            require(checked["kernel_checked"] is True and native["kernel_checked"] is True
                    and checked["source_sha256"] == case["source_sha256"] and checked["originals"] == pins
                    and checked["binding"] == case["binding"]
                    and native["checker_build"] == request["candidate"]["checker_build"]
                    and native["registry"] == request["candidate"]["registry_digest"]
                    and native["proof_environment"]["manifest_sha256"] == environment,
                    code + "_SCOPE", case["id"])
            require(history["target"] == case["target"] and history["status"] == case["history_status"]
                    and [row["interval_s"] for row in history["stages"]]
                    == projection["solver_input_scope"]["ordered_stage_intervals_seconds"],
                    code + "_PROJECTION", case["id"])
            require(event == {"case": case["id"], "ensemble_request_sha256": ensemble_request,
                              "target": request["event_target"], "enclosure_kg": case["target"]["enclosure_kg"],
                              "status": case["event_status"]}, code + "_EVENT", case["id"])
            receipt_raw = json.dumps(native, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
            receipt_pin = raw_digest(receipt_raw)
            require(restricted.isdisjoint((receipt_pin, native["proof_source_sha256"], native["proof_object_sha256"])),
                    code + "_RESTRICTED", case["id"])
            store.put_attachment(receipt_raw)
            reviewed.append({
                "case": case["id"], "source_sha256": checked["source_sha256"], "originals": pins,
                "conditional_status": history["status"], "event_status": case["event_status"],
                "event": event,
                "target": history["target"], "native_receipt_sha256": receipt_pin,
                "proof_source_sha256": native["proof_source_sha256"], "proof_object_sha256": native["proof_object_sha256"],
                "compiler_sha256": native["input_command"]["compiler_sha256"], "named_axiom_audits": native["input_audits"],
            })
    report = {
        "format": NATIVE_HISTORY_CORRESPONDENCE, "status": "ORIGINAL_FINITE_HISTORIES_REPLAYED",
        "proof_manifest_sha256": selected["proof_manifest_sha256"],
        "proof_request_sha256": selected["proof_request_sha256"],
        "history_correspondence_sha256": raw_digest(canonical(selected, limits)),
        "candidate": request["candidate"], "proof_environment_sha256": environment, "cases": reviewed,
        "finite_history_native_checked": True, "continuum_correspondence_established": False,
        "empirical_qualification_established": False,
    }
    pin = raw_digest(canonical(report, limits))
    require(pin not in restricted, code + "_RESTRICTED")
    return {**report, "result_sha256": pin}


def review_moving_box_ensemble_proof_inputs(
    path, *, adopted_proof_manifest_sha256, adopted_proof_request_sha256, adopted_manifest_sha256,
    adopted_source_sha256, adopted_request_sha256, binding, case_source_digests, history_binding,
    limits=None, expected_execution=None, restricted=frozenset(), include_history_correspondence=False,
    history_installation=None,
):
    """Recompute the exact formal request from a self-contained, independently selected package."""
    limits = limits or Limits()
    code = _PREFIX + "_PROOF_INPUTS"
    require(history_installation is None or include_history_correspondence, code + "_NATIVE_SCOPE")
    with open_publication(path, PROOF_INPUTS_MANIFEST, manifest_limit=limits.bytes, diagnostic_prefix=code) as (raw, directory):
        require(raw_digest(raw) == adopted_proof_manifest_sha256, code + "_PIN")
        selected = decode(raw, limits)
        require(type(selected) is dict and set(selected) == {
            "format", "ensemble_manifest_sha256", "proof_request_sha256", "files", "kernel_checked",
        } and selected["format"] == PROOF_INPUTS and selected["kernel_checked"] is False, code)
        require(selected["proof_request_sha256"] == adopted_proof_request_sha256
                and selected["ensemble_manifest_sha256"] == adopted_manifest_sha256, code + "_SELECTION")
        files = selected["files"]
        validate_file_inventory(files, max_files=limits.objects, max_file_bytes=limits.bytes,
                                total_limit=limits.bytes, diagnostic_prefix=code)
        require(adopted_proof_manifest_sha256 not in files and adopted_manifest_sha256 != adopted_proof_request_sha256
                and {adopted_manifest_sha256, adopted_proof_request_sha256} <= files.keys(), code + "_ROLES")
        require(restricted.isdisjoint({adopted_proof_manifest_sha256, *files}), code + "_RESTRICTED")
        require(isinstance(case_source_digests, Mapping) and case_source_digests
                and all(type(name) is str and name and type(pin) is str and pin in files
                        for name, pin in case_source_digests.items()), code + "_CASE_SOURCE_ROSTER")
        originals = PublishedOriginals(directory, files, max_file_bytes=limits.bytes, diagnostic_prefix=code)
        parent_raw = originals[adopted_manifest_sha256]
        parent, generated = _selected_publication(
            parent_raw, adopted_manifest_sha256=adopted_manifest_sha256, adopted_source_sha256=adopted_source_sha256,
            adopted_request_sha256=adopted_request_sha256, binding=binding,
            limits=limits, expected_execution=expected_execution, restricted=restricted,
        )
        require(all(files.get(pin) == ref for pin, ref in parent["files"].items()), code + "_PARENT_FILES")
        rebuilt, retained = _rebuild_publication(parent_raw, parent, generated, originals, limits)
        case_sources = {name: (originals[pin], pin) for name, pin in case_source_digests.items()}
        expected, request, rebuilt_originals = _build_proof_inputs(
            rebuilt, retained, parent_raw, case_sources, history_binding, limits,
        )
        require(expected["proof_request_sha256"] == adopted_proof_request_sha256
                and originals[adopted_proof_request_sha256] == canonical(request, limits), code + "_REQUEST")
        require(canonical(expected, limits) == raw, code + "_MISMATCH")
        originals.verify_remaining()
    result = {
        "format": PROOF_INPUTS_REVIEW,
        "status": "PROOF_INPUTS_REPRODUCED",
        "proof_manifest_sha256": adopted_proof_manifest_sha256,
        "proof_request_sha256": adopted_proof_request_sha256,
        "ensemble_manifest_sha256": adopted_manifest_sha256,
        "original_byte_counts": {
            adopted_proof_manifest_sha256: len(raw),
            **{pin: reference["bytes"] for pin, reference in expected["files"].items()},
        },
        "ensemble_review": _publication_review(rebuilt, retained, adopted_manifest_sha256, binding, limits,
                                               observed=expected_execution is not None),
        "request": request,
        "kernel_checked": False,
        "statistical_independence_established": False,
        "empirical_qualification_established": False,
    }
    if include_history_correspondence:
        result["history_correspondence"] = _history_correspondence(
            request, adopted_proof_manifest_sha256, adopted_proof_request_sha256, retained, limits,
        )
    if history_installation is not None:
        result["native_history_correspondence"] = _native_history_correspondence(
            request, result["history_correspondence"], rebuilt_originals, history_installation, limits, restricted,
        )
    return result
