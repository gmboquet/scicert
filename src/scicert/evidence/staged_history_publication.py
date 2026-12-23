"""Publish original staged-history inputs and the exact cells requested of GeoLean."""

from contextlib import contextmanager
from pathlib import Path

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..language.v1.scientific import bind_source
from ..packages import measurement_inference
from . import affine_worlds as affine
from . import finite_world_measurements as model
from . import forward_worlds as forward
from .published_originals import PublishedOriginals, open_publication, validate_file_inventory, write_publication
from .workload_measurement import _digest


MANIFEST = "staged-history-originals.json"
FORMAT = "scicert-staged-history-publication/1"
CELLS = "scicert-staged-history-affine-witnesses/1"
FORECAST_CELLS = "scicert-staged-history-affine-witnesses/2"
CONFLICT_CELLS = "scicert-staged-reading-conflict-witnesses/1"
PROOF_REQUEST = "scicert-staged-history-proof-request/1"
_CODE = "STAGED_HISTORY_PUBLICATION"
_LIMITS = Limits()
_MAX_FILES = 260
_MAX_BYTES = 256 * 1024 * 1024


def _row_originals(rows, axes, budget):
    return [{"role": list(role), "coefficients": forward._point(axes, a, budget),
             "upper": affine._wire_fraction(b, budget)} for role, (a, b) in rows.items()]


def _forecast_world(world, budget):
    def extrema(roles, axes, certificate):
        return None if certificate is None else forward._extrema(roles, axes, certificate, budget)

    forecasts = {}
    for channel, pieces in world["planned_forecast_witnesses"].items():
        trace = []
        for piece in pieces:
            index = piece["fitted_cell"]
            fitted = world["staged_cells"][index]
            axes = fitted["variables"]
            trace.append({
                "fitted_cell": index,
                "fitted_age_seconds": forward.wire_intervals((piece["fitted_age_seconds"],), budget)[0],
                "fitted_age_extrema": extrema(fitted["affine_rows"], axes, piece["fitted_age_certificate"]),
                "stages": [{
                    "stage": row["stage"],
                    "forcing_extrema": extrema(row["row_roles"], axes, row["forcing_certificate"]),
                } for row in piece["stages"]],
            })
        forecasts[channel] = trace
    return forecasts


def affine_witness_bytes(model_pin, request_pin, finding, worlds, *, budget=None, retain_forecasts=True):
    """Encode the named affine witnesses shared by publication and native replay."""
    budget = budget or Budget()
    rows = {}
    witness_key = "measurement_witnesses" if finding["result_kind"] == "exact-attainable-set" else "relaxation_witnesses"
    for name, world in worlds.items():
        cells = []
        visible = finding[witness_key][name]["stage_cells"]
        for cell, published in zip(world["staged_cells"], visible, strict=True):
            axes, (base, coefficients) = cell["variables"], cell["objective"]
            cells.append({
                **published, "axes": list(axes),
                "objective": {"constant": affine._wire_fraction(base, budget), "coefficients": forward._point(axes, coefficients, budget)},
                "prior_rows": _row_originals(cell["prior_rows"], axes, budget),
                "conditioned_rows": _row_originals(cell["affine_rows"], axes, budget),
                "response_domain_extrema": cell["support_extrema"],
            })
        rows[name] = {"phase_coverage": world["stage_coverage"], "cells": cells}
    result = {"format": CELLS, "model_sha256": model_pin, "joint_identification_request_sha256": request_pin,
              "worlds": rows, "result_kind": finding["result_kind"]}
    if retain_forecasts and finding.get("planned_observation_forecasts", {}).get("status") == "CONDITIONAL_ENCLOSURES":
        result.update(format=FORECAST_CELLS, forecast_worlds={
            name: _forecast_world(world, budget) for name, world in worlds.items()
        })
    return canonical(result, budget.limits)


def conflict_witness_bytes(model_pin, request_pin, worlds, *, budget):
    """Archive exact row-role proofs of singleton and inclusion-minimal joint conflicts."""
    by_world = {}
    for name, world in sorted(worlds.items()):
        conflict = world["conflict_witnesses"]
        if conflict is None:
            by_world[name] = None
            continue
        cells = world["staged_cells"]

        def wire(names, witness):
            if "multipliers" in witness:
                return {"dual": [
                    forward._weights(affine._subset(cell["affine_rows"], names), multipliers, budget)
                    for cell, multipliers in zip(cells, witness["multipliers"], strict=True)
                ]}
            index = witness["cell"]
            return {"cell": index, "point": forward._point(cells[index]["variables"], witness["point"], budget)}

        joint = world["joint_exclusion"]
        joint_trace = conflict["joint"]
        by_world[name] = {
            "singletons": {channel: wire({channel}, witness) for channel, witness in conflict["singletons"].items()},
            "joint": None if joint_trace is None else {
                "channels": joint,
                "excluded": wire(set(joint), joint_trace["excluded"]),
                "omissions": {removed: wire(set(joint) - {removed}, witness)
                              for removed, witness in joint_trace["omissions"].items()},
            },
        }
    return canonical({
        "format": CONFLICT_CELLS, "model_sha256": model_pin, "joint_identification_request_sha256": request_pin,
        "worlds": by_world,
    }, budget.limits)


def _proof_request(manifest, finding):
    return {
        "format": PROOF_REQUEST, "task_id": "W45-SCI02", "requested_handoff": "GL-W45-SCI02",
        "geolean_source_root": "lean/GeoLean/UQ",
        "upstream_receipts": ["GL-W41-A01", "GL-W44-A01"],
        "source_sha256": manifest["source_sha256"], "module_lock_sha256": manifest["module_lock_sha256"],
        "binding": manifest["binding"], "joint_identification_request_sha256": manifest["request_sha256"],
        "host_finding_sha256": manifest["finding_sha256"], "affine_witnesses_sha256": manifest["witnesses_sha256"],
        "model_sha256": manifest["model_sha256"], "original_roles": manifest["original_roles"],
        "result_kind": finding["result_kind"], "target_id": finding["target_id"],
        "declarations": [
            "Reconstruct original trajectory stages, dimensioned boundary feedback, affine forcing and the registered clocks and units.",
            "Show every admissible shared nuisance point belongs to a staged age cell, with jointly constrained observed ages.",
            "Check the separate quadratic, forcing-age and structural radii and prove compatible reference observations satisfy the widened cell.",
            "Use exact dual infeasibility and feasible endpoint witnesses to check all cell images and exclusions before taking the interval union.",
            "Claim exact attainment only when every fitted response and target radius is zero.",
            "For each planned instrument, check its forecast projection separately from measurement conditioning.",
        ],
        "local_arithmetic_module": "SciCert.Statistics.StagedContinuousBounds",
        "scientific_premises": ["Registered model family and supports", "Physical discrepancy bound and measurement validity"],
        "status": "ORIGINAL_PROOF_INPUTS_PREPARED", "kernel_checked": False,
    }


def _prepare(source, request, *, binding, attachments, dependencies, retain_forecasts=True):
    require(type(source) is bytes and type(request) is bytes and type(attachments) is dict
            and all(type(raw) is bytes and raw and _digest(key) and raw_digest(raw) == key for key, raw in attachments.items()),
            _CODE + "_ORIGINAL_SCOPE")
    bound = bind_source(source, dependencies=dependencies)
    selected = bound.binding(binding)
    require((selected.category, selected.profile) == ("inference", "measurement_inference.joint_identification"),
            _CODE + "_BINDING")
    finding, _, worlds = measurement_inference.reconstruct(selected.value, attachments, request, report_unresolved=True)
    require(finding["model_format"] == model.STAGED_CONTINUOUS_FORMAT and finding["result_kind"] != "unresolved",
            "UNRESOLVED_OBLIGATION", "A resolved staged target or outer enclosure is needed before proof publication")
    model_pin = finding["model_digest"]
    reference = decode(attachments[model_pin], _LIMITS)
    planned = set(reference.get("forecast_channels", ()))
    science_roles = {
        "measurements": {name: row["source"] for name, row in reference["channels"].items() if name not in planned},
        "planned_instruments": {name: reference["channels"][name]["source"] for name in sorted(planned)},
        "physical_worlds": {name: row["dynamics"] for name, row in reference["worlds"].items()},
    }
    all_inputs = (model_pin, *finding["measurement_digests"], *finding.get("planned_instrument_digests", ()),
                  *finding["simulation_digests"])
    pins = set(all_inputs)
    require(set(attachments) == pins and len(pins) == len(all_inputs), _CODE + "_ORIGINAL_SCOPE")
    source_pin, request_pin = map(raw_digest, (source, request))
    dependency_pins = [raw_digest(raw) for raw in dependencies]
    input_pins = (source_pin, request_pin, *dependency_pins)
    require(len(set(input_pins)) == len(input_pins) and pins.isdisjoint(input_pins), _CODE + "_ORIGINAL_SCOPE")
    result_raw = canonical(finding, _LIMITS)
    witnesses = affine_witness_bytes(model_pin, request_pin, finding, worlds, retain_forecasts=retain_forecasts)
    result_pin, witness_pin = map(raw_digest, (result_raw, witnesses))
    manifest = {
        "format": FORMAT, "task_id": "W45-SCI02",
        "source_sha256": source_pin, "dependencies": dependency_pins, "binding": binding,
        "module_lock_sha256": bound.module_lock_sha256, "request_sha256": request_pin, "model_sha256": model_pin,
        "finding_sha256": result_pin, "witnesses_sha256": witness_pin, "original_roles": science_roles,
        "checker_build": build_identity(), "registry_digest": registry_identity(), "kernel_checked": False,
    }
    proof = canonical(_proof_request(manifest, finding), _LIMITS)
    proof_pin = raw_digest(proof)
    outputs = {result_pin: result_raw, witness_pin: witnesses, proof_pin: proof}
    require(len(outputs) == 3 and outputs.keys().isdisjoint(pins | set(input_pins)), _CODE + "_ORIGINAL_SCOPE")
    retained = {**attachments, source_pin: source, request_pin: request, **dict(zip(dependency_pins, dependencies, strict=True)), **outputs}
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)} for pin, raw in sorted(retained.items())}
    validate_file_inventory(files, max_files=_MAX_FILES, max_file_bytes=_LIMITS.bytes, total_limit=_MAX_BYTES, diagnostic_prefix=_CODE)
    return {**manifest, "proof_request_sha256": proof_pin, "files": files}, retained


def publish(source, request, *, binding, attachments, output, dependencies=()):
    """Prepare new proof inputs from the same originals used by the source operator."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
    manifest, material = _prepare(source, request, binding=binding, attachments=attachments, dependencies=tuple(dependencies))
    write_publication(output, MANIFEST, canonical(manifest, _LIMITS), material, manifest["files"])
    return manifest


@contextmanager
def reopen(path, adopted_digest):
    """Independently reconstruct a formally unverified packet from selected original bytes."""
    with open_publication(path, MANIFEST, manifest_limit=_LIMITS.bytes, diagnostic_prefix=_CODE) as (raw, directory):
        require(_digest(adopted_digest) and raw_digest(raw) == adopted_digest, _CODE + "_MANIFEST_PIN")
        manifest = decode(raw, _LIMITS)
        require(type(manifest) is dict and manifest.get("format") == FORMAT, _CODE + "_MANIFEST")
        files = manifest["files"]
        validate_file_inventory(files, max_files=_MAX_FILES, max_file_bytes=_LIMITS.bytes, total_limit=_MAX_BYTES,
                                diagnostic_prefix=_CODE)
        inventory = PublishedOriginals(directory, files, max_file_bytes=_LIMITS.bytes, diagnostic_prefix=_CODE)
        roles = manifest["original_roles"]
        attachment_pins = {manifest["model_sha256"], *roles["measurements"].values(),
                           *roles["physical_worlds"].values(), *roles["planned_instruments"].values()}
        witness = decode(inventory.read(manifest["witnesses_sha256"]), _LIMITS)
        require(type(witness) is dict and witness.get("format") in (CELLS, FORECAST_CELLS), _CODE + "_WITNESS_FORMAT")
        regenerated, material = _prepare(
            inventory.read(manifest["source_sha256"]), inventory.read(manifest["request_sha256"]),
            binding=manifest["binding"], attachments={pin: inventory.read(pin) for pin in attachment_pins},
            dependencies=tuple(inventory.read(pin) for pin in manifest["dependencies"]),
            retain_forecasts=witness["format"] == FORECAST_CELLS,
        )
        require(raw == canonical(regenerated, _LIMITS), _CODE + "_MANIFEST_BINDING")
        for pin in ("finding_sha256", "witnesses_sha256", "proof_request_sha256"):
            digest = manifest[pin]
            require(inventory.read(digest) == material[digest], _CODE + "_DERIVED_WITNESS", path=pin)
        yield manifest, inventory
        inventory.verify_remaining()
