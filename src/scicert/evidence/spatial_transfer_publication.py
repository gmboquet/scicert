"""Publish or reopen exact selected W42 component exchange originals."""

import argparse
import os
from pathlib import Path
from tempfile import NamedTemporaryFile

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity
from ..core.multiscale_kernel import render_source_certificate
from ..language.v1.ast import LanguageError
from ..language.v1.cli import emit, read
from ..numerics.rational import rational
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES, fields, original_reader
from .host_originals import HostOriginals, SelectedHostOriginals
from .published_originals import PublishedOriginals, open_publication, validate_file_inventory, write_publication
from .spatial_transfer_intake import ORIGINAL_ROLES, prepare_spatial_exchange
from .workload_measurement import _digest


APPROVAL = "scicert-spatial-exchange-publication-selection/1"
FORMAT = "scicert-spatial-exchange-formal-inputs/1"
MANIFEST = "spatial-exchange-formal-inputs.json"
_CODE = "SPATIAL_EXCHANGE_PUBLICATION"
_FILE_ROLES = ("request_sha256", *ORIGINAL_ROLES)


def _selection(raw, pin):
    require(_digest(pin) and raw_digest(raw) == pin, _CODE + "_APPROVAL_PIN")
    selected = fields(decode(raw, LIMITS), ("format", "checker_sha256", "originals"), _CODE + "_APPROVAL")
    require(selected["format"] == APPROVAL and selected["checker_sha256"] == build_identity(),
            _CODE + "_CHECKER")
    originals = fields(selected["originals"], _FILE_ROLES, _CODE + "_ORIGINAL_ROLES")
    pins = {}
    for role, original in originals.items():
        ref = fields(original, ("path", "sha256"), _CODE + "_ORIGINAL_REFERENCE")
        require(_digest(ref["sha256"]), _CODE + "_ORIGINAL_REFERENCE")
        pins[role] = ref["sha256"]
    require(len({pin, *pins.values()}) == len(pins) + 1, _CODE + "_ALIAS")
    return selected, pins


def _checked_package(approval, checker, pins, originals):
    request = originals[pins["request_sha256"]]
    decoded = decode(request)
    require(type(decoded) is dict and all(decoded.get(role) == pins[role] for role in ORIGINAL_ROLES),
            _CODE + "_REQUEST_ROLES")
    checked = prepare_spatial_exchange(request, originals.__getitem__)
    proof_input = canonical(checked)
    roles = {"approval_sha256": raw_digest(approval), **pins, "proof_input_sha256": raw_digest(proof_input)}
    require(len(set(roles.values())) == len(roles), _CODE + "_ALIAS")
    contents = {roles["approval_sha256"]: approval, roles["proof_input_sha256"]: proof_input}
    contents.update({pin: originals[pin] for pin in pins.values()})
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "sha256": pin, "bytes": len(raw)}
             for pin, raw in contents.items()}
    _check_files(files)
    manifest = {
        "format": FORMAT, "status": "INPUTS_PREPARED", "formal_task": "GL-W42-SCI01-HANDOFF",
        "checker_sha256": checker, "roles": roles, "files": files,
        "formal_intake_complete": False, "physical_qualification_established": False,
    }
    return manifest, contents


def _check_files(files):
    validate_file_inventory(files, max_files=len(_FILE_ROLES) + 2, max_file_bytes=MAX_ORIGINAL_BYTES,
                            total_limit=MAX_TOTAL_BYTES, diagnostic_prefix=_CODE)


def publish(approval, approval_sha256, *, original_directory, output):
    """Verify independently pinned originals before writing the selected proof inputs."""
    selected, pins = _selection(approval, approval_sha256)
    reader = HostOriginals(Path(original_directory), diagnostic_prefix=_CODE, total_limit=MAX_TOTAL_BYTES)
    refs = {pins[role]: ref for role, ref in selected["originals"].items()}
    originals = SelectedHostOriginals(reader, refs)
    manifest, contents = _checked_package(approval, selected["checker_sha256"], pins, originals)
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), contents, manifest["files"])
    return manifest


def _selected_manifest(raw, manifest_sha256, approval_sha256, blocked):
    if blocked:
        require(all(map(_digest, (manifest_sha256, approval_sha256)))
                and {manifest_sha256, approval_sha256}.isdisjoint(blocked), _CODE + "_RESTRICTED")
    require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and _digest(manifest_sha256)
            and raw_digest(raw) == manifest_sha256, _CODE + "_MANIFEST_PIN")
    saved = fields(decode(raw, LIMITS), (
        "format", "status", "formal_task", "checker_sha256", "roles", "files",
        "formal_intake_complete", "physical_qualification_established",
    ), _CODE + "_MANIFEST")
    require(saved["format"] == FORMAT, _CODE + "_MANIFEST")
    _check_files(saved["files"])
    require(_digest(approval_sha256) and approval_sha256 in saved["files"], _CODE + "_ORIGINAL_SCOPE")
    require(saved["files"][approval_sha256]["bytes"] <= LIMITS.bytes, _CODE + "_FILE_SIZE")
    if blocked:
        require(_digest(saved["checker_sha256"]) and {saved["checker_sha256"], *saved["files"]}.isdisjoint(blocked),
                _CODE + "_RESTRICTED")
    return saved


def _recompute(raw, approval_sha256, originals):
    approval = originals[approval_sha256]
    selected, pins = _selection(approval, approval_sha256)
    expected, contents = _checked_package(approval, selected["checker_sha256"], pins, originals)
    require(raw == canonical(expected, LIMITS), _CODE + "_MANIFEST_BINDING")
    proof_pin = expected["roles"]["proof_input_sha256"]
    require(originals[proof_pin] == contents[proof_pin], _CODE + "_PROOF_INPUT")
    return expected, contents


def reopen_originals(raw, manifest_sha256, approval_sha256, *, original, blocked=frozenset()):
    """Rebuild a selected publication whose original bytes are provided by digest."""
    saved = _selected_manifest(raw, manifest_sha256, approval_sha256, blocked)
    read = original_reader(original, blocked, prefix=_CODE)
    originals = {}
    for pin, entry in saved["files"].items():
        original_raw = read(pin, entry["bytes"])
        require(len(original_raw) == entry["bytes"], _CODE + "_FILE_SIZE", pin)
        originals[pin] = original_raw
    return _recompute(raw, approval_sha256, originals)


def _reopen_checked(manifest_path, manifest_sha256, approval_sha256, *, blocked=frozenset()):
    with open_publication(manifest_path, MANIFEST, manifest_limit=LIMITS.bytes, diagnostic_prefix=_CODE) as (raw, files):
        saved = _selected_manifest(raw, manifest_sha256, approval_sha256, blocked)
        originals = PublishedOriginals(files, saved["files"], max_file_bytes=MAX_ORIGINAL_BYTES,
                                      diagnostic_prefix=_CODE)
        expected, contents = _recompute(raw, approval_sha256, originals)
        originals.verify_remaining()
    return expected, contents


def reopen(manifest_path, manifest_sha256, *, approval_sha256):
    """Recompute the same proof inputs from the pinned publication under the current checker."""
    manifest, _ = _reopen_checked(manifest_path, manifest_sha256, approval_sha256)
    return manifest


def _geolean_scalar_source(roles, contents):
    proof = decode(contents[roles["proof_input_sha256"]], LIMITS)
    exchange = contents[roles["exchange_sha256"]]
    return render_scalar_transfer_source(
        proof, context=contents[roles["request_sha256"]], donor_grid=exchange, receiver_grid=exchange,
        field=contents[roles["field_sha256"]],
        provenance=("The enclosing checked publication binds the two subgrids of the same\n"
                    "original exchange to their ordered intervals and original scalar field."),
    )


def render_scalar_transfer_source(proof, *, context, donor_grid, receiver_grid, field, provenance):
    """Render the exact scalar obligation with the identities of its checked inputs."""

    def source_index(raw):
        return f'⟨"{raw_digest(raw)}", {len(raw)}⟩'

    def number(text):
        exact = rational(text, LIMITS.input_integer_bits)
        return f"(({exact.numerator} : ℚ) / {exact.denominator})"

    def grid(rows, original):
        cells = ", ".join(f"⟨{number(lower)}, {number(upper)}⟩" for lower, upper in (row["interval"] for row in rows))
        return f'⟨{source_index(original)}, [{cells}]⟩'

    def means(rows):
        return "[" + ", ".join(number(row["mean"]) for row in rows) + "]"

    donor, receiver = proof["donors"], proof["receivers"]
    integral = number(proof["conserved_field_integral"])
    return f"""import GeoLean.FEM.ConservativeCellTransfer

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace GeoLean.SciCertSpatialExchangeInput

open GeoLean.FEM.ConservativeCellTransfer MeasureTheory
open scoped BigOperators

/-- {provenance} -/
def selected : Selection :=
  ⟨{source_index(context)}, {grid(donor, donor_grid)}, {grid(receiver, receiver_grid)}, {source_index(field)}, {means(donor)}⟩

def deliveredMeans : List ℚ := {means(receiver)}

theorem selection_admitted : (CheckedTransfer.check selected selected).isSome = true := by
  decide +kernel

def checked : CheckedTransfer selected selected :=
  (CheckedTransfer.check selected selected).get selection_admitted

theorem delivered_means_match : deliveredMeans = List.ofFn checked.remap :=
  (checked.matchesReceiver_exact deliveredMeans).mp (by decide +kernel)

theorem delivered_integral_matches :
    (∑ i : Fin selected.receiver.cells.length,
      selected.weights.destinationVolume i * checked.remap i) = {integral} := by
  decide +kernel

theorem original_integral_on_receiver (receiver : Fin selected.receiver.cells.length) :
    (∫ point in (selected.receiver.cell receiver).domain,
      selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) =
    volume.real (selected.receiver.cell receiver).domain * (checked.remap receiver : ℝ) :=
  checked.receiver_integrates_donor receiver

theorem real_integral_conserved :
    (∫ point, selected.receiver.piecewiseConstant (fun cell => (checked.remap cell : ℝ)) point) =
    (∫ point, selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) :=
  checked.conserves_real_integral

#print axioms selection_admitted
#print axioms delivered_means_match
#print axioms delivered_integral_matches
#print axioms original_integral_on_receiver
#print axioms real_integral_conserved

end GeoLean.SciCertSpatialExchangeInput
"""


def render_geolean_source(roles, contents, proof_scope):
    """Render source from an already reopened publication and its original contents."""
    require(proof_scope in ("scalar", "boundary"), _CODE + "_GEOLEAN_SCOPE")
    if proof_scope == "boundary":
        return render_source_certificate(contents[roles["exchange_sha256"]], LIMITS, geolean=True).encode("utf-8")
    return _geolean_scalar_source(roles, contents).encode("utf-8")


def prepare_geolean_source(manifest_path, manifest_sha256, *, approval_sha256, output, proof_scope="scalar"):
    """Render a selected GeoLean obligation from the exact reviewed publication."""
    manifest, contents = _reopen_checked(manifest_path, manifest_sha256, approval_sha256)
    roles = manifest["roles"]
    source = render_geolean_source(roles, contents, proof_scope)
    extra = {}
    if proof_scope == "boundary":
        scope = "original P1/RT0 interface geometry, derived local mass and energy flux, and component budgets"
        extra["exchange_sha256"] = roles["exchange_sha256"]
    else:
        scope = "selected static scalar receiver means and integral conservation"
    with NamedTemporaryFile(dir=output.parent) as staged:
        staged.write(source)
        staged.flush()
        os.link(staged.name, output)
    return {
        "format": "scicert-spatial-exchange-geolean-source/1",
        "formal_task": manifest["formal_task"],
        "publication_sha256": manifest_sha256,
        "approval_sha256": approval_sha256,
        "proof_input_sha256": roles["proof_input_sha256"],
        "source_sha256": raw_digest(source),
        "source_bytes": len(source),
        "scope": scope,
        "formal_intake_complete": False,
        **extra,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    publish_parser = commands.add_parser("publish")
    publish_parser.add_argument("--approval", type=Path, required=True)
    publish_parser.add_argument("--original-directory", type=Path, required=True)
    publish_parser.add_argument("--output-directory", type=Path, required=True)
    review_parser = commands.add_parser("reopen")
    review_parser.add_argument("--manifest", type=Path, required=True)
    review_parser.add_argument("--manifest-sha256", required=True)
    geolean_parser = commands.add_parser("geolean-source")
    geolean_parser.add_argument("--manifest", type=Path, required=True)
    geolean_parser.add_argument("--manifest-sha256", required=True)
    geolean_parser.add_argument("--output", type=Path, required=True)
    geolean_parser.add_argument("--scope", choices=("scalar", "boundary"), default="scalar")
    for command in (publish_parser, review_parser, geolean_parser):
        command.add_argument("--approval-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        if args.command == "publish":
            result = publish(read(args.approval, LIMITS.bytes), args.approval_sha256,
                             original_directory=args.original_directory, output=args.output_directory)
        elif args.command == "reopen":
            result = reopen(args.manifest, args.manifest_sha256, approval_sha256=args.approval_sha256)
        else:
            result = prepare_geolean_source(args.manifest, args.manifest_sha256, approval_sha256=args.approval_sha256,
                                            output=args.output, proof_scope=args.scope)
            emit(result)
            return 0
    except (OSError, ValueError, LanguageError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    emit({**result, "publication_sha256": raw_digest(canonical(result, LIMITS))})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
