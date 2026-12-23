"""Prepare exact W49 charge-preservation proof inputs for GeoLean."""

from ..campaign.checkpoint_campaign import CHARGE_THEOREM, prepare_selected_checkpoint_charge_preservation
from ..core.budget import Budget
from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from .geolean_handoff_common import fields, original_reader
from .published_originals import write_publication
from .workload_measurement import _digest


FORMAT = "scicert-w49-checkpoint-charge-proof-inputs/1"
MANIFEST = "w49-checkpoint-charge-proof-inputs.json"
DECLARATION = "GeoLean.SciCertCheckpointCharge.original_replays_preserve_declared_charge"
_CODE = "W49_CHECKPOINT_CHARGE_PUBLICATION"
_WIRE_LIMIT_FIELDS = ("bytes", "depth", "nodes", "stringChars")


def _source_index(reference):
    return f'⟨"{reference["sha256"]}", {reference["bytes"]}⟩'


def _proof_source(files, wire_limits, prepared):
    limits = ", ".join(f"{key} := {wire_limits[key]}" for key in _WIRE_LIMIT_FIELDS)
    ordered = []
    for entry in prepared["ordered_reservations"]:
        disposition = entry["disposition"].replace("rolled_back", "rolledBack")
        ordered.append(f"  ({_source_index(entry['reservation'])}, .{disposition})")
    rows = ",\n".join(ordered)
    numerator, denominator = prepared["charged_risk"].split("/")
    issued = _source_index(prepared["reports"][0]["issued_reservation"])
    return f'''import GeoLean.RecordedRun

namespace GeoLean.SciCertCheckpointCharge

open GeoLean.Statistics.CheckpointCampaign GeoLean.Statistics.CheckpointCampaignSource

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def request := bytes (include_str "{files['request']}")
private def issuedReport := bytes (include_str "{files['issued_report']}")
private def declinedReport := bytes (include_str "{files['declined_report']}")
private def limits : Wire.Limits := {{ {limits} }}

private def ordered : List (General.SourceIndex × Disposition) := [
{rows}
]

private def summary (report : Report) :=
  (report.receipts.map (fun row => (row.reservation, row.disposition)), report.chargedRisk, report.issued)

private def checked (report : List UInt8) :=
  ((replay request report limits).toOption).map (fun result => summary result.report)

#guard checked issuedReport == some (ordered, ({numerator} / {denominator} : ℚ), some {issued})
#guard checked declinedReport == some (ordered, ({numerator} / {denominator} : ℚ), none)

theorem original_replays_preserve_declared_charge
    (issued : OriginalCertificate request issuedReport limits)
    (declined : OriginalCertificate request declinedReport limits) :
    issued.selected = declined.selected ∧
    issued.report.receipts.map (fun row => (row.reservation, row.disposition)) =
      declined.report.receipts.map (fun row => (row.reservation, row.disposition)) ∧
    issued.report.chargedRisk = declined.report.chargedRisk :=
  RecordedRun.checkpoint_replays_preserve_declared_charge issued declined

#print axioms original_replays_preserve_declared_charge

end GeoLean.SciCertCheckpointCharge
'''.encode("utf-8")


def assemble_checkpoint_charge_proof_inputs(
    selection_raw, *, adopted_selection_sha256, expected_candidate, originals,
    risk_registry, promotion_gates, trust, now, max_age, budget=None,
):
    """Reopen selected host originals and derive a publication before formal replay."""
    budget = budget or Budget()
    limits = budget.limits
    candidate = dict(fields(expected_candidate, ("source_digest", "build_digest", "registry_digest"),
                            _CODE + "_CANDIDATE"))
    require(all(map(_digest, candidate.values())) and candidate["build_digest"] == build_identity()
            and candidate["registry_digest"] == registry_identity(), _CODE + "_CANDIDATE")
    prepared = prepare_selected_checkpoint_charge_preservation(
        selection_raw, adopted_selection_sha256=adopted_selection_sha256, originals=originals,
        risk_registry=risk_registry, promotion_gates=promotion_gates, trust=trust,
        now=now, max_age=max_age, budget=budget,
    )
    issued, declined = prepared["reports"]
    pins = {
        "request": prepared["request_sha256"],
        "issued_report": issued["report_sha256"], "issued_capture": issued["capture_sha256"],
        "declined_report": declined["report_sha256"], "declined_capture": declined["capture_sha256"],
    }
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint(candidate.values()), _CODE + "_RESTRICTED")
    read = original_reader(originals.__getitem__, blocked, prefix=_CODE)
    documents = {role: read(pin, limits.bytes) for role, pin in pins.items()}
    documents["selection"] = selection_raw
    documents["host_preparation"] = canonical(prepared, limits)
    wire_limits = dict(zip(_WIRE_LIMIT_FIELDS, (limits.bytes, limits.depth, limits.nodes, limits.string_chars),
                           strict=True))
    paths = {role: "objects/" + pin.removeprefix("sha256:") for role, pin in pins.items()}
    documents["proof_source"] = _proof_source(paths, wire_limits, prepared)
    roles = {role: raw_digest(raw) for role, raw in documents.items()}
    require(len(set(roles.values())) == len(documents) and blocked.isdisjoint(roles.values()), _CODE + "_ROLES")
    require(sum(map(len, documents.values())) <= limits.bytes, "BYTE_LIMIT")
    contents = {roles[role]: raw for role, raw in documents.items()}
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "bytes": len(raw), "sha256": pin}
             for pin, raw in contents.items()}
    manifest = {
        "format": FORMAT, "status": "OPEN", "scope": "DECLARED_SCOPE_ONLY", "candidate": candidate,
        "producer": prepared["producer"], "formal_intake": prepared["formal_intake"],
        "required_theorem": CHARGE_THEOREM, "proof_declaration": DECLARATION, "wire_limits": wire_limits,
        "roles": roles, "files": files, "kernel_checked": False,
    }
    return manifest, contents


def publish_checkpoint_charge_proof_inputs(selection_raw, *, output, **options):
    """Write the immutable originals and derived proof source to a new directory."""
    manifest, contents = assemble_checkpoint_charge_proof_inputs(selection_raw, **options)
    write_publication(output, MANIFEST, canonical(manifest), contents, manifest["files"])
    return manifest
