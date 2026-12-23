"""Replay deterministic adopted validation from original request and observation bytes."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from ..numerics.rational import format_q, rational
from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .lean_source import SourceLines, byte_source, kernel_decision
from .owned_kernel import check_owned_source
from .owned_library import ordered_imports
from .wire_document_native import METHOD as DOCUMENT_METHOD, MODULE as DOCUMENT_MODULE, render_document


MODULE = "SciCert.Validation.AdoptedValidationSource"
NAMESPACE = "SciCert.AdoptedValidationInput"
THEOREM = NAMESPACE + ".originalAdoptedValidation"
PROFILE = "adopted-scalar-validation-deterministic-allowances/v1"
_CODE = "NATIVE_ADOPTED_VALIDATION"
_CHANNELS = ("measurement_uncertainty", "structural_discrepancy", "tolerance")
_CONTROL_NAMES = {
    "structural_discrepancy": "changedStructuralAllowanceRejected",
    "threshold": "changedAdoptedThresholdRejected",
}


def _attachment(store, digest):
    raw = store.get(digest)
    require(type(raw) is bytes and raw_digest(raw) == digest, _CODE)
    return raw


def _q(value, bits):
    q = rational(value, bits)
    return f"(({q.numerator} : ℚ) / {q.denominator})"


def _band(value, bits):
    if value is None:
        return "none"
    lo, hi = (_q(edge, bits) for edge in value)
    return f"some ({lo}, {hi})"


def _expected(checked, target, bits):
    status = {
        "LOCAL_DECISION_VERIFIED": ".localDecisionVerified",
        "OPEN": ".openOutcome",
        "REJECTED": ".rejected",
    }[checked["status"]]
    rows = []
    partitions = {"calibration": ".calibration", "validation": ".validation", "replication": ".replication"}
    interval = "held_out_excess_interval" in checked
    for witness in checked["observation_records"]:
        observed = witness["observed_interval"] if interval else [witness["observed_value"]] * 2
        allowances = ", ".join(_q(witness[key], bits) for key in _CHANNELS)
        role = partitions[witness["partition"]]
        rows.append(f"    ⟨{json.dumps(witness['id'])}, {role}, {_band(observed, bits)}, "
                    f"{_q(witness['predicted_value'], bits)}, ⟨{allowances}⟩⟩")
    excess = checked["held_out_excess_interval"] if interval else [checked["held_out_excess_bound"]] * 2
    missing = checked["missing_held_out_count"] if interval else 0
    return (
        "⟨[\n" + ",\n".join(rows) + f"\n  ], {_q(target['threshold'], bits)}, {_band(excess, bits)}, "
        f"{missing}, {status}⟩"
    )


def render_source(packet, request, attachments, checked, budget):
    """Generate the exact replay and native mutations without trusting a host verdict."""
    limits = budget.limits
    published, target = decode(packet, limits), decode(request, limits)
    request_pin = raw_digest(request)
    require(checked.get("adopted_request_sha256") == request_pin, _CODE)
    observations = published["observations"]
    require(observations and len(observations) <= 512, _CODE)
    documents = {target["threshold_basis"]}
    source_files = set()
    for row in observations:
        budget.tick()
        cal = row["calibration_digest"]
        documents.update((cal, row["operator_digest"], target["observations"][row["id"]]["basis"]))
        source_files.add(row["source_digest"])
        calibration = decode(_attachment(attachments, cal), limits)
        if "source_digest" in calibration:
            source_files.add(calibration["source_digest"])
    inputs = {digest: _attachment(attachments, digest) for digest in documents | source_files}
    require(sum(map(len, inputs.values())) + len(packet) + len(request) <= limits.bytes, "BYTE_LIMIT")
    lines = SourceLines(limits.bytes)
    lines.extend([
        f"import {MODULE}", f"import {DOCUMENT_MODULE}", f"namespace {NAMESPACE}",
        f"open {MODULE} Set", "set_option maxRecDepth 100000", "set_option maxHeartbeats 64000000",
    ])
    audits = []
    json_bindings = [("packet", packet), ("adoption", request)]
    json_bindings.extend((f"attachment{i}", inputs[pin]) for i, pin in enumerate(sorted(documents)))
    for name, raw in json_bindings:
        document, roots = render_document(name, raw, source_limit=lines.remaining, character_capture=True)
        lines.extend(document)
        audits.extend(roots)
    csv_terms = []
    for i, pin in enumerate(sorted(source_files)):
        raw = inputs[pin]
        require(0 < len(raw) <= 65536 and all(
            byte in (10, 13) or 32 <= byte <= 126 and byte != 34 for byte in raw
        ), "NATIVE_VALIDATION_CSV_PROFILE")
        name = f"originalTable{i}"
        lines.append(f"def {name} : List UInt8 := {byte_source(raw)}")
        csv_terms.append(f"({json.dumps(pin)}, {name})")
    doc_terms = [f"({json.dumps(pin)}, attachment{i}Value)" for i, pin in enumerate(sorted(documents))]
    row_terms = [f"({json.dumps(row['id'])}, {json.dumps(raw_digest(canonical(row)))})" for row in observations]
    bits = min(limits.arithmetic_bits, 4096)
    args = f"adoptionValue {json.dumps(request_pin)} originalSources measurementPins"
    claim = f"replay packetValue {args} = some expected"
    lines.extend([
        f"def originalSources : Sources := ⟨[{', '.join(doc_terms)}], [{', '.join(csv_terms)}]⟩",
        f"def measurementPins : List (String × String) := [{', '.join(row_terms)}]",
        "def expected : Result := " + _expected(checked, target, bits),
        f"theorem sourceReplayed : {claim} := " + kernel_decision(claim, _CODE),
        "theorem originalAdoptedValidation :",
        "    SciCert.Wire.Grammar.Document packetChars packetValue ∧",
        "    SciCert.Wire.Grammar.Document adoptionChars adoptionValue ∧",
        f"    {claim} ∧",
        "    (∀ row ∈ expected.rows, ∀ lo hi : ℚ, ∀ x : ℝ,",
        "      row.observed = some (lo,hi) → x ∈ Icc (lo : ℝ) (hi : ℝ) →",
        "      ∃ band, row.excess = some band ∧",
        "        max (|x - (row.prediction : ℝ)| - (row.allowances.total : ℝ)) 0 ∈ Icc (band.1 : ℝ) (band.2 : ℝ)) := by",
        "  refine ⟨packetValid, adoptionValid, sourceReplayed, ?_⟩",
        "  intro row _ lower upper x observed member",
        "  exact rowExcess_sound row observed member",
        "#print axioms originalAdoptedValidation",
    ])
    audits.append("originalAdoptedValidation")

    first = next(row for row in checked["observation_records"] if row["partition"] == "validation")
    chosen = next(row for row in observations if row["id"] == first["id"])
    increased = format_q(rational(chosen["structural_discrepancy"]) + 1)
    replacement = format_q(rational(target["threshold"]) + 1)
    altered_rows = [{**row, "structural_discrepancy": increased} if row["id"] == chosen["id"] else row
                    for row in observations]
    controls = {
        "structural_discrepancy": (
            f"changeStructural packetValue {json.dumps(chosen['id'])} (.string {json.dumps(increased)})",
            {**published, "observations": altered_rows},
        ),
        "threshold": (
            f"changeThreshold packetValue (.string {json.dumps(replacement)})",
            {**published, "discrepancy": {**published["discrepancy"], "threshold": replacement}},
        ),
    }
    control_receipts = {}
    for kind, (mutation, altered) in controls.items():
        theorem = _CONTROL_NAMES[kind]
        lines.extend([
            f"theorem {theorem} : ({mutation}).map (fun changed => replay changed {args}) = some none := by",
            "  decide +kernel",
            f"#print axioms {theorem}",
        ])
        audits.append(theorem)
        control_receipts[kind] = {"theorem": NAMESPACE + "." + theorem,
                                  "changed_packet_canonical_sha256": raw_digest(canonical(altered))}
    lines.append(f"end {NAMESPACE}")
    identity = {
        "profile": PROFILE, "theorem": THEOREM, "packet_sha256": raw_digest(packet),
        "request_sha256": request_pin, "json_artifact_sha256": sorted(documents), "csv_artifact_sha256": sorted(source_files),
        "host_digest_custody": True, "controls": control_receipts,
        "threshold": target["threshold"],
    }
    return lines.source(), [f"{NAMESPACE}.{name}" for name in audits], identity


def replay(packet, request, attachments, checked, installation, *, budget=None):
    """Check the original adopted validation and quantitative conclusion in GeoLean."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    source, roots, identity = render_source(packet, request, attachments, checked, budget)
    with TemporaryDirectory(prefix="scicert-adopted-validation-") as directory:
        proof = check_owned_source(
            installation, ordered_imports(installation, [MODULE, DOCUMENT_MODULE], budget),
            (DOCUMENT_METHOD, MODULE + ".excessBand_sound", MODULE + ".rowExcess_sound"),
            roots, source, Path(directory) / "AdoptedValidation.lean", budget,
            helpers=(Path(__file__), Path(__file__).with_name("wire_document_native.py")),
            source_limit=budget.limits.bytes,
        )
    return {**identity, "kernel_evidence": proof}
