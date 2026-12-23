"""Prepare a portable inspection and replay request from a selected saved preview."""

from html import escape

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.store import ContentStore
from .host_originals import HostOriginals
from .scientific_chain_replay import (
    DISCOVERY_LIMITS, HOST_SCOPE, PROFILE, REQUEST_FORMAT, _inventory, replay_selection,
)


FORMAT = "scicert-scientific-preview-inspection/1"
CODE = "SCIENTIFIC_PREVIEW_INSPECTION"


def _document(path):
    with path.open("rb") as stream:
        raw = stream.read(DISCOVERY_LIMITS.bytes + 1)
    return raw, decode(raw, DISCOVERY_LIMITS)


def _valid_report_details(outcome, scientific):
    target = scientific.get("target")
    terms = scientific.get("uncertainties")
    proof = outcome.get("proof_coverage")
    require(type(target) is dict and all(type(target.get(key)) is str for key in ("target_id", "horizon_id", "start", "end"))
            and "identified_target_enclosure" in scientific and type(scientific.get("retained_worlds")) is list
            and scientific.get("kernel_scope") == "HOST_COMPOSITION_ONLY"
            and type(terms) is dict and terms
            and all(type(row) is dict and type(row.get("uncertainty_id")) is str
                    and type(row.get("shared_error_group")) is str for row in terms.values())
            and type(proof) is dict and type(proof.get("original_byte_native_obligations")) is list
            and type(outcome.get("observed_host_wall_ns")) is int and outcome["observed_host_wall_ns"] >= 0,
            CODE + "_REPORT_DETAILS")
    require(all(type(gaps) is list and all(type(item) is str for item in gaps) for gaps in (
        scientific.get("unmet_obligations"), outcome.get("unmet_obligations"),
    )), CODE + "_REPORT_DETAILS")


def _html(outcome, scientific, links):
    def text(value):
        return escape(str(value))

    def rendered(data):
        return text(canonical(data, DISCOVERY_LIMITS).decode("ascii"))

    target = scientific["target"]
    uncertain = "".join(
        f"<tr><td>{text(channel)}</td><td>{text(row['uncertainty_id'])}</td>"
        f"<td>{text(row['shared_error_group'])}</td></tr>"
        for channel, row in sorted(scientific["uncertainties"].items())
    )
    obligations = [*outcome["unmet_obligations"], *scientific["unmet_obligations"]]
    sources = "".join(
        f'<li><a href="{escape(ref["path"], quote=True)}">{text(ref["role"])}</a> '
        f'<code>{text(ref["sha256"])}</code></li>' for ref in links
    )
    pending = "".join(f"<li><code>{text(name)}</code></li>" for name in obligations)
    return (
        '<!doctype html><html lang="en"><meta charset="utf-8"><title>Calibrated history preview</title>'
        '<main><h1>Calibrated history preview</h1>'
        '<p>Saved host result. Scientific and training qualification remain open.</p>'
        f'<h2>{text(target["target_id"])}</h2>'
        f'<p>Target enclosure on the recorded model scale '
        f'<code>{rendered(scientific["identified_target_enclosure"])}</code>.</p>'
        f'<p>Target width <code>{rendered(scientific.get("identified_target_width"))}</code>. '
        f'Numerical error upper bound <code>{rendered(scientific.get("numerical_error_upper"))}</code>.</p>'
        f'<p>Retained worlds <code>{rendered(scientific["retained_worlds"])}</code>.</p>'
        f'<p>Horizon <code>{text(target["horizon_id"])}</code>, '
        f'<code>{text(target["start"])}</code> to <code>{text(target["end"])}</code> '
        'on the original model time scale.</p>'
        f'<p>Scientific result <code>{text(outcome["scientific_sha256"])}</code>. '
        f'Saved wall time {text(outcome["observed_host_wall_ns"])} ns.</p>'
        '<h2>Uncertainty</h2><table><thead><tr><th>Channel</th><th>Original term</th>'
        '<th>Shared error group</th></tr></thead><tbody>' + uncertain + '</tbody></table>'
        '<h2>Proof coverage</h2>'
        f'<p><code>{text(scientific["kernel_scope"])}</code></p>'
        f'<p>Pending native branches <code>{rendered(outcome["proof_coverage"]["original_byte_native_obligations"])}</code>.</p>'
        f'<h2>Open obligations</h2><ul>{pending}</ul><h2>Original files</h2><ul>{sources}</ul>'
        '</main></html>\n'
    ).encode("utf-8")


def prepare_inspection(args):
    """Bind the saved receipt to the original case and write a new portable directory."""
    report_raw, receipt = _document(args.report)
    require(raw_digest(report_raw) == args.report_sha256, CODE + "_REPORT_PIN")
    packet_raw, packet = _document(args.packet)
    selection_raw, selection = _document(args.selection)
    budget = Budget(DISCOVERY_LIMITS)
    source, claim, observed = _inventory(packet, budget)
    packet_pin = raw_digest(packet_raw)
    require(type(selection) is dict and selection.keys() == {
        "format", "packet_sha256", "scope", "expected_scientific_sha256",
    } and selection["format"] == REQUEST_FORMAT and selection["scope"] == HOST_SCOPE
            and selection["packet_sha256"] == packet_pin, CODE + "_SELECTION")
    require(type(receipt) is dict and receipt.get("format") == "scicert-general-receipt/0.1"
            and receipt.get("profile") == PROFILE and receipt.get("status") == "OPEN"
            and receipt.get("source_digest") == packet_pin and receipt.get("kernel_checked") is False
            and receipt.get("diagnostics") == [], CODE + "_REPORT_SCOPE")
    outcome = receipt.get("outcome")
    expected = {
        "status": "OPEN", "scope": HOST_SCOPE, "packet_sha256": packet_pin,
        "request_digest": raw_digest(selection_raw), "original_source_sha256": source["sha256"],
        "original_claim_sha256": claim["sha256"], "observations": observed,
        "native_profile_replay_established": False, "training_credit_authorized": False,
        "empirical_validation_established": False, "qualification_status": "NOT_QUALIFIED",
    }
    require(type(outcome) is dict and all(outcome.get(key) == value for key, value in expected.items()),
            CODE + "_REPORT_BINDING")
    scientific = outcome.get("scientific_result")
    require(type(scientific) is dict, CODE + "_RESULT")
    stable = {key: value for key, value in scientific.items() if key != "resource_use"}
    science_pin = raw_digest(canonical(stable, DISCOVERY_LIMITS))
    require(science_pin == outcome.get("scientific_sha256")
            and selection["expected_scientific_sha256"] in (None, science_pin), CODE + "_RESULT_PIN")

    _valid_report_details(outcome, scientific)
    input_store = HostOriginals(args.attachment_store, diagnostic_prefix=CODE)
    originals = {}
    links = []
    for role, ref in [("source", source), ("claim", claim), *(("observation", row) for row in observed)]:
        pin = ref["sha256"]
        relative = f"attachment/{pin[7:9]}/{pin[9:]}"
        raw = input_store.read({"path": relative, "sha256": pin}, limit=ref["bytes"])
        require(len(raw) == ref["bytes"], CODE + "_ORIGINAL_LENGTH")
        originals[pin] = raw
        links.append({**ref, "role": role, "path": f"store/{relative}"})
    html = _html(outcome, scientific, links)
    replay = replay_selection(packet_raw, scope=HOST_SCOPE, expected_scientific_sha256=science_pin)

    output = args.output_dir
    output.mkdir(parents=True, exist_ok=False)
    store = ContentStore(output / "store")
    for raw in originals.values():
        store.put_attachment(raw)
    for name, raw in {
        "packet.json": packet_raw, "selection.json": selection_raw, "report.json": report_raw,
        "report.html": html, "replay-selection.json": replay,
    }.items():
        (output / name).write_bytes(raw)
    return {
        "format": FORMAT, "status": "SAVED_PREVIEW_INSPECTED", "report_sha256": args.report_sha256,
        "packet_sha256": packet_pin, "scientific_sha256": science_pin, "replay_selection_sha256": raw_digest(replay),
        "originals": links, "qualification_status": "NOT_QUALIFIED",
    }
