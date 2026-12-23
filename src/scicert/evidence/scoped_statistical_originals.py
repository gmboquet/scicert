"""Reopen an independently selected statistical request and its original byte closure."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ._observed_attachments import ObservedAttachments
from .shared_identity import DIGEST
from .geolean_handoff_common import LIMITS, fields


def statistical_original_path(prefix, pin):
    return prefix + "originals/" + pin.removeprefix("sha256:") + ".bin"


def revalidate_statistical_originals(
    artifacts, *, prefix, selection_format, code, adopted_digest, candidate, restricted, prepare,
):
    """Match the host selection, rerun its scoped evaluator, and return all consumed roots."""
    remaining = LIMITS.bytes

    def material(path, role, expected=None):
        nonlocal remaining
        raw = artifacts.get(path)
        diagnostic = code + "_" + role
        require(type(raw) is bytes and raw, diagnostic)
        remaining -= len(raw)
        require(remaining >= 0, "BYTE_LIMIT")
        pin = raw_digest(raw)
        require(expected is None or pin == expected, diagnostic)
        require(pin not in restricted, "ACCEPTANCE_EVIDENCE_WITHDRAWN")
        return raw

    selection_path, request_path, report_path, result_path = (
        prefix + name for name in ("selection.json", "request.json", "report.json", "preparation.json")
    )
    adopted = material(selection_path, "SELECTION", adopted_digest)
    selection = fields(decode(adopted, LIMITS), (
        "format", "candidate", "request_sha256", "report_sha256", "originals",
    ), code + "_SELECTION")
    require(selection["format"] == selection_format, code + "_SELECTION")
    require(selection["candidate"] == candidate, code + "_CANDIDATE")
    request_pin, report_pin = (selection[key] for key in ("request_sha256", "report_sha256"))
    pins = selection["originals"]
    require(type(pins) is list and pins and all(type(pin) is str and DIGEST.fullmatch(pin)
            for pin in (request_pin, report_pin, *pins)), code + "_ORIGINALS")
    require(len({adopted_digest, request_pin, report_pin, *pins}) == len(pins) + 3, code + "_ORIGINALS")

    request = material(request_path, "REQUEST", request_pin)
    report = material(report_path, "REPORT", report_pin)
    retained = material(result_path, "RESULT")
    paths = {pin: statistical_original_path(prefix, pin) for pin in pins}
    originals = {pin: material(path, "ORIGINAL", pin) for pin, path in paths.items()}
    opened = set()
    result = prepare(
        request, report, adopted_request_sha256=request_pin, originals=ObservedAttachments(originals, opened),
    )
    require(opened == originals.keys(), code + "_ORIGINALS")
    require(retained == canonical(result, LIMITS), code + "_RESULT_MISMATCH")
    roots = (selection_path, request_path, report_path, result_path, *(paths[pin] for pin in sorted(opened)))
    return result, roots
