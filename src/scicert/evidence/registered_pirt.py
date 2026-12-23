"""Reopen measurement evidence for each adopted phenomenon and hierarchy level."""
from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .observations import verify_real_observation
from .quantitative_validation import evaluate_pirt_coverage


REQUEST_FORMAT = "scicert-registered-pirt-request/1"
_PREFIX = "REGISTERED_PIRT"


def _same(left, right):
    return canonical(left, LIMITS) == canonical(right, LIMITS)


def _released_measurement(item, reference, *, phenomenon, selection, intended, document, assets):
    code = _PREFIX + "_EVIDENCE"
    record = fields(document(reference), (
        "format", "use", "phenomenon", "level", "origin", "support", "measurement",
    ), code)
    require(reference["sha256"] == item["digest"]
            and record["format"] == "scicert-pirt-method-evidence/1"
            and _same(record["use"], selection)
            and (record["phenomenon"], record["level"], record["origin"]) ==
            (phenomenon, item["level"], item["origin"]), code)
    support = fields(document(record["support"]), ("format", "domain", "level", "population", "study"), code)
    require(support["format"] == "scicert-pirt-measurement-support/1"
            and _same(support["domain"], intended["domain"])
            and support["level"] == item["level"]
            and all(type(support[key]) is str and support[key] for key in ("population", "study")), code)
    if item["origin"] == "synthetic":
        require(record["measurement"] is None, code)
        return None, record["support"]["sha256"]

    observation = document(record["measurement"])
    require(type(observation) is dict and observation.get("format") in
            ("scicert-public-observation/0.1", "scicert-public-observation/0.2"), code)
    reading = verify_real_observation(observation, attachments=assets)
    require(_same(reading["unit"], intended["unit"]) and reading["regime"] == intended["regime"]
            and reading["study"] == support["study"]
            and reading["partition"] in ("validation", "replication"), _PREFIX + "_MEASUREMENT_SCOPE")
    return reading, record["support"]["sha256"]


def verify_registered_pirt(request, *, attachments):
    """Bind exact intended-use, support and original measurements for bounded PIRT coverage."""
    code = _PREFIX + "_REQUEST"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    selected = fields(decode(request, LIMITS), ("format", "coverage", "intended_use", "phenomena", "assets"), code)
    require(selected["format"] == REQUEST_FORMAT and type(selected["assets"]) is list, code)
    request_pin = raw_digest(request)
    read = original_reader(attachments.__getitem__, {request_pin}, prefix=_PREFIX)
    budget = Budget(LIMITS)

    def original(reference):
        return read(verify_source_index(reference, read, budget, prefix=_PREFIX), LIMITS.bytes)

    def document(reference):
        return decode(original(reference), LIMITS)

    coverage = document(selected["coverage"])
    result = evaluate_pirt_coverage(coverage)
    intended = fields(document(selected["intended_use"]), (
        "format", "id", "regime", "domain", "unit", "phenomena",
    ), code)
    require(intended["format"] == "scicert-pirt-intended-use/1"
            and (intended["id"], intended["regime"]) == (result["intended_use"], result["regime"])
            and intended["phenomena"] == result["pirt_phenomena"], code)
    require(type(intended["unit"]) is list and len(intended["unit"]) == 7
            and all(type(axis) is int for axis in intended["unit"]), code)
    domain = fields(document(intended["domain"]), ("format", "id", "regime", "unit"), code)
    require(domain["format"] == "scicert-pirt-domain/1" and type(domain["id"]) is str and domain["id"]
            and _same(domain["unit"], intended["unit"]) and domain["regime"] == intended["regime"], code)
    roster = fields(selected["phenomena"], result["pirt_phenomena"], code)
    assets = {}
    for reference in selected["assets"]:
        raw = original(reference)
        require(reference["sha256"] not in assets, code)
        assets[reference["sha256"]] = raw

    seen_cells, matched = set(), []
    gaps = result["missing_evidence"]
    for entry in coverage["entries"]:
        name = entry["phenomenon"]
        chosen = fields(roster[name], ("rationale", "levels"), code)
        original(chosen["rationale"])
        require(chosen["rationale"]["sha256"] == entry["rationale_digest"], _PREFIX + "_RATIONALE")
        levels = fields(chosen["levels"], (item["level"] for item in entry["evidence"]), code)
        for item in entry["evidence"]:
            level = item["level"]
            reading, support = _released_measurement(
                item, levels[level], phenomenon=name, selection=selected["intended_use"],
                intended=intended, document=document, assets=assets,
            )
            if reading is None:
                continue
            locator = reading["source_locator"]
            cell = (name, reading["source_digest"], locator["row_key_column"], locator["row_key"])
            require(cell not in seen_cells, _PREFIX + "_HIERARCHY_REUSE")
            seen_cells.add(cell)
            matched.append({"phenomenon": name, "level": level, "support_sha256": support, "reading": reading})
            if reading.get("missing_data") == "unassessed" and entry["importance"] == "HIGH":
                gaps.append({"phenomenon": name, "level": level, "reason": "ORIGINAL_MEASUREMENT_UNASSESSED"})
    return {**result, "status": "OPEN" if gaps else result["status"],
            "registered_request_sha256": request_pin, "intended_use_sha256": selected["intended_use"]["sha256"],
            "original_measurements": matched, "independent_acquisition_established": False}
