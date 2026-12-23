"""Supervise the value actually recorded in a signed, fit-only scientific acquisition."""
import csv
from fractions import Fraction
from io import StringIO
import re

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.measures import unit as measure_unit
from scicert.evidence.attestations import verify_attestation
from scicert.numerics.rational import format_q, rational
from .trust_snapshot import TrustSnapshot

PROFILE = "observed-scalar-fit/v1"
REQUEST = "scicert-observed-training-task/1"
CHART_REQUEST = "scicert-observed-training-task/2"
BACKEND = "host-python/exact-rational"
KERNEL_SCOPE = "ORIGINAL_SIGNED_SOURCE_CELL"
CREDIT_SCOPE = "source-observation/v1"
CLAIM_SCOPE = "publisher-reported-measurement-in-the-declared-unit"
CHART_CLAIM_SCOPE = "publisher-reported-measurement-in-the-signed-coordinate-chart"
ORIGIN_SCOPE = "publisher-attested-acquisition"
VALUE_STATUS = "RECORDED_OBSERVATION"
ASSUMPTIONS = ["publisher-authorizes-declared-acquisition-and-partition"]
LIMITATIONS = ["PHYSICAL_MEASUREMENT_ERROR_UNQUANTIFIED", "EMPIRICAL_VALIDATION_NOT_ESTABLISHED"]
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_COLUMN = re.compile(r"[a-zA-Z][a-zA-Z0-9_.-]{0,95}\Z")
_DECIMAL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?\Z")


def _label(value):
    return type(value) is str and value and value.strip() == value


def symbol_scale(symbol, *, difference=False):
    """Dimensions and difference scale of a unit symbol in the language registry."""
    from scicert.language.v1.ast import LanguageError
    from scicert.language.v1.types import unit_info

    require(_label(symbol), "OBSERVED_UNIT_SYMBOL")
    if symbol in ("degC", "degF"):
        require(not difference, "OBSERVED_UNIT_SYMBOL")
        from scicert.language.v1.affine import point_chart
        return point_chart(symbol)[:2]
    if symbol in ("d", "percent"):
        return (unit_info("s")[0], Fraction(86400)) if symbol == "d" else (unit_info("1")[0], Fraction(1, 100))
    try:
        return unit_info(symbol)
    except LanguageError as error:
        raise VerificationError("OBSERVED_UNIT_SYMBOL") from error


def validate_target_chart(target):
    (kind, axes, _), scale, offset = measure_unit(target["chart"])
    dimension, expected_scale = symbol_scale(target["unit"], difference=kind == "difference")
    from scicert.language.v1.affine import point_chart
    expected_offset = point_chart(target["unit"])[2] if target["unit"] in ("degC", "degF") else 0
    require(tuple(axes) == dimension and scale == expected_scale and
            offset == expected_offset, "OBSERVED_TARGET_CHART")


def target_for_request(q):
    return {"target_id": q["target_id"], "unit": q["target"]["unit"],
            **({"chart": q["target"]["chart"]} if q["format"] == CHART_REQUEST else {})}


def validate_request(q):
    require(type(q) is dict and set(q) == {"format", "request_id", "source_digest", "publisher", "acquisition",
            "family", "upstream", "target_id", "locator", "features", "target", "partition_column"}
            and q["format"] in (REQUEST, CHART_REQUEST), "OBSERVED_TASK")
    for key in ("request_id", "publisher", "acquisition", "target_id"):
        require(_label(q[key]), "OBSERVED_TASK")
    require(type(q["upstream"]) is list and all(type(v) is str and _DIGEST.fullmatch(v) for v in q["upstream"])
            and q["upstream"] == sorted(set(q["upstream"])), "OBSERVED_UPSTREAM")
    for key in ("source_digest", "family"):
        require(type(q[key]) is str and _DIGEST.fullmatch(q[key]), "OBSERVED_SOURCE_IDENTITY")
    require(type(q["locator"]) is dict and set(q["locator"]) == {"column", "value"} and _label(q["locator"]["value"]),
            "OBSERVED_LOCATOR")
    require(type(q["features"]) is list and 1 <= len(q["features"]) <= 128, "OBSERVED_FEATURES")
    columns = [q["locator"]["column"], q["partition_column"]]
    for field in q["features"]:
        require(type(field) is dict and set(field) == {"column", "unit"} and _label(field["unit"]), "OBSERVED_COLUMN")
        columns.append(field["column"])
    target = q["target"]
    charted = q["format"] == CHART_REQUEST
    require(type(target) is dict and set(target) == ({"column", "unit", "chart"} if charted else {"column", "unit"})
            and _label(target["unit"]), "OBSERVED_COLUMN")
    if charted:
        validate_target_chart(target)
    columns.append(target["column"])
    require(all(type(c) is str and _COLUMN.fullmatch(c) for c in columns) and len(set(columns)) == len(columns),
            "OBSERVED_COLUMN")
    return columns


def origin_statement(q):
    """The publisher fixes the measured source, coordinate labels, partition and source family."""
    validate_request(q)
    return {"format": "scicert-observed-fit-origin/2" if q["format"] == CHART_REQUEST else "scicert-observed-fit-origin/1",
            "acquisition": q["acquisition"], "source": q["source_digest"],
            "family": q["family"], "upstream": q["upstream"], "locator_column": q["locator"]["column"],
            "features": q["features"], "target": q["target"], "target_id": q["target_id"],
            "partition_column": q["partition_column"], "partition": "fit", "origin": "reported-measurement"}


def _number(s):
    require(len(s) <= 128, "OBSERVED_CELL_PRECISION")
    if "/" in s:
        return format_q(rational(s, 384))
    match = _DECIMAL.fullmatch(s)
    require(match is not None, "OBSERVED_NUMERIC_CELL")
    # Bound the power of ten before constructing its exact integer.
    require(abs(int(match[1] or "0")) <= 1200, "OBSERVED_CELL_PRECISION")
    value = Fraction(s)
    require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <= 4096,
            "OBSERVED_CELL_PRECISION")
    return format_q(value)


def _rows(raw, q, columns, wanted):
    require(type(raw) is bytes and 0 < len(raw) <= 16_000_000 and raw_digest(raw) == q["source_digest"],
            "OBSERVED_SOURCE_BINDING")
    try:
        table = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        header = next(table, [])
        require(len(header) == len(columns) and set(header) == set(columns), "OBSERVED_HEADER")
        seen, selected = set(), {}
        for cells in table:
            require(len(cells) == len(header), "OBSERVED_ROW_SHAPE")
            row = dict(zip(header, cells))
            identifier = row[q["locator"]["column"]]
            require(_label(identifier) and identifier not in seen, "OBSERVED_ROW_ID")
            seen.add(identifier)
            # The trainer can see the original file. Every row must belong to the fit split.
            require(row[q["partition_column"]] == "fit", "OBSERVED_MIXED_PARTITION")
            if identifier in wanted:
                selected[identifier] = ([_number(row[f["column"]]) for f in q["features"]],
                                        _number(row[q["target"]["column"]]))
    except (csv.Error, UnicodeError) as error:
        raise VerificationError("OBSERVED_CSV") from error
    require(set(selected) == wanted, "OBSERVED_ROW_MISSING")
    return selected


def _verify_origin(q, statement, origin, trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "OBSERVED_CURRENT_TRUST_REQUIRED")
    require(type(origin) is bytes, "OBSERVED_ORIGIN_REQUIRED")
    packet = decode(origin)
    require(type(packet) is dict and set(packet) == {"attestation", "attachments"} and
            type(packet["attachments"]) is dict, "OBSERVED_ORIGIN_REQUIRED")
    envelope = packet["attestation"]
    require(type(envelope) is dict and envelope.get("signer_id") == q["publisher"] and
            all(type(envelope.get(k)) is dict and type(envelope[k].get("sha256")) is str
                for k in ("payload", "signature")), "OBSERVED_ORIGIN_SIGNER")
    files = {}
    require(set(packet["attachments"]) == {envelope[k]["sha256"] for k in ("payload", "signature")},
            "OBSERVED_ORIGIN_ATTACHMENTS")
    for key, value in packet["attachments"].items():
        require(type(value) is str and len(value) % 2 == 0 and re.fullmatch(r"[0-9a-f]+", value),
                "OBSERVED_ORIGIN_ATTACHMENTS")
        files[key] = bytes.fromhex(value)
    subject = raw_digest(canonical(statement))
    issuers = trust.issuers
    body = verify_attestation(envelope, files, issuers, subject=subject, purpose="origin",
                              evaluation_time=now, withdrawn=trust.withdrawn)
    require(body == statement, "OBSERVED_ORIGIN_STATEMENT")
    issuer = issuers[q["publisher"]]
    require(now <= issuer["valid_until"], "OBSERVED_PUBLISHER_EXPIRED")
    roots = {"source": q["source_digest"], "family": q["family"], "publisher": q["publisher"],
             "publisher_key": raw_digest(bytes.fromhex(issuer["public_key"])),
             "origin_subject": subject, "origin": raw_digest(origin), "envelope": raw_digest(canonical(envelope)),
             "payload": envelope["payload"]["sha256"], "signature": envelope["signature"]["sha256"],
             **{f"upstream_{i}": k for i, k in enumerate(q["upstream"])}}
    require(not trust.withdrawn.intersection(roots.values()), "OBSERVED_INPUT_WITHDRAWN")
    chart = q["target"].get("chart", {})
    if chart.get("type", {}).get("kind") == "point":
        roots["coordinate_origin"] = chart["type"]["origin"]
        require(roots["coordinate_origin"] not in trust.withdrawn, "OBSERVED_INPUT_WITHDRAWN")
    return roots


def _receipt(q, features, value, roots):
    return {"profile": PROFILE, "status": "CONDITIONAL", "kernel_checked": False, "source_digest": q["source_digest"],
            "root_digest": q["source_digest"], "outcome": {"status": "CONDITIONAL", "request_id": q["request_id"],
            "request_digest": raw_digest(canonical(q)), "target": target_for_request(q),
            "recorded_features": list(features), "signed_original_measurement_replayed": True, "kernel_scope": KERNEL_SCOPE,
            "assumptions": list(ASSUMPTIONS), "identified_target_values": [value],
            "identified_target_enclosure": {"lower": value, "upper": value}, "identified_target_width": "0/1",
            "maximum_useful_width": "0/1", "numerical_error_upper": "0/1", "risk_upper": None,
            "task_useful_accuracy_met": True, "supporting_document_digests": dict(roots),
            "empirical_validation_established": False, "actual_study_sampling_established": False,
            "not_established": list(LIMITATIONS)}}


def verify_observed_scalars(source, requests, *, origin, trust, now, max_age):
    """Read one signed acquisition once for all selected cells, preserving request order."""
    require(type(requests) in (list, tuple) and 0 < len(requests) <= 1024, "OBSERVED_BATCH")
    tasks = [decode(raw) for raw in requests]
    first = tasks[0]
    columns = validate_request(first)
    statement = origin_statement(first)
    for q in tasks[1:]:
        require(origin_statement(q) == statement and q["publisher"] == first["publisher"],
                "OBSERVED_SHARED_ACQUISITION")
    roots = _verify_origin(first, statement, origin, trust, now, max_age)
    selected = _rows(source, first, columns, {q["locator"]["value"] for q in tasks})
    return [_receipt(q, *selected[q["locator"]["value"]], roots) for q in tasks]


def verify_observed_scalar(source, request, *, origin, trust, now, max_age):
    return verify_observed_scalars(source, [request], origin=origin, trust=trust, now=now, max_age=max_age)[0]
