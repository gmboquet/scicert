"""Review the adopted original difference-of-squares worksheet."""

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require

from .api import run_workflow
from .exact_wire import format_rational, parse_rational


FORMAT = "scicert-analytical-worksheet-review/1"
ORIGINAL_SHA256 = "sha256:7362afc821f8c832e49c50984f79b0f7eae3442939ee2750ac4dbd185c16003e"
NATIVE_SHA256 = "sha256:d816ecb758345df3ee45c306ee0a53b6bff5f7f333a0a5d19b20584d08fd50b6"
_LIMITS = Limits(bytes=16_384, nodes=640, depth=16, string_chars=2048)
_CLAIM = {
    "quantifier": "forall",
    "domain": "rational",
    "side_condition": "x != 2",
    "original_quotient": "(x*x - 4)/(x - 2)",
    "simplified_expression": "x + 2",
    "excluded_value": None,
}
_AUTHORITY = {
    "source_alignment": "SCOPED_REVIEW_FIXTURE",
    "mechanical_translation_established": False,
    "universal_kernel_proof_established": False,
}
_SPANS = {
    "domain": ((0, 103), ((52, 70), (85, 110))),
    "factorization": ((104, 187), ((113, 122), (123, 128), (131, 136))),
    "cancellation": ((188, 279), ((112, 136),)),
    "excluded_point": ((280, 398), ((85, 110),)),
}


def read_adopted_worksheet(original: bytes, *, adopted_digest: str) -> dict:
    """Read the bounded host-selected interpretation before reopening its inputs."""
    require(type(original) is bytes and raw_digest(original) == adopted_digest, "WORKSHEET_ADOPTION")
    selected = decode(original, _LIMITS)
    require(type(selected) is dict and selected.keys() == {
        "format", "source", "typed_source", "claim", "source_map", "cases", "authority",
    } and selected["format"] == "scicert-fixed-analytical-interpretation-fixture/1", "WORKSHEET_SELECTION")
    require(selected["claim"] == _CLAIM, "WORKSHEET_CLAIM_SCOPE")
    authority = selected["authority"]
    require(type(authority) is dict and authority.keys() == _AUTHORITY.keys()
            and authority["source_alignment"] == _AUTHORITY["source_alignment"]
            and authority["mechanical_translation_established"] is False
            and authority["universal_kernel_proof_established"] is False,
            "WORKSHEET_INTERPRETATION_AUTHORITY")
    return selected


def _exact_original(raw, reference, expected, code):
    require(type(reference) is dict and type(raw) is bytes
            and reference.get("sha256") == expected == raw_digest(raw)
            and type(reference.get("bytes")) is int and reference["bytes"] == len(raw), code)


def _source_map(selected, worksheet, native_source):
    require(type(selected) is dict and selected.keys() == _SPANS.keys(), "WORKSHEET_SOURCE_MAP")
    for kind, ((start, stop), spans) in _SPANS.items():
        row = selected[kind]
        require(type(row) is dict and row.keys() == {"original_span", "original_text", "typed_excerpts"}
                and type(row["original_span"]) is list
                and all(type(offset) is int for offset in row["original_span"])
                and row["original_span"] == [start, stop]
                and row["original_text"] == worksheet[start:stop].decode("ascii")
                and type(row["typed_excerpts"]) is list and len(row["typed_excerpts"]) == len(spans),
                "WORKSHEET_SOURCE_SPAN", kind)
        for excerpt, (begin, end) in zip(row["typed_excerpts"], spans, strict=True):
            require(excerpt == {"span": [begin, end], "text": native_source[begin:end].decode("ascii")},
                    "WORKSHEET_NATIVE_SPAN", kind)


def review_adopted_worksheet(interpretation: bytes, worksheet: bytes, native_source: bytes, request: bytes, *,
                             adopted_digest: str, request_sha256: str) -> dict:
    """Bind explicit original and adopted meaning to the ordinary language workflow."""
    selected = read_adopted_worksheet(interpretation, adopted_digest=adopted_digest)
    _exact_original(worksheet, selected["source"], ORIGINAL_SHA256, "WORKSHEET_ORIGINAL")
    _exact_original(native_source, selected["typed_source"], NATIVE_SHA256, "WORKSHEET_NATIVE_ORIGINAL")
    _source_map(selected["source_map"], worksheet, native_source)
    require(type(request) is bytes and raw_digest(request) == request_sha256, "WORKSHEET_INPUT_PIN")
    values = decode(request, _LIMITS)
    require(type(values) is dict and values.keys() == {"x"}, "WORKSHEET_INPUT")
    value = values["x"]
    require(type(value) is dict and value.keys() == {"kind", "value"} and value["kind"] == "number",
            "WORKSHEET_INPUT")
    x = parse_rational(value["value"])
    require(value["value"] == format_rational(x), "WORKSHEET_INPUT")
    workflow = run_workflow(native_source, inputs={"x": x})
    return {
        "format": FORMAT,
        "original_sha256": ORIGINAL_SHA256,
        "native_source_sha256": NATIVE_SHA256,
        "adopted_interpretation_sha256": adopted_digest,
        "input_sha256": request_sha256,
        "input": values,
        "applicability": "EXCLUDED_UNDEFINED_QUOTIENT" if x == 2 else "IN_REGISTERED_DOMAIN",
        "claim": selected["claim"],
        "source_map": selected["source_map"],
        "workflow": workflow,
        "authority": {
            **_AUTHORITY,
            "scientific_qualification_established": False,
        },
    }
