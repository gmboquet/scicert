"""Carry exact scoped scientific bounds under a separately adopted cap."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from ..numerics.rational import rational
from .authority_operations import read_authority_receipt
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "scicert-scoped-scientific-transport-request/1"
RECEIPT = "scicert-scoped-scientific-transport-receipt/1"
CAPS = "scicert-scoped-scientific-transport-caps/1"
UNIT = "scicert-scoped-scientific-transport-unit/1"
RESULT = "scicert-scoped-scientific-transport-result/1"
_PREFIX = "SCOPED_TRANSPORT"
_SCOPE_ORIGINALS = ("unit", "model", "law", "world", "conditioning", "authority")
_SCOPE_FIELDS = (*_SCOPE_ORIGINALS, "dimension")


def _read_record(raw, expected_format, limits):
    code = _PREFIX + "_RECORD"
    record = fields(decode(raw, limits), ("format", "scope", "bounds"), code)
    require(record["format"] == expected_format, code)
    fields(record["scope"], _SCOPE_FIELDS, _PREFIX + "_SCOPE")
    unit_type(record["scope"]["dimension"])
    fields(record["bounds"], ("failure", "error"), _PREFIX + "_BOUNDS")
    return record


def _check_scope(scope, original, limits):
    materials = {role: original(scope[role])[1] for role in _SCOPE_ORIGINALS}
    code = _PREFIX + "_UNIT"
    unit = fields(decode(materials["unit"], limits), ("format", "dimension", "coordinate"), code)
    require(unit["format"] == UNIT and type(unit["coordinate"]) is str and bool(unit["coordinate"]), code)
    require(unit_type(unit["dimension"]) == unit_type(scope["dimension"]), code)
    authority, _ = read_authority_receipt(materials["authority"], original, limits)
    return authority


def read_scoped_scientific_receipt(raw, original, budget):
    """Reopen a scientific scope and check the admissible bounds on the original claim."""
    limits = budget.limits
    receipt = _read_record(raw, RECEIPT, limits)
    authority = _check_scope(receipt["scope"], original, limits)
    failure, error = (budget.fraction(rational(receipt["bounds"][role], limits.input_integer_bits))
                      for role in ("failure", "error"))
    require(0 <= failure <= 1, _PREFIX + "_FAILURE")
    require(0 <= error, _PREFIX + "_ERROR")
    return receipt, authority


def verify_scoped_scientific_transport(
    request, *, adopted_digest, approved_digest, attachments, restricted=(), budget=None,
):
    """Check equal original claim scope and carry conditional bounds within approved caps."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    blocked = frozenset(restricted)
    pin = raw_digest(request)
    require(pin == adopted_digest and pin not in blocked, code)
    selection = fields(decode(request, limits), ("format", "source", "destination", "approved"), code)
    require(selection["format"] == REQUEST, code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return identity, read(identity, ref["bytes"])

    source_pin, source_raw = original(selection["source"])
    destination_pin, destination_raw = original(selection["destination"])
    caps_pin, caps_raw = original(selection["approved"])
    require(caps_pin == approved_digest, _PREFIX + "_APPROVAL")

    source = _read_record(source_raw, RECEIPT, limits)
    destination = _read_record(destination_raw, RECEIPT, limits)
    approved = _read_record(caps_raw, CAPS, limits)
    scope = source["scope"]
    encoded_scope = canonical(scope, limits)
    require(encoded_scope == canonical(destination["scope"], limits)
            == canonical(approved["scope"], limits), _PREFIX + "_SCOPE")
    authority = _check_scope(scope, original, limits)

    bounds = {}
    for name in ("failure", "error"):
        endpoint_bounds = [record["bounds"][name] for record in (source, destination, approved)]
        lower, carried, cap = (
            budget.fraction(rational(value, limits.input_integer_bits)) for value in endpoint_bounds
        )
        bound_code = _PREFIX + "_" + name.upper()
        require(0 <= lower <= carried <= cap, bound_code)
        if name == "failure":
            require(cap <= 1, bound_code)
        bounds[name] = {"source": endpoint_bounds[0], "destination": endpoint_bounds[1], "approved": endpoint_bounds[2]}

    return {
        "format": RESULT,
        "status": "LOCAL_SCOPED_TRANSPORT_CHECKED",
        "request_sha256": pin,
        "source_sha256": source_pin,
        "destination_sha256": destination_pin,
        "approval_sha256": caps_pin,
        "scope": scope,
        "authority": authority,
        "bounds": bounds,
        "required_source_premises": {
            "failure_probability_upper": bounds["failure"]["source"],
            "absolute_error_upper": bounds["error"]["source"],
        },
        "native_kernel_checked": False,
        "production_admitted": False,
    }
