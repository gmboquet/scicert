"""Check the original authority receipts on a selected operation path."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "scicert-authority-operation-path-request/1"
STEP = "scicert-authority-operation-step/1"
RECEIPT = "scicert-authority-operation-receipt/1"
RESULT = "scicert-authority-operation-path-result/1"
_PREFIX = "AUTHORITY_OPERATION"
_AUTHORITIES = ("operational", "review", "empirical", "mathematical")
_OPERATIONS = ("cut", "cache", "extension", "sourceMigration")


def read_authority_receipt(raw, original, limits):
    """Read an authority receipt and resolve its original conclusion and premise roles."""
    code = _PREFIX + "_RECEIPT"
    receipt = fields(decode(raw, limits),
                     ("format", "conclusion", "authority", "unconditionalPhysical", "empiricalPremises"), code)
    require(receipt["format"] == RECEIPT and receipt["authority"] in _AUTHORITIES
            and type(receipt["unconditionalPhysical"]) is bool
            and type(receipt["empiricalPremises"]) is list, code)
    conclusion, _ = original(receipt["conclusion"])
    premises = [original(ref)[0] for ref in receipt["empiricalPremises"]]
    require(len(set(premises)) == len(premises) and conclusion not in premises, _PREFIX + "_PREMISES")
    require(receipt["authority"] != "empirical" or bool(premises), _PREFIX + "_PREMISES")
    require(not premises or (receipt["authority"] != "mathematical" and not receipt["unconditionalPhysical"]),
            _PREFIX + "_AUTHORITY")
    return receipt, set(premises)


def verify_authority_operation_path(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Reconstruct the authority projection of the exact adopted path from its originals."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    pin = raw_digest(request)
    blocked = frozenset(restricted)
    require(pin == adopted_digest and pin not in blocked, code)
    selection = fields(decode(request, limits), ("format", "initial", "operations"), code)
    steps = selection["operations"]
    require(selection["format"] == REQUEST and type(steps) is list and steps
            and len(steps) <= limits.objects, code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return identity, read(identity, ref["bytes"])

    current_ref = selection["initial"]
    initial_pin, initial_raw = original(current_ref)
    current, premises = read_authority_receipt(initial_raw, original, limits)
    require(bool(premises), _PREFIX + "_EMPIRICAL_PATH")
    trace = []
    for chosen in steps:
        fields(chosen, ("operation", "record"), _PREFIX + "_STEP")
        operation = chosen["operation"]
        require(operation in _OPERATIONS, _PREFIX + "_STEP")
        identity, raw = original(chosen["record"])
        step = fields(decode(raw, limits), ("format", "operation", "before", "after"), _PREFIX + "_STEP")
        require(step["format"] == STEP and step["operation"] == operation, _PREFIX + "_STEP")
        require(canonical(step["before"], limits) == canonical(current_ref, limits), _PREFIX + "_PATH")

        next_pin, next_raw = original(step["after"])
        after, retained = read_authority_receipt(next_raw, original, limits)
        require(after["conclusion"] == current["conclusion"], _PREFIX + "_CONCLUSION")
        if operation in ("cache", "sourceMigration"):
            require(after == current, _PREFIX + "_EXACT_RECEIPT")
        else:
            require(_AUTHORITIES.index(after["authority"]) <= _AUTHORITIES.index(current["authority"]),
                    _PREFIX + "_AUTHORITY")
            require(premises <= retained, _PREFIX + "_DROPPED_PREMISE")
        trace.append({"operation": operation, "record_sha256": identity,
                      "before_sha256": current_ref["sha256"], "after_sha256": next_pin})
        current_ref, current, premises = step["after"], after, retained

    return {
        "format": RESULT, "status": "LOCAL_AUTHORITY_PATH_CHECKED", "request_sha256": pin,
        "initial_receipt_sha256": initial_pin, "final_receipt_sha256": current_ref["sha256"],
        "conclusion": current["conclusion"], "authority": current["authority"],
        "unconditionalPhysical": current["unconditionalPhysical"], "empiricalPremises": current["empiricalPremises"],
        "operations": trace, "native_kernel_checked": False, "production_admitted": False,
    }
