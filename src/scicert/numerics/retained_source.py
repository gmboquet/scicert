"""Bind retained source results for independently reconstructed exact operands."""

from ..core.errors import require
from ..language.v1 import compiler
from ..language.v1.runtime import encode_value

_FIELDS = {
    "format", "source_sha256", "compiled_identity", "lock", "binding", "inputs", "limits",
    "outcome", "value", "diagnostic", "trace", "steps", "authority", "identity",
}


def bind_retained_result(receipt, *, source_sha256, operands, binding="result"):
    """Return a sealed successful result value for exact public operand names.

    This checks the receipt envelope and input correspondence without executing
    the program. The caller must check the returned value against its own
    scientific reconstruction or arrange independent execution replay.
    """
    require(type(receipt) is dict and receipt.keys() == _FIELDS
            and receipt["format"] == compiler.RECEIPT_FORMAT
            and receipt["source_sha256"] == source_sha256
            and receipt["binding"] == binding
            and receipt["outcome"] == "SUCCESS" and receipt["diagnostic"] is None,
            "RETAINED_SOURCE_RESULT_ENVELOPE")
    encoded = {name: encode_value(value) for name, value in operands.items()}
    require(compiler.canonical(receipt["inputs"]) == compiler.canonical(encoded),
            "RETAINED_SOURCE_RESULT_OPERANDS")
    body = {name: value for name, value in receipt.items() if name != "identity"}
    require(compiler.digest(body) == receipt["identity"], "RETAINED_SOURCE_RESULT_IDENTITY")
    return receipt["value"]
