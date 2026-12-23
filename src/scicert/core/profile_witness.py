"""Verifier-owned, declarative witness decoding for governed profile output."""

import re

from .budget import Limits
from .codec import canonical, decode
from .errors import require
from ..numerics.rational import rational


SCHEMA_FORMAT = "scicert-profile-witness-schema/1"
CODEC = "scicert-canonical-json-witness/1"
_SCHEMA_LIMITS = Limits(bytes=65_536, depth=8, nodes=4_096)
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_TYPES = {
    "boolean": bool, "integer": int, "text": str,
    "sha256": str, "rational": str, "array": list, "object": dict,
}


def witness_schema(raw):
    """Resolve the fixed codec and its exact allowed payload fields."""
    schema = decode(raw, _SCHEMA_LIMITS)
    require(type(schema) is dict and schema.keys() == {"format", "required", "optional"}
            and schema["format"] == SCHEMA_FORMAT, "PROFILE_WITNESS_SCHEMA_FORMAT")
    required, optional = schema["required"], schema["optional"]
    require(type(required) is dict and type(optional) is dict
            and not required.keys() & optional.keys(), "PROFILE_WITNESS_SCHEMA_FIELDS")
    require(all(name and type(kind) is str and kind in _TYPES
                for name, kind in (required | optional).items()), "PROFILE_WITNESS_SCHEMA_FIELDS")
    return schema


def validate_witness_payload(raw, payload, *, max_bytes):
    """Validate structure under the reviewed codec. Mathematical meaning is checked separately."""
    schema = witness_schema(raw)
    required, optional = schema["required"], schema["optional"]
    fields = required | optional
    require(type(payload) is dict and required.keys() <= payload.keys() <= fields.keys(),
            "PROFILE_WITNESS_PAYLOAD_FIELDS")
    canonical(payload, Limits(bytes=min(max_bytes, Limits().bytes)))
    for name, value in payload.items():
        kind = fields[name]
        require(type(value) is _TYPES[kind], "PROFILE_WITNESS_PAYLOAD_TYPE", name)
        if kind == "sha256":
            require(_DIGEST.fullmatch(value) is not None, "PROFILE_WITNESS_PAYLOAD_TYPE", name)
        elif kind == "rational":
            rational(value)
