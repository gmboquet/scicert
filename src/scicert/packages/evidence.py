"""Verify content-addressed originals before a scientific package interprets them."""
from collections.abc import Mapping
import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require


def original_bytes(store, pin, *, error_code, nonempty=False):
    """Return the exact original after checking its declared SHA-256 identity."""
    require(isinstance(store, Mapping) and type(pin) is str
            and re.fullmatch(r"sha256:[0-9a-f]{64}", pin), error_code)
    data = store.get(pin)
    require(type(data) is bytes and (not nonempty or bool(data)) and raw_digest(data) == pin,
            error_code)
    return data


def original_document(store, pin, *, format_id, fields, original_error, schema_error,
                      optional_fields=(), limits=None):
    """Decode an original with the provider's limits and closed required/optional schema."""
    data = original_bytes(store, pin, error_code=original_error)
    document = decode(data, limits)
    required = {"format", *fields}
    require(type(document) is dict and required <= document.keys() <= required | set(optional_fields)
            and document["format"] == format_id, schema_error)
    return document
