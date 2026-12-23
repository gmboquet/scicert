"""Reader for finite host measurements with unambiguous field names."""
import json
import math
from typing import Any

from ..core.errors import VerificationError, require


def _host_json(raw: bytes) -> dict[str, Any]:
    """Decode retained host JSON, including finite floats, without strict ingress."""
    try:
        text = raw.decode("utf-8", errors="strict")
        require(not text.startswith("\ufeff"), "E2E_STAGE_JSON")

        def pairs(items):
            result = {}
            for key, value in items:
                require(key not in result, "E2E_STAGE_JSON")
                result[key] = value
            return result

        value = json.loads(
            text, object_pairs_hook=pairs,
            parse_constant=lambda token: require(False, "E2E_STAGE_JSON", token),
        )
    except VerificationError:
        raise
    except (UnicodeError, ValueError, RecursionError) as error:
        raise VerificationError("E2E_STAGE_JSON") from error
    require(type(value) is dict, "E2E_STAGE_JSON")
    stack = [value]
    while stack:
        item = stack.pop()
        if type(item) is dict:
            stack.extend(item.values())
        elif type(item) is list:
            stack.extend(item)
        elif type(item) is float:
            require(math.isfinite(item), "E2E_STAGE_JSON")
    return value
