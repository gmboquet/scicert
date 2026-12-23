"""Recheck an independently selected bounded target map with the installed checker."""

import argparse
from io import BytesIO
from pathlib import Path
import re
import sys
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..policy.trust_snapshot import read_trust_snapshot
from .finite_target_map import BOUNDED_REQUEST, verify_finite_target_map
from .geolean_handoff_common import LIMITS, fields
from .host_originals import HostOriginals, SelectedHostOriginals

SELECTION = "scicert-bounded-target-transport-selection/1"
RESULT = "scicert-bounded-target-transport-receipt/1"
_CODE = "BOUNDED_TARGET_TRANSPORT"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


def replay(selection, *, selection_sha256, trust_raw, trust_sha256, originals, now, max_age):
    """Reconstruct the local conditional result from the exact installed inputs."""
    code = _CODE + "_SELECTION"
    require(type(selection) is bytes and len(selection) <= LIMITS.bytes
            and raw_digest(selection) == selection_sha256, code)
    selected = fields(decode(selection, LIMITS), (
        "format", "checker_build", "registry_digest", "request_sha256", "original_sha256s",
    ), code)
    require(selected["format"] == SELECTION, code)
    request_pin = selected["request_sha256"]
    pins = selected["original_sha256s"]
    require(type(pins) is list and 0 < len(pins) <= LIMITS.objects, code)
    build, registry = build_identity(), registry_identity()
    require((selected["checker_build"], selected["registry_digest"]) == (build, registry),
            _CODE + "_CHECKER")
    require(type(trust_raw) is bytes and len(trust_raw) <= LIMITS.bytes
            and raw_digest(trust_raw) == trust_sha256, _CODE + "_TRUST")
    roots = {selection_sha256, trust_sha256, build, registry}
    require(all(type(pin) is str and _PIN.fullmatch(pin) for pin in (request_pin, *pins))
            and len(set(pins)) == len(pins) and request_pin not in pins
            and roots.isdisjoint([request_pin, *pins]), code)
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    require(trust.fresh(now, max_age), _CODE + "_TRUST")
    trust_identity = trust.identity()
    blocked = trust.withdrawn | trust.advisories
    require((roots | {request_pin, *pins, trust_identity, BOUNDED_REQUEST}).isdisjoint(blocked),
            _CODE + "_RESTRICTED")

    store = HostOriginals(originals, diagnostic_prefix=_CODE, unavailable=blocked)
    request = store.read({"path": request_pin[7:], "sha256": request_pin}, limit=LIMITS.bytes)
    document = decode(request, LIMITS)
    require(type(document) is dict and document.get("format") == BOUNDED_REQUEST, _CODE + "_PROFILE")
    materials = SelectedHostOriginals(store, {pin: {"path": pin[7:], "sha256": pin} for pin in pins})
    result = verify_finite_target_map(
        request, adopted_digest=request_pin, attachments=materials, restricted=blocked,
    )
    require(materials.opened.keys() == materials.references.keys(), _CODE + "_ORIGINAL_ROSTER")
    return {
        "format": RESULT, "selection_sha256": selection_sha256, "trust_sha256": trust_sha256,
        "trust_identity": trust_identity, "checker_build": build, "registry_digest": registry,
        "originals": materials.opened, "result": result,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--originals", type=Path, required=True)
    parser.add_argument("--trust", type=Path, required=True)
    parser.add_argument("--trust-sha256", required=True)
    parser.add_argument("--max-trust-age", type=int, required=True)
    args = parser.parse_args(argv)
    try:
        with args.selection.open("rb") as selection, args.trust.open("rb") as trust:
            result = replay(
                selection.read(LIMITS.bytes + 1), selection_sha256=args.selection_sha256,
                trust_raw=trust.read(LIMITS.bytes + 1), trust_sha256=args.trust_sha256,
                originals=args.originals, now=int(time()), max_age=args.max_trust_age,
            )
        sys.stdout.buffer.write(canonical(result, LIMITS) + b"\n")
    except (OSError, VerificationError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
