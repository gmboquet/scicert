"""Prepare an ordinary scalar derivative packet from four selected originals."""

import argparse
from pathlib import Path

from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.cli import emit, write_bytes_new
from ..numerics import analytic_derivative as derivative
from .geolean_handoff_common import LIMITS, fields
from .host_originals import HostOriginals

_PREFIX = "ANALYTIC_DERIVATIVE_PREPARATION"
_ROLES = ("primal", "approximation", "differentiation_variable", "normalization")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("request", *_ROLES, "output"):
        parser.add_argument("--" + role.replace("_", "-"), required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args(argv)

    def read(path, pin, limit):
        return HostOriginals(path.parent, diagnostic_prefix=_PREFIX).read(
            {"path": path.name, "sha256": pin}, limit=limit,
        )

    try:
        request_raw = read(args.request, args.request_sha256, LIMITS.bytes)
        request = derivative._request(request_raw, args.request_sha256, LIMITS, used_bytes=len(request_raw))
        require(request["format"] == derivative.REQUEST, _PREFIX + "_FORMAT")
        _, indices = derivative._model_indices(derivative._declaration(request["declaration"]))
        remaining = LIMITS.bytes - len(request_raw)
        attachments = {}
        for role in _ROLES:
            ref = fields(indices[role], ("sha256", "bytes"), _PREFIX + "_REFERENCE")
            size = ref["bytes"]
            require(type(size) is int and 0 < size <= remaining, _PREFIX + "_REFERENCE", path=role)
            raw = read(getattr(args, role), ref["sha256"], size)
            require(len(raw) == size, _PREFIX + "_REFERENCE", path=role)
            attachments[ref["sha256"]] = raw
            remaining -= size
        packet, assessment = derivative.produce_analytic_derivative(
            request_raw, adopted_digest=args.request_sha256, attachments=attachments, limits=LIMITS,
        )
        write_bytes_new(args.output, packet)
        emit({"status": "ANALYTIC_DERIVATIVE_PACKET_PREPARED", **assessment})
    except (LanguageError, OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
