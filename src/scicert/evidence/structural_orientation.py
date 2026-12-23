"""Normalize whole-degree structural geology bearings and planes."""

import argparse
from pathlib import Path
import sys

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..language.v1.ast import LanguageError
from ..language.v1.cli import read, write_bytes_new

LIMITS = Limits(bytes=4096, depth=8, nodes=128, string_chars=256)
FORMAT = "scicert-structural-orientation/1"
FIELDS = {
    "azimuth": {"azimuth_deg"},
    "quadrant": {"quadrant_ns", "quadrant_angle_deg", "quadrant_ew"},
    "dip-direction": {"dip_direction_deg", "dip_deg"},
    "strike-with-side": {"strike_deg", "dip_deg", "dip_side"},
}


def _degree(value, maximum):
    require(type(value) is int and 0 <= value <= maximum, "STRUCTURAL_ORIENTATION_DEGREES")
    return value


def _bearing(azimuth):
    if azimuth <= 90:
        ns, angle, ew = "N", azimuth, "E"
    elif azimuth <= 180:
        ns, angle, ew = "S", 180 - azimuth, "E"
    elif azimuth <= 270:
        ns, angle, ew = "S", azimuth - 180, "W"
    else:
        ns, angle, ew = "N", 360 - azimuth, "W"
    return {"kind": "bearing", "azimuth_deg": azimuth, "quadrant_ns": ns,
            "quadrant_angle_deg": angle, "quadrant_ew": ew}


def _compass_side(azimuth):
    return ("N", "NE", "E", "SE", "S", "SW", "W", "NW")[
        2 * (azimuth // 90) + bool(azimuth % 90)
    ]


def _matches_side(azimuth, selected):
    # Cardinal letters admit their open half-plane. A quadrant label admits
    # the open quadrant. An exact compass axis has its own cardinal label.
    if selected == "N":
        return azimuth < 90 or azimuth > 270
    if selected == "S":
        return 90 < azimuth < 270
    if selected == "E":
        return 0 < azimuth < 180
    if selected == "W":
        return 180 < azimuth
    return selected == _compass_side(azimuth)


def _plane(dip_direction, dip):
    strike = (dip_direction - 90) % 360
    if dip == 0:
        return {"kind": "horizontal", "azimuth_deg": None, "dip_deg": dip,
                "dip_direction_deg": None, "dip_side": None}
    if dip == 90:
        return {"kind": "vertical", "azimuth_deg": strike % 180, "dip_deg": dip,
                "dip_direction_deg": None, "dip_side": None}
    return {"kind": "inclined", "azimuth_deg": strike, "dip_deg": dip,
            "dip_direction_deg": dip_direction, "dip_side": _compass_side(dip_direction)}


def normalize(original: bytes, *, input_sha256: str) -> dict:
    """Interpret the recorded convention using the supplied north reference."""
    require(raw_digest(original) == input_sha256, "STRUCTURAL_ORIENTATION_INPUT_DIGEST")
    data = decode(original, LIMITS)
    require(type(data) is dict and data.get("format") == FORMAT, "STRUCTURAL_ORIENTATION_FORMAT")
    kind = data.get("kind")
    require(type(kind) is str and kind in FIELDS and data.keys() == {"format", "kind", *FIELDS[kind]},
            "STRUCTURAL_ORIENTATION_FIELDS")
    if kind == "azimuth":
        orientation = _bearing(_degree(data["azimuth_deg"], 360) % 360)
    elif kind == "quadrant":
        ns, ew = data["quadrant_ns"], data["quadrant_ew"]
        angle = _degree(data["quadrant_angle_deg"], 90)
        require(ns in ("N", "S") and ew in ("E", "W"), "STRUCTURAL_ORIENTATION_QUADRANT")
        north_azimuth = angle if ew == "E" else -angle
        azimuth = north_azimuth if ns == "N" else 180 - north_azimuth
        orientation = _bearing(azimuth % 360)
    else:
        dip = _degree(data["dip_deg"], 90)
        if kind == "dip-direction":
            dip_direction = _degree(data["dip_direction_deg"], 360) % 360
        else:
            strike = _degree(data["strike_deg"], 360)
            dip_direction = (strike + 90) % 360
            if dip in (0, 90):
                require(data["dip_side"] is None, "STRUCTURAL_ORIENTATION_DEGENERATE_SIDE")
            else:
                side = data["dip_side"]
                opposite = (strike - 90) % 360
                right, left = _matches_side(dip_direction, side), _matches_side(opposite, side)
                require(right != left, "STRUCTURAL_ORIENTATION_INCONSISTENT_SIDE")
                if left:
                    dip_direction = opposite
        orientation = _plane(dip_direction, dip)
    return {"format": "scicert-structural-orientation-result/1", "input_sha256": input_sha256,
            "orientation": orientation}


def prepare_proof(original: bytes, report: bytes, *, input_sha256: str) -> str:
    """Capture the exact orientation request and result for GeoLean replay."""
    require(raw_digest(original) == input_sha256, "STRUCTURAL_ORIENTATION_INPUT_DIGEST")
    require(0 < len(original) <= LIMITS.bytes and 0 < len(report) <= LIMITS.bytes,
            "STRUCTURAL_ORIENTATION_PROOF_BYTES")
    target = "checkOriginal requestBytes reportBytes limits inputDigest = some ()"
    lines = SourceLines(8 * LIMITS.bytes + 2048)
    lines.extend([
        "import GeoLean.Structural.Orientation",
        "set_option maxRecDepth 10000",
        "namespace SciCertStructuralOrientationInput",
        "open GeoLean.Structural.Orientation",
        f"def limits : GeoLean.Wire.Limits := ⟨{LIMITS.bytes}, {LIMITS.depth}, {LIMITS.nodes}, {LIMITS.string_chars}⟩",
        f'def inputDigest : String := "{input_sha256}"',
        f"def requestBytes : List UInt8 := {byte_source(original)}",
        f"def reportBytes : List UInt8 := {byte_source(report)}",
        f"theorem checkedOriginal : {target} := " + kernel_decision(target, "STRUCTURAL_ORIENTATION_MISMATCH"),
        "#print axioms checkedOriginal",
        "end SciCertStructuralOrientationInput",
    ])
    return lines.source()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("normalize", "prepare-proof"):
        command = commands.add_parser(name)
        command.add_argument("--input", type=Path, required=True)
        command.add_argument("--input-sha256", required=True)
        command.add_argument("--output", type=Path, required=True)
    commands.choices["prepare-proof"].add_argument("--report", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        original = read(args.input, LIMITS.bytes)
        if args.command == "normalize":
            raw = canonical(normalize(original, input_sha256=args.input_sha256), LIMITS)
        else:
            raw = prepare_proof(original, read(args.report, LIMITS.bytes),
                                input_sha256=args.input_sha256).encode("utf-8")
        write_bytes_new(args.output, raw)
    except (OSError, LanguageError, VerificationError) as error:
        print(error, file=sys.stderr)
        return 2
    print(raw_digest(raw))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
