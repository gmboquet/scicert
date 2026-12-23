"""Enclose confined radial Theis drawdown and prepare a GeoLean original-byte proof."""

import argparse
from fractions import Fraction
from math import ceil, floor, factorial
from pathlib import Path
import sys

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..language.v1.ast import LanguageError
from ..language.v1.cli import read, write_bytes_new
from ..numerics.rational import format_q, rational

LIMITS = Limits(bytes=4096, depth=8, nodes=128, string_chars=320)
FIELDS = ("discharge_m3_s", "transmissivity_m2_s", "storativity", "radius_m", "elapsed_s", "initial_head_m")
PI_LOWER = Fraction(3141592, 1000000)
PI_UPPER = Fraction(3141593, 1000000)
OUTPUT_SCALE = 10 ** 9


def _well_bounds(u):
    """Use an integrated degree-64 exponential polynomial over [u, 16], plus the tail."""
    require(Fraction(1, 2 ** 40) <= u <= 16, "THEIS_PARAMETER_RANGE")
    ratio = 16 / u
    power = 0
    while ratio > 1:
        ratio /= 2
        power += 1
    x = 1 - ratio
    # log(16/u) = power * log(2) + log(1-x), with 0 <= x <= 1/2.
    log_adjustment = sum(x ** n / n for n in range(1, 41))
    log_error = x ** 41 / (1 - x)
    contribution = sum(Fraction((-1) ** n, n * factorial(n)) * (16 ** n - u ** n)
                       for n in range(1, 65))
    exp_error = (16 - u) * Fraction(16 ** 64, factorial(65))
    midpoint_adjustment = contribution - log_adjustment
    lower = power * Fraction(6931471803, 10 ** 10) + midpoint_adjustment - log_error - exp_error
    upper = power * Fraction(6931471808, 10 ** 10) + midpoint_adjustment + log_error + exp_error
    tail = Fraction(3, 8) ** 16 / 16
    return power, x, max(Fraction(), lower), upper + tail


def _round_band(low, high):
    return Fraction(floor(low * OUTPUT_SCALE), OUTPUT_SCALE), Fraction(ceil(high * OUTPUT_SCALE), OUTPUT_SCALE)


def _wire_band(bounds):
    low, high = bounds
    return {"lower": format_q(low), "upper": format_q(high)}


def predict(original: bytes, *, input_sha256: str) -> dict:
    require(raw_digest(original) == input_sha256, "THEIS_INPUT_DIGEST")
    data = decode(original, LIMITS)
    require(type(data) is dict and data.keys() == {"format", *FIELDS} and data["format"] == "scicert-theis/1",
            "THEIS_INPUT_FIELDS")
    discharge, transmissivity, storage, radius, elapsed, initial_head = (rational(data[key], 64) for key in FIELDS)
    require(min(discharge, transmissivity, storage, radius, elapsed) > 0, "THEIS_POSITIVE_INPUTS")
    u = radius ** 2 * storage / (4 * transmissivity * elapsed)
    power, argument, lower, upper = _well_bounds(u)
    well = _round_band(lower, upper)
    drawdown = _round_band(discharge * well[0] / (4 * PI_UPPER * transmissivity),
                           discharge * well[1] / (4 * PI_LOWER * transmissivity))
    head = _round_band(initial_head - drawdown[1], initial_head - drawdown[0])
    return {"format": "scicert-theis-result/1", "input_sha256": input_sha256, "u": format_q(u),
            "log_argument": format_q(argument), "log_power_of_two": power, "well_function": _wire_band(well),
            "drawdown_m": _wire_band(drawdown), "head_m": _wire_band(head)}


def prepare_proof(original: bytes, report: bytes, *, input_sha256: str) -> str:
    require(raw_digest(original) == input_sha256, "THEIS_INPUT_DIGEST")
    require(0 < len(original) <= LIMITS.bytes and 0 < len(report) <= LIMITS.bytes, "THEIS_PROOF_BYTES")
    decision = "checkOriginal requestBytes reportBytes limits digest = some ()"
    source = SourceLines(8 * LIMITS.bytes + 4096)
    source.extend([
        "import GeoLean.Hydrogeology.TheisSource",
        "set_option maxRecDepth 16000",
        "set_option maxHeartbeats 4000000",
        "namespace SciCertTheisInput",
        "open GeoLean.Hydrogeology.Theis GeoLean.Hydrogeology.TheisSource GeoLean.Wire.Fields",
        f"def limits : GeoLean.Wire.Limits := ⟨{LIMITS.bytes}, {LIMITS.depth}, {LIMITS.nodes}, {LIMITS.string_chars}⟩",
        f'def digest : String := "{input_sha256}"',
        f"def requestBytes : List UInt8 := {byte_source(original)}",
        f"def reportBytes : List UInt8 := {byte_source(report)}",
        f"theorem checkedOriginal : {decision} := " + kernel_decision(decision, "THEIS_ENCLOSURE_NOT_ESTABLISHED"),
        "theorem certifiedOriginal : ∃ m r, decodeBytes readModel requestBytes limits = some m ∧",
        "    decodeBytes (readEnclosure digest) reportBytes limits = some r ∧ Encloses m r :=",
        "  checkOriginal_sound checkedOriginal",
        "#print axioms certifiedOriginal",
        "end SciCertTheisInput",
    ])
    return source.source()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("predict", "prepare-proof"):
        command = commands.add_parser(name)
        command.add_argument("--input", type=Path, required=True)
        command.add_argument("--input-sha256", required=True)
        command.add_argument("--output", type=Path, required=True)
    commands.choices["prepare-proof"].add_argument("--report", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        original = read(args.input, LIMITS.bytes)
        if args.command == "predict":
            raw = canonical(predict(original, input_sha256=args.input_sha256), LIMITS)
        else:
            raw = prepare_proof(original, read(args.report, LIMITS.bytes), input_sha256=args.input_sha256).encode("utf-8")
        write_bytes_new(args.output, raw)
    except (OSError, LanguageError, VerificationError) as error:
        print(error, file=sys.stderr)
        return 2
    print(raw_digest(raw))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
