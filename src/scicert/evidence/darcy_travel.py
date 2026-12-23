"""Compute and prepare a GeoLean check of steady saturated Darcy transit."""

import argparse
from fractions import Fraction
from pathlib import Path
import sys

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..language.v1.ast import LanguageError
from ..language.v1.cli import read, write_bytes_new
from ..numerics.rational import format_q, rational

MODEL = "scicert-darcy-path/1"
RESULT = "scicert-darcy-path-result/1"
LIMITS = Limits(bytes=512 * 1024, depth=12, nodes=1024, string_chars=10240,
                input_integer_bits=48, arithmetic_bits=16384)


def _check_pin(original, expected):
    require(raw_digest(original) == expected, "DARCY_PATH_INPUT_DIGEST")


def predict(original: bytes, *, input_sha256: str) -> dict:
    """Solve an ordered, constant-area, steady path from exact SI inputs."""
    _check_pin(original, input_sha256)
    document = decode(original, LIMITS)
    require(type(document) is dict and document.keys() == {"format", "head_start_m", "head_end_m", "layers"}
            and document["format"] == MODEL, "DARCY_PATH_MODEL")
    budget = Budget(LIMITS)

    def quantity(value):
        return rational(value, LIMITS.input_integer_bits)

    layers = document["layers"]
    require(type(layers) is list and 1 <= len(layers) <= 32, "DARCY_PATH_LAYERS")
    start = quantity(document["head_start_m"])
    end = quantity(document["head_end_m"])
    inputs = []
    resistance = Fraction(0)
    for layer in layers:
        require(type(layer) is dict and layer.keys() == {"length_m", "conductivity_m_s", "effective_porosity"},
                "DARCY_PATH_LAYER_FIELDS")
        length = quantity(layer["length_m"])
        conductivity = quantity(layer["conductivity_m_s"])
        porosity = quantity(layer["effective_porosity"])
        require(length > 0 and conductivity > 0 and 0 < porosity <= 1, "DARCY_PATH_LAYER_RANGE")
        segment_resistance = budget.fraction(length / conductivity)
        resistance = budget.fraction(resistance + segment_resistance)
        inputs.append((length, conductivity, porosity, segment_resistance))

    flux = budget.fraction((start - end) / resistance)
    head = start
    elapsed = Fraction(0)
    predictions = []
    for length, conductivity, porosity, segment_resistance in inputs:
        head = budget.fraction(head - flux * segment_resistance)
        gradient = budget.fraction(flux / conductivity)
        velocity = budget.fraction(flux / porosity)
        duration = budget.fraction(length / abs(velocity)) if velocity else None
        if duration is not None:
            elapsed = budget.fraction(elapsed + duration)
        predictions.append({
            "end_head_m": format_q(head),
            "head_fall_per_m": format_q(gradient),
            "pore_velocity_m_s": format_q(velocity),
            "travel_time_s": None if duration is None else format_q(duration),
        })

    if flux > 0:
        direction = "start_to_end"
    elif flux < 0:
        direction = "end_to_start"
    else:
        direction = "stagnant"
    return {
        "format": RESULT,
        "input_sha256": input_sha256,
        "darcy_flux_m_s": format_q(flux),
        "flow_direction": direction,
        "travel_time_s": format_q(elapsed) if flux else None,
        "layers": predictions,
    }


def prepare_proof(original: bytes, report: bytes, *, input_sha256: str) -> str:
    """Emit a closed proposition over the exact supplied request and result bytes."""
    _check_pin(original, input_sha256)
    require(0 < len(original) <= LIMITS.bytes and 0 < len(report) <= LIMITS.bytes, "DARCY_PATH_PROOF_BYTES")
    source = SourceLines(2 * LIMITS.bytes + 4096)
    target = "checkOriginal requestBytes reportBytes limits inputBits outputBits inputDigest = some ()"
    source.extend([
        "import GeoLean.Hydrogeology.DarcyTravel",
        "set_option maxRecDepth 10000",
        "namespace SciCertDarcyTravelInput",
        "open GeoLean.Hydrogeology.DarcyTravel",
        f"def limits : GeoLean.Wire.Limits := ⟨{LIMITS.bytes}, {LIMITS.depth}, {LIMITS.nodes}, {LIMITS.string_chars}⟩",
        f"def inputBits : Nat := {LIMITS.input_integer_bits}",
        f"def outputBits : Nat := {LIMITS.arithmetic_bits}",
        f'def inputDigest : String := "{input_sha256}"',
        f"def reportBytes : List UInt8 := {byte_source(report)}",
        f"def requestBytes : List UInt8 := {byte_source(original)}",
        f"theorem checkedOriginal : {target} := " + kernel_decision(target, "DARCY_PATH_PREDICTION_MISMATCH"),
        "#print axioms checkedOriginal",
        "end SciCertDarcyTravelInput",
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
            report = read(args.report, LIMITS.bytes)
            raw = prepare_proof(original, report, input_sha256=args.input_sha256).encode("utf-8")
        write_bytes_new(args.output, raw)
    except (OSError, LanguageError, VerificationError) as error:
        print(error, file=sys.stderr)
        return 2
    print(raw_digest(raw))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
