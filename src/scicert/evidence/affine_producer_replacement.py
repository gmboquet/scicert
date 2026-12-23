"""Run and compare two installed affine solvers on externally adopted source bytes."""
from __future__ import annotations

import argparse
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import platform
import sys
from typing import Any

from ..core import codec
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import (
    affine_reference, closed_form_multirate_producer, dynamics_certificates,
    independent_producer, multirate_coupling, rational as rational_arithmetic,
)
from ..numerics.rational import format_q, rational


ADOPTION_FORMAT = "scicert-affine-producer-replacement-adoption/0.1"
REPORT_FORMAT = "scicert-affine-producer-replacement-report/0.1"
SOURCE_LIMITS = Limits(bytes=262_144)
MAX_OBSERVATION_TIMES = 256
ROUTES = {
    "stepped": (independent_producer, independent_producer.execute_producer,
                multirate_coupling.verify_e2e_producer_output),
    "closed-form": (closed_form_multirate_producer, closed_form_multirate_producer.execute_producer,
                    multirate_coupling.verify_e2e_producer_output),
    "continuous-reference": (affine_reference, affine_reference.execute_reference,
                             affine_reference.verify_reference_output),
}


def implementation_inventory() -> dict[str, str]:
    """Record solver definitions and the owned calculation/checker dependencies."""
    modules = {name: module for name, (module, _, _) in ROUTES.items()}
    modules.update({"shared-witness-checker": multirate_coupling, "shared-residual-checker": dynamics_certificates,
                    "shared-rational-codec": rational_arithmetic, "shared-json-codec": codec})
    files = {name: Path(module.__file__) for name, module in modules.items()}
    files["comparison"] = Path(__file__)
    return {name: raw_digest(path.read_bytes()) for name, path in files.items()}


def _adoption(raw: bytes, pin: str, source: bytes) -> dict[str, Any]:
    require(type(raw) is bytes and raw_digest(raw) == pin, "AFFINE_REPLACEMENT_ADOPTION_PIN")
    plan = decode(raw, SOURCE_LIMITS)
    require(type(plan) is dict and set(plan) == {
        "format", "source_sha256", "implementation_sha256", "maximum_field_error",
        "maximum_observation_error", "reference_tail_strictly_below",
    } and plan["format"] == ADOPTION_FORMAT, "AFFINE_REPLACEMENT_ADOPTION")
    require(type(source) is bytes and raw_digest(source) == plan["source_sha256"],
            "AFFINE_REPLACEMENT_SOURCE_PIN")
    require(plan["implementation_sha256"] == implementation_inventory(),
            "AFFINE_REPLACEMENT_IMPLEMENTATION_PIN")
    require(rational(plan["maximum_field_error"]) >= 0
            and rational(plan["maximum_observation_error"]) >= 0
            and rational(plan["reference_tail_strictly_below"]) > 0, "AFFINE_REPLACEMENT_TOLERANCES")
    return plan


def _reference_errors(source: dict, candidate: dict, reference: dict) -> dict[str, Any]:
    # The independent Taylor solver includes a verified componentwise tail.
    # Transport that tail through the declared affine readout with absolute weights.
    bounds = {row["time"]: [rational(radius) for radius in row["truncation_bound"]]
              for row in reference["reference_witness"]["states"]}
    reference_fields = {row["time"]: row["state"] for row in reference["candidate_field"]}
    reference_observations = {row["time"]: row["values"] for row in reference["raw_observations"]}
    linear = [[rational(coefficient) for coefficient in row] for row in source["observation"]["linear"]]
    max_field = max(
        abs(rational(row[name]) - rational(reference_fields[row["time"]][index]))
        + bounds[row["time"]][index]
        for row in candidate["candidate_field"] for index, name in enumerate(("slow", "fast"))
    )
    max_observation = max(
        abs(rational(value) - rational(reference_observations[row["time"]][index]))
        + sum(abs(coefficient) * radius for coefficient, radius in
              zip(linear[index], bounds[row["time"]], strict=True))
        for row in candidate["raw_observations"] for index, value in enumerate(row["values"])
    )
    return {
        "maximum_field_error_upper": format_q(max_field),
        "maximum_observation_error_upper": format_q(max_observation),
    }


def execute_affine_replacement(
    source_raw: bytes, adoption_raw: bytes, *, adopted_digest: str,
) -> tuple[dict[str, Any], dict[str, bytes]]:
    """Execute each pinned implementation and retain successful outputs and failures."""
    plan = _adoption(adoption_raw, adopted_digest, source_raw)
    source = decode(source_raw, SOURCE_LIMITS)
    require(type(source) is dict and type(source.get("observation_times")) is list
            and 0 < len(source["observation_times"]) <= MAX_OBSERVATION_TIMES,
            "AFFINE_REPLACEMENT_OBSERVATION_LIMIT")
    artifacts = {"source.json": source_raw, "adoption.json": adoption_raw}
    attempts = {}
    checked_outputs = {}
    for role, (module, execute, check) in ROUTES.items():
        name = role + ".json"
        attempt = {"callable": module.__name__ + "." + execute.__name__,
                   "implementation": module.IMPLEMENTATION,
                   "implementation_sha256": plan["implementation_sha256"][role],
                   "status": "FAILED", "diagnostic": None, "output": None, "verification": None}
        try:
            output = execute(deepcopy(source))
            artifacts[name] = canonical(output)
            attempt["output"] = {"path": name, "sha256": raw_digest(artifacts[name])}
            require(output.get("implementation") == module.IMPLEMENTATION, "PRODUCER_IMPLEMENTATION")
            verdict = check(source, output)
            attempt.update(status=verdict["status"], verification=verdict)
            checked_outputs[role] = output
        except VerificationError as error:
            attempt.update(status=error.status, diagnostic=error.code)
        except (KeyError, TypeError, ValueError, ArithmeticError) as error:
            attempt.update(status="FAILED", diagnostic=type(error).__name__)
        attempts[role] = attempt

    numerical = {}
    reference = checked_outputs.get("continuous-reference")
    stepped, closed = checked_outputs.get("stepped"), checked_outputs.get("closed-form")
    shared_witness = stepped is not None and closed is not None and (
        stepped["dynamics_witness"]["format"] == closed["dynamics_witness"]["format"]
        == multirate_coupling.MULTIRATE_FORMAT
    )
    exact_replacement = shared_witness and all(stepped[name] == closed[name] for name in (
        "dynamics_witness", "candidate_field", "trajectory", "raw_observations", "verification",
    ))
    if reference is not None:
        tail = rational(attempts["continuous-reference"]["verification"]["max_truncation_error"])
        for role, output in (("stepped", stepped), ("closed-form", closed)):
            if output is None:
                continue
            try:
                errors = _reference_errors(source, output, reference)
                within = (
                    tail < rational(plan["reference_tail_strictly_below"])
                    and rational(errors["maximum_field_error_upper"], 16384) <= rational(plan["maximum_field_error"])
                    and rational(errors["maximum_observation_error_upper"], 16384)
                    <= rational(plan["maximum_observation_error"])
                )
                canonical(errors)
                numerical[role] = {**errors, "within_adopted_tolerances": within}
            except VerificationError as error:
                numerical[role] = {"within_adopted_tolerances": False, "diagnostic": error.code}
    stable_code = implementation_inventory() == plan["implementation_sha256"]
    met = (stable_code and exact_replacement and len(numerical) == 2
           and all(row["status"] == "BOUND_VERIFIED" for row in attempts.values())
           and all(row["within_adopted_tolerances"] for row in numerical.values()))
    return {
        "format": REPORT_FORMAT,
        "adoption_sha256": adopted_digest,
        "source_sha256": plan["source_sha256"],
        "implementation_sha256": plan["implementation_sha256"],
        "implementation_cohort_stable": stable_code,
        "runtime": {"python": platform.python_version(), "platform": sys.platform, "machine": platform.machine()},
        "attempts": attempts,
        "shared_witness_contract": shared_witness,
        "exact_discrete_replacement": exact_replacement,
        "reference_comparison": numerical,
        "scope": {
            "kind": "bounded-source-bound-numerical-code-comparison",
            "shared_ancestry": ["same original source and continuous affine model",
                                "same readout chart and witness checker", "common exact-rational and JSON runtime"],
            "shared_discrete_ancestry": ["same macro and micro schedule", "same admitted split-step equations"],
        },
        "adopted_numerical_comparison_met": met,
        "native_profile_replay_established": False,
        "physical_validation_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }, artifacts


def _read_source(path: Path) -> bytes:
    with path.open("rb") as stream:
        return stream.read(SOURCE_LIMITS.bytes + 1)


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("adoption", type=Path)
    parser.add_argument("--adoption-digest", required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.output_dir.exists():
        parser.error("output directory already exists")
    report, artifacts = execute_affine_replacement(
        _read_source(args.source), _read_source(args.adoption), adopted_digest=args.adoption_digest,
    )
    report["command"] = [sys.executable, "-m", "scicert.evidence.affine_producer_replacement", *argv]
    args.output_dir.mkdir(parents=True)
    for name, raw in artifacts.items():
        (args.output_dir / name).write_bytes(raw)
    (args.output_dir / "report.json").write_bytes(canonical(report) + b"\n")
    return 0 if report["adopted_numerical_comparison_met"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
