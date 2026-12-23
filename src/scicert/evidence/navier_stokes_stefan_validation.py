"""Joint PDE, Lean-evidence, ensemble-UQ and empirical-agreement verification.

The final gate is deliberately narrower than physical truth: it certifies exact
arithmetic and agreement at declared observations under explicit uncertainty
and discrepancy premises. Synthetic observations can never pass the real gate.
"""
from __future__ import annotations

import csv
import hashlib
import io
from fractions import Fraction
from importlib.resources import files
from pathlib import Path
from typing import Any, Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.navier_stokes_stefan_certificates import _polynomial, verify_navier_stokes_stefan
from ..numerics.rational import format_q, rational


FORMAT = "scicert-navier-stokes-stefan-real-verification/0.1"
MODULE = "SciCert.Flooding.NavierStokesStefan"
AUDITS = {
    "SystemCertificate.sound",
    "ObservationCertificate.sound",
    "AcceptanceCertificate.sound",
}
CHANNELS = ("distribution", "sampling", "discretization", "solver", "surrogate", "numerical")
QOIS = ("temperature", "pressure", "liquid_fraction", "velocity_x", "velocity_y", "velocity_z")


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and len(value) == 71 and value.startswith("sha256:") and
            all(character in "0123456789abcdef" for character in value[7:]), code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def candidate_set_digest(candidates: list[Any]) -> str:
    return raw_digest(canonical(candidates))


def observation_tolerance_digest(observations: list[Any]) -> str:
    return raw_digest(canonical({entry["id"]: entry["tolerance"] for entry in observations}))


def protocol_identity_digest(protocol: Any) -> str:
    return raw_digest(canonical({key: protocol[key] for key in
                                ("version", "intended_use", "tolerance_digest")}))


def _evidence_sources(value: Any, attachments: Mapping[str, bytes] | None) -> tuple[dict[str, Any], dict[str, bytes]]:
    """Bind retained publisher bytes; URLs are provenance, not a network fetch."""
    value = _fields(value, {"sources"}, "NS_REAL_EVIDENCE_FIELDS")
    require(type(value["sources"]) is list, "NS_REAL_SOURCE_LIST")
    sources, raw_sources = {}, {}
    for source in value["sources"]:
        source = _fields(source, {
            "digest", "role", "publisher", "persistent_id", "version", "url",
            "filename", "media_type", "format", "bytes", "retrieved_at",
            "license", "publisher_md5",
        }, "NS_REAL_SOURCE_FIELDS")
        digest = _digest(source["digest"], "NS_REAL_SOURCE_DIGEST")
        require(digest not in sources, "NS_REAL_SOURCE_IDENTITY")
        require(source["role"] in {"observations", "calibration", "independent-review", "metadata"},
                "NS_REAL_SOURCE_ROLE")
        require(source["format"] in {"csv", "pdf", "json"}, "NS_REAL_SOURCE_FORMAT")
        require(all(type(source[key]) is str and source[key] for key in
                    ("publisher", "persistent_id", "version", "filename", "media_type",
                     "retrieved_at", "license")), "NS_REAL_SOURCE_PROVENANCE")
        require(type(source["url"]) is str and source["url"].startswith("https://") and
                not any(character.isspace() for character in source["url"]),
                "NS_REAL_SOURCE_URL")
        require(Path(source["filename"]).name == source["filename"], "NS_REAL_SOURCE_FILENAME")
        require(type(source["bytes"]) is int and source["bytes"] > 0, "NS_REAL_SOURCE_SIZE")
        md5 = source["publisher_md5"]
        require(md5 is None or (type(md5) is str and len(md5) == 32 and
                all(character in "0123456789abcdef" for character in md5)),
                "NS_REAL_SOURCE_MD5")
        require(isinstance(attachments, Mapping), "NS_REAL_SOURCE_ATTACHMENTS_REQUIRED")
        raw = attachments.get(digest)
        require(type(raw) is bytes, "NS_REAL_SOURCE_ATTACHMENT_REQUIRED")
        require(raw_digest(raw) == digest and len(raw) == source["bytes"],
                "NS_REAL_SOURCE_BYTE_BINDING")
        require(md5 is None or hashlib.md5(raw).hexdigest() == md5,
                "NS_REAL_SOURCE_PUBLISHER_CHECKSUM")
        sources[digest], raw_sources[digest] = source, raw
    return sources, raw_sources


def _csv_cell(source: Any, raw: bytes, locator: Any) -> Fraction:
    """Decode one unique original CSV cell without changing its exact value."""
    require(source["format"] == "csv" and source["role"] == "observations",
            "NS_REAL_OBSERVATION_SOURCE_ROLE")
    locator = _fields(locator, {"row_key_column", "row_key", "column"},
                      "NS_REAL_SOURCE_LOCATOR_FIELDS")
    require(all(type(locator[key]) is str and locator[key] for key in locator),
            "NS_REAL_SOURCE_LOCATOR")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise VerificationError("NS_REAL_SOURCE_UTF8") from error
    require(not text.startswith("\ufeff"), "NS_REAL_SOURCE_UTF8")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    require(reader.fieldnames is not None and
            len(reader.fieldnames) == len(set(reader.fieldnames)) and
            locator["row_key_column"] in reader.fieldnames and locator["column"] in reader.fieldnames,
            "NS_REAL_SOURCE_COLUMNS")
    rows = [row for row in reader if row.get(locator["row_key_column"]) == locator["row_key"]]
    require(len(rows) == 1, "NS_REAL_SOURCE_ROW")
    cell = rows[0].get(locator["column"])
    require(type(cell) is str and cell.count(".") == 1 and
            cell.removeprefix("-").replace(".", "").isdigit(),
            "NS_REAL_SOURCE_CELL")
    return Fraction(cell)


def _evaluate(polynomial: Any, coordinate: tuple[Fraction, ...], budget: Budget) -> Fraction:
    result = Fraction(0)
    for powers, coefficient in polynomial.items():
        budget.tick()
        term = coefficient
        for axis, power in enumerate(powers):
            term *= coordinate[axis] ** power
        result = budget.fraction(result + term)
    return result


def _kernel_evidence(value: Any, candidates: list[Any]) -> None:
    value = _fields(value, {
        "module", "accepted", "source_sha256", "axioms", "environment_digest",
        "candidate_set_sha256", "named_axiom_audits",
    }, "NS_REAL_KERNEL_FIELDS")
    require(value["module"] == MODULE and value["accepted"] is True, "NS_REAL_LEAN_REQUIRED")
    _digest(value["environment_digest"], "NS_REAL_ENVIRONMENT_DIGEST")
    require(value["candidate_set_sha256"] == candidate_set_digest(candidates),
            "NS_REAL_KERNEL_CANDIDATE_BINDING")
    source = Path(str(files("scicert.proofs"))) / "SciCert/Flooding/NavierStokesStefan.lean"
    require(value["source_sha256"] == raw_digest(source.read_bytes()), "NS_REAL_KERNEL_STALE_SOURCE")
    require(type(value["axioms"]) is list and
            set(value["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
            "NS_REAL_AXIOM_POLICY")
    require(type(value["named_axiom_audits"]) is list and
            set(value["named_axiom_audits"]) == AUDITS and
            len(value["named_axiom_audits"]) == len(AUDITS), "NS_REAL_NAMED_AXIOM_AUDIT")


def verify_real_verification(
    value: Any, *, budget: Budget | None = None,
    attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Public verification always binds real observations to original CSV cells."""
    return _verify_real_verification(value, budget=budget, attachments=attachments)


def _verify_host_revalidated_real_verification(
    value: Any, typed_observations: list[dict[str, Any]], *,
    budget: Budget | None = None,
    attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """W52-only reuse of an already host-revalidated typed observation bundle."""
    return _verify_real_verification(
        value, budget=budget, attachments=attachments,
        _host_revalidated_observations=typed_observations,
    )


def _verify_real_verification(
    value: Any, *, budget: Budget | None = None,
    attachments: Mapping[str, bytes] | None = None,
    _host_revalidated_observations: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    budget = budget or Budget()
    value = _fields(value, {"format", "uq", "observations", "protocol", "kernel", "evidence"},
                    "NS_REAL_FIELDS")
    require(value["format"] == FORMAT, "NS_REAL_FORMAT")
    sources, raw_sources = _evidence_sources(value["evidence"], attachments)
    uq = _fields(value["uq"], {"input_law_digest", "scenarios"}, "NS_REAL_UQ_FIELDS")
    _digest(uq["input_law_digest"], "NS_REAL_INPUT_LAW")
    scenarios = uq["scenarios"]
    require(type(scenarios) is list and 0 < len(scenarios) <= 100, "NS_REAL_SCENARIO_LIMIT")
    candidates = [scenario.get("candidate") if type(scenario) is dict else None
                  for scenario in scenarios]
    _kernel_evidence(value["kernel"], candidates)

    observations = value["observations"]
    require(type(observations) is list and 0 < len(observations) <= 10000,
            "NS_REAL_OBSERVATION_LIMIT")
    require(
        _host_revalidated_observations is None
        or (type(_host_revalidated_observations) is list
            and len(_host_revalidated_observations) == len(observations)),
        "NS_REAL_HOST_OBSERVATION_BINDING",
    )
    parsed_observations = []
    identifiers, series = set(), {}
    bias_partitions = {}
    for observation_index, observation in enumerate(observations):
        budget.tick()
        observation = _fields(observation, {
            "id", "series", "origin", "partition", "source_digest", "source_locator",
            "calibration_digest", "bias_groups", "unit", "coordinate", "qoi", "scale",
            "offset", "value", "measurement_uncertainty", "structural_discrepancy", "tolerance",
        }, "NS_REAL_OBSERVATION_FIELDS")
        require(type(observation["id"]) is str and observation["id"] and
                observation["id"] not in identifiers, "NS_REAL_OBSERVATION_IDENTITY")
        identifiers.add(observation["id"])
        require(type(observation["series"]) is str and observation["series"],
                "NS_REAL_SERIES_IDENTITY")
        require(observation["partition"] in {"calibration", "validation"},
                "NS_REAL_PARTITION")
        require(observation["series"] not in series or
                series[observation["series"]] == observation["partition"],
                "NS_REAL_PARTITION_LEAKAGE")
        series[observation["series"]] = observation["partition"]
        require(observation["origin"] in {"real", "synthetic"}, "NS_REAL_OBSERVATION_ORIGIN")
        _digest(observation["source_digest"], "NS_REAL_OBSERVATION_SOURCE")
        _digest(observation["calibration_digest"], "NS_REAL_OBSERVATION_CALIBRATION")
        require(type(observation["unit"]) is str and observation["unit"], "NS_REAL_OBSERVATION_UNIT")
        require(type(observation["bias_groups"]) is list and
                all(type(group) is str and group for group in observation["bias_groups"]),
                "NS_REAL_BIAS_GROUPS")
        for group in observation["bias_groups"]:
            require(group not in bias_partitions or
                    bias_partitions[group] == observation["partition"],
                    "NS_REAL_SHARED_SYSTEMATIC_ERROR")
            bias_partitions[group] = observation["partition"]
        coordinate = observation["coordinate"]
        require(type(coordinate) is list and len(coordinate) == 4, "NS_REAL_COORDINATE")
        coordinate = tuple(rational(entry) for entry in coordinate)
        require(all(0 <= entry <= 1 for entry in coordinate), "NS_REAL_COORDINATE_RANGE")
        require(observation["qoi"] in QOIS, "NS_REAL_QOI")
        scale = rational(observation["scale"])
        require(scale != 0, "NS_REAL_OBSERVATION_SCALE")
        parsed = {
            **observation,
            "coordinate": coordinate,
            "scale": scale,
            "offset": rational(observation["offset"]),
            "value": rational(observation["value"]),
            "measurement_uncertainty": _nonnegative(
                observation["measurement_uncertainty"], "NS_REAL_MEASUREMENT_UNCERTAINTY"),
            "tolerance": _nonnegative(observation["tolerance"], "NS_REAL_TOLERANCE"),
        }
        if observation["origin"] == "real":
            source = sources.get(observation["source_digest"])
            calibration = sources.get(observation["calibration_digest"])
            require(source is not None, "NS_REAL_OBSERVATION_SOURCE_UNREGISTERED")
            require(calibration is not None and calibration["role"] == "calibration",
                    "NS_REAL_CALIBRATION_SOURCE_ROLE")
            if _host_revalidated_observations is None:
                require(_csv_cell(source, raw_sources[observation["source_digest"]],
                                  observation["source_locator"]) == parsed["value"],
                        "NS_REAL_OBSERVATION_VALUE_BINDING")
            else:
                typed = _host_revalidated_observations[observation_index]
                require(
                    type(typed) is dict
                    and typed.get("id") == observation["id"]
                    and typed.get("series") == observation["series"]
                    and typed.get("origin") == "real"
                    and typed.get("source_digest") == observation["source_digest"]
                    and typed.get("source_locator") == observation["source_locator"]
                    and typed.get("value") == observation["value"],
                    "NS_REAL_HOST_OBSERVATION_BINDING",
                )
        else:
            require(observation["source_locator"] is None, "NS_REAL_SYNTHETIC_SOURCE_LOCATOR")
        discrepancy = _fields(observation["structural_discrepancy"], {"bound", "basis_digest"},
                              "NS_REAL_DISCREPANCY_FIELDS")
        parsed["structural_bound"] = _nonnegative(discrepancy["bound"], "NS_REAL_DISCREPANCY_BOUND")
        _digest(discrepancy["basis_digest"], "NS_REAL_DISCREPANCY_BASIS")
        parsed_observations.append(parsed)
    partitions = {entry["partition"] for entry in parsed_observations}
    require(partitions == {"calibration", "validation"}, "NS_REAL_HELD_OUT_PARTITIONS")
    calibration_series = {entry["series"] for entry in parsed_observations
                          if entry["partition"] == "calibration"}
    validation_series = {entry["series"] for entry in parsed_observations
                         if entry["partition"] == "validation"}
    require(not calibration_series & validation_series, "NS_REAL_PARTITION_LEAKAGE")

    protocol = _fields(value["protocol"], {
        "version", "intended_use", "adopted", "tolerance_digest",
        "independent_review_digest", "review_decision",
    }, "NS_REAL_PROTOCOL_FIELDS")
    require(type(protocol["version"]) is str and protocol["version"] and
            type(protocol["intended_use"]) is str and protocol["intended_use"],
            "NS_REAL_PROTOCOL_IDENTITY")
    require(protocol["adopted"] is True, "NS_REAL_PROTOCOL_NOT_ADOPTED")
    require(protocol["tolerance_digest"] == observation_tolerance_digest(observations),
            "NS_REAL_TOLERANCE_BINDING")
    decision = protocol["review_decision"]
    require(decision in {"accept", "reject", "pending"}, "NS_REAL_REVIEW_DECISION")
    if decision == "pending":
        require(protocol["independent_review_digest"] is None, "NS_REAL_REVIEW_PENDING_EVIDENCE")
    else:
        review_digest = _digest(protocol["independent_review_digest"], "NS_REAL_INDEPENDENT_REVIEW")
        if any(observation["origin"] == "real" for observation in observations):
            review = sources.get(review_digest)
            require(review is not None and review["role"] == "independent-review" and
                    review["format"] == "json", "NS_REAL_REVIEW_SOURCE_ROLE")
            record = _fields(decode(raw_sources[review_digest]), {
                "decision", "protocol_digest", "reviewer", "independent", "reviewed_at",
            }, "NS_REAL_REVIEW_RECORD_FIELDS")
            require(record["decision"] == decision and
                    record["protocol_digest"] == protocol_identity_digest(protocol) and
                    record["independent"] is True and
                    type(record["reviewer"]) is str and record["reviewer"] and
                    type(record["reviewed_at"]) is str and record["reviewed_at"],
                    "NS_REAL_REVIEW_RECORD_BINDING")

    parsed_scenarios = []
    weight_total = Fraction(0)
    for scenario in scenarios:
        scenario = _fields(scenario, {"weight", "candidate", "error_bounds", "basis_digest"},
                           "NS_REAL_SCENARIO_FIELDS")
        weight = rational(scenario["weight"])
        require(weight > 0, "NS_REAL_SCENARIO_WEIGHT")
        weight_total += weight
        _digest(scenario["basis_digest"], "NS_REAL_SCENARIO_BASIS")
        numerical = verify_navier_stokes_stefan(scenario["candidate"], budget=budget)
        require(numerical["classical_solution_verified"], "NS_REAL_SCENARIO_PDE_REQUIRED")
        error_bounds = scenario["error_bounds"]
        require(type(error_bounds) is dict and set(error_bounds) == set(CHANNELS),
                "NS_REAL_UQ_CHANNEL_COVERAGE")
        error_total = Fraction(0)
        for channel in CHANNELS:
            bound = _fields(error_bounds[channel], {"bound", "basis_digest"},
                            "NS_REAL_UQ_CHANNEL_FIELDS")
            error_total += _nonnegative(bound["bound"], "NS_REAL_UQ_CHANNEL_BOUND")
            _digest(bound["basis_digest"], "NS_REAL_UQ_CHANNEL_BASIS")
        fields = scenario["candidate"]["fields"]
        polynomials = {
            "temperature": _polynomial(fields["temperature"], budget),
            "pressure": _polynomial(fields["pressure"], budget),
            "liquid_fraction": _polynomial(fields["liquid_fraction"], budget),
            **{f"velocity_{axis}": polynomial for axis, polynomial in zip(
                ("x", "y", "z"), [_polynomial(entry, budget) for entry in fields["velocity"]])},
        }
        parsed_scenarios.append({
            "weight": weight, "uncertainty": error_total,
            "polynomials": polynomials, "numerical": numerical,
        })
    require(weight_total == 1, "NS_REAL_PROBABILITY_NORMALIZATION")

    prediction_records = []
    synthetic = False
    all_agree = True
    validation_count = validation_agreements = 0
    for observation in parsed_observations:
        predictions = []
        predictive_mean = Fraction(0)
        uncertainty = Fraction(0)
        for scenario in parsed_scenarios:
            normalized = _evaluate(scenario["polynomials"][observation["qoi"]],
                                   observation["coordinate"], budget)
            prediction = observation["scale"] * normalized + observation["offset"]
            predictions.append(prediction)
            predictive_mean += scenario["weight"] * prediction
            uncertainty += scenario["weight"] * scenario["uncertainty"] * abs(observation["scale"])
        discrepancy = abs(observation["value"] - predictive_mean)
        allowance = (uncertainty + observation["measurement_uncertainty"] +
                     observation["structural_bound"] + observation["tolerance"])
        agreement = discrepancy <= allowance
        all_agree &= agreement
        synthetic |= observation["origin"] == "synthetic"
        if observation["partition"] == "validation":
            validation_count += 1
            validation_agreements += int(agreement)
        prediction_records.append({
            "id": observation["id"], "partition": observation["partition"],
            "origin": observation["origin"], "qoi": observation["qoi"],
            "scenario_predictions": [format_q(entry) for entry in predictions],
            "predictive_mean": format_q(predictive_mean),
            "observed_value": format_q(observation["value"]),
            "absolute_discrepancy": format_q(discrepancy),
            "uq_error_allowance": format_q(uncertainty),
            "measurement_uncertainty": format_q(observation["measurement_uncertainty"]),
            "structural_discrepancy_bound": format_q(observation["structural_bound"]),
            "tolerance": format_q(observation["tolerance"]),
            "total_allowance": format_q(allowance),
            "agreement": agreement,
        })

    if not all_agree or protocol["review_decision"] == "reject":
        status = "REJECTED"
    elif synthetic:
        status = "SYNTHETIC_VALIDATION_ONLY"
    elif protocol["review_decision"] == "pending":
        status = "OPEN"
    else:
        status = "REAL_VERIFICATION_PASSED"
    passed = status == "REAL_VERIFICATION_PASSED"
    return {
        "status": status,
        "real_verification_passed": passed,
        "pde_verified": True,
        "lean_checked": True,
        "uq_arithmetic_verified": True,
        "empirical_agreement": all_agree,
        "review_status": protocol["review_decision"],
        "real_observation_count": sum(entry["origin"] == "real" for entry in parsed_observations),
        "authenticated_source_count": len(sources),
        "authenticated_source_bytes": sum(len(raw) for raw in raw_sources.values()),
        "physical_validation": (
            "ESTABLISHED_ONLY_FOR_DECLARED_OBSERVATIONS_AND_ASSUMPTIONS" if passed
            else "NOT_ESTABLISHED"),
        "synthetic_evidence_only": synthetic,
        "held_out_observation_count": validation_count,
        "held_out_agreement_count": validation_agreements,
        "candidate_set_sha256": candidate_set_digest(candidates),
        "scenario_count": len(parsed_scenarios),
        "predictions": prediction_records,
        "scope": "Joint exact-PDE, externally replayed Lean-evidence, finite-ensemble UQ arithmetic and observation-agreement certificate. A real pass is limited to the declared observations, adopted tolerances, uncertainty bounds, discrepancy premises and intended use. It is not a universal climate model or inundation-map validation.",
        "uq_scope": "Weighted scenario means with conservative propagated error allowances. This is not posterior convergence or distribution-free coverage for an unmodelled continuous law.",
        "kernel_scope": "Lean compilation and named-axiom evidence are bound to this candidate set and owned source hash. Per-input polynomial evaluation and original-byte CSV decoding remain Python-checked.",
        "evidence_scope": "Real observations are bound to retained source bytes, publisher checksums and unique CSV cells. Offline replay does not independently authenticate the publisher or replace domain review.",
    }
