"""Quantitative validation contracts with explicit empirical authority limits."""
from __future__ import annotations

import re
from fractions import Fraction
from typing import Any, Mapping

from ..core.errors import require
from ..numerics.rational import rational
from .observations import _attachment, _csv_record, verify_real_observation


def _fields(value: Any, names: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, "VALIDATION_FIELDS")
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def _covariance_definiteness(covariance: Any) -> str:
    """Check an exact symmetric rational matrix by LDLᵀ elimination, without inversion."""
    _, pivots = covariance_ldlt(covariance)
    return "positive-semidefinite-singular" if 0 in pivots else "positive-definite"


def covariance_ldlt(covariance):
    """Return unit lower-triangular L and diagonal D for a symmetric PSD matrix L D Lᵀ."""
    require(type(covariance) is list and covariance and
            all(type(row) is list and len(row) == len(covariance) for row in covariance),
            "COVARIANCE_SHAPE")
    matrix = [[rational(entry) for entry in row] for row in covariance]
    size = len(matrix)
    for i, row in enumerate(matrix):
        for j in range(size):
            require(row[j] == matrix[j][i], "COVARIANCE_SYMMETRY")
        require(row[i] >= 0, "COVARIANCE_POSITIVE")

    residual = [row.copy() for row in matrix]
    lower = [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]
    pivots = []
    for column in range(size):
        pivot = residual[column][column]
        require(pivot >= 0, "COVARIANCE_NOT_PSD")
        pivots.append(pivot)
        if pivot == 0:
            require(all(residual[row][column] == 0
                        for row in range(column + 1, size)), "COVARIANCE_NOT_PSD")
            continue
        for row in range(column + 1, size):
            multiplier = residual[row][column] / pivot
            lower[row][column] = multiplier
            for other in range(column + 1, size):
                residual[row][other] -= multiplier * residual[column][other]
    return lower, pivots


PIRT_MAX_ENTRIES = 64
PIRT_HIERARCHY_LEVELS = ("component", "subsystem", "system")


def evaluate_pirt_coverage(value: Any) -> dict[str, Any]:
    """Check bounded HIGH-importance PIRT coverage for one intended use.

    This conservative profile requires real component, subsystem and complete-
    system evidence for every HIGH-importance phenomenon whose knowledge is
    ADEQUATE. LIMITED/UNKNOWN knowledge and missing real levels remain explicit
    OPEN obligations. Synthetic evidence cannot discharge a level. The result
    is only a declared-coverage check: it establishes none of the ASCI layers.
    """
    value = _fields(value, {"format", "intended_use", "entries"})
    require(value["format"] == "scicert-pirt-coverage/0.1", "PIRT_COVERAGE_FORMAT")
    intended_use = _fields(value["intended_use"], {"id", "regime"})
    require(type(intended_use["id"]) is str and intended_use["id"] and
            type(intended_use["regime"]) is str and intended_use["regime"],
            "PIRT_INTENDED_USE")
    entries = value["entries"]
    require(type(entries) is list and 0 < len(entries) <= PIRT_MAX_ENTRIES,
            "PIRT_ENTRY_LIMIT")
    phenomena = set()
    missing = []
    high_count = 0
    for entry in entries:
        entry = _fields(entry, {
            "phenomenon", "regime", "importance", "knowledge",
            "rationale_digest", "evidence",
        })
        phenomenon = entry["phenomenon"]
        require(type(phenomenon) is str and phenomenon and phenomenon not in phenomena,
                "PIRT_PHENOMENON_IDENTITY")
        phenomena.add(phenomenon)
        require(entry["regime"] == intended_use["regime"], "PIRT_REGIME_BINDING")
        require(entry["importance"] in {"HIGH", "MEDIUM", "LOW"},
                "PIRT_IMPORTANCE")
        require(entry["knowledge"] in {"ADEQUATE", "LIMITED", "UNKNOWN"},
                "PIRT_KNOWLEDGE")
        _digest(entry["rationale_digest"], "PIRT_RATIONALE")
        evidence = entry["evidence"]
        require(type(evidence) is list and len(evidence) <= len(PIRT_HIERARCHY_LEVELS),
                "PIRT_EVIDENCE_LIMIT")
        real_levels = set()
        seen_levels = set()
        for item in evidence:
            item = _fields(item, {"level", "origin", "digest"})
            require(item["level"] in PIRT_HIERARCHY_LEVELS and
                    item["level"] not in seen_levels, "PIRT_HIERARCHY_EVIDENCE")
            seen_levels.add(item["level"])
            require(item["origin"] in {"real", "synthetic"}, "PIRT_EVIDENCE_ORIGIN")
            _digest(item["digest"], "PIRT_EVIDENCE_DIGEST")
            if item["origin"] == "real":
                real_levels.add(item["level"])
        if entry["importance"] != "HIGH":
            continue
        high_count += 1
        if entry["knowledge"] != "ADEQUATE":
            missing.append({
                "phenomenon": phenomenon,
                "reason": "KNOWLEDGE_NOT_ADEQUATE",
                "knowledge": entry["knowledge"],
            })
        for level in PIRT_HIERARCHY_LEVELS:
            if level not in real_levels:
                missing.append({
                    "phenomenon": phenomenon, "level": level,
                    "reason": "REAL_EVIDENCE_REQUIRED",
                })
    require(high_count > 0, "PIRT_NONVACUITY")
    return {
        "format": "scicert-pirt-coverage-witness/0.1",
        "status": "OPEN" if missing else "LOCAL_PIRT_COVERAGE_VERIFIED",
        "intended_use": intended_use["id"],
        "regime": intended_use["regime"],
        "pirt_phenomena": [entry["phenomenon"] for entry in entries],
        "pirt_entry_count": len(entries),
        "high_importance_entry_count": high_count,
        "required_hierarchy_levels": list(PIRT_HIERARCHY_LEVELS),
        "missing_evidence": missing,
        "code_verification": "NOT_ESTABLISHED",
        "solution_verification": "NOT_ESTABLISHED",
        "physical_validation": "NOT_ESTABLISHED",
        "intended_use_qualification": "NOT_ESTABLISHED",
    }


def evaluate_validation(value: Any) -> dict[str, Any]:
    value = _fields(value, {"format", "protocol", "pirt", "measurements", "world_analysis", "discrepancy", "scope", "review"})
    require(value["format"] == "scicert-quantitative-validation/0.1", "VALIDATION_FORMAT")
    protocol = _fields(value["protocol"], {"version", "intended_use", "threshold_digest", "adopted"})
    require(type(protocol["version"]) is str and protocol["version"], "PROTOCOL_VERSION")
    require(type(protocol["intended_use"]) is str and protocol["intended_use"], "INTENDED_USE")
    _digest(protocol["threshold_digest"], "UNREVIEWED_THRESHOLD")
    require(protocol["adopted"] is True, "PROTOCOL_NOT_ADOPTED")
    pirt = _fields(value["pirt"], {"hierarchy", "sensitivity_digest", "identifiability_digest"})
    require(type(pirt["hierarchy"]) is list and pirt["hierarchy"], "PIRT_HIERARCHY")
    require(len(set(pirt["hierarchy"])) == len(pirt["hierarchy"]), "PIRT_HIERARCHY")
    _digest(pirt["sensitivity_digest"], "SENSITIVITY_WITNESS")
    _digest(pirt["identifiability_digest"], "IDENTIFIABILITY_WITNESS")

    measurements = value["measurements"]
    require(type(measurements) is list and measurements, "REAL_MEASUREMENTS")
    identifiers, partitions, systematic = set(), {}, {}
    covariance_checks = []
    synthetic = False
    for measurement in measurements:
        measurement = _fields(measurement, {"id", "source_digest", "origin", "partition", "unit", "operator_digest", "covariance", "bias_groups", "censoring", "calibration_digest"})
        require(type(measurement["id"]) is str and measurement["id"] not in identifiers, "MEASUREMENT_IDENTITY")
        identifiers.add(measurement["id"])
        _digest(measurement["source_digest"], "MEASUREMENT_SOURCE")
        require(measurement["origin"] in {"real", "synthetic"}, "MEASUREMENT_ORIGIN")
        synthetic |= measurement["origin"] == "synthetic"
        require(measurement["partition"] in {"calibration", "validation", "replication"}, "VALIDATION_PARTITION")
        partitions.setdefault(measurement["id"], set()).add(measurement["partition"])
        require(type(measurement["unit"]) is list and len(measurement["unit"]) == 7, "MEASUREMENT_UNIT")
        _digest(measurement["operator_digest"], "MEASUREMENT_OPERATOR")
        definiteness = _covariance_definiteness(measurement["covariance"])
        covariance_checks.append({
            "measurement_id": measurement["id"], "definiteness": definiteness,
            "method": "exact-rational-symmetric-ldl/no-inverse/v1",
        })
        require(type(measurement["bias_groups"]) is list, "SHARED_BIAS")
        for group in measurement["bias_groups"]:
            systematic.setdefault(group, set()).add(measurement["partition"])
        require(measurement["censoring"] in {"none", "left", "right", "interval"}, "CENSORING_SEMANTICS")
        _digest(measurement["calibration_digest"], "MEASUREMENT_CALIBRATION")
    validation = [entry for entry in measurements if entry["partition"] == "validation"]
    calibration = [entry for entry in measurements if entry["partition"] == "calibration"]
    require(validation and calibration, "HELD_OUT_PARTITIONS")
    require(not {entry["id"] for entry in validation}.intersection(entry["id"] for entry in calibration), "CALIBRATION_VALIDATION_LEAKAGE")
    for groups in systematic.values():
        require(not ({"calibration", "validation"} <= groups), "SHARED_SYSTEMATIC_ERROR")

    world = _fields(value["world_analysis"], {"status", "nonvacuity_digest", "compatibility_digest"})
    require(world["status"] in {"compatible", "contradictory", "unknown"}, "WORLD_STATUS")
    _digest(world["nonvacuity_digest"], "EMPTY_WORLD")
    _digest(world["compatibility_digest"], "WORLD_COMPATIBILITY")
    discrepancy = _fields(value["discrepancy"], {"method", "bound", "threshold"})
    require(type(discrepancy["method"]) is str and discrepancy["method"], "DISCREPANCY_METHOD")
    bound, threshold = rational(discrepancy["bound"]), rational(discrepancy["threshold"])
    require(bound >= 0 and threshold >= 0, "DISCREPANCY_BOUND")
    scope = _fields(value["scope"], {"regimes", "observed_regimes", "transport_warrant"})
    require(type(scope["regimes"]) is list and type(scope["observed_regimes"]) is list, "VALIDATION_SCOPE")
    extrapolates = not set(scope["regimes"]) <= set(scope["observed_regimes"])
    if extrapolates:
        _digest(scope["transport_warrant"], "UNSUPPORTED_EXTRAPOLATION")
    else:
        require(scope["transport_warrant"] is None, "UNNECESSARY_TRANSPORT")
    review = _fields(value["review"], {"domain_attestation", "independent", "decision"})
    _digest(review["domain_attestation"], "DOMAIN_REVIEW")
    require(review["independent"] is True, "DOMAIN_REVIEW_INDEPENDENCE")
    require(review["decision"] in {"accept", "reject"}, "DOMAIN_DECISION")
    status = "LOCAL_DECISION_VERIFIED"
    if world["status"] == "contradictory" or review["decision"] == "reject" or bound > threshold:
        status = "REJECTED"
    elif world["status"] == "unknown" or synthetic:
        status = "OPEN"
    return {
        "status": status,
        "mathematical_result": "measurement-and-discrepancy-contract-only",
        "empirical_decision": status,
        "physical_qualification": "NOT_ESTABLISHED",
        "synthetic_evidence_only": synthetic,
        "held_out_measurement_count": len(validation),
        "covariance_checks": covariance_checks,
        "extrapolation_warrant_required": extrapolates,
    }


def _check_original_partitions(witnesses, attachments, *, require_calibration_fit=False):
    """Keep fitted and held-out original CSV records in disjoint partitions."""
    sources, locations = {}, {}

    def row_identity(digest, key_column, key):
        location = (digest, key_column, key)
        if location not in locations:
            if digest not in sources:
                sources[digest] = _attachment(attachments, digest, "MEASUREMENT_SOURCE_ATTACHMENT_REQUIRED")
            _, _, index = _csv_record(sources[digest], {"row_key_column": key_column, "row_key": key})
            locations[location] = (digest, index)
        return locations[location]

    partitions, series = {}, {}
    declared_fit, observed_fit = {}, {}
    held_out_rows = set()
    for witness in witnesses:
        locator = witness["source_locator"]
        row = row_identity(witness["source_digest"], locator["row_key_column"], locator["row_key"])
        partition = witness["partition"]
        require(partitions.setdefault(row, partition) == partition
                and series.setdefault(witness["series"], partition) == partition,
                "CALIBRATION_VALIDATION_LEAKAGE")
        if partition != "calibration":
            held_out_rows.add(row)

        row_keys = witness["calibration_row_keys"]
        require(bool(row_keys) or not require_calibration_fit, "MEASUREMENT_CALIBRATION_BINDING")
        if row_keys:
            digest = witness["calibration_digest"]
            if digest not in declared_fit:
                declared_fit[digest] = {
                    row_identity(witness["calibration_source_digest"], witness["calibration_row_key_column"], key)
                    for key in row_keys
                }
            if partition == "calibration":
                observed_fit.setdefault(digest, set()).add(row)

    for digest, rows in declared_fit.items():
        require(observed_fit.get(digest, set()) == rows, "CALIBRATION_PARTITION_BINDING")
        require(rows.isdisjoint(held_out_rows), "CALIBRATION_VALIDATION_LEAKAGE")
    return bool(declared_fit) and all(row["calibration_row_keys"] for row in witnesses)


def evaluate_real_validation(
    value: Any, *, attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Evaluate held-out real observations with byte-bound measurement semantics.

    This composes the established validation contract with recomputed observation
    values and operators. The discrepancy bound is the largest held-out excess
    beyond measurement, structural-discrepancy and tolerance allowances. Public
    calibration/0.2 records also bind the complete fit set to calibration rows.
    """
    value = _fields(value, {
        "format", "protocol", "pirt", "observations", "world_analysis",
        "discrepancy", "scope", "review",
    })
    require(value["format"] == "scicert-real-quantitative-validation/0.1",
            "VALIDATION_FORMAT")
    observations = value["observations"]
    require(type(observations) is list and observations, "REAL_MEASUREMENTS")
    require(all(type(observation) is dict and
                observation.get("format") != "scicert-public-observation/0.2"
                for observation in observations), "INTERVAL_VALIDATION_REQUIRED")
    witnesses = [verify_real_observation(observation, attachments=attachments)
                 for observation in observations]
    held_out = [witness for witness in witnesses if witness["partition"] == "validation"]
    require(held_out, "HELD_OUT_PARTITIONS")

    source_bound_calibration = _check_original_partitions(witnesses, attachments)

    excesses = [max(rational(witness["absolute_discrepancy"]) -
                    rational(witness["total_allowance"]), rational("0/1"))
                for witness in held_out]
    held_out_bound = max(excesses)
    discrepancy = value["discrepancy"]
    require(type(discrepancy) is dict and
            discrepancy.get("method") == "held-out-excess-error/v1",
            "DISCREPANCY_METHOD")
    require(rational(discrepancy.get("bound")) == held_out_bound,
            "DISCREPANCY_BINDING")

    measurements = [{
        "id": witness["id"],
        "source_digest": witness["source_digest"],
        "origin": witness["origin"],
        "partition": witness["partition"],
        "unit": witness["unit"],
        "operator_digest": witness["operator_digest"],
        "covariance": witness["covariance"],
        "bias_groups": witness["bias_groups"],
        "censoring": witness["censoring"],
        "calibration_digest": witness["calibration_digest"],
    } for witness in witnesses]
    base = evaluate_validation({
        "format": "scicert-quantitative-validation/0.1",
        "protocol": value["protocol"],
        "pirt": value["pirt"],
        "measurements": measurements,
        "world_analysis": value["world_analysis"],
        "discrepancy": discrepancy,
        "scope": value["scope"],
        "review": value["review"],
    })
    return {
        **base,
        "format": "scicert-real-quantitative-validation-witness/0.1",
        "evidence_binding": "original-observation/operator/calibration-bytes-verified",
        "real_observation_count": len(witnesses),
        "observation_records": witnesses,
        "held_out_excess_bound": discrepancy["bound"],
        "source_bound_observations": all(
            witness.get("source_adapter") == "scicert-public-observation/0.1"
            for witness in witnesses),
        "source_bound_calibration": source_bound_calibration,
        "calibration_fit": "recomputed-from-original-cells" if source_bound_calibration
                           else "adopted-record-only",
        "publisher_authenticated": False,
        "physical_qualification": "NOT_ESTABLISHED",
    }


def evaluate_interval_validation(
    value: Any, *, attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Evaluate finite censoring brackets without imputing missing observations.

    Rowwise absolute-discrepancy intervals are reduced by the declared allowance
    and aggregated by a worst-row interval envelope. Missing held-out rows never
    contribute agreement or bounds and make the empirical decision OPEN.
    """
    value = _fields(value, {
        "format", "protocol", "pirt", "observations", "world_analysis",
        "discrepancy", "scope", "review",
    })
    require(value["format"] == "scicert-interval-quantitative-validation/0.1",
            "VALIDATION_FORMAT")
    observations = value["observations"]
    require(type(observations) is list and observations, "REAL_MEASUREMENTS")
    require(all(type(observation) is dict and
                observation.get("format") == "scicert-public-observation/0.2"
                for observation in observations), "INTERVAL_OBSERVATION_REQUIRED")
    witnesses = [verify_real_observation(observation, attachments=attachments)
                 for observation in observations]
    held_out = [witness for witness in witnesses if witness["partition"] == "validation"]
    require(held_out, "HELD_OUT_PARTITIONS")

    _check_original_partitions(witnesses, attachments, require_calibration_fit=True)

    discrepancy = _fields(value["discrepancy"], {"method", "lower", "upper", "threshold"})
    require(discrepancy["method"] == "held-out-interval-excess-error/v1",
            "DISCREPANCY_METHOD")
    threshold = rational(discrepancy["threshold"])
    require(threshold >= 0, "DISCREPANCY_BOUND")
    missing = [witness for witness in held_out if witness["identification_mode"] == "unresolved"]
    evaluable = [witness for witness in held_out if witness["identification_mode"] != "unresolved"]
    if evaluable:
        lower = max(max(rational(witness["absolute_discrepancy_lower"]) -
                        rational(witness["total_allowance"]), rational("0/1"))
                    for witness in evaluable)
        upper = max(max(rational(witness["absolute_discrepancy_upper"]) -
                        rational(witness["total_allowance"]), rational("0/1"))
                    for witness in evaluable)
        require(rational(discrepancy["lower"]) == lower and
                rational(discrepancy["upper"]) == upper, "DISCREPANCY_BINDING")
        interval = [discrepancy["lower"], discrepancy["upper"]]
        base_bound = discrepancy["upper"]
    else:
        lower = upper = None
        require(discrepancy["lower"] is None and discrepancy["upper"] is None,
                "DISCREPANCY_BINDING")
        interval = None
        base_bound = "0/1"

    measurements = [{
        "id": witness["id"], "source_digest": witness["source_digest"],
        "origin": witness["origin"], "partition": witness["partition"],
        "unit": witness["unit"], "operator_digest": witness["operator_digest"],
        "covariance": witness["covariance"], "bias_groups": witness["bias_groups"],
        "censoring": witness["censoring"], "calibration_digest": witness["calibration_digest"],
    } for witness in witnesses]
    base = evaluate_validation({
        "format": "scicert-quantitative-validation/0.1",
        "protocol": value["protocol"], "pirt": value["pirt"],
        "measurements": measurements, "world_analysis": value["world_analysis"],
        "discrepancy": {"method": discrepancy["method"], "bound": base_bound,
                        "threshold": discrepancy["threshold"]},
        "scope": value["scope"], "review": value["review"],
    })
    definite_excess = lower is not None and lower > threshold
    hard_rejection = (value["world_analysis"]["status"] == "contradictory" or
                      value["review"]["decision"] == "reject" or definite_excess)
    if hard_rejection:
        status = "REJECTED"
    elif missing or not evaluable or base["status"] == "OPEN" or upper > threshold:
        status = "OPEN"
    else:
        status = "LOCAL_DECISION_VERIFIED"
    if missing or not evaluable:
        identification_mode = "unresolved"
    elif any(witness["identification_mode"] == "set-valued" for witness in held_out) or lower != upper:
        identification_mode = "set-valued"
    else:
        identification_mode = "point"
    return {
        **base,
        "status": status,
        "empirical_decision": status,
        "format": "scicert-interval-quantitative-validation-witness/0.1",
        "mathematical_result": "interval-observation-discrepancy-contract-only",
        "evidence_binding": "original-bracket/operator/calibration-bytes-verified",
        "real_observation_count": len(witnesses),
        "observation_records": witnesses,
        "held_out_excess_interval": interval,
        "discrepancy_threshold": discrepancy["threshold"],
        "evaluable_held_out_count": len(evaluable),
        "censored_held_out_count": sum(
            witness["identification_mode"] == "set-valued" for witness in held_out),
        "missing_held_out_count": len(missing),
        "identified_mode": identification_mode,
        "missingness_assumption": "UNASSESSED_MISSING_HELD_OUT_ROWS_FORCE_OPEN",
        "source_bound_observations": True,
        "source_bound_calibration": True,
        "calibration_fit": "recomputed-from-exact-original-cells",
        "publisher_authenticated": False,
        "physical_qualification": "NOT_ESTABLISHED",
    }


def replay_native_validation(
    packet: bytes, *, installation: Any, proof_source: Any = None, budget: Any = None,
) -> dict[str, Any]:
    """Replay the bounded basic certificate from its original serialized bytes.

    This entry point does not authenticate the declared measurement/review
    payloads and never upgrades synthetic consistency or local agreement to
    empirical adequacy or physical qualification.
    """
    from ..core.quantitative_validation_kernel import replay_quantitative_validation
    return replay_quantitative_validation(
        packet, installation, proof_source=proof_source, budget=budget)
