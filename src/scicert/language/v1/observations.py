"""Typed acquisition semantics with deterministic raw-to-observation replay.

This bounded host API does not add an empirical or proof authority.  Original
CSV cells and affine transformations are checked here; empirical observations
and validation decisions are then recomputed by the existing evidence
verifiers.  A dataset has one unit/frame/time/sample-support context, finite
censoring brackets, scalar positive covariance, and exactly two point
calibration records.  Missing values remain unresolved throughout.
"""
from __future__ import annotations

import csv
from dataclasses import dataclass
from fractions import Fraction
import io
import re
from types import MappingProxyType
from typing import Any, Mapping

from ...core.codec import canonical, digest, raw_digest
from ...core.errors import require
from ...core.temporal_frames import ProperTimeModel, TemporalSupport, temporal_support
from ...core.types import unit_type
from ...evidence.observations import verify_real_observation
from ...evidence.quantitative_validation import evaluate_interval_validation
from ...numerics.rational import format_q, rational


FORMAT = "scicert-language-observation-semantics/1"
MAX_RECORDS = 4096
MAX_LINEAGE_STEPS = 64
MAX_SOURCE_BYTES = 16_000_000
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_DECIMAL_CELL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]{1,4}))?\Z")
_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_.:/-]{0,127}\Z")
AUTHORITY = MappingProxyType({
    "formal_proof_established": False,
    "empirical_qualification_established": False,
    "physical_qualification_established": False,
    "scientific_qualification_established": False,
    "publisher_authenticated": False,
    "physical_independence_proved": False,
})


def _identifier(value: Any, code: str = "OBSERVATION_IDENTIFIER") -> str:
    require(type(value) is str and _IDENTIFIER.fullmatch(value) is not None, code)
    return value


def _digest(value: Any, code: str = "OBSERVATION_DIGEST") -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _q(value: Any) -> Fraction:
    if type(value) is str:
        return rational(value)
    require(type(value) in (int, Fraction), "EXACT_RATIONAL_TYPE")
    result = Fraction(value)
    require(max(abs(result.numerator).bit_length(), result.denominator.bit_length()) <= 4096,
            "RATIONAL_LIMIT")
    return result


def _axis_payload(axis: Any) -> dict[str, Any] | None:
    if axis is None:
        return None
    return {
        "convention_id": axis.convention_id,
        "canonical_meaning": axis.canonical_meaning,
        "unit": axis.unit,
        "direction": axis.direction,
        "epoch_offset": axis.epoch_offset,
        "source_digest": axis.source_digest,
    }


@dataclass(frozen=True)
class TimeSupport:
    """Immutable snapshot of the existing checked temporal-support semantics."""

    identifier: str
    model: str
    kind: str
    dimension: tuple[int, ...]
    scale: Fraction
    axis: Any | None
    proper_time: ProperTimeModel | None
    unit: str | None
    lower: Fraction
    upper: Fraction
    canonical_lower: Fraction
    canonical_upper: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "dimension", tuple(self.dimension))
        for name in ("scale", "lower", "upper", "canonical_lower", "canonical_upper"):
            object.__setattr__(self, name, _q(getattr(self, name)))
        parsed = self.to_temporal_support()
        require(tuple(parsed.dimension) == self.dimension and
                rational(parsed.scale) == self.scale and
                rational(parsed.support["lower"]) == self.lower and
                rational(parsed.support["upper"]) == self.upper and
                rational(parsed.canonical_support["lower"]) == self.canonical_lower and
                rational(parsed.canonical_support["upper"]) == self.canonical_upper,
                "TIME_SUPPORT_IDENTITY")

    @classmethod
    def from_temporal(cls, value: TemporalSupport) -> "TimeSupport":
        require(type(value) is TemporalSupport, "TEMPORAL_SUPPORT_REQUIRED")
        return cls(
            value.identifier, value.model, value.kind, tuple(value.dimension),
            rational(value.scale), value.axis, value.proper_time, value.unit,
            rational(value.support["lower"]), rational(value.support["upper"]),
            rational(value.canonical_support["lower"]),
            rational(value.canonical_support["upper"]),
        )

    def to_temporal_support(self) -> TemporalSupport:
        return temporal_support({
            "format": "scicert-temporal-support/0.1",
            "id": self.identifier,
            "model": self.model,
            "kind": self.kind,
            "dimension": list(self.dimension),
            "scale": format_q(self.scale),
            "axis": _axis_payload(self.axis),
            "proper_time": None if self.proper_time is None else self.proper_time.to_dict(),
            "unit": self.unit,
            "support": {"lower": format_q(self.lower), "upper": format_q(self.upper)},
        })

    @property
    def identity(self) -> str:
        return self.to_temporal_support().identity

    def to_dict(self) -> dict[str, Any]:
        return {
            "identity": self.identity,
            "id": self.identifier,
            "model": self.model,
            "kind": self.kind,
            "support": {"lower": format_q(self.lower), "upper": format_q(self.upper)},
            "canonical_support": {
                "lower": format_q(self.canonical_lower),
                "upper": format_q(self.canonical_upper),
            },
        }


@dataclass(frozen=True)
class SampleSupport:
    """Nominal sample support; equal numeric readings never erase this identity."""

    identifier: str
    kind: str
    definition_digest: str

    def __post_init__(self) -> None:
        _identifier(self.identifier, "SAMPLE_SUPPORT_IDENTIFIER")
        _identifier(self.kind, "SAMPLE_SUPPORT_KIND")
        _digest(self.definition_digest, "SAMPLE_SUPPORT_DEFINITION")

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.identifier,
            "kind": self.kind,
            "definition_digest": self.definition_digest,
        }


@dataclass(frozen=True)
class ObservationSupport:
    """Complete semantic context retained unchanged by affine transformations."""

    unit: tuple[int, ...]
    frame: str
    time_support: TimeSupport
    sample_support: SampleSupport

    def __post_init__(self) -> None:
        require(type(self.unit) in (tuple, list), "MEASUREMENT_UNIT")
        object.__setattr__(self, "unit", unit_type(list(self.unit)))
        _identifier(self.frame, "OBSERVATION_FRAME")
        require(type(self.time_support) is TimeSupport, "TEMPORAL_SUPPORT_REQUIRED")
        require(type(self.sample_support) is SampleSupport, "SAMPLE_SUPPORT_REQUIRED")

    @property
    def identity(self) -> str:
        return digest({"format": "scicert-language-observation-support/1", **self.to_dict()})

    def to_dict(self) -> dict[str, Any]:
        return {
            "unit": list(self.unit),
            "frame": self.frame,
            "time_support": self.time_support.to_dict(),
            "sample_support": self.sample_support.to_dict(),
        }


@dataclass(frozen=True)
class ObservationValue:
    """A point, a finite censoring bracket, or an explicitly missing value."""

    lower: Fraction | None
    upper: Fraction | None
    censoring: str = "none"
    missing_data: str = "none"

    def __post_init__(self) -> None:
        require(self.missing_data in {"none", "unassessed"}, "MISSING_DATA_SEMANTICS")
        require(self.censoring in {"none", "left", "right", "interval"}, "CENSORING_SEMANTICS")
        if self.missing_data == "unassessed":
            require(self.lower is None and self.upper is None and self.censoring == "none",
                    "MISSING_DATA_SEMANTICS")
            return
        require(self.lower is not None and self.upper is not None, "MISSING_DATA_SEMANTICS")
        lower, upper = _q(self.lower), _q(self.upper)
        object.__setattr__(self, "lower", lower)
        object.__setattr__(self, "upper", upper)
        require((self.censoring == "none" and lower == upper) or
                (self.censoring != "none" and lower < upper), "CENSORING_INTERVAL")

    @classmethod
    def point(cls, value: Any) -> "ObservationValue":
        value = _q(value)
        return cls(value, value)

    @classmethod
    def censored(cls, lower: Any, upper: Any, kind: str) -> "ObservationValue":
        return cls(_q(lower), _q(upper), kind)

    @classmethod
    def missing(cls) -> "ObservationValue":
        return cls(None, None, missing_data="unassessed")

    @property
    def is_missing(self) -> bool:
        return self.missing_data == "unassessed"

    def to_dict(self) -> dict[str, Any]:
        return {
            "lower": None if self.lower is None else format_q(self.lower),
            "upper": None if self.upper is None else format_q(self.upper),
            "censoring": self.censoring,
            "missing_data": self.missing_data,
        }


@dataclass(frozen=True)
class AffineOperator:
    """Exact nonzero-scale affine map used for processing or observation."""

    scale: Fraction
    offset: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        object.__setattr__(self, "scale", _q(self.scale))
        object.__setattr__(self, "offset", _q(self.offset))
        require(self.scale != 0, "MEASUREMENT_OPERATOR_SCALE")

    def apply(self, value: ObservationValue) -> ObservationValue:
        require(type(value) is ObservationValue, "OBSERVATION_VALUE_REQUIRED")
        if value.is_missing:
            return ObservationValue.missing()
        endpoints = (self.scale * value.lower + self.offset,
                     self.scale * value.upper + self.offset)
        censoring = value.censoring
        if self.scale < 0:
            censoring = {"left": "right", "right": "left"}.get(censoring, censoring)
        return ObservationValue(min(endpoints), max(endpoints), censoring)

    def apply_scalar(self, value: Any) -> Fraction:
        return self.scale * _q(value) + self.offset

    def to_dict(self) -> dict[str, str]:
        return {"scale": format_q(self.scale), "offset": format_q(self.offset)}


@dataclass(frozen=True)
class SourceColumns:
    row_key: str
    series: str
    regime: str
    partition: str
    observed_lower: str
    observed_upper: str
    model_output: str
    censoring: str
    missing_data: str
    acquisition: str
    instrument: str
    sample: str

    def __post_init__(self) -> None:
        for value in self.__dict__.values():
            _identifier(value, "ACQUISITION_SOURCE_COLUMNS")
        require(len(set(self.__dict__.values())) == len(self.__dict__),
                "ACQUISITION_SOURCE_COLUMNS")

    def to_dict(self) -> dict[str, str]:
        return dict(self.__dict__)


@dataclass(frozen=True)
class SourceGenealogy:
    """Original artifact/row plus acquisition, instrument and sample identity."""

    source_digest: str
    columns: SourceColumns
    row_key: str
    acquisition_id: str
    instrument_id: str
    sample_id: str

    def __post_init__(self) -> None:
        _digest(self.source_digest, "ACQUISITION_SOURCE")
        require(type(self.columns) is SourceColumns, "ACQUISITION_SOURCE_COLUMNS")
        for value in (self.row_key, self.acquisition_id, self.instrument_id, self.sample_id):
            _identifier(value, "SOURCE_GENEALOGY_IDENTITY")

    def to_dict(self) -> dict[str, Any]:
        return {
            "source_digest": self.source_digest,
            "columns": self.columns.to_dict(),
            "row_key": self.row_key,
            "acquisition_id": self.acquisition_id,
            "instrument_id": self.instrument_id,
            "sample_id": self.sample_id,
        }


@dataclass(frozen=True)
class DiscrepancyAllowance:
    measurement: Fraction
    structural: Fraction
    tolerance: Fraction

    def __post_init__(self) -> None:
        for name in ("measurement", "structural", "tolerance"):
            value = _q(getattr(self, name))
            require(value >= 0, "MEASUREMENT_UNCERTAINTY")
            object.__setattr__(self, name, value)

    def to_dict(self) -> dict[str, str]:
        return {
            "measurement_uncertainty": format_q(self.measurement),
            "structural_discrepancy": format_q(self.structural),
            "tolerance": format_q(self.tolerance),
        }


@dataclass(frozen=True)
class AcquisitionRecord:
    """Immutable declared interpretation of one original finite CSV row."""

    identifier: str
    study: str
    series: str
    regime: str
    partition: str
    genealogy: SourceGenealogy
    support: ObservationSupport
    value: ObservationValue
    model_output: Fraction
    covariance: tuple[tuple[Fraction, ...], ...]
    bias_groups: tuple[str, ...]
    allowance: DiscrepancyAllowance
    origin: str = "real"

    def __post_init__(self) -> None:
        for value in (self.identifier, self.study, self.series, self.regime):
            _identifier(value)
        require(self.partition in {"calibration", "validation", "replication"},
                "VALIDATION_PARTITION")
        require(self.origin == "real", "REAL_MEASUREMENTS")
        require(type(self.genealogy) is SourceGenealogy, "SOURCE_GENEALOGY_REQUIRED")
        require(type(self.support) is ObservationSupport, "OBSERVATION_SUPPORT_REQUIRED")
        require(type(self.value) is ObservationValue, "OBSERVATION_VALUE_REQUIRED")
        object.__setattr__(self, "model_output", _q(self.model_output))
        require(type(self.covariance) in (tuple, list), "COVARIANCE_SHAPE")
        matrix = tuple(tuple(_q(entry) for entry in row) for row in self.covariance)
        require(len(matrix) == 1 and len(matrix[0]) == 1 and matrix[0][0] > 0,
                "COVARIANCE_SHAPE")
        object.__setattr__(self, "covariance", matrix)
        groups = tuple(self.bias_groups)
        require(all(type(group) is str and group for group in groups) and
                len(groups) == len(set(groups)), "SHARED_BIAS")
        object.__setattr__(self, "bias_groups", groups)
        require(type(self.allowance) is DiscrepancyAllowance, "MEASUREMENT_UNCERTAINTY")

    @property
    def identity(self) -> str:
        return digest({"format": "scicert-language-acquisition/1", **self.to_dict()})

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.identifier,
            "study": self.study,
            "series": self.series,
            "regime": self.regime,
            "partition": self.partition,
            "origin": self.origin,
            "genealogy": self.genealogy.to_dict(),
            "support": self.support.to_dict(),
            "value": self.value.to_dict(),
            "model_output": format_q(self.model_output),
            "covariance": [[format_q(entry) for entry in row] for row in self.covariance],
            "bias_groups": list(self.bias_groups),
            **self.allowance.to_dict(),
        }


@dataclass(frozen=True)
class AffineTransformation:
    identifier: str
    operator: AffineOperator

    def __post_init__(self) -> None:
        _identifier(self.identifier, "TRANSFORMATION_IDENTIFIER")
        require(type(self.operator) is AffineOperator, "TRANSFORMATION_OPERATOR")
        # There is deliberately no drop/impute policy in this bounded profile.

    @property
    def missingness_policy(self) -> str:
        return "preserve-explicit-missingness-and-censoring/v1"

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.identifier,
            "operator": self.operator.to_dict(),
            "missingness_policy": self.missingness_policy,
            "support_policy": "preserve-unit-frame-time-sample-support/v1",
        }


def _value_identity(value: ObservationValue, support: ObservationSupport) -> str:
    return digest({
        "format": "scicert-language-observation-value/1",
        "value": value.to_dict(),
        "support_identity": support.identity,
    })


@dataclass(frozen=True)
class TransformationStep:
    transformation: AffineTransformation
    input_identity: str
    output_identity: str

    def __post_init__(self) -> None:
        require(type(self.transformation) is AffineTransformation, "TRANSFORMATION_REQUIRED")
        _digest(self.input_identity, "TRANSFORMATION_INPUT")
        _digest(self.output_identity, "TRANSFORMATION_OUTPUT")

    def to_dict(self) -> dict[str, Any]:
        return {
            "transformation": self.transformation.to_dict(),
            "input_identity": self.input_identity,
            "output_identity": self.output_identity,
        }


@dataclass(frozen=True)
class TransformationLineage:
    original_identity: str
    steps: tuple[TransformationStep, ...] = ()

    def __post_init__(self) -> None:
        _digest(self.original_identity, "LINEAGE_ORIGINAL")
        object.__setattr__(self, "steps", tuple(self.steps))
        require(len(self.steps) <= MAX_LINEAGE_STEPS and
                all(type(step) is TransformationStep for step in self.steps),
                "TRANSFORMATION_LINEAGE")

    @property
    def identity(self) -> str:
        return digest({"format": "scicert-language-transformation-lineage/1", **self.to_dict()})

    def to_dict(self) -> dict[str, Any]:
        return {
            "original_identity": self.original_identity,
            "steps": [step.to_dict() for step in self.steps],
        }


@dataclass(frozen=True)
class ObservationRecord:
    acquisition: AcquisitionRecord
    value: ObservationValue
    lineage: TransformationLineage

    def __post_init__(self) -> None:
        require(type(self.acquisition) is AcquisitionRecord, "ACQUISITION_REQUIRED")
        require(type(self.value) is ObservationValue, "OBSERVATION_VALUE_REQUIRED")
        require(type(self.lineage) is TransformationLineage, "TRANSFORMATION_LINEAGE")

    @property
    def identifier(self) -> str:
        return self.acquisition.identifier

    @property
    def support(self) -> ObservationSupport:
        return self.acquisition.support

    @property
    def identity(self) -> str:
        return digest({"format": "scicert-language-observation/1", **self.to_dict()})

    def to_dict(self) -> dict[str, Any]:
        return {
            "acquisition": self.acquisition.to_dict(),
            "value": self.value.to_dict(),
            "lineage": self.lineage.to_dict(),
        }


def _replay(record: ObservationRecord) -> ObservationValue:
    acquisition = record.acquisition
    require(record.lineage.original_identity == acquisition.identity,
            "STALE_TRANSFORMATION_LINEAGE")
    current = acquisition.value
    for step in record.lineage.steps:
        require(step.input_identity == _value_identity(current, acquisition.support),
                "STALE_TRANSFORMATION_LINEAGE")
        current = step.transformation.operator.apply(current)
        require(step.output_identity == _value_identity(current, acquisition.support),
                "TRANSFORMATION_REPLAY_MISMATCH")
    require(current == record.value, "TRANSFORMATION_REPLAY_MISMATCH")
    return current


def apply_transformation(
    record: AcquisitionRecord | ObservationRecord,
    transformation: AffineTransformation,
) -> ObservationRecord:
    """Append one step only after replaying every preceding step from acquisition."""
    require(type(transformation) is AffineTransformation, "TRANSFORMATION_REQUIRED")
    if type(record) is AcquisitionRecord:
        record = ObservationRecord(record, record.value, TransformationLineage(record.identity))
    require(type(record) is ObservationRecord, "OBSERVATION_REQUIRED")
    current = _replay(record)
    require(len(record.lineage.steps) < MAX_LINEAGE_STEPS, "TRANSFORMATION_LINEAGE_LIMIT")
    output = transformation.operator.apply(current)
    step = TransformationStep(
        transformation,
        _value_identity(current, record.support),
        _value_identity(output, record.support),
    )
    return ObservationRecord(
        record.acquisition, output,
        TransformationLineage(record.lineage.original_identity, (*record.lineage.steps, step)),
    )


def transform_acquisition(
    acquisition: AcquisitionRecord,
    transformations: tuple[AffineTransformation, ...] = (),
) -> ObservationRecord:
    require(type(acquisition) is AcquisitionRecord, "ACQUISITION_REQUIRED")
    record = ObservationRecord(acquisition, acquisition.value, TransformationLineage(acquisition.identity))
    for transformation in tuple(transformations):
        record = apply_transformation(record, transformation)
    return record


def replay_observation(
    record: ObservationRecord, *, attachments: Mapping[str, bytes]
) -> ObservationRecord:
    """Check the original row, then replay all transformations from that row."""
    require(type(record) is ObservationRecord, "OBSERVATION_REQUIRED")
    _verify_original(record.acquisition, attachments)
    _replay(record)
    return record


@dataclass(frozen=True)
class AffineCalibration:
    operator: AffineOperator
    calibration_record_ids: tuple[str, str]

    def __post_init__(self) -> None:
        require(type(self.operator) is AffineOperator, "MEASUREMENT_OPERATOR")
        identifiers = tuple(sorted(self.calibration_record_ids))
        require(len(identifiers) == 2 and identifiers[0] != identifiers[1] and
                all(type(item) is str and item for item in identifiers),
                "MEASUREMENT_CALIBRATION_ROWS")
        object.__setattr__(self, "calibration_record_ids", identifiers)

    def to_dict(self) -> dict[str, Any]:
        return {
            "operator": self.operator.to_dict(),
            "calibration_record_ids": list(self.calibration_record_ids),
        }


def fit_affine_calibration(first: ObservationRecord, second: ObservationRecord) -> AffineCalibration:
    """Fit the existing two-point exact observation-operator model."""
    require(type(first) is ObservationRecord and type(second) is ObservationRecord,
            "OBSERVATION_REQUIRED")
    records = tuple(sorted((first, second), key=lambda item: item.identifier))
    require(all(item.acquisition.partition == "calibration" for item in records),
            "CALIBRATION_PARTITION")
    require(first.acquisition.study == second.acquisition.study and
            first.acquisition.regime == second.acquisition.regime and
            first.support == second.support, "MEASUREMENT_CALIBRATION_BINDING")
    values = [_replay(item) for item in records]
    require(all(not value.is_missing and value.censoring == "none" for value in values),
            "CALIBRATION_CENSORING")
    (x0, x1) = (item.acquisition.model_output for item in records)
    y0, y1 = values[0].lower, values[1].lower
    require(x0 != x1, "MEASUREMENT_CALIBRATION_DEGENERATE")
    scale = (y1 - y0) / (x1 - x0)
    offset = y0 - scale * x0
    return AffineCalibration(
        AffineOperator(scale, offset), tuple(item.identifier for item in records),
    )


@dataclass(frozen=True)
class EmpiricalDataset:
    records: tuple[ObservationRecord, ...]
    calibration: AffineCalibration

    def __post_init__(self) -> None:
        records = tuple(sorted(tuple(self.records), key=lambda item: item.identifier))
        require(1 < len(records) <= MAX_RECORDS and
                all(type(item) is ObservationRecord for item in records), "REAL_MEASUREMENTS")
        require(len({item.identifier for item in records}) == len(records), "MEASUREMENT_IDENTITY")
        object.__setattr__(self, "records", records)
        require(type(self.calibration) is AffineCalibration, "MEASUREMENT_CALIBRATION")
        calibration = tuple(item for item in records if item.acquisition.partition == "calibration")
        require(len(calibration) == 2 and
                tuple(item.identifier for item in calibration) == self.calibration.calibration_record_ids,
                "CALIBRATION_PARTITION_BINDING")
        require(any(item.acquisition.partition == "validation" for item in records),
                "HELD_OUT_PARTITIONS")
        fitted = fit_affine_calibration(*calibration)
        require(fitted.operator == self.calibration.operator, "MEASUREMENT_CALIBRATION_OPERATOR")
        first = records[0].acquisition
        for item in records[1:]:
            current = item.acquisition
            require(current.study == first.study and current.regime == first.regime and
                    current.support == first.support, "OBSERVATION_SUPPORT_MISMATCH")
        # The derived evidence rows must not launder reuse of an original row.
        origins = {}
        for item in records:
            genealogy = item.acquisition.genealogy
            key = (genealogy.source_digest, genealogy.columns.row_key, genealogy.row_key)
            require(key not in origins, "OBSERVATION_SOURCE_REUSE")
            origins[key] = item.acquisition.partition
        for attribute in ("series", "sample_id", "acquisition_id"):
            partitions: dict[str, set[str]] = {}
            for item in records:
                acquisition = item.acquisition
                value = (acquisition.series if attribute == "series"
                         else getattr(acquisition.genealogy, attribute))
                partitions.setdefault(value, set()).add(acquisition.partition)
            require(all(not {"calibration", "validation"} <= roles
                        for roles in partitions.values()), "CALIBRATION_VALIDATION_LEAKAGE")

    @property
    def identity(self) -> str:
        return digest({
            "format": "scicert-language-empirical-dataset/1",
            "records": [item.to_dict() for item in self.records],
            "calibration": self.calibration.to_dict(),
        })


@dataclass(frozen=True)
class ValidationProtocol:
    """Typed adapter for the existing interval-validation request fields."""

    intended_use: str
    threshold_digest: str
    discrepancy_threshold: Fraction
    pirt_hierarchy: tuple[str, ...]
    sensitivity_digest: str
    identifiability_digest: str
    world_status: str
    nonvacuity_digest: str
    compatibility_digest: str
    regimes: tuple[str, ...]
    observed_regimes: tuple[str, ...]
    transport_warrant: str | None
    domain_attestation: str
    independent: bool
    decision: str
    version: str = "1.0.0"
    adopted: bool = True

    def __post_init__(self) -> None:
        require(type(self.intended_use) is str and bool(self.intended_use), "INTENDED_USE")
        require(type(self.version) is str and bool(self.version), "PROTOCOL_VERSION")
        _digest(self.threshold_digest, "UNREVIEWED_THRESHOLD")
        object.__setattr__(self, "discrepancy_threshold", _q(self.discrepancy_threshold))
        require(self.discrepancy_threshold >= 0, "DISCREPANCY_BOUND")
        object.__setattr__(self, "pirt_hierarchy", tuple(self.pirt_hierarchy))
        object.__setattr__(self, "regimes", tuple(self.regimes))
        object.__setattr__(self, "observed_regimes", tuple(self.observed_regimes))
        for name in ("sensitivity_digest", "identifiability_digest", "nonvacuity_digest",
                     "compatibility_digest", "domain_attestation"):
            _digest(getattr(self, name))
        require(self.world_status in {"compatible", "contradictory", "unknown"}, "WORLD_STATUS")
        require(type(self.independent) is bool and type(self.adopted) is bool,
                "VALIDATION_PROTOCOL_FLAGS")
        require(self.decision in {"accept", "reject"}, "DOMAIN_DECISION")
        if self.transport_warrant is not None:
            _digest(self.transport_warrant, "UNSUPPORTED_EXTRAPOLATION")


def _attachment(attachments: Mapping[str, bytes], identity: str) -> bytes:
    require(isinstance(attachments, Mapping), "MEASUREMENT_ATTACHMENTS_REQUIRED")
    raw = attachments.get(identity)
    require(type(raw) is bytes, "ACQUISITION_SOURCE_ATTACHMENT_REQUIRED")
    require(raw_digest(raw) == identity, "MEASUREMENT_SOURCE_BYTE_BINDING")
    require(len(raw) <= MAX_SOURCE_BYTES, "ACQUISITION_SOURCE_LIMIT")
    return raw


def _decimal(cell: Any) -> Fraction:
    require(type(cell) is str and len(cell) <= 2500, "MEASUREMENT_SOURCE_CELL")
    match = _DECIMAL_CELL.fullmatch(cell)
    require(match is not None and abs(int(match.group(1) or "0")) <= 2500, "MEASUREMENT_SOURCE_CELL")
    return _q(Fraction(cell))


def _csv_row(raw: bytes, genealogy: SourceGenealogy) -> dict[str, str]:
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        from ...core.errors import VerificationError
        raise VerificationError("MEASUREMENT_SOURCE_UTF8") from error
    require(not text.startswith("\ufeff"), "MEASUREMENT_SOURCE_UTF8")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    columns = genealogy.columns.to_dict()
    require(reader.fieldnames is not None and
            len(reader.fieldnames) == len(set(reader.fieldnames)) and
            all(column in reader.fieldnames for column in columns.values()),
            "MEASUREMENT_SOURCE_COLUMNS")
    rows = [row for row in reader if row.get(columns["row_key"]) == genealogy.row_key]
    require(len(rows) == 1, "MEASUREMENT_SOURCE_ROW")
    return rows[0]


def _verify_original(record: AcquisitionRecord, attachments: Mapping[str, bytes]) -> None:
    raw = _attachment(attachments, record.genealogy.source_digest)
    row = _csv_row(raw, record.genealogy)
    columns = record.genealogy.columns
    expected = {
        columns.series: record.series,
        columns.regime: record.regime,
        columns.partition: record.partition,
        columns.censoring: record.value.censoring,
        columns.missing_data: record.value.missing_data,
        columns.acquisition: record.genealogy.acquisition_id,
        columns.instrument: record.genealogy.instrument_id,
        columns.sample: record.genealogy.sample_id,
    }
    require(all(row.get(column) == value for column, value in expected.items()),
            "ACQUISITION_SEMANTIC_BINDING")
    require(_decimal(row.get(columns.model_output)) == record.model_output,
            "ACQUISITION_MODEL_OUTPUT_BINDING")
    if record.value.is_missing:
        require(row.get(columns.observed_lower) == "NA" and
                row.get(columns.observed_upper) == "NA", "MISSING_DATA_SEMANTICS")
    else:
        require(_decimal(row.get(columns.observed_lower)) == record.value.lower and
                _decimal(row.get(columns.observed_upper)) == record.value.upper,
                "ACQUISITION_VALUE_BINDING")


def _finite_decimal(value: Fraction) -> str:
    denominator = value.denominator
    twos = fives = 0
    while denominator % 2 == 0:
        denominator //= 2
        twos += 1
    while denominator % 5 == 0:
        denominator //= 5
        fives += 1
    require(denominator == 1, "DERIVED_SOURCE_DECIMAL")
    places = max(twos, fives, 1)
    scaled = value * 10**places
    require(scaled.denominator == 1, "DERIVED_SOURCE_DECIMAL")
    integer = scaled.numerator
    sign = "-" if integer < 0 else ""
    digits = str(abs(integer)).rjust(places + 1, "0")
    return f"{sign}{digits[:-places]}.{digits[-places:]}"


def _derived_source(records: tuple[ObservationRecord, ...]) -> bytes:
    output = io.StringIO(newline="")
    fields = ["id", "series", "regime", "partition", "observed_lower", "observed_upper",
              "model_output", "censoring", "missing"]
    writer = csv.DictWriter(output, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    for record in records:
        acquisition = record.acquisition
        value = record.value
        writer.writerow({
            "id": record.identifier,
            "series": acquisition.series,
            "regime": acquisition.regime,
            "partition": acquisition.partition,
            "observed_lower": "NA" if value.is_missing else _finite_decimal(value.lower),
            "observed_upper": "NA" if value.is_missing else _finite_decimal(value.upper),
            "model_output": _finite_decimal(acquisition.model_output),
            "censoring": value.censoring,
            "missing": value.missing_data,
        })
    return output.getvalue().encode("utf-8")


def _evidence_inputs(dataset: EmpiricalDataset) -> tuple[list[dict[str, Any]], dict[str, bytes], str]:
    source_raw = _derived_source(dataset.records)
    source_digest = raw_digest(source_raw)
    first = dataset.records[0].acquisition
    operator_raw = canonical({
        "format": "scicert-observation-operator/0.1",
        "study": first.study,
        "regime": first.regime,
        "unit": list(first.support.unit),
        **dataset.calibration.operator.to_dict(),
    })
    operator_digest = raw_digest(operator_raw)
    calibration_raw = canonical({
        "format": "scicert-observation-calibration/0.2",
        "study": first.study,
        "source_digest": source_digest,
        "row_key_column": "id",
        "observed_column": "observed_lower",
        "model_output_column": "model_output",
        "calibration_rows": list(dataset.calibration.calibration_record_ids),
        "operator_digest": operator_digest,
        "unit": list(first.support.unit),
        "method": "two-point-affine/v1",
        "partition": "calibration",
        "status": "adopted",
    })
    calibration_digest = raw_digest(calibration_raw)
    packets = []
    for record in dataset.records:
        acquisition = record.acquisition
        packets.append({
            "format": "scicert-public-observation/0.2",
            "id": record.identifier,
            "study": acquisition.study,
            "source_digest": source_digest,
            "source_row": {
                "row_key_column": "id",
                "row_key": record.identifier,
                "series_column": "series",
                "regime_column": "regime",
                "partition_column": "partition",
                "observed_lower_column": "observed_lower",
                "observed_upper_column": "observed_upper",
                "model_output_column": "model_output",
                "censoring_column": "censoring",
                "missing_data_column": "missing",
            },
            "operator_digest": operator_digest,
            "calibration_digest": calibration_digest,
            "unit": list(acquisition.support.unit),
            "covariance": [[format_q(entry) for entry in row] for row in acquisition.covariance],
            "bias_groups": list(acquisition.bias_groups),
            **acquisition.allowance.to_dict(),
        })
    attachments = {
        source_digest: source_raw,
        operator_digest: operator_raw,
        calibration_digest: calibration_raw,
    }
    return packets, attachments, source_digest


def _verified(
    dataset: EmpiricalDataset, attachments: Mapping[str, bytes]
) -> tuple[list[dict[str, Any]], dict[str, bytes], str]:
    require(type(dataset) is EmpiricalDataset, "EMPIRICAL_DATASET_REQUIRED")
    require(isinstance(attachments, Mapping) and len(attachments) <= MAX_RECORDS + 3,
            "MEASUREMENT_ATTACHMENTS_REQUIRED")
    for identity, raw in attachments.items():
        _digest(identity, "MEASUREMENT_SOURCE")
        require(type(raw) is bytes and raw_digest(raw) == identity,
                "MEASUREMENT_SOURCE_BYTE_BINDING")
    for record in dataset.records:
        replay_observation(record, attachments=attachments)
    packets, derived, source_digest = _evidence_inputs(dataset)
    evidence_attachments = {**attachments, **derived}
    witnesses = [verify_real_observation(packet, attachments=evidence_attachments)
                 for packet in packets]
    return witnesses, derived, source_digest


def _lineage_evidence(dataset: EmpiricalDataset, derived_source_digest: str) -> dict[str, Any]:
    return {
        "format": FORMAT,
        "derived_source_digest": derived_source_digest,
        "original_source_cells_verified": True,
        "transformations_replayed_from_original_records": True,
        "records": [{
            "id": record.identifier,
            "acquisition_identity": record.acquisition.identity,
            "observation_identity": record.identity,
            "lineage_identity": record.lineage.identity,
            "original_source_digest": record.acquisition.genealogy.source_digest,
            "original_row_key": record.acquisition.genealogy.row_key,
            "acquisition_id": record.acquisition.genealogy.acquisition_id,
            "instrument_id": record.acquisition.genealogy.instrument_id,
            "sample_id": record.acquisition.genealogy.sample_id,
            "support_identity": record.support.identity,
            "transformation_count": len(record.lineage.steps),
        } for record in dataset.records],
        "authority": dict(AUTHORITY),
    }


def verify_empirical_observations(
    dataset: EmpiricalDataset, *, attachments: Mapping[str, bytes]
) -> dict[str, Any]:
    """Replay acquisitions and delegate exact agreement to the existing verifier."""
    witnesses, _, source_digest = _verified(dataset, attachments)
    return {
        "format": "scicert-language-empirical-observations/1",
        "observation_records": witnesses,
        "observation_count": len(witnesses),
        "evaluable_count": sum(item["agreement_status"] != "missing" for item in witnesses),
        "missing_count": sum(item["agreement_status"] == "missing" for item in witnesses),
        "language_observation_semantics": _lineage_evidence(dataset, source_digest),
        **dict(AUTHORITY),
    }


def evaluate_empirical_validation(
    dataset: EmpiricalDataset,
    protocol: ValidationProtocol,
    *,
    attachments: Mapping[str, bytes],
) -> dict[str, Any]:
    """Compute discrepancy exactly, then use the established validation route."""
    require(type(protocol) is ValidationProtocol, "VALIDATION_PROTOCOL_REQUIRED")
    witnesses, _, source_digest = _verified(dataset, attachments)
    held_out = [item for item in witnesses if item["partition"] == "validation"]
    evaluable = [item for item in held_out if item["identification_mode"] != "unresolved"]
    if evaluable:
        lower = max(max(rational(item["absolute_discrepancy_lower"]) -
                        rational(item["total_allowance"]), Fraction(0)) for item in evaluable)
        upper = max(max(rational(item["absolute_discrepancy_upper"]) -
                        rational(item["total_allowance"]), Fraction(0)) for item in evaluable)
        discrepancy = {"lower": format_q(lower), "upper": format_q(upper)}
    else:
        discrepancy = {"lower": None, "upper": None}
    packets, derived, _ = _evidence_inputs(dataset)
    packet = {
        "format": "scicert-interval-quantitative-validation/0.1",
        "protocol": {
            "version": protocol.version,
            "intended_use": protocol.intended_use,
            "threshold_digest": protocol.threshold_digest,
            "adopted": protocol.adopted,
        },
        "pirt": {
            "hierarchy": list(protocol.pirt_hierarchy),
            "sensitivity_digest": protocol.sensitivity_digest,
            "identifiability_digest": protocol.identifiability_digest,
        },
        "observations": packets,
        "world_analysis": {
            "status": protocol.world_status,
            "nonvacuity_digest": protocol.nonvacuity_digest,
            "compatibility_digest": protocol.compatibility_digest,
        },
        "discrepancy": {
            "method": "held-out-interval-excess-error/v1",
            **discrepancy,
            "threshold": format_q(protocol.discrepancy_threshold),
        },
        "scope": {
            "regimes": list(protocol.regimes),
            "observed_regimes": list(protocol.observed_regimes),
            "transport_warrant": protocol.transport_warrant,
        },
        "review": {
            "domain_attestation": protocol.domain_attestation,
            "independent": protocol.independent,
            "decision": protocol.decision,
        },
    }
    result = evaluate_interval_validation(packet, attachments={**attachments, **derived})
    return {
        **result,
        "language_observation_semantics": _lineage_evidence(dataset, source_digest),
        **dict(AUTHORITY),
    }


# A descriptive alias: agreement remains per-row and never implies qualification.
evaluate_empirical_agreement = verify_empirical_observations


__all__ = [
    "AUTHORITY", "FORMAT", "AcquisitionRecord", "AffineCalibration", "AffineOperator",
    "AffineTransformation", "DiscrepancyAllowance", "EmpiricalDataset", "ObservationRecord",
    "ObservationSupport", "ObservationValue", "SampleSupport", "SourceColumns",
    "SourceGenealogy", "TimeSupport", "TransformationLineage", "TransformationStep",
    "ValidationProtocol", "apply_transformation", "evaluate_empirical_agreement",
    "evaluate_empirical_validation", "fit_affine_calibration", "replay_observation",
    "transform_acquisition", "verify_empirical_observations",
]
