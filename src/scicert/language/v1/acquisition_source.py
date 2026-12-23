"""Source-authored scalar acquisition transforms and independently bound held-out validation."""

import csv
from dataclasses import fields
from fractions import Fraction
import io

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.temporal_frames import temporal_support
from scicert.core.types import unit_type
from scicert.numerics.rational import format_q, rational

from . import observations as obs
from .types import unit_info

FORMAT = "scicert-language-acquisition-validation/1"
DATASET = "scicert-scalar-acquisition-dataset/1"
REQUEST = "scicert-scalar-acquisition-validation-request/1"
THRESHOLD = "scicert-scalar-acquisition-threshold/1"
_UNIT_TRANSFORM = "scicert:input-unit-normalization"


def _fields(value, names, code):
    require(type(value) is dict and set(value) == set(names), code)


def lower(value):
    """Check the source context and ordered, unit-preserving affine transformations."""
    _fields(value, ("format", "dataset_digest", "study", "regime", "unit", "frame", "transformations"), "ACQUISITION_SOURCE_FIELDS")
    require(value["format"] == FORMAT, "ACQUISITION_SOURCE_FORMAT")
    obs._digest(value["dataset_digest"])
    unit_type(value["unit"])
    for key in ("study", "regime", "frame"):
        obs._identifier(value[key])
    steps = value["transformations"]
    require(type(steps) is list and len(steps) <= obs.MAX_LINEAGE_STEPS, "TRANSFORMATION_LINEAGE_LIMIT")
    transforms = []
    for step in steps:
        _fields(step, ("id", "scale", "offset"), "ACQUISITION_TRANSFORM_FIELDS")
        transforms.append(obs.AffineTransformation(step["id"], obs.AffineOperator(rational(step["scale"]), rational(step["offset"]))))
    require(_UNIT_TRANSFORM not in {t.identifier for t in transforms} and len({t.identifier for t in transforms}) == len(transforms), "TRANSFORMATION_IDENTIFIER")
    return tuple(transforms)


def _raw_rows(raw, columns):
    try:
        table = csv.DictReader(io.StringIO(raw.decode("utf-8"), newline=""), strict=True)
        header = table.fieldnames
        require(header and len(set(header)) == len(header) and set(columns.to_dict().values()) <= set(header)
                and all(name and not name.startswith("\ufeff") for name in header), "ACQUISITION_SOURCE_COLUMNS")
        rows = {}
        for row in table:
            require(len(rows) < obs.MAX_RECORDS and None not in row and None not in row.values(), "ACQUISITION_SOURCE_ROW")
            key = row[columns.row_key]
            require(key not in rows, "ACQUISITION_SOURCE_ROW")
            rows[key] = row
        return rows
    except (csv.Error, UnicodeError) as error:
        raise VerificationError("ACQUISITION_SOURCE_CSV") from error


def _support(manifest, source, original):
    support = manifest["support"]
    _fields(support, ("input_unit", "reference_unit", "frame", "frame_definition", "time", "sample"), "ACQUISITION_SUPPORT")
    require(type(support["reference_unit"]) is str and type(support["input_unit"]) is str, "ACQUISITION_UNIT_FRAME")
    dimension, scale = unit_info(support["reference_unit"])
    input_dimension, input_scale = unit_info(support["input_unit"])
    require(scale == 1 and tuple(source["unit"]) == dimension == input_dimension and support["frame"] == source["frame"],
            "ACQUISITION_UNIT_FRAME")
    original(support["frame_definition"])
    time = obs.TimeSupport.from_temporal(temporal_support(decode(original(support["time"]))))
    if time.axis is not None:
        original(time.axis.source_digest)
    if time.proper_time is not None:
        require(time.proper_time.observer_frame == support["frame"], "ACQUISITION_PROPER_FRAME")
    sample = support["sample"]
    _fields(sample, ("id", "kind", "definition"), "ACQUISITION_SAMPLE_SUPPORT")
    original(sample["definition"])
    return (obs.ObservationSupport(dimension, support["frame"], time,
                                   obs.SampleSupport(sample["id"], sample["kind"], sample["definition"])), input_scale)


def _typed_record(row, columns, source_digest, metadata, source, support, gain):
    _fields(metadata, ("raw_variance", "raw_measurement_uncertainty", "output_structural_discrepancy",
                       "output_tolerance", "bias_groups"), "ACQUISITION_ROW_METADATA")
    groups = metadata["bias_groups"]
    require(type(groups) is list and all(type(g) is str and bool(g) for g in groups), "SHARED_BIAS")
    value = row[columns.missing_data]
    lo, hi = row[columns.observed_lower], row[columns.observed_upper]
    censor = row[columns.censoring]
    if value == "unassessed":
        require(lo == hi == "NA" and censor == "none", "MISSING_DATA_SEMANTICS")
        observed = obs.ObservationValue.missing()
    else:
        require(value == "none", "MISSING_DATA_SEMANTICS")
        observed = obs.ObservationValue(obs._decimal(lo), obs._decimal(hi), censor)
    require(row[columns.regime] == source["regime"], "ACQUISITION_REGIME")
    key = row[columns.row_key]
    genealogy = obs.SourceGenealogy(source_digest, columns, key, row[columns.acquisition], row[columns.instrument], row[columns.sample])
    # Measurement errors and variances originate in the raw coordinate. The
    # independently adopted structural discrepancy and tolerance use the reported coordinate.
    allowance = obs.DiscrepancyAllowance(abs(gain) * rational(metadata["raw_measurement_uncertainty"]),
                                         rational(metadata["output_structural_discrepancy"]), rational(metadata["output_tolerance"]))
    return obs.AcquisitionRecord(key, source["study"], row[columns.series], source["regime"], row[columns.partition],
                                 genealogy, support, observed, obs._decimal(row[columns.model_output]),
                                 ((gain * gain * rational(metadata["raw_variance"]),),), tuple(groups), allowance)


def _dataset(manifest, source, transforms, original):
    _fields(manifest, ("format", "study", "regime", "source", "columns", "support", "rows"), "ACQUISITION_DATASET_FIELDS")
    require(manifest["format"] == DATASET and all(manifest[k] == source[k] for k in ("study", "regime")), "ACQUISITION_DATASET")
    _fields(manifest["columns"], (field.name for field in fields(obs.SourceColumns)), "ACQUISITION_SOURCE_COLUMNS")
    columns = obs.SourceColumns(**manifest["columns"])
    support, input_scale = _support(manifest, source, original)
    if input_scale != 1:
        transforms = (obs.AffineTransformation(_UNIT_TRANSFORM, obs.AffineOperator(input_scale)), *transforms)
        require(len(transforms) <= obs.MAX_LINEAGE_STEPS, "TRANSFORMATION_LINEAGE_LIMIT")
    raw = original(manifest["source"])
    rows = _raw_rows(raw, columns)
    metadata = manifest["rows"]
    require(type(metadata) is dict and set(rows) == set(metadata), "ACQUISITION_ROW_COVERAGE")
    gain = Fraction(1)
    for transform in transforms:
        gain *= transform.operator.scale
        obs._q(gain)
    records = []
    for key, row in rows.items():
        record = _typed_record(row, columns, manifest["source"], metadata[key], source, support, gain)
        records.append(obs.transform_acquisition(record, transforms))
    calibration = [r for r in records if r.acquisition.partition == "calibration"]
    require(len(calibration) == 2, "CALIBRATION_PARTITION_BINDING")
    return obs.EmpiricalDataset(tuple(records), obs.fit_affine_calibration(*calibration)), raw, transforms


def validate_protocol(values, source):
    """Check the selected protocol's shape and declared regime before opening its originals."""
    _fields(values, (field.name for field in fields(obs.ValidationProtocol)), "ACQUISITION_PROTOCOL_FIELDS")
    for key in ("pirt_hierarchy", "regimes", "observed_regimes"):
        require(type(values[key]) is list and values[key] and all(type(x) is str and x for x in values[key]),
                "ACQUISITION_PROTOCOL_SCOPE")
    protocol = obs.ValidationProtocol(**values)
    require(protocol.observed_regimes == (source["regime"],) and source["regime"] in protocol.regimes, "ACQUISITION_REGIME")
    return protocol


def _protocol(values, source, original):
    protocol = validate_protocol(values, source)
    expected = {"format": THRESHOLD, "intended_use": protocol.intended_use, "unit": source["unit"],
                "maximum_excess": format_q(protocol.discrepancy_threshold)}
    require(canonical(decode(original(protocol.threshold_digest))) == canonical(expected), "ACQUISITION_THRESHOLD_BINDING")
    for key in ("sensitivity_digest", "identifiability_digest", "nonvacuity_digest", "compatibility_digest",
                "domain_attestation", "transport_warrant"):
        if values[key] is not None:
            original(values[key])
    return protocol


def read_adopted_request(request):
    """Read the selected acquisition contract without opening its evidence."""
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    adopted = decode(request)
    _fields(adopted, ("format", "source", "protocol"), "ACQUISITION_REQUEST_FIELDS")
    require(adopted["format"] == REQUEST, "ACQUISITION_REQUEST_MISMATCH")
    return adopted


def evaluate(source, store, request):
    """Recompute every CSV row's processed value, two-point fit and held-out discrepancy."""
    transforms = lower(source)
    adopted = read_adopted_request(request)
    require(canonical(source) == canonical(adopted["source"]), "ACQUISITION_REQUEST_MISMATCH")
    consumed = set()

    def original(reference):
        obs._digest(reference)
        raw = obs._attachment(store, reference)
        consumed.add(reference)
        return raw

    protocol = _protocol(adopted["protocol"], source, original)
    manifest = decode(original(source["dataset_digest"]))
    dataset, raw, effective_transforms = _dataset(manifest, source, transforms, original)
    result = obs.evaluate_empirical_validation(dataset, protocol, attachments={manifest["source"]: raw})
    return {**result, "request_digest": raw_digest(request), "dataset_digest": source["dataset_digest"],
            "originals": sorted(consumed), "acquisition_support": manifest["support"],
            "transformations": [step.to_dict() for step in effective_transforms], "calibration": dataset.calibration.to_dict(),
            "calibration_input_unit": manifest["support"]["input_unit"], "observation_output_unit": manifest["support"]["reference_unit"],
            "upstream_model_prediction_independence_verified": False, "external_review_authenticated": False}
