"""Bind finite fossil observations to the selected process, effort and acquisition records."""
from collections.abc import Mapping
import csv
from fractions import Fraction
from io import StringIO
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational
from .fossil_observations import verify_fossil_observations
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


REQUEST_FORMAT = "scicert-registered-fossil-observations-request/1"
_PREFIX = "REGISTERED_FOSSIL_OBSERVATIONS"
_REGIME = ("deposit", "laboratory", "instrument", "preservation_regime")
_ROOTS = ("specimen", "site", "source-family")


def _read_record(original, reference, format_id, names, code):
    document = fields(decode(original(reference), LIMITS), ("format", *names), code)
    require(document["format"] == format_id, code)
    return {key: document[key] for key in names}


def _same(original, reference, format_id, definition, code):
    contents = _read_record(original, reference, format_id, definition, code)
    require(canonical(contents, LIMITS) == canonical(definition, LIMITS), code)


def _bound(original, reference, format_id, row, code, *, extra=None):
    definition = {key: part for key, part in row.items() if key != "source_digest"}
    if extra is not None:
        definition.update(extra)
    _same(original, reference, format_id, definition, code)
    require(row["source_digest"] == reference["sha256"], code)


def _check_processes(value, selected, original):
    code = _PREFIX + "_PROCESS"
    states = {row["state_id"]: row for row in value["latent_states"]}
    processes = {row["process_id"]: row for row in value["observation_processes"]}
    fields(selected["states"], states, code)
    fields(selected["processes"], processes, code)
    for state, row in states.items():
        _bound(original, selected["states"][state], "scicert-fossil-latent-count/1", row, code)
    for process, row in processes.items():
        entry = fields(selected["processes"][process], ("process", "missingness"), code)
        _same(original, entry["missingness"], "scicert-fossil-missingness-warrant/1", {
            "process_id": process,
            "mechanism": row["missingness_mechanism"],
        }, _PREFIX + "_MISSINGNESS")
        require(entry["missingness"]["sha256"] == row["missingness_source_digest"], _PREFIX + "_MISSINGNESS")
        _bound(original, entry["process"], "scicert-fossil-observable-process/1", row, code,
               extra={"state_sha256": selected["states"][row["state_id"]]["sha256"],
                      "taxonomy_sha256": selected["taxonomy"]["sha256"]})
    return processes


def _check_effort(original, reference, observation, process):
    code = _PREFIX + "_EFFORT"
    effort = _read_record(original, reference, "scicert-fossil-observation-effort/1", (
        "observation_id", "process_id", "regime", "planned_attempts", "completed_attempts",
        "searched_area_m2", "collection_probability",
    ), code)
    require(effort["observation_id"] == observation["observation_id"]
            and effort["process_id"] == observation["process_id"]
            and effort["regime"] == {key: observation[key] for key in _REGIME}, code)
    planned, completed = effort["planned_attempts"], effort["completed_attempts"]
    require(type(planned) is int and type(completed) is int and planned > 0 and 0 <= completed <= planned, code)
    area = rational(effort["searched_area_m2"])
    require(area >= 0 and (not observation["recovered"] or (completed > 0 and area > 0)), code)
    require(effort["collection_probability"] == process["stage_probabilities"]["collection"], code)
    return effort


def _check_observations(value, selected, processes, original):
    code = _PREFIX + "_MEASUREMENT"
    observations = {row["observation_id"]: row for row in value["observations"]}
    fields(selected["observations"], observations, code)
    root_partitions, evidence_partitions = {}, {}
    sampling = {}
    for name, row in observations.items():
        partition = row["partition"]
        entry = fields(selected["observations"][name], ("measurement", "likelihood", "effort", "ancestry"), code)
        effort = _check_effort(original, entry["effort"], row, processes[row["process_id"]])
        ancestry = fields(entry["ancestry"], _ROOTS, _PREFIX + "_ANCESTRY")
        roots = {}
        for role, ref in ancestry.items():
            root = _read_record(original, ref, "scicert-fossil-acquisition-root/1",
                                ("role", "stable_id"), _PREFIX + "_ANCESTRY")
            identity = root["stable_id"]
            require(root["role"] == role and type(identity) is str and identity, _PREFIX + "_ANCESTRY")
            require(root_partitions.setdefault((role, identity), partition) == partition, _PREFIX + "_ANCESTRY_LEAKAGE")
            roots[role] = identity
        _bound(original, entry["measurement"], "scicert-registered-fossil-measurement/1", row, code,
               extra={
                   "effort_sha256": entry["effort"]["sha256"],
                   "ancestry_sha256": {role: ref["sha256"] for role, ref in ancestry.items()},
               })
        original(entry["likelihood"])
        require(entry["likelihood"]["sha256"] == row["observation_likelihood_digest"], code)
        evidence = {entry[role]["sha256"] for role in ("measurement", "likelihood", "effort")}
        require(len(evidence) == 3, code)
        for pin in evidence:
            require(evidence_partitions.setdefault(pin, partition) == partition, _PREFIX + "_EVIDENCE_LEAKAGE")
        sampling[name] = {
            "regime": effort["regime"], "planned_attempts": effort["planned_attempts"],
            "completed_attempts": effort["completed_attempts"], "searched_area_m2": effort["searched_area_m2"],
            "effort_sha256": entry["effort"]["sha256"], "acquisition_roots": roots,
            "partition": partition,
        }
    return sampling


def _shift_diagnostics(sampling):
    fitted = [row["regime"] for row in sampling.values() if row["partition"] == "calibration"]
    return {
        name: {
            "joint_regime_seen_in_calibration": row["regime"] in fitted,
            "factors_absent_from_calibration": [
                key for key in _REGIME if all(row["regime"][key] != regime[key] for regime in fitted)
            ],
        }
        for name, row in sampling.items() if row["partition"] == "withheld"
    }


def verify_registered_fossil_observations(value, *, request, attachments, budget=None):
    """Check selected originals alongside the conditional finite observation calculation."""
    code = _PREFIX + "_REQUEST"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    budget = budget or Budget(LIMITS)
    selected = fields(decode(request, LIMITS), ("format", "model", "states", "processes", "taxonomy", "observations"), code)
    require(selected["format"] == REQUEST_FORMAT, code)
    request_pin = raw_digest(request)
    read = original_reader(attachments.__getitem__, {request_pin}, prefix=_PREFIX)

    def original(reference):
        return read(verify_source_index(reference, read, budget, prefix=_PREFIX), LIMITS.bytes)

    result = verify_fossil_observations(value, attachments=attachments)
    _bound(original, selected["model"], "scicert-fossil-registered-model/1", value["model"], _PREFIX + "_MODEL",
           extra={"prediction_coverage": value["prediction_coverage"]})
    _bound(original, selected["taxonomy"], "scicert-fossil-taxonomic-calibration/1", value["taxonomic_model"],
           _PREFIX + "_TAXONOMY")
    processes = _check_processes(value, selected, original)
    sampling = _check_observations(value, selected, processes, original)
    return {**result, "registered_request_sha256": request_pin, "original_sampling": sampling,
            "registered_shift_diagnostics": _shift_diagnostics(sampling),
            "transfer_qualification": "NOT_ESTABLISHED"}


COUNT_SHIFT_REQUEST = "scicert-fossil-count-shift-request/1"
_COUNT_SHIFT_LIMITS = Limits(bytes=65_536, depth=12, nodes=4096)
_COUNT_SHIFT = "FOSSIL_COUNT_SHIFT"


def _read_count_shift_table(raw, selected_columns):
    try:
        reader = csv.DictReader(StringIO(raw.decode("utf-8"), newline=""), delimiter="\t", strict=True)
        header = reader.fieldnames
        require(header is not None and len(header) == len(set(header))
                and set(selected_columns) <= set(header), _COUNT_SHIFT + "_COLUMNS")
        rows = list(reader)
    except (UnicodeError, csv.Error) as error:
        raise VerificationError(_COUNT_SHIFT + "_TABLE") from error
    require(0 < len(rows) <= 256 and all(None not in row and None not in row.values() for row in rows),
            _COUNT_SHIFT + "_ROWS")
    return rows


def _count_shift_readout(row, columns):
    markers = columns["markers_added"]
    names = (columns["count"], columns["volume"], columns["markers_counted"], *markers)

    def exact(cell, pattern):
        if cell == "":
            return None
        require(re.fullmatch(pattern, cell) is not None, _COUNT_SHIFT + "_CELL")
        return Fraction(cell)

    count, volume, counted, *added = (
        exact(row[name], r"[0-9]{1,12}(?:\.[0-9]{1,10})?" if index == 1 else r"[0-9]{1,12}")
        for index, name in enumerate(names)
    )
    added_total = None if None in added else added[0] * (added[1] if len(added) == 2 else 1)
    can_normalize = count is not None and all(
        value is not None and value > 0 for value in (added_total, counted, volume)
    )
    return {
        "observed_count": None if count is None else int(count),
        "observation_status": "UNREPORTED" if count is None else "REPORTED",
        "sample_volume_cm3": None if volume is None else format_q(volume),
        "markers_counted": None if counted is None else int(counted),
        "markers_added": None if added_total is None else int(added_total),
        "nominal_count_per_cm3": format_q(count * added_total / (counted * volume)) if can_normalize else None,
        "certain_ecological_absence": False,
    }


def review_registered_fossil_count_shift(request, *, adopted_digest, attachments):
    """Reconstruct descriptive pollen counts on a host-selected source split.

    The host adopts the exact table locations and source-family/deposit mapping.
    Marker normalization is arithmetic for the reported sample. Site difference,
    blank readings, and a counted zero grant no field transfer or absence warrant.
    """
    code = _COUNT_SHIFT
    require(type(request) is bytes and raw_digest(request) == adopted_digest, code + "_REQUEST")
    require(isinstance(attachments, Mapping), code + "_REQUEST")
    selected = fields(decode(request, _COUNT_SHIFT_LIMITS), ("format", "sources"), code + "_REQUEST")
    require(selected["format"] == COUNT_SHIFT_REQUEST and type(selected["sources"]) is dict
            and 2 <= len(selected["sources"]) <= 8, code + "_REQUEST")
    read = original_reader(attachments.__getitem__, {adopted_digest}, prefix=code)
    budget = Budget(_COUNT_SHIFT_LIMITS)
    origins = {}
    deposits = {"calibration": set(), "withheld": set()}
    results = {}
    for name, source in selected["sources"].items():
        fields(source, ("original", "partition", "source_family", "site", "deposit", "columns", "rows"), code + "_SOURCE")
        partition = source["partition"]
        require(type(partition) is str and partition in deposits and all(
            type(source[role]) is str and source[role] for role in ("source_family", "site", "deposit")
        ), code + "_SOURCE")
        pin = verify_source_index(source["original"], read, budget, prefix=code)
        identities = {"source_family": source["source_family"], "site": source["site"], "original": pin}
        require(all(origins.setdefault((role, value), partition) == partition for role, value in identities.items()),
                code + "_HOLDOUT")
        columns = fields(source["columns"], ("count", "volume", "markers_counted", "markers_added"), code + "_COLUMNS")
        added = columns["markers_added"]
        require(type(added) is list and len(added) in (1, 2), code + "_COLUMNS")
        table_columns = (columns["count"], columns["volume"], columns["markers_counted"], *added)
        require(all(type(item) is str and item for item in table_columns)
                and len(table_columns) == len(set(table_columns)), code + "_COLUMNS")
        rows = _read_count_shift_table(read(pin, _COUNT_SHIFT_LIMITS.bytes), table_columns)
        refs = source["rows"]
        require(type(refs) is dict and 0 < len(refs) <= len(rows), code + "_ROW_LOCATOR")
        readouts, seen_rows = {}, set()
        for label, locator in refs.items():
            fields(locator, ("column", "value"), code + "_ROW_LOCATOR")
            column, value = locator["column"], locator["value"]
            require(all(type(item) is str and item for item in (column, value)), code + "_ROW_LOCATOR")
            matches = [index for index, row in enumerate(rows) if row.get(column) == value]
            require(len(matches) == 1 and matches[0] not in seen_rows, code + "_ROW_LOCATOR")
            seen_rows.add(matches[0])
            readouts[label] = {"locator": locator, **_count_shift_readout(rows[matches[0]], columns)}
        deposits[partition].add(source["deposit"])
        results[name] = {**identities, "partition": partition, "deposit": source["deposit"], "rows": readouts}
    shifted = deposits["withheld"] - deposits["calibration"]
    require(bool(deposits["calibration"]) and bool(shifted), code + "_DEPOSIT_SHIFT")
    return {
        "format": "scicert-fossil-count-shift-review/1",
        "request_sha256": adopted_digest,
        "sources": results,
        "shifted_deposits": sorted(shifted),
        "effort_calibration_scope": "REPORTED_MARKERS_AND_SAMPLE_VOLUME_ONLY",
        "classifier_and_detection_calibration": "NOT_ESTABLISHED",
        "transfer_qualification": "NOT_ESTABLISHED",
    }
