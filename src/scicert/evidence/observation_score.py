"""Source-bound error scores over a registered held-out observation roster."""
from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from ..core.store import StoredAttachments
from ..numerics.rational import format_q, rational
from .observations import _csv_record, _digest, _fields, _unit, verify_real_observation


FORMAT = "scicert-observation-score/0.1"
PROFILE = "observation-score/v1"
PROFILE_FORMAT = "scicert-observation-score-profile/0.1"
REQUEST_FORMAT = "scicert-observation-score-request/0.1"
METRIC_POWERS = {"mean-absolute-error/v1": 1, "mean-squared-error/v1": 2}
MAX_ROSTER = 256
MAX_ATTACHMENT_BYTES = 1_000_000


def _label(value, code):
    require(type(value) is str and 0 < len(value) <= 128
            and all(32 <= ord(character) <= 126 for character in value), code)
    return value


def _read_attachments(attachments, keys, budget, retained):
    require(isinstance(attachments, (Mapping, StoredAttachments)), "SCORE_ATTACHMENTS")
    total = sum(map(len, retained.values()))
    for key in sorted(set(keys) - retained.keys()):
        budget.tick()
        remaining = min(MAX_ATTACHMENT_BYTES, budget.limits.bytes - total)
        require(remaining > 0, "BYTE_LIMIT")
        if isinstance(attachments, StoredAttachments):
            raw = attachments.get_bounded(key, remaining)
        else:
            raw = attachments.get(key)
        require(type(raw) is bytes, "SCORE_ATTACHMENT_REQUIRED", key)
        require(len(raw) <= remaining, "BYTE_LIMIT")
        total += len(raw)
        require(raw_digest(raw) == key, "SCORE_ATTACHMENT_BINDING", key)
        retained[key] = raw


def evaluate_observation_score(source, *, request, attachments, budget=None):
    """Reconstruct per-unit and equally weighted loss intervals from original bytes."""
    budget = Budget() if budget is None else budget
    require(type(source) is bytes and type(request) is bytes, "SCORE_REQUEST_BYTES")
    limits = budget.limits
    packet = _fields(ingress(source, limits), {"format", "profile_sha256", "observations"}, "SCORE_PACKET_FIELDS")
    require(packet["format"] == FORMAT, "SCORE_FORMAT")
    profile_digest = _digest(packet["profile_sha256"], "SCORE_PROFILE_DIGEST")
    request_data = _fields(ingress(request, limits), {"format", "source_sha256", "profile_sha256"},
                           "SCORE_REQUEST_FIELDS")
    require(request_data == {"format": REQUEST_FORMAT, "source_sha256": raw_digest(source),
                             "profile_sha256": profile_digest}, "SCORE_REQUEST_BINDING")
    retained = {}
    _read_attachments(attachments, [profile_digest], budget, retained)
    profile = _fields(ingress(retained[profile_digest], limits),
                      {"format", "metric", "study", "partition", "unit", "exposure_unit", "columns",
                       "observation_sha256"},
                      "SCORE_PROFILE_FIELDS")
    require(profile["format"] == PROFILE_FORMAT, "SCORE_PROFILE_FORMAT")
    metric = _label(profile["metric"], "SCORE_METRIC")
    study = _label(profile["study"], "SCORE_STUDY")
    partition = profile["partition"]
    require(partition in ("validation", "replication"), "SCORE_PARTITION")
    unit = _unit(profile["unit"])
    exposure_unit = _unit(profile["exposure_unit"])
    columns = _fields(profile["columns"], {"independent_unit", "mask", "exposure"}, "SCORE_COLUMNS")
    selected_columns = {_label(name, "SCORE_COLUMNS") for name in columns.values()}
    require(len(selected_columns) == 3, "SCORE_COLUMNS")
    roster = profile["observation_sha256"]
    observations = packet["observations"]
    require(type(roster) is list and 0 < len(roster) <= MAX_ROSTER
            and type(observations) is list and len(observations) == len(roster), "SCORE_ROSTER")
    require(all(_digest(key, "SCORE_OBSERVATION_DIGEST") for key in roster)
            and len(set(roster)) == len(roster), "SCORE_ROSTER")

    keys = {profile_digest}
    calibration_keys = set()
    for observation, identity in zip(observations, roster):
        budget.tick()
        require(type(observation) is dict and observation.get("format") in (
            "scicert-public-observation/0.1", "scicert-public-observation/0.2"), "SCORE_PUBLIC_OBSERVATION")
        require(raw_digest(canonical(observation, limits)) == identity, "SCORE_ROSTER_BINDING")
        for field in ("source_digest", "operator_digest", "calibration_digest"):
            key = _digest(observation.get(field), "SCORE_ATTACHMENT_DIGEST")
            keys.add(key)
            if field == "calibration_digest":
                calibration_keys.add(key)
    _read_attachments(attachments, keys, budget, retained)
    for key in sorted(calibration_keys):
        calibration = ingress(retained[key], limits)
        require(type(calibration) is dict and calibration.get("format") == "scicert-observation-calibration/0.2",
                "SCORE_RECOMPUTED_CALIBRATION_REQUIRED")
        keys.add(_digest(calibration.get("source_digest"), "SCORE_CALIBRATION_SOURCE"))
    _read_attachments(attachments, keys, budget, retained)

    power = METRIC_POWERS.get(metric)
    score_unit = None if power is None else [value * power for value in unit]
    require(score_unit is None or all(-2**63 <= value < 2**63 for value in score_unit), "SCORE_UNIT")
    seen_rows, seen_ids = set(), set()
    fit_rows, locations, groups, rows = set(), {}, {}, []
    group_units = {}

    def locate(source_digest, key_column, row_key):
        locator = (source_digest, key_column, row_key)
        if locator not in locations:
            locations[locator] = _csv_record(retained[source_digest], {"row_key_column": key_column, "row_key": row_key})
        return locations[locator]

    for observation, identity in zip(observations, roster):
        budget.tick()
        witness = verify_real_observation(observation, attachments=retained)
        require(witness["unit"] == unit and witness["study"] == study and witness["partition"] == partition,
                "SCORE_OBSERVATION_SCOPE")
        locator = witness["source_locator"]
        source_digest = witness["source_digest"]
        record, header, row_index = locate(source_digest, locator["row_key_column"], locator["row_key"])
        require(None not in record and None not in record.values(), "SCORE_SOURCE_ROW")
        row_identity = (source_digest, row_index)
        require(row_identity not in seen_rows and witness["id"] not in seen_ids, "SCORE_DUPLICATE_OBSERVATION")
        seen_rows.add(row_identity)
        seen_ids.add(witness["id"])
        for fitted in witness["calibration_row_keys"]:
            fit_source = witness["calibration_source_digest"]
            _, _, fit_index = locate(fit_source, witness["calibration_row_key_column"], fitted)
            fit_rows.add((fit_source, fit_index))
        require(selected_columns <= set(header) and not selected_columns.intersection(
            value for key, value in observation["source_row"].items() if key.endswith("_column")
        ), "SCORE_COLUMNS")
        group = _label(record[columns["independent_unit"]], "SCORE_INDEPENDENT_UNIT")
        mask = record[columns["mask"]]
        require(mask in ("include", "exclude"), "SCORE_MASK")
        exposure = budget.fraction(rational(record[columns["exposure"]], limits.input_integer_bits))
        require(exposure >= 0 and (mask == "exclude" or exposure > 0), "SCORE_EXPOSURE")
        group_rows = groups.setdefault(group, [])
        row = {"observation_sha256": identity, "independent_unit": group, "mask": mask, "exposure": format_q(exposure),
               "censoring": witness["censoring"], "missing": witness.get("identification_mode") == "unresolved",
               "bias_groups": sorted(witness["bias_groups"]), "loss": None}
        rows.append(row)
        if mask == "exclude":
            continue
        for bias in witness["bias_groups"]:
            group_units.setdefault(bias, set()).add(group)
        loss = None
        if power is not None and not row["missing"]:
            point = witness["absolute_discrepancy"]
            lower = witness.get("absolute_discrepancy_lower", point)
            upper = witness.get("absolute_discrepancy_upper", point)
            loss = tuple(budget.fraction(rational(bound, limits.arithmetic_bits)**power) for bound in (lower, upper))
            row["loss"] = [format_q(bound) for bound in loss]
        group_rows.append((exposure, loss))

    require(not seen_rows & fit_rows, "CALIBRATION_VALIDATION_LEAKAGE")
    shared = {bias: sorted(units) for bias, units in sorted(group_units.items()) if len(units) > 1}
    unresolved = []
    if power is None:
        unresolved.append("UNSUPPORTED_SCORE_METRIC")
    if any(row["mask"] == "include" and row["missing"] for row in rows):
        unresolved.append("MISSING_INCLUDED_OBSERVATION")
    if any(not records for records in groups.values()):
        unresolved.append("NO_INCLUDED_UNIT_OBSERVATIONS")
    if shared:
        unresolved.append("SHARED_SYSTEMATIC_ERROR")

    unit_scores = []
    for group, records in sorted(groups.items()):
        exposure_sum = Fraction(0)
        lower, upper = Fraction(0), Fraction(0)
        missing_loss = not records
        for exposure, loss in records:
            exposure_sum = budget.fraction(exposure_sum + exposure)
            if loss is None:
                missing_loss = True
            else:
                lower = budget.fraction(lower + exposure * loss[0])
                upper = budget.fraction(upper + exposure * loss[1])
        interval = None if missing_loss else (
            budget.fraction(lower / exposure_sum), budget.fraction(upper / exposure_sum)
        )
        unit_scores.append((group, len(records), exposure_sum, interval))
    score = None
    if not unresolved:
        totals = [Fraction(0), Fraction(0)]
        for _, _, _, interval in unit_scores:
            totals = [budget.fraction(value + bound) for value, bound in zip(totals, interval)]
        score = [format_q(budget.fraction(value / len(unit_scores))) for value in totals]
    return {
        "format": "scicert-observation-score-result/0.1",
        "status": "OPEN" if unresolved else "SCORE_COMPUTED",
        "source_sha256": raw_digest(source), "request_sha256": raw_digest(request), "profile_sha256": profile_digest,
        "study": study, "partition": partition, "metric": metric, "observation_unit": unit,
        "exposure_unit": exposure_unit, "score_unit": score_unit,
        "aggregation": "exposure-weighted-within-equal-weight-across-units/v1",
        "score_interval": score, "unresolved": unresolved, "shared_bias_across_units": shared, "rows": rows,
        "units": [{"id": group, "included_rows": count, "exposure": format_q(exposure),
                   "score_interval": None if interval is None else [format_q(x) for x in interval]}
                  for group, count, exposure, interval in unit_scores],
        "independence_established": False, "physical_qualification": "NOT_ESTABLISHED",
    }
