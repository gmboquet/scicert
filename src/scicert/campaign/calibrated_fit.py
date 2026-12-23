"""A measured linear fit with one uncertain additive correction per instrument or calibrated epoch.

At a fixed model, the worst squared loss is convex in each shared correction,
so its maximum is attained at a calibration endpoint. At that endpoint each
reported cell may take its most adverse admissible rounding error. The same
joint witness supplies the subgradient for all coefficients and the intercept.
"""
from collections import defaultdict
from fractions import Fraction

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy.observed_training import symbol_scale
from . import calibrated_promotion as calibration
from . import calibration_epochs as epochs
from . import linear_fit
from .measured_fit import bounded, canonical_doc, dot

PROFILE = "shared-calibrated-linear-full-batch-step/v1"
CONFIG = "scicert-shared-calibrated-linear-fit/1"
TRAINER = "scicert-shared-calibrated-linear-trainer/1"
CHECKPOINT = linear_fit.CHECKPOINT
OBJECTIVE = "worst-joint-half-mean-squared-coordinate-error"


def study(declaration, basis, files, checked, excluded):
    """Bind the original upstream reference tables to the signed measured acquisitions."""
    from .observed_promotion import _chart
    rule = basis["verified_learning"]
    design = rule["fit_calibration"]
    code = "CALIBRATED_FIT_DESIGN"
    require(type(design) is dict and type(design.get("measurement_calibration")) is dict, code)
    timed = design["measurement_calibration"].get("rule") == epochs.RULE
    require(set(design) == {"measurement_calibration", "source_groups"} | ({"acquisition_clocks"} if timed else set()), code)
    sources = design["source_groups"]
    rows = declaration["measured_rows"]
    require(type(sources) is dict and sources.keys() == {r["source"] for r in rows}, code)
    target = basis["target"]
    semantics = basis["promotion_measurements"][0]["semantics"]
    dimension, target_scale, _ = _chart(target["unit"], semantics)
    _, loss_scale = symbol_scale(basis["criterion_unit"], difference=True)
    plan = {**design, "semantics":semantics, "error_unit":basis["criterion_unit"]}
    spec = design["measurement_calibration"]
    require(type(spec) is dict and set(spec) == {"rule", "groups"}, code)
    protected = {s for c in declaration["promotion_roster"] for s in (c["family"], *c["members"])}
    protected.update(r["predictor_source"] for r in rule["predictors"])
    if "measurement_calibration" in rule:
        protected.update(calibration.pins(rule))
    calibration.validate_groups(spec, list(sources.values()), protected | set(sources) | {declaration["checkpoint"]},
                                semantics, _chart, dimension)
    pins = calibration.pins(plan)
    clocks = design.get("acquisition_clocks", {})
    if timed:
        require(type(clocks) is dict and clocks.keys() == sources.keys() and
                all(type(pin) is str and pin in files and raw_digest(files[pin]) == pin for pin in clocks.values())
                and len(set(clocks.values())) == len(clocks) and
                set(clocks.values()).isdisjoint(pins | protected | set(sources) | {declaration["checkpoint"]}), "CALIBRATED_FIT_CLOCK")
        pins.update(clocks.values())
    require(sorted(pins) == declaration["fit_calibration_materials"], "CALIBRATED_FIT_MATERIALS")
    require(pins.isdisjoint(excluded), "CALIBRATED_FIT_STANDARD_WITHDRAWN")
    roster = calibration.calibrate_roster(plan, files)
    instruments = {}
    # Convert temperature *differences* back to the model's target coordinates.
    factor = loss_scale / target_scale
    for group, device in roster.items():
        if timed:
            require(device["drift_status"] == "WITHIN_LIMIT", "CALIBRATED_FIT_DRIFT_" + device["drift_status"])
        for band in device["epochs"] if timed else [device]:
            key = epochs.correction_key(group,band["epoch"]) if timed else group
            instruments[key] = {**band, **{end:format_q(bounded(rational(band[end],2048) * factor))
                                            for end in ("lower", "upper")}}
    acquisitions, records = {}, {}
    timestamps = {}
    for row in rows:
        query = decode(files[row["request"]])
        group = sources[row["source"]]
        device = spec["groups"][group]
        require({device["readings"], device["references"]} <= set(query["upstream"]),
                "CALIBRATED_FIT_PUBLISHER_ORIGIN")
        shared = group
        timing = {}
        if timed:
            pin = clocks[row["source"]]
            require(pin in query["upstream"], "CALIBRATED_FIT_CLOCK_ORIGIN")
            publisher = decode(files[row["measurement_origin"]])["attestation"]
            epochs.check_recorded_by(roster[group], publisher["issued_at"])
            if pin not in timestamps:
                timestamps[pin] = epochs.fit_clock(files[pin],row["source"],query["locator"]["column"],group)
            label = query["locator"]["value"]
            require(label in timestamps[pin], "CALIBRATED_FIT_CLOCK_ROW")
            when = timestamps[pin][label]
            epoch = epochs.locate(roster[group],when)["epoch"]
            shared = epochs.correction_key(group,epoch)
            timing = {"instrument_group":group,"epoch":epoch,epochs.TIME:when,"clock":pin}
        acquisition = (query["publisher"], query["acquisition"])
        require(acquisitions.setdefault(acquisition, group) == group, "CALIBRATED_FIT_ACQUISITION_SPLIT")
        values = checked[row["record"]][1]["identified_target_values"]
        reported = calibration._point(rational(values[0],1024), target["unit"], plan)
        radius = bounded(calibration._display_radius(reported, device, plan) * factor)
        records[row["record"]] = {"group":shared, "radius":format_q(radius), **timing}
    return {"instruments":instruments, "records":records, "coordinate_unit":target["unit"],
            "standard_materials":sorted(pins), "physical_transfer_independently_established":False,
            **({"epoch_calibration":roster,"calibration_unit":basis["criterion_unit"]} if timed else {})}


def _worst_at(rows, correction):
    total = Fraction(0)
    chosen = {}
    for record, predicted, reported, radius in rows:
        residual = bounded(predicted - reported - correction)
        rounding = -radius if residual >= 0 else radius
        error = bounded(residual - rounding)
        total = bounded(total + bounded(error * error))
        chosen[record] = rounding
    return total, chosen


def _worst_batch(weights, bias, batch, records, evidence):
    grouped = defaultdict(list)
    for record, (xs, y) in zip(records, batch, strict=True):
        field = evidence["records"][record]
        grouped[field["group"]].append((record, dot(weights,bias,xs), y, rational(field["radius"])))
    total = Fraction(0)
    corrections, rounding = {}, {}
    for group, rows in grouped.items():
        band = evidence["instruments"][group]
        lower, upper = rational(band["lower"]), rational(band["upper"])
        correction = lower
        loss, chosen = _worst_at(rows, lower)
        if lower != upper:
            other, at_upper = _worst_at(rows, upper)
            if other > loss:
                correction, loss, chosen = upper, other, at_upper
        corrections[group] = correction
        rounding.update(chosen)
        total = bounded(total + loss)
    targets = [(xs, bounded(y + corrections[evidence["records"][rec]["group"]] + rounding[rec]))
               for rec, (xs,y) in zip(records,batch,strict=True)]
    witness = {"shared_corrections":{g:format_q(v) for g,v in corrections.items()},
               "reading_corrections":{r:format_q(v) for r,v in rounding.items()}}
    return targets, bounded(total / (2 * len(batch))), witness


def transition(pre, features, target, config_raw, rows, records, evidence):
    config = canonical_doc(config_raw, ("learning_rate",), CONFIG)
    rate = rational(config["learning_rate"],128)
    require(rate > 0, "LINEAR_FIT_LEARNING_RATE")
    schema, weights, bias = linear_fit._parameters(pre, features, target)
    targets, before, first = _worst_batch(weights, bias, rows, records, evidence)
    next_w, next_b, _ = linear_fit._step(weights, bias, targets, rate)
    expected = linear_fit.encode_checkpoint(schema, next_w, next_b)
    _, after, last = _worst_batch(next_w, next_b, rows, records, evidence)
    return expected, before, {"objective_after":format_q(after), "maximizer_before":first, "maximizer_after":last,
                              "standard_materials":evidence["standard_materials"],
                              **({"epoch_calibration":evidence["epoch_calibration"], "calibration_unit":evidence["calibration_unit"],
                                  "row_calibration":evidence["records"]} if "epoch_calibration" in evidence else {}),
                              "target_coordinate_unit":target["unit"], "physical_transfer_independently_established":False}


def check_selected_materials(con, job, decision):
    """Reopen the calibration originals and their checkpoint edges on current use."""
    key = job["scientific_protocol"]
    row = con.execute("SELECT original FROM science_protocols WHERE id=?", (key,)).fetchone()
    require(row and raw_digest(row[0]) == key, "CALIBRATED_FIT_ANCESTRY")
    study = decode(row[0])
    standards = study.get("fit_calibration_materials")
    require(type(standards) is list and standards and set(standards) <= set(decision["authority_dependencies"]),
            "CALIBRATED_FIT_ANCESTRY")
    for pin in standards:
        raw = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (pin,)).fetchone()
        edge = con.execute("SELECT 1 FROM training_dependencies WHERE kind='checkpoint' AND identity=? "
                           "AND parent_kind='calibrated_update' AND parent=?", (decision["candidate"],pin)).fetchone()
        require(raw and raw_digest(raw[0]) == pin and edge, "CALIBRATED_FIT_ANCESTRY")
