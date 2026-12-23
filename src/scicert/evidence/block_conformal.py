"""Split conformal bands for all registered measurements in one future acquisition block.

Each calibration score is a block's maximum absolute error. Conditional on a fixed
predictor, exchangeability of the complete calibration and future blocks gives a
marginal rank guarantee for a future block. Dependence inside a block is unrestricted.
Different block sizes are allowed only under that same block-level sampling premise.
The observed validation fraction is descriptive. Neither file identities nor a good
observed fraction establish the sampling premise, predictive execution or chronology.
"""
from collections.abc import Mapping
import csv
from fractions import Fraction
from io import StringIO
import re

from ..core.budget import Budget, Limits
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics.rational import format_q, rational
from ..policy.observed_training import _number, validate_target_chart
from . import conformal


PROTOCOL = "scicert-block-conformal-protocol/1"
REQUEST = "scicert-block-conformal-request/1"
FORECASTS = "scicert-block-forecast-manifest/1"
MEASUREMENTS = "scicert-block-measurement-manifest/1"
REPORT = "scicert-block-conformal-report/1"
LANGUAGE_FORMAT = "scicert-language-block-conformal-validation/1"
METHOD = "split-conformal/block-maximum-absolute-error/v1"
ASSUMPTIONS = (
    "predictor-and-score-fixed-independently-of-calibration-and-validation-outcomes",
    "complete-acquisition-blocks-including-size-and-case-selection-are-independent-and-exchangeable",
    "finite-measurable-scores-in-a-common-physical-coordinate-system",
)
LIMITS = Limits(bytes=1_000_000, depth=16, nodes=100_000, string_chars=512,
                input_integer_bits=128, arithmetic_bits=1024, steps=250_000)
KEYS = ("protocol_digest", "forecasts_digest", "measurements_digest")
STUDY = {"target", "risk"}
MAX_CASES = 4096
DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")


def _fields(obj, keys, code):
    require(type(obj) is dict and set(obj) == set(keys), code)


def _digest(s):
    require(type(s) is str and DIGEST.fullmatch(s), "BLOCK_CONFORMAL_DIGEST")


def _label(s):
    return type(s) is str and 0 < len(s) <= 128 and s == s.strip()


def _roster(p):
    blocks = p["blocks"]
    require(type(blocks) is list and 2 <= len(blocks) <= 1024, "BLOCK_CONFORMAL_ROSTER")
    ids, families, cases = set(), set(), {}
    for block in blocks:
        _fields(block, ("block", "family", "partition", "cases"), "BLOCK_CONFORMAL_BLOCK")
        name, family, split = block["block"], block["family"], block["partition"]
        _digest(family)
        require(_label(name) and name not in ids and family not in families and
                split in ("calibration", "validation"), "BLOCK_CONFORMAL_BLOCK_REUSE")
        ids.add(name)
        families.add(family)
        require(type(block["cases"]) is list and 0 < len(block["cases"]) <= MAX_CASES-len(cases),
                "BLOCK_CONFORMAL_CASE_ROSTER")
        for row in block["cases"]:
            _fields(row, ("case", "spatial_support", "temporal_support"), "BLOCK_CONFORMAL_CASE_ROSTER")
            case = row["case"]
            require(all(_label(v) for v in row.values()) and case not in cases, "BLOCK_CONFORMAL_CASE_REUSE")
            cases[case] = (name, family, split, row["spatial_support"], row["temporal_support"])
    require({b["partition"] for b in blocks} == {"calibration", "validation"}, "BLOCK_CONFORMAL_PARTITIONS")
    return cases, families


def _table(raw, roster, *, forecast):
    """Exact long-format CSV, with target/unit labels carried by its content-pinned manifest."""
    column = "forecast" if forecast else "measurement"
    header = ("case","block","family","partition","spatial_support","temporal_support",column)
    values = {}
    try:
        reader = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        require(tuple(next(reader, ())) == header, "BLOCK_CONFORMAL_TABLE_SCHEMA")
        for cells in reader:
            require(len(cells) == len(header), "BLOCK_CONFORMAL_TABLE_SCHEMA")
            case = cells[0]
            require(case in roster and case not in values and tuple(cells[1:-1]) == roster[case],
                    "BLOCK_CONFORMAL_ROW_BINDING")
            values[case] = rational(_number(cells[-1]),128)
    except (UnicodeError, csv.Error) as e:
        raise VerificationError("BLOCK_CONFORMAL_TABLE_SCHEMA") from e
    require(values.keys() == roster.keys(), "BLOCK_CONFORMAL_MISSING_CASE")
    return values


def _inventory(p, families, forbidden, file):
    rows = p["fit_inputs"]
    require(type(rows) is list and len(rows) <= 128, "BLOCK_CONFORMAL_FIT_INVENTORY")
    fit_sources = set()
    for row in rows:
        _fields(row, ("family","source"), "BLOCK_CONFORMAL_FIT_INVENTORY")
        source, family = row["source"], row["family"]
        _digest(source)
        _digest(family)
        require(source not in fit_sources and family not in families and
                source not in forbidden and source not in families and family not in forbidden, "BLOCK_CONFORMAL_FIT_OVERLAP")
        file(source)
        fit_sources.add(source)
    return len({row["family"] for row in rows})


def evaluate(value, attachments, request):
    """Verify the host-selected protocol, retained forecasts and original measurement table."""
    require(isinstance(value, Mapping) and set(value)-{"format"} in (set(KEYS), set(KEYS)|STUDY) and
            value.get("format", LANGUAGE_FORMAT) == LANGUAGE_FORMAT and isinstance(attachments, Mapping)
            and len(attachments) <= 4096 and type(request) is bytes, "BLOCK_CONFORMAL_INPUT")
    req = decode(request, LIMITS)
    _fields(req, ("format", *KEYS, "target", "risk"), "BLOCK_CONFORMAL_REQUEST")
    require(req["format"] == REQUEST and all(req[k] == value[k] for k in KEYS)
            and all(value[k] == req[k] for k in STUDY if k in value), "BLOCK_CONFORMAL_REQUEST_BINDING")
    risk = rational(req["risk"], 64)
    require(0 < risk < 1, "BLOCK_CONFORMAL_RISK")
    total_bytes = 0
    checked = set()

    def file(key):
        nonlocal total_bytes
        _digest(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and 0 < len(raw) <= 4_000_000, "BLOCK_CONFORMAL_ORIGINAL_REQUIRED")
        if key not in checked:
            total_bytes += len(raw)
            require(total_bytes <= 16_000_000 and raw_digest(raw) == key, "BLOCK_CONFORMAL_ORIGINAL_BINDING")
            checked.add(key)
        return raw

    p, forecasts, observations = (decode(file(req[k]), LIMITS) for k in KEYS)
    _fields(p, ("format","method","target","risk","report_unit","report_chart","model","configuration","fit_inputs",
                "assumptions","blocks"), "BLOCK_CONFORMAL_PROTOCOL")
    require(p["format"] == PROTOCOL and p["method"] == METHOD and _label(p["target"]) and
            p["target"] == req["target"] and p["risk"] == req["risk"] and p["assumptions"] == list(ASSUMPTIONS),
            "BLOCK_CONFORMAL_PROTOCOL")
    _fields(forecasts, ("format","protocol_digest","target","model","configuration","unit","chart","table"),
            "BLOCK_CONFORMAL_FORECAST_MANIFEST")
    _fields(observations, ("format","protocol_digest","target","publisher","unit","chart","table"),
            "BLOCK_CONFORMAL_MEASUREMENT_MANIFEST")
    require(forecasts["format"] == FORECASTS and observations["format"] == MEASUREMENTS and
            _label(observations["publisher"]) and all(doc["target"] == p["target"] and
            doc["protocol_digest"] == req["protocol_digest"] for doc in (forecasts,observations)) and
            all(forecasts[k] == p[k] for k in ("model","configuration")), "BLOCK_CONFORMAL_MANIFEST_BINDING")
    roots = [p["model"],p["configuration"],forecasts["table"],observations["table"],*(req[k] for k in KEYS)]
    for key in roots:
        file(key)
    require(len(set(roots)) == len(roots), "BLOCK_CONFORMAL_ORIGINAL_ROLE_REUSE")
    roster, families = _roster(p)
    require(families.isdisjoint(roots), "BLOCK_CONFORMAL_ORIGINAL_ROLE_REUSE")
    fit_count = _inventory(p, families, set(roots), file)
    budget = Budget(LIMITS)
    chart = {"unit":p["report_unit"], "chart":p["report_chart"]}
    for spec in (forecasts, observations, chart):
        validate_target_chart(spec)
    typ, scale, offset = unit(chart["chart"], budget)
    report_values = []
    for document, forecast in ((forecasts,True),(observations,False)):
        incoming, factor, origin = unit(document["chart"], budget)
        require(incoming == typ, "BLOCK_CONFORMAL_CHART")
        cells = _table(file(document["table"]), roster, forecast=forecast)
        report_values.append({k:budget.fraction((factor*v + origin - offset)/scale) for k,v in cells.items()})
    predictions, measurements = report_values
    errors = {k:budget.fraction(abs(measurements[k]-predictions[k])) for k in roster}
    maxima = {b["block"]:max(errors[row["case"]] for row in b["cases"]) for b in p["blocks"]}
    calibration = [b for b in p["blocks"] if b["partition"] == "calibration"]
    held = [b for b in p["blocks"] if b["partition"] == "validation"]
    n = len(calibration)
    k = conformal.rank_for(n, req["risk"])
    difference = {"kind":"difference", "dimension":list(typ[1])}
    error_chart = {"type":difference,"scale":p["report_chart"]["scale"],"offset":"0/1"}
    # The generic rank/cutoff checker works in reference difference units. All
    # row reports and intervals below are converted back to the requested chart.
    proc = {"format":conformal.FORMAT,"output_type":difference,"calibration_count":n,"rank":k,
            "calibration_error":"0/1","test_error":"0/1","risk":req["risk"]}
    rank_record = conformal.cutoff_record(proc, [format_q(maxima[b["block"]]*scale) for b in calibration])
    conformal.check_cutoff(rank_record)
    radius = None if rank_record["cutoff"] is None else rational(rank_record["cutoff"],256)/scale
    blocks = []
    covered_blocks = covered_rows = row_count = 0
    for b in p["blocks"]:
        maximum = maxima[b["block"]]
        block = {"block":b["block"],"family":b["family"],"partition":b["partition"],"rows":len(b["cases"]),
                 "maximum_absolute_error":format_q(maximum)}
        if b["partition"] == "validation":
            block["all_cases_covered"] = radius is None or maximum <= radius
            covered_blocks += int(block["all_cases_covered"])
            block["cases"] = []
            for row in b["cases"]:
                case = row["case"]
                center = predictions[case]
                covered = radius is None or errors[case] <= radius
                covered_rows += int(covered)
                row_count += 1
                block["cases"].append({**row,"forecast":format_q(center),"measurement":format_q(measurements[case]),
                    "absolute_error":format_q(errors[case]),"covered":covered,
                    "lower":None if radius is None else format_q(center-radius),
                    "upper":None if radius is None else format_q(center+radius)})
        blocks.append(block)
    return {"status":"OPEN","block_conformal":{
        "format":REPORT, "target":p["target"], "risk":req["risk"], "method":METHOD,
        "request_digest":raw_digest(request), **{key:req[key] for key in KEYS},
        "model":p["model"], "configuration":p["configuration"], "fit_family_count":fit_count,
        "calibration_block_count":n,"calibration_row_count":sum(len(b["cases"]) for b in calibration),
        "validation_block_count":len(held),"validation_row_count":row_count,
        "validation_blocks_covered":covered_blocks,"validation_rows_covered":covered_rows,
        "observed_simultaneous_validation_coverage":format_q(Fraction(covered_blocks,len(held))),
        "rank":k, "cutoff":None if radius is None else format_q(radius),"cutoff_chart":error_chart,
        "interval_chart":chart,"finite_radius":radius is not None,"cutoff_record":rank_record,
        "future_block_marginal_coverage_lower_bound_under_assumptions":format_q(Fraction(k,n+1)),
        "conditional_on_realized_calibration_coverage_established":False,
        "simultaneous_coverage_across_future_blocks_established":False,"blocks":blocks,
        "assumptions":list(ASSUMPTIONS),"exchangeability_established":False,
        "acquisition_independence_established":False,"prospective_registration_established":False,
        "unreported_training_exposure_excluded":False,"external_model_execution_verified":False,
        "measurement_accuracy_established":False,"kernel_checked":False,"scientific_qualification_established":False}}
