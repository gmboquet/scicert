"""Protected scalar forecast comparisons with a shared additive instrument correction.

Reference enclosures and instrument readings are reopened for every assessment.
Cases share the correction for their instrument or its measured epoch. Each registered performance
criterion is bounded over the resulting Cartesian set of possible corrections.
"""
import csv
from collections import defaultdict
from fractions import Fraction
from io import StringIO

from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational
from ..policy.observed_training import _number
from . import calibration_epochs as epochs


RULE = "shared-additive-reference-calibration/v1"
QUANTIZED = "shared-additive-reference-calibration-with-display-resolution/v1"
COLUMN = "instrument_group"
ZERO = Fraction(0)


def pins(plan):
    return {spec[k] for spec in plan["measurement_calibration"]["groups"].values() for k in ("readings","references")}


def validate(plan, cases, reserved, chart, dimension):
    code = "PROMOTION_CALIBRATION_PLAN"
    validate_groups(plan["measurement_calibration"], [c[COLUMN] for c in cases], reserved, plan["semantics"], chart, dimension)
    for case in cases:
        reserved_columns = {COLUMN,epochs.TIME} if plan["measurement_calibration"]["rule"] == epochs.RULE else {COLUMN}
        require(reserved_columns.isdisjoint((case["locator"]["column"],case["locator"]["measurement_column"])), code)



def validate_groups(calibration, assignments, reserved, semantics, chart, dimension):
    code = "PROMOTION_CALIBRATION_PLAN"
    require(type(calibration) is dict and set(calibration) in ({"rule","groups"},{"rule","groups","certificates"})
            and calibration["rule"] in (RULE,QUANTIZED,epochs.RULE), code)
    groups = calibration["groups"]
    require(type(groups) is dict and 0 < len(groups) <= len(assignments) and
            all(type(name) is str for name in assignments) and set(groups) == set(assignments), code)
    if "certificates" in calibration:
        require(type(calibration["certificates"]) is dict and calibration["certificates"].keys() == groups.keys(),
                "METROLOGY_CERTIFICATES")
    from .observed_promotion import _digest
    sources = set()
    for group, spec in groups.items():
        fields = {"readings","references","reading_unit","reference_unit"}
        if calibration["rule"] == epochs.RULE:
            fields.update(("maximum_change","change_unit"))
        rounded_epoch = calibration["rule"] == epochs.RULE and type(spec) is dict and "display_increment" in spec
        if calibration["rule"] == QUANTIZED or rounded_epoch:
            fields.add("display_increment")
        require(type(group) is str and 0 < len(group) <= 128 and group == group.strip() and
                type(spec) is dict and set(spec) == fields, code)
        if calibration["rule"] == epochs.RULE:
            require(rational(spec["maximum_change"],128) >= 0 and
                    chart(spec["change_unit"],"linear-difference")[0] == dimension, "CALIBRATION_DRIFT_LIMIT")
        if "display_increment" in fields:
            require(rational(spec["display_increment"],128)>0, "PROMOTION_CALIBRATION_RESOLUTION")
        for k in ("readings","references"):
            _digest(spec[k])
            require(spec[k] not in reserved | sources, "PROMOTION_CALIBRATION_REUSE")
            sources.add(spec[k])
        for k in ("reading_unit","reference_unit"):
            require(chart(spec[k],semantics)[0] == dimension, "PROMOTION_CALIBRATION_UNIT")

def _standards(raw, columns):
    try:
        rows = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        header = next(rows, [])
        require(len(header) == len(columns) and set(header) == set(columns), "PROMOTION_CALIBRATION_COLUMNS")
        standards = {}
        for cells in rows:
            require(len(cells) == len(header), "PROMOTION_CALIBRATION_COLUMNS")
            row = dict(zip(header,cells,strict=True))
            key = row["standard_id"]
            require(0 < len(key) <= 128 and key.strip() == key and key not in standards and
                    len(standards) < 4096, "PROMOTION_CALIBRATION_STANDARDS")
            standards[key] = row
    except (csv.Error, UnicodeError) as exc:
        raise VerificationError("PROMOTION_CALIBRATION_CSV") from exc
    require(standards, "PROMOTION_CALIBRATION_STANDARDS")
    return standards


def _point(value, symbol, plan):
    from .observed_promotion import _chart
    _, scale, origin = _chart(symbol,plan["semantics"])
    _, error_scale, _ = _chart(plan["error_unit"], "linear-difference")
    return _bounded((value * scale + origin) / error_scale)


def _bounded(value):
    require(max(abs(value.numerator).bit_length(),value.denominator.bit_length()) <= 2048,
            "PROMOTION_ARITHMETIC_LIMIT")
    return value


def _display_radius(reading, spec, plan):
    """Check the display lattice in its own chart, including its temperature origin."""
    if "display_increment" not in spec:
        return ZERO
    tick = rational(spec["display_increment"],128)
    origin = _point(ZERO,spec["reading_unit"],plan)
    step = _point(tick,spec["reading_unit"],plan)-origin
    require(((reading-origin)/step).denominator == 1, "PROMOTION_CALIBRATION_OFF_LATTICE")
    return step/2


def _calibrate(group, spec, files, plan):
    timed = plan["measurement_calibration"]["rule"] == epochs.RULE
    columns = ("standard_id",COLUMN,"reading")
    obs = _standards(files[spec["readings"]], (*columns, epochs.EPOCH, epochs.TIME) if timed else columns)
    refs = _standards(files[spec["references"]], ("standard_id","reference_lower","reference_upper"))
    require(obs.keys() == refs.keys(), "PROMOTION_CALIBRATION_STANDARDS")
    bands, controls = [], []
    for key, row in obs.items():
        require(row[COLUMN] == group, "PROMOTION_CALIBRATION_INSTRUMENT")
        reading = _point(rational(_number(row["reading"]),128),spec["reading_unit"],plan)
        radius = _display_radius(reading,spec,plan)
        low, high = (_point(rational(_number(refs[key][k]),128),spec["reference_unit"],plan)
                     for k in ("reference_lower","reference_upper"))
        require(low <= high, "PROMOTION_CALIBRATION_REFERENCE")
        lower, upper = _bounded(low-reading-radius), _bounded(high-reading+radius)
        if timed:
            controls.append((row[epochs.EPOCH],epochs.timestamp(row[epochs.TIME]),lower,upper))
        else:
            bands.append((lower,upper))
    if timed:
        from .observed_promotion import _chart
        scale = _chart(spec["change_unit"], "linear-difference")[1] / _chart(plan["error_unit"], "linear-difference")[1]
        return {**epochs.summarize(controls, _bounded(rational(spec["maximum_change"],128)*scale)),
                "standard_count":len(obs), "change_unit":plan["error_unit"]}
    lo, hi = max(low for low,_ in bands), min(high for _,high in bands)
    require(lo <= hi, "PROMOTION_CALIBRATION_INCONSISTENT")
    return {"lower":format_q(lo),"upper":format_q(hi),"standard_count":len(obs)}


class _CurveSum:
    """Sum continuous linear splines by merging their changes of slope."""
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
        self.start = ZERO
        self.changes = defaultdict(Fraction)

    def add(self, xs, ys, weight):
        self.start = _bounded(self.start + weight * ys[0])
        previous = ZERO
        for i in range(len(xs)-1):
            slope = _bounded(weight*(ys[i+1]-ys[i])/(xs[i+1]-xs[i]))
            self.changes[xs[i]] = _bounded(self.changes[xs[i]] + slope - previous)
            previous = slope

    def extrema(self):
        value = self.start
        slope = ZERO
        at = self.lo
        low = high = (value,at)
        for x in sorted({*self.changes, self.hi}):
            value = _bounded(value + (x-at)*slope)
            if value < low[0]:
                low = (value,x)
            if value > high[0]:
                high = (value,x)
            slope = _bounded(slope + self.changes.get(x,ZERO))
            at = x
        return low, high


def _response(row, plan, lo, hi):
    """Evaluate every corner of the piecewise-affine paired scoring functions."""
    observed = _point(rational(row["measurement"],2048),row["measurement_unit"],plan)
    scale = rational(plan["error_scale"])
    interval = plan["interval_scoring"]
    multiplier = 2/(1-rational(interval["coverage"]))
    arms = []
    knots = {lo,hi}
    for role in ("baseline","candidate"):
        unit = row[role+"_unit"]
        center = _point(rational(row[role+"_value"],2048),unit,plan)
        ends = row[role+"_interval"]
        lower, upper = (_point(rational(ends[k],2048),unit,plan) for k in ("lower","upper"))
        arms.append((center,lower,upper))
        knots.update(k-observed for k in (center-scale,center,center+scale,lower,upper) if lo < k-observed < hi)
    xs = sorted(knots)
    values = defaultdict(list)
    for bias in xs:
        y = observed+bias
        losses = [abs(y-center) for center,_,_ in arms]
        utilities = [max(ZERO,1-error/scale) for error in losses]
        scores = [upper-lower + multiplier*max(lower-y,y-upper,ZERO) for _,lower,upper in arms]
        for key, result in (("baseline_error",losses[0]),("candidate_error",losses[1]),
                            ("mae_gain",losses[0]-losses[1]),("utility_gain",utilities[1]-utilities[0]),
                            ("score_increase",scores[1]-scores[0])):
            values[key].append(_bounded(result))
    return xs, values


def calibrate_roster(plan, files, *, cutoff=None):
    specs = plan["measurement_calibration"]["groups"]
    instruments = {}
    for group,spec in sorted(specs.items()):
        bounds = _calibrate(group,spec,files,plan)
        if cutoff is not None:
            epochs.check_recorded_by(bounds,cutoff)
        if "epochs" in bounds and "certificates" in plan["measurement_calibration"]:
            certificate = plan["measurement_calibration"]["certificates"][group]
            require(type(certificate) is dict and type(certificate.get("instrument")) is dict,
                    "METROLOGY_CERTIFICATES")
            envelope = certificate["instrument"].get("envelope")
            require(type(envelope) is dict and type(envelope.get("issued_at")) is int, "METROLOGY_SIGNATURE_ORDER")
            epochs.check_recorded_by(bounds,envelope["issued_at"])
        instruments[group] = {**bounds, "readings":spec["readings"],"references":spec["references"]}
        if "display_increment" in spec:
            instruments[group].update(display_increment=spec["display_increment"],display_unit=spec["reading_unit"])
    return instruments


def panel_standards(con, p, *, incoming=None, freeze=None, cutoff=None):
    """Resolve every instrument regardless of which blocks the panel draws."""
    from .promotion_panel import enabled
    plan = p.get("observed_scoring",{})
    if "measurement_calibration" not in plan or not enabled(p):
        return {}, None
    files = {}
    for pin in pins(plan):
        if incoming is None:
            row = con.execute("SELECT original FROM promotion_calibration_materials WHERE id=?", (pin,)).fetchone()
            raw = row[0] if row else None
        else:
            raw = incoming.get(pin)
        require(type(raw) is bytes and 0 < len(raw) <= 524288 and raw_digest(raw) == pin,
                "PROMOTION_PANEL_STANDARD_ORIGINAL")
        files[pin] = raw
    require(sum(map(len,files.values())) <= 3_000_000, "PROMOTION_OBSERVED_ORIGINALS")
    results = calibrate_roster(plan,files,cutoff=cutoff)
    identity = raw_digest(canonical(results))
    if freeze is not None:
        require(freeze.get("calibration_roster") == identity, "PROMOTION_PANEL_CALIBRATION_HISTORY")
    elif incoming is not None:
        con.executemany("INSERT OR IGNORE INTO promotion_calibration_materials VALUES (?,?)",files.items())
        for pin, raw in files.items():
            require(con.execute("SELECT original FROM promotion_calibration_materials WHERE id=?",(pin,)).fetchone() == (raw,),
                    "PROMOTION_PANEL_STANDARD_ORIGINAL")
    return files, identity


def assess(p, files, cases):
    from . import quantized_calibration as quantized
    from . import scientific_transfer
    plan = p["observed_scoring"]
    specs = plan["measurement_calibration"]["groups"]
    n = len(cases)
    blocks = p.get("paired_skill_test",{}).get("case_blocks",{})
    transfer_cells = scientific_transfer.case_cells(p["transfer_design"]) if "transfer_design" in p else {}
    counts = defaultdict(int)
    for row in cases:
        if blocks:
            counts[blocks[row["case"]]] += 1
    instruments = calibrate_roster(plan,files)
    timed = plan["measurement_calibration"]["rule"] == epochs.RULE
    grouped, row_bounds, witnesses = defaultdict(dict), {}, defaultdict(list)
    for source, row in zip(plan["cases"],cases,strict=True):
        group = source[COLUMN]
        interval = instruments[group]
        shared = group
        if timed:
            interval = epochs.locate(interval,row[epochs.TIME])
            shared = epochs.correction_key(group,interval["epoch"])
        lo, hi = (rational(interval[k],2048) for k in ("lower","upper"))
        reported = _point(rational(row["measurement"],2048),row["measurement_unit"],plan)
        radius = _display_radius(reported,specs[group],plan)
        xs, values = _response(row,plan,lo-radius,hi+radius)
        weight = rational(row["weight"],2048)
        means = [("weighted_mae_gain","mae_gain",weight),
                 ("mean_utility_gain","utility_gain",Fraction(1,n)),
                 ("weighted_score_increase","score_increase",weight),
                 ("mean_uncertainty_loss_increase","score_increase",Fraction(1,n)/rational(plan["interval_scoring"]["scale"]))]
        if blocks:
            block = blocks[row["case"]]
            means.append(("block:"+block,"utility_gain",Fraction(1,counts[block])))
        if transfer_cells:
            index, cell = transfer_cells[row["case"]]
            means.extend(scientific_transfer.calibration_metrics(index, len(cell["cases"])))
        sums = grouped[shared]
        for name, metric, w in means:
            if name not in sums:
                sums[name] = (_CurveSum(lo,hi),_CurveSum(lo,hi))
            positions,lower,upper = quantized.envelopes(xs,values[metric],lo,hi,radius)
            for curve, ys in zip(sums[name],(lower,upper),strict=True):
                curve.add(positions,ys,w)
            if radius:
                witnesses[name,shared].append((row["case"],xs,values[metric],radius))
        row_bounds[row["case"]] = {"instrument_group":group,
            **({"epoch":interval["epoch"],"correction_key":shared,epochs.TIME:row[epochs.TIME]} if timed else {}),
            "baseline_error_upper":format_q(max(values["baseline_error"])),
            "candidate_error_upper":format_q(max(values["candidate_error"])),
            "error_increase_upper":format_q(-min(values["mae_gain"])),
            "utility_drop_upper":format_q(-min(values["utility_gain"]))}
    metrics = {}
    for group, sums in grouped.items():
        for name, (lower,upper) in sums.items():
            result = metrics.setdefault(name,{"lower":ZERO,"upper":ZERO,"at_lower":{},"at_upper":{}})
            low, high = lower.extrema()[0], upper.extrema()[1]
            for key,(value,bias) in (("lower",low),("upper",high)):
                result[key] = _bounded(result[key]+value)
                result["at_"+key][group] = format_q(bias)
                if (name,group) in witnesses:
                    offsets = result.setdefault("rounding_at_"+key,{})
                    for case,xs,ys,radius in witnesses[name,group]:
                        offsets[case] = format_q(_bounded(quantized.residual_witness(xs,ys,bias,radius,key)))
    for result in metrics.values():
        for key in ("lower","upper"):
            result[key] = format_q(result[key])
    def maximum(metric):
        return format_q(max(ZERO,*(rational(value[metric],2048) for value in row_bounds.values())))
    return {"rule":plan["measurement_calibration"]["rule"],"error_unit":plan["error_unit"],"corrections":instruments,"cases":row_bounds,"metrics":metrics,
            "worst_case_error_increase_upper":maximum("error_increase_upper"),
            "worst_case_utility_drop_upper":maximum("utility_drop_upper"),
            "maximum_candidate_absolute_error_upper":maximum("candidate_error_upper"),
            "correction_semantics":("one additive correction shared within each bracketed instrument epoch" if timed else
                                    "one additive correction shared by every case on each instrument"),
            **({"all_instruments_within_drift_limit":all(v["drift_status"] == "WITHIN_LIMIT" for v in instruments.values())} if timed else {}),
            **({"indication_enclosure":"closed half of one display increment per reading"} if witnesses else {}),
            "independent_reference_accuracy_established":False,"calibration_transfer_established":False,
            "population_generalization_established":False}
