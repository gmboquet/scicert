"""Read-only comparisons of explicitly released predictions and measurements."""
from dataclasses import dataclass, fields
from fractions import Fraction as Q

from .ast import LanguageError
from .exact_wire import format_rational, parse_rational
from .modules import source_digest

FORMAT = "scicert-exposed-comparisons/1"


def need(condition, message):
    if not condition:
        raise LanguageError("INVESTIGATION", message)


def _q(value):
    if value is None:
        return None
    need(type(value) in (int, Q), "Use exact released values")
    q = Q(value)
    need(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 1024,
         "Released coordinate exceeds the arithmetic limit")
    return q


def _interval(band):
    if band is None:
        return None
    need(type(band) is tuple and len(band) == 2, "Expected a closed released interval")
    low, high = map(_q, band)
    need(low is not None and high is not None and low <= high, "Invalid interval endpoints")
    return low, high


def _wire(value):
    if type(value) is tuple:
        return [format_rational(q) for q in value]
    return None if value is None else format_rational(value)


def _gap(a, b):
    return None if a is None or b is None else max(Q(0), a[0]-b[1], b[0]-a[1])


def _causes(numeric_gap, gap, missing):
    return [
        dict(channel="numerical", support="allowance missing" if "numerical" in missing else
             "numerical band alone misses the reading" if numeric_gap else "no independent numerical attribution",
             discriminator="Hold support and forcing fixed. Compare a refined enclosure with an independent solution."),
        dict(channel="input_or_boundary", support="missing input envelope" if "input" in missing else
             "full declared envelope still separated" if gap else "input effects not isolated",
             discriminator="Recover forcing, boundary and opening records available at issue. Vary one input at a time."),
        dict(channel="measurement", support="missing reading or allowance" if {"reading", "measurement"} & set(missing)
             else "conditional on the declared instrument interval",
             discriminator="Check timestamp, datum, integration window and an independently calibrated colocated sensor."),
        dict(channel="model_form_or_missing_process", support="joint premises challenged" if gap else
             "no independent distinction",
             discriminator="Measure an intermediate flux or state where the competing mechanisms disagree."),
    ]


@dataclass(frozen=True)
class Comparison:
    source: str
    original: str
    field: str
    site: str
    unit: str
    clock: str
    start: int
    end: int
    prediction: Q | None
    numerical: Q | None
    inputs: tuple | None
    # A precombined member hull can be wider or tighter than a sum of independent radii.
    combined: tuple | None
    observation: Q | None
    measurement: Q | None

    def report(self):
        need(all(type(s) is str and 0 < len(s) <= 256 and s.isprintable()
                 for s in (self.source, self.original, self.field, self.site, self.unit, self.clock))
             and type(self.start) is int and type(self.end) is int and
             -(2**63) <= self.start <= self.end < 2**63, "Invalid released coordinate")
        p, r, y, e = map(_q, (self.prediction, self.numerical, self.observation, self.measurement))
        need((r is None or r >= 0) and (e is None or e >= 0), "A radius must be nonnegative")
        inputs, full = _interval(self.inputs), _interval(self.combined)
        need(inputs is None or full is None, "Do not add numerical error to a precombined hull")
        input_basis = "precombined" if full is not None else "input_only"
        if inputs is not None:
            need(p is None or inputs[0] <= p <= inputs[1], "Input-only hull must include its nominal prediction")
            if r is not None:
                full = (inputs[0]-r, inputs[1]+r)
        numeric = None if p is None or r is None else (p-r, p+r)
        observed = None if y is None or e is None else (y-e, y+e)
        residual = None if p is None or y is None else p-y
        numeric_gap = _gap(numeric, None if y is None else (y, y))
        gap = _gap(full, observed)
        missing = [key for key, value in (("prediction", p), ("numerical", r),
                   ("input", self.combined if inputs is None else inputs),
                   ("reading", y), ("measurement", e)) if value is None]
        state = ("MISSING_EVIDENCE" if missing else "SEPARATED" if gap else "JOINT_FEASIBILITY_OPEN")
        return dict(source=self.source, original=self.original, field=self.field, site=self.site, unit=self.unit,
                    clock=self.clock, start=self.start, end=self.end, state=state, missing=missing,
                    prediction=_wire(p), numerical_radius=_wire(r), numerical_band=_wire(numeric),
                    input_only_band=_wire(inputs), envelope_basis=input_basis, prediction_support=_wire(full),
                    observation=_wire(y), measurement_radius=_wire(e), measurement_band=_wire(observed),
                    signed_prediction_minus_reading=_wire(residual), numerical_gap_to_reading=_wire(numeric_gap),
                    remaining_gap=_wire(gap), alternatives=_causes(numeric_gap, gap, missing),
                    interpretation="Conditional comparison only. Overlap cannot establish joint feasibility or cause.")


def exposed_view(raw, source, dependencies):
    """Decode the small public development format, never an assessment or private record."""
    need(type(raw) is dict and set(raw) == {"format", "audience", "source", "dependencies", "rows"}
         and raw["format"] == FORMAT and raw["audience"] == "exposed-development"
         and raw["source"] == source_digest(source)
         and raw["dependencies"] == [source_digest(b) for b in dependencies]
         and type(raw["rows"]) is list and 1 <= len(raw["rows"]) <= 256,
         "Require an exposed development view for the exact original source and imports")
    rows = []
    for item in raw["rows"]:
        need(type(item) is dict and set(item) == {f.name for f in fields(Comparison)},
             "Expected only public comparison fields")
        data = item.copy()
        for k in ("prediction", "numerical", "observation", "measurement"):
            if data[k] is not None:
                data[k] = parse_rational(data[k])
        for k in ("inputs", "combined"):
            if data[k] is not None:
                need(type(data[k]) is list and len(data[k]) == 2, "Expected two public endpoints")
                data[k] = tuple(map(parse_rational, data[k]))
        rows.append(Comparison(**data))
    return tuple(rows)


def forecast_example(row, *, source, alias):
    """Host adapter for an approved public forecast_score discrepancy example only."""
    def q(x):
        return parse_rational(x) if type(x) is str else _q(x)
    issue, lead = row["issue"], row["lead_h"]
    need(type(issue) is int and type(lead) is int and 1 <= lead <= 6, "Unbound forecast support")
    end = issue + 3600*lead
    return Comparison(source, alias, "hourly_mean_discharge", row["site"], "m^3/s", "UTC seconds",
                      end-3600, end, q(row["predicted_m3_s"]), q(row["numerical_radius_m3_s"]),
                      None, tuple(q(v) for v in row["envelope_m3_s"]), q(row["observed_m3_s"]),
                      q(row.get("measurement_error_m3_s")))


def render(view):
    lines = [view["decision"] or "Released comparisons"]
    if view["first_unsupported"]:
        lines.append("First unsupported dependency  " + view["first_unsupported"])
    for item in view["rows"]:
        lines.append(f'{item["state"]}  {item["field"]}  {item["site"]}  '
                     f'{item["start"]}–{item["end"]}  {item["clock"]}  {item["unit"]}')
        lines.append("  " + " → ".join(f'{r["address"]} (line {r["line"]})' for r in item["path"]))
        lines.append("  Other affected decisions  " + (", ".join(item["affected"]) or "none identified"))
        lines.append("  Released source  " + item["original"])
        for key in ("prediction", "numerical_radius", "numerical_band", "input_only_band", "envelope_basis",
                    "prediction_support", "observation", "measurement_radius", "measurement_band",
                    "signed_prediction_minus_reading", "numerical_gap_to_reading", "remaining_gap"):
            lines.append("  " + key.replace("_", " ") + "  " + str(item[key] if item[key] is not None else "open"))
        if item["missing"]:
            lines.append("  Missing  " + ", ".join(item["missing"]))
        for hypothesis in item["alternatives"]:
            lines.append(f'  {hypothesis["channel"]}  {hypothesis["support"]}. {hypothesis["discriminator"]}')
        lines.append("  " + item["interpretation"])
    if not view["rows"]:
        lines.append("No released comparisons on this support.")
    return "\n".join(lines)
