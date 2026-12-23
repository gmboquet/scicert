"""Exact forward and inverse images under a piecewise-linear calibration."""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
import re

from ..core import measures
from ..core.errors import require
from .closed_intervals import union


FORMAT = "scicert-piecewise-linear-proxy-calibration/1"
TWO_STAGE_FORMAT = "scicert-two-stage-proxy-calibration/1"
CHAIN_FORMAT = "scicert-proxy-calibration-chain/1"
FORMATS = (FORMAT, TWO_STAGE_FORMAT, CHAIN_FORMAT)
MAX_KNOTS = 256
MAX_STAGES = 32


class PreparedChains:
    """Retain successful chain compositions for one bounded study evaluation."""

    def __init__(self, budget):
        self._budget = budget
        self._curves = {}


@dataclass(frozen=True)
class Curve:
    knots: tuple[tuple[Fraction, Fraction], ...]
    discrepancy: Fraction

    @property
    def domain(self):
        return self.knots[0][0], self.knots[-1][0]

    def reduced_knots(self, budget):
        """Return the endpoints and exact slope changes of the canonical transfer."""
        reduced = [self.knots[0]]
        previous_slope = None
        for (x0, y0), (x1, y1) in zip(self.knots, self.knots[1:]):
            slope = budget.fraction(budget.fraction(y1 - y0) / budget.fraction(x1 - x0))
            if previous_slope is not None and slope != previous_slope:
                reduced.append((x0, y0))
            previous_slope = slope
        reduced.append(self.knots[-1])
        return tuple(reduced)

    def image(self, intervals, budget):
        """Map canonical physical input components to nominal output components."""
        domain_lo, domain_hi = self.domain
        inputs = []
        for pair in intervals:
            budget.tick()
            require(isinstance(pair, (list, tuple)) and len(pair) == 2
                    and all(type(v) in (int, Fraction) for v in pair), "PROXY_CALIBRATION_INPUT")
            lo, hi = (budget.fraction(Fraction(v)) for v in pair)
            require(lo <= hi, "INTERVAL_ORDER")
            require(domain_lo <= lo and hi <= domain_hi, "UNRESOLVED_OBLIGATION",
                    "Calibration domain does not cover the predicted physical input")
            require(len(inputs) < budget.limits.nodes, "RESOURCE_LIMIT", "Proxy prediction input components")
            inputs.append((lo, hi))

        outputs = []
        segment = 0
        for lo, hi in union(inputs):
            # Both the inputs and the knot coordinates increase. A shared knot
            # has the same output from either adjoining segment.
            while self.knots[segment + 1][0] < lo:
                budget.tick()
                segment += 1
            while True:
                budget.tick()
                x0, y0 = self.knots[segment]
                x1, y1 = self.knots[segment + 1]
                values = []
                for x in (max(x0, lo), min(x1, hi)):
                    if x == x0 or y0 == y1:
                        y = y0
                    elif x == x1:
                        y = y1
                    else:
                        t = budget.fraction(budget.fraction(x - x0) / budget.fraction(x1 - x0))
                        y = budget.fraction(y0 + budget.fraction(t * budget.fraction(y1 - y0)))
                    values.append(y)
                outputs.append((min(values), max(values)))
                require(len(outputs) <= budget.limits.nodes, "RESOURCE_LIMIT", "Proxy prediction output components")
                if hi <= x1:
                    break
                segment += 1
        return union(outputs)

    def preimage(self, reading_pair, budget):
        """Recover all canonical input values compatible with this closed reading band."""
        require(isinstance(reading_pair, (list, tuple)) and len(reading_pair) == 2
                and all(type(v) in (int, Fraction) for v in reading_pair)
                and reading_pair[0] <= reading_pair[1], "PROXY_CALIBRATION_READING")
        lower = budget.fraction(reading_pair[0] - self.discrepancy)
        upper = budget.fraction(reading_pair[1] + self.discrepancy)
        pieces = []
        for (x0, y0), (x1, y1) in zip(self.knots, self.knots[1:]):
            budget.tick()
            bottom, top = min(y0, y1), max(y0, y1)
            if upper < bottom or top < lower:
                continue
            if lower <= bottom and top <= upper:
                # Includes a constant segment whose output matches a point reading.
                pieces.append((x0, x1))
                continue
            dx, dy = budget.fraction(x1 - x0), budget.fraction(y1 - y0)
            limits = []
            for y in (max(lower, bottom), min(upper, top)):
                fraction = budget.fraction(budget.fraction(y - y0) / dy)
                limits.append(budget.fraction(x0 + budget.fraction(fraction * dx)))
            pieces.append((min(limits), max(limits)))
        return union(pieces)


def _read_knots(raw, x_chart, y_chart, budget):
    _, x_scale, x_offset = x_chart
    _, y_scale, y_offset = y_chart
    require(type(raw) is list and len(raw) >= 2, "PROXY_CALIBRATION_KNOTS")
    require(len(raw) <= MAX_KNOTS, "RESOURCE_LIMIT", "Proxy calibration knots")
    knots = []
    for pair in raw:
        require(type(pair) is list and len(pair) == 2, "PROXY_CALIBRATION_KNOTS")
        x = budget.fraction(budget.fraction(x_scale * measures.q(pair[0], budget)) + x_offset)
        y = budget.fraction(budget.fraction(y_scale * measures.q(pair[1], budget)) + y_offset)
        require(not knots or knots[-1][0] < x, "PROXY_CALIBRATION_KNOT_ORDER")
        knots.append((x, y))
    return tuple(knots)


def _interpolate(at, x0, x1, y0, y1, budget):
    if y0 == y1:
        return y0
    t = budget.fraction(budget.fraction(at - x0) / budget.fraction(x1 - x0))
    return budget.fraction(y0 + budget.fraction(t * budget.fraction(y1 - y0)))


def _compose_knots(first, second, budget, *, stage_number=2):
    positions = tuple(x for x, _ in second)
    coverage_error = ("Second calibration stage does not cover the entire first-stage image" if stage_number == 2
                      else f"Calibration stage {stage_number} does not cover the composed image of earlier stages")
    for _, intermediate in first:
        budget.tick()
        require(positions[0] <= intermediate <= positions[-1], "UNRESOLVED_OBLIGATION", coverage_error)

    search_cost = len(positions).bit_length()

    def output_at(value):
        budget.tick(search_cost)
        i = bisect_left(positions, value)
        if value == positions[i]:
            return second[i][1]
        x0, y0 = second[i - 1]
        x1, y1 = second[i]
        return _interpolate(value, x0, x1, y0, y1, budget)

    knots = [(first[0][0], output_at(first[0][1]))]
    for (x0, y0), (x1, y1) in zip(first, first[1:]):
        # Interior crossings follow input order even when this segment descends.
        crossings = range(0)
        if y0 != y1:
            budget.tick(2 * search_cost)
            start = bisect_right(positions, min(y0, y1))
            stop = bisect_left(positions, max(y0, y1))
            crossings = range(start, stop) if y0 < y1 else range(stop - 1, start - 1, -1)
        require(len(knots) + len(crossings) + 1 <= MAX_KNOTS, "RESOURCE_LIMIT",
                "Composed proxy calibration knots")
        for index in crossings:
            intermediate, output = second[index]
            x = _interpolate(intermediate, y0, y1, x0, x1, budget)
            knots.append((x, output))
        knots.append((x1, output_at(y1)))
    return tuple(knots)


def _read_chain(stages, input_chart, output_chart, budget):
    require(type(stages) is list and len(stages) > 0, "PROXY_CALIBRATION_STAGES")
    require(len(stages) <= MAX_STAGES, "RESOURCE_LIMIT", "Proxy calibration stages")
    tables = []
    for stage in stages:
        require(type(stage) is dict and stage.keys() == {"output_unit", "knots"}, "PROXY_CALIBRATION_SCHEMA")
        next_chart = measures.unit(stage["output_unit"], budget)
        tables.append(_read_knots(stage["knots"], input_chart, next_chart, budget))
        input_chart = next_chart
    require(input_chart == output_chart, "PROXY_CALIBRATION_UNIT",
            "Final stage must use the registered output chart")
    return tables


def read_curve(doc, *, state, quantity, support, time_datum, input_kind, output_kind, budget,
               original_pin=None, prepared_chains=None):
    """Bind a calibration to the observed quantity, physical state, support and clock."""
    require(type(doc) is dict and doc.get("format") in FORMATS, "PROXY_CALIBRATION_SCHEMA")
    fields = {"format", "input_state", "quantity", "support", "time_datum", "input_unit",
              "output_unit", "output_discrepancy"}
    fields.update({FORMAT: ("knots",), TWO_STAGE_FORMAT: ("intermediate_unit", "first_knots", "second_knots"),
                   CHAIN_FORMAT: ("stages",)}[doc["format"]])
    require(doc.keys() == fields, "PROXY_CALIBRATION_SCHEMA")
    bindings = {"input_state": state, "quantity": quantity, "support": support, "time_datum": time_datum}
    require(all(type(v) is str and 0 < len(v) <= 160 and v.strip() == v and doc[k] == v
                for k, v in bindings.items()) and re.fullmatch(r"sha256:[0-9a-f]{64}", time_datum),
            "PROXY_CALIBRATION_BINDING")
    x_chart = measures.unit(doc["input_unit"], budget)
    y_chart = measures.unit(doc["output_unit"], budget)
    require(x_chart[0] == input_kind and y_chart[0] == output_kind, "PROXY_CALIBRATION_UNIT")
    key = None
    if doc["format"] == CHAIN_FORMAT and prepared_chains is not None:
        # Only the deterministic transfer is shared. The physical law has supplied the input kind above.
        require(isinstance(prepared_chains, PreparedChains) and prepared_chains._budget is budget
                and type(original_pin) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", original_pin),
                "PROXY_CALIBRATION_BINDING")
        budget.tick()
        key = (original_pin, state, quantity, support, time_datum, x_chart, y_chart)
        previous = prepared_chains._curves.get(key)
        if previous is not None and previous[0] is doc:
            return previous[1]
    if doc["format"] == TWO_STAGE_FORMAT:
        middle_chart = measures.unit(doc["intermediate_unit"], budget)
        tables = [_read_knots(doc["first_knots"], x_chart, middle_chart, budget),
                  _read_knots(doc["second_knots"], middle_chart, y_chart, budget)]
    elif doc["format"] == CHAIN_FORMAT:
        tables = _read_chain(doc["stages"], x_chart, y_chart, budget)
    else:
        tables = [_read_knots(doc["knots"], x_chart, y_chart, budget)]
    radius = budget.fraction(y_chart[1] * measures.q(doc["output_discrepancy"], budget))
    require(radius >= 0, "PROXY_CALIBRATION_DISCREPANCY")
    knots = tables[0]
    for number, table in enumerate(tables[1:], start=2):
        knots = _compose_knots(knots, table, budget, stage_number=number)
    curve = Curve(knots, radius)
    if key is not None:
        prepared_chains._curves[key] = doc, curve
    return curve
