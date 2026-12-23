"""Shared exact support and partition checks for source-declared schedules."""

from dataclasses import dataclass
from fractions import Fraction

from .exact_wire import format_rational, parse_rational
from .scientific_support import _coordinate, elements, need, time


_CLOSED = {"closed": (True, True), "left_closed": (True, False),
           "right_closed": (False, True), "open": (False, False)}


@dataclass(frozen=True)
class ExactInterval:
    start: Fraction
    end: Fraction
    left: bool
    right: bool

    @classmethod
    def read(cls, clock):
        return cls(*map(parse_rational, clock["seconds"]), *_CLOSED[clock["endpoints"]])

    def includes(self, point):
        return ((self.start < point or (self.left and self.start == point))
                and (point < self.end or (self.right and point == self.end)))

    def covers(self, other):
        return (self.start <= other.start and other.end <= self.end
                and (not other.left or self.includes(other.start))
                and (not other.right or self.includes(other.end)))

    def intersects(self, other):
        start, end = max(self.start, other.start), min(self.end, other.end)
        return start < end or (start == end and self.includes(start) and other.includes(start))


def same_interval_clock(left, right):
    return (left["kind"] == right["kind"] == "interval" and left["clock"] == right["clock"]
            and left["epoch"] == right["epoch"])


def segment_interval(node, clock, span, code):
    declared = time(node)
    need(same_interval_clock(declared, clock), code, "a segment must use the declared interval clock and epoch", node)
    interval = ExactInterval.read(declared)
    need(span.covers(interval), code, "the segment extends outside its declared time support", node)
    return interval, declared


def require_partition(schedule, span, name, node, code):
    """Retain a time-ordered partition with exactly one owner of every supported instant."""
    need(bool(schedule), code + "_UNCOVERED", f"no scheduled condition for {name}", node)
    schedule.sort(key=lambda condition: condition.span.start)
    start, finish = schedule[0], schedule[-1]
    need(start.span.start == span.start and start.span.left == span.left, code + "_UNCOVERED",
         f"uncovered opening interval for {name}", start.source)
    for previous, current in zip(schedule, schedule[1:]):
        left, right = previous.span, current.span
        need(left.end <= right.start and not (left.end == right.start and left.right and right.left),
             code + "_SWITCH", f"overlapping conditions or switch ownership for {name}", current.source)
        need(left.end == right.start and (left.right or right.left), code + "_UNCOVERED",
             f"uncovered interval or switch instant for {name}", current.source)
    need(finish.span.end == span.end and finish.span.right == span.right, code + "_UNCOVERED",
         f"uncovered closing interval for {name}", finish.source)


def quantity_bounds(node, dimension, code):
    if node.kind != "array":
        value = _coordinate(node, dimension)
        return value, value
    endpoints = elements(node)
    need(len(endpoints) == 2, code, "expected two endpoints for a closed quantity enclosure", node)
    lower, upper = (_coordinate(point, dimension) for point in endpoints)
    need(lower <= upper, code, "quantity enclosure is reversed", node)
    return lower, upper


def wire_bounds(values):
    return [format_rational(value) for value in values]
