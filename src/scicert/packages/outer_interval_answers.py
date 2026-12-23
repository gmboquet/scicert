"""Typed answers covering a conservative union of closed intervals in one display unit."""
from dataclasses import KW_ONLY, dataclass
from fractions import Fraction
import re

from ..core.budget import Budget, Limits
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..numerics import closed_intervals
from ..numerics.rational import format_q, rational
from .answer_outputs import _check_roster, _slot_member


_MAX_COMPONENTS = 4096
_LIMITS = Limits(steps=200_000, arithmetic_bits=8192)


def _components(value, budget):
    require(type(value) is list, "INTERVAL_COMPONENTS")
    require(len(value) <= _MAX_COMPONENTS, "RESOURCE_LIMIT", "Outer interval component count")
    pairs = []
    for pair in value:
        require(type(pair) is list and len(pair) == 2, "INTERVAL_COMPONENTS")
        for endpoint in pair:
            require(type(endpoint) is str, "INTERVAL_ENDPOINT")
            require(len(endpoint) <= budget.limits.string_chars, "STRING_LIMIT")
        pairs.append(tuple(budget.fraction(closed_intervals.endpoint(s)) for s in pair))
    result = closed_intervals.union(pairs)
    budget.tick(len(pairs))
    return result


@dataclass(frozen=True)
class OuterIntervalUnion:
    field: str
    _: KW_ONLY
    unit_field: str
    request_format: str | tuple[str, ...]
    request_unit_object: str
    time_datum_field: str = ""
    member_slot: str = ""
    roster_field: str = ""
    member_field: str = ""
    kind = "outer_interval_union"

    def __post_init__(self):
        if not self.unit_field or not self.request_unit_object or not self.request_format:
            raise ValueError("an outer interval union requires a registered display unit and request format")
        if (self.roster_field or self.member_field) and not self.member_slot:
            raise ValueError("a member output requires a slot selector")

    def selected_member(self, slot):
        return _slot_member(slot, self.member_slot) if self.member_slot else ""

    def check_request_unit(self, request, unit):
        declaration = request.get(self.request_unit_object)
        key = "time_unit" if self.time_datum_field else "unit"
        require(type(declaration) is dict and declaration.get(key) == unit, "ANSWER_TASK_UNIT")

    def read(self, report, *, slot=None):
        member = self.selected_member(slot)
        _check_roster(report, self.roster_field, member)
        limited = report.get("status") == "RESOURCE_LIMIT"
        require(limited or self.field in report, "ANSWER_REFERENCE_OUTER_UNION")
        value = None if limited else report[self.field]
        unit = report.get(self.unit_field)
        unresolved = report.get("result_kind") == "unresolved" and type(report.get("diagnostic")) is dict
        if unit is None and value is None and (limited or unresolved):
            unit = slot.get("unit") if type(slot) is dict else None
        require(type(unit) is str and unit, "ANSWER_REFERENCE_UNIT")
        metadata = {"unit": unit}
        if self.time_datum_field:
            datum = report.get(self.time_datum_field)
            if datum is None and (limited or unresolved) and type(slot) is dict:
                datum = slot.get("time_datum")
            require(type(datum) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", datum), "ANSWER_REFERENCE_TIME_DATUM")
            metadata["time_datum"] = datum
        if member and value is not None:
            require(type(value) is dict and member in value, "ANSWER_REFERENCE_OUTER_UNION")
            if self.roster_field:
                require(type(report.get(self.roster_field)) is dict, "ANSWER_REFERENCE_ROSTER")
            value = value[member]
            if self.member_field:
                require(type(value) is dict and self.member_field in value, "ANSWER_REFERENCE_OUTER_UNION")
                value = value[self.member_field]
        if value is None:
            return {**metadata, "intervals": None}
        try:
            intervals = _components(value, Budget(_LIMITS))
        except VerificationError as error:
            if error.status != "RESOURCE_LIMIT":
                raise
            return {**metadata, "intervals": None, "diagnostic": error.diagnostic()}
        wire = [[format_q(lo), format_q(hi)] for lo, hi in intervals]
        return {**metadata, "intervals": wire if self.kind == "exact_interval_union" else wire or None}


class ExactIntervalUnion(OuterIntervalUnion):
    """A complete set of attainable intervals in its registered unit and clock."""
    kind = "exact_interval_union"


def _width_within(intervals, maximum, budget):
    total = Fraction()
    for low, high in intervals:
        budget.tick()
        # Widths are nonnegative. Stop once the cap is exceeded. Between components,
        # bound the accumulator before combining it with another unrelated denominator.
        value = total + (high - low)
        if value > maximum:
            return False
        total = budget.fraction(value)
    return True


def _covers(submitted, reference, budget):
    i = 0
    for low, high in reference:
        budget.tick()
        while i < len(submitted) and submitted[i][1] < low:
            budget.tick()
            i += 1
        if i == len(submitted) or submitted[i][0] > low or submitted[i][1] < high:
            return False
    return True


def compare(slot, reference, answer):
    """Compare registered interval sets by exact equality or adopted outer coverage."""
    require(type(slot) is dict and slot.get("criterion") in ("cover_outer_union", "exact_interval_union"),
            "ANSWER_TASK_OUTER_UNION")
    exact = slot["criterion"] == "exact_interval_union"
    maximum = None if exact else rational(slot.get("maximum_total_width"))
    require(exact or maximum >= 0, "ANSWER_TASK_OUTER_UNION")
    fields = {"unit", "intervals"}
    if "time_datum" in slot:
        fields.add("time_datum")
    require(type(reference) is dict and set(reference) in (fields, fields | {"diagnostic"}) and
            type(reference["unit"]) is str and reference["unit"] and reference["unit"] == slot.get("unit"), "ANSWER_TASK_UNIT")
    require(type(answer) is dict and set(answer) == fields, "ANSWER_SUBMISSION_OUTER_UNION")
    require(type(answer["unit"]) is str and answer["unit"], "ANSWER_SUBMISSION_UNIT")
    if "time_datum" in slot:
        require(reference["time_datum"] == slot["time_datum"], "ANSWER_TASK_TIME_DATUM")
        require(type(answer["time_datum"]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", answer["time_datum"]),
                "ANSWER_SUBMISSION_TIME_DATUM")
    budget = Budget(_LIMITS)
    try:
        offered = _components(answer["intervals"], budget)
        if "diagnostic" in reference:
            failure = reference["diagnostic"]
            require(reference["intervals"] is None and type(failure) is dict and type(failure.get("code")) is str
                    and failure["code"] in RESOURCE_CODES, "ANSWER_REFERENCE_OUTER_UNION")
            return "UNASSESSABLE", "EXACT_UNION_RESOURCE_LIMIT" if exact else "OUTER_UNION_RESOURCE_LIMIT", {"code": failure["code"]}
        expected = [] if reference["intervals"] is None else _components(reference["intervals"], budget)
        if exact and reference["intervals"] is None:
            return "UNASSESSABLE", "EXACT_ATTAINABLE_TARGET_SET_UNAVAILABLE", {}
        if not exact and not expected:
            return "UNASSESSABLE", "NO_FINITE_REFERENCE_OUTER_UNION", {}
        metrics = {"reference_components": len(expected), "submitted_components": len(offered)}
        if not exact and not _width_within(expected, maximum, budget):
            return "UNASSESSABLE", "REFERENCE_EXCEEDS_ADOPTED_WIDTH", metrics
        if answer["unit"] != reference["unit"]:
            return "MISMATCH", "DIFFERENT_UNIT", metrics
        if "time_datum" in slot and answer["time_datum"] != reference["time_datum"]:
            return "MISMATCH", "DIFFERENT_TIME_DATUM", metrics
        if exact:
            if expected == offered:
                return "MATCH", "EXACT_ATTAINABLE_TARGET_SET", metrics
            return "MISMATCH", "DIFFERENT_ATTAINABLE_TARGET_SET", metrics
        if not _width_within(offered, maximum, budget):
            return "MISMATCH", "ANSWER_EXCEEDS_ADOPTED_WIDTH", metrics
        if not _covers(offered, expected, budget):
            return "MISMATCH", "ANSWER_DOES_NOT_ENCLOSE_REFERENCE", metrics
        return "MATCH", "COVERS_OUTER_UNION_WITHIN_ADOPTED_WIDTH", metrics
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT":
            raise
        return "UNASSESSABLE", "EXACT_UNION_RESOURCE_LIMIT" if exact else "OUTER_UNION_RESOURCE_LIMIT", {"code": error.code}
