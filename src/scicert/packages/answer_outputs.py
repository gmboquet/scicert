"""Package-owned projections of scientific findings that can serve as reference answers."""
import re
from dataclasses import dataclass

from scicert.core.errors import require
from scicert.numerics.rational import rational


def reference_endpoint(value):
    """A computed posterior endpoint may use the full exact-integration arithmetic budget."""
    return rational(value, 8192)


def _slot_member(slot, selector):
    name = slot.get(selector) if type(slot) is dict else None
    require(type(name) is str and 0 < len(name) <= 160 and name == name.strip(), "ANSWER_TASK_MEMBER")
    return name


def _check_roster(report, field, member):
    roster = report.get(field) if field else None
    if roster is not None:
        require(type(roster) is dict, "ANSWER_REFERENCE_ROSTER")
        require(member in roster, "ANSWER_TASK_UNKNOWN_MEMBER")


@dataclass(frozen=True)
class Category:
    field: str
    unavailable: tuple[str, ...] = ()
    require_resolved: bool = False
    member_slot: str = ""
    roster_field: str = ""
    member_field: str = ""
    available: tuple[str, ...] = ()
    request_format: str | tuple[str, ...] = ""
    phase: str = ""
    kind = "category"

    def selected_member(self, slot):
        return _slot_member(slot, self.member_slot)

    def read(self, report, *, slot=None):
        if self.member_slot:
            member = self.selected_member(slot)
            _check_roster(report, self.roster_field, member)
        if report.get("status") == "RESOURCE_LIMIT" or (self.require_resolved and report.get("result_kind") == "unresolved"):
            return None
        if self.phase:
            report = report.get(self.phase)
            if report is None:
                return None
            require(type(report) is dict, "ANSWER_REFERENCE_CATEGORY")
        value = report.get(self.field)
        if self.member_slot:
            if value is None:
                return None
            require(type(value) is dict, "ANSWER_REFERENCE_CATEGORY")
            if member not in value:
                return None
            require(type(report.get(self.roster_field)) is dict, "ANSWER_REFERENCE_ROSTER")
            require(type(value[member]) is dict, "ANSWER_REFERENCE_CATEGORY")
            value = value[member].get(self.member_field)
            if value is None:
                return None
        elif self.member_field:
            if value is None:
                return None
            require(type(value) is dict, "ANSWER_REFERENCE_CATEGORY")
            value = value.get(self.member_field)
        require(type(value) is str and value, "ANSWER_REFERENCE_CATEGORY")
        if value in self.unavailable:
            return None
        require(not self.available or value in self.available, "ANSWER_REFERENCE_CATEGORY")
        return value


def reading_conflict_output(request_format):
    return Category("reading_conflict", member_field="status", require_resolved=True, unavailable=("unresolved",),
                    available=("compatible", "minimal-conflict", "nonminimal-conflict"), request_format=request_format)


@dataclass(frozen=True)
class Enclosure:
    field: str
    unit: str = ""
    unit_field: str = ""
    member: str = ""
    kinds_field: str = ""
    kind_arguments: tuple = ()
    optional_field: bool = False
    phase: str = ""
    member_slot: str = ""
    roster_field: str = ""
    request_format: str | tuple[str, ...] = ""
    result_kind_field: str = ""
    secondary_slot: str = ""
    secondary_roster: str | tuple[str, str] = ""
    unresolved_unit_from_slot: bool = False
    time_datum_field: str = ""
    member_field: str = ""
    request_unit_object: str = ""
    kind = "enclosure"

    def __post_init__(self):
        if bool(self.unit) == bool(self.unit_field):
            raise ValueError("supply a fixed unit or a unit from the scientific report")
        if self.kind_arguments and (not self.kinds_field or len(self.kind_arguments) != 2):
            raise ValueError("a single declared kind requires catalog and member arguments")
        if self.member_slot and self.member:
            raise ValueError("supply a fixed member or a slot-selected member")
        if self.roster_field and not self.member_slot:
            raise ValueError("a member roster requires a slot selector")
        if self.member_field and not self.member_slot:
            raise ValueError("an enclosure member field requires a slot selector")
        if self.secondary_slot and (not self.member_slot or self.secondary_slot == self.member_slot):
            raise ValueError("a nested member requires two distinct selectors")
        if bool(self.secondary_slot) != bool(self.secondary_roster):
            raise ValueError("a nested member requires its roster")

    def check_request_unit(self, request, unit):
        if self.request_unit_object:
            quantity = request.get(self.request_unit_object)
            require(type(quantity) is dict and quantity.get("unit") == unit, "ANSWER_TASK_UNIT")

    def secondary_member(self, slot):
        return _slot_member(slot, self.secondary_slot)

    def selected_member(self, slot):
        if not self.member_slot:
            return self.member
        return _slot_member(slot, self.member_slot)

    def read(self, report, *, slot=None):
        member = self.selected_member(slot)
        _check_roster(report, self.roster_field, member)
        if self.secondary_slot:
            secondary = self.secondary_member(slot)
            if isinstance(self.secondary_roster, tuple):
                collection, field = self.secondary_roster
                roster = report.get(collection)
                if roster is not None:
                    require(type(roster) is dict and member in roster and type(roster[member]) is dict,
                            "ANSWER_REFERENCE_ROSTER")
                    _check_roster(roster[member], field, secondary)
            else:
                _check_roster(report, self.secondary_roster, secondary)
        limited = report.get("status") == "RESOURCE_LIMIT"
        if self.phase:
            phase = report.get(self.phase)
            require(type(phase) is dict or (phase is None and (self.optional_field or limited)), "ANSWER_REFERENCE_ENCLOSURE")
            report = {} if phase is None else phase
        unit = self.unit or report.get(self.unit_field)
        declared = slot if type(slot) is dict else {}
        if limited and unit is None:
            unit = declared.get("unit")
        if (unit is None and self.unresolved_unit_from_slot and report.get("result_kind") == "unresolved"
                and isinstance(report.get("diagnostic"), dict) and report.get(self.field) is None):
            # A bounded failure can precede opening the original unit. No number is graded.
            adopted = declared.get("unit")
            require(type(adopted) is str and adopted, "ANSWER_REFERENCE_UNIT")
            return {"unit": adopted, "bounds": None}
        require(type(unit) is str and unit, "ANSWER_REFERENCE_UNIT")
        metadata = {"unit":unit}
        if self.time_datum_field:
            datum = report.get(self.time_datum_field)
            missing = isinstance(report.get("diagnostic"), dict) and report.get(self.field) is None
            if datum is None and (limited or missing):
                datum = declared.get("time_datum")
            require(type(datum) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", datum), "ANSWER_REFERENCE_TIME_DATUM")
            metadata["time_datum"] = datum
        if self.kinds_field:
            from scicert.language.v1.quantity_kinds import from_wire, to_wire
            kinds = report.get(self.kinds_field)
            metadata["kinds"] = to_wire(from_wire(declared.get("kinds") if limited and kinds is None else kinds))
        if limited:
            return {**metadata, "bounds": None}
        require(self.optional_field or self.field in report, "ANSWER_REFERENCE_ENCLOSURE")
        value = report.get(self.field)
        if member and value is not None:
            require(type(value) is dict and (bool(self.member_slot) or member in value), "ANSWER_REFERENCE_ENCLOSURE")
            value = value.get(member)
            if self.member_field and value is not None:
                require(type(value) is dict and self.member_field in value, "ANSWER_REFERENCE_ENCLOSURE")
                value = value[self.member_field]
        if self.secondary_slot and value is not None:
            require(type(value) is dict and secondary in value, "ANSWER_REFERENCE_ENCLOSURE")
            value = value[secondary]
        if type(value) is list and len(value) == 2:
            value = {"lower": value[0], "upper": value[1]}
        if value is None:
            return {**metadata, "bounds": None}
        require(type(value) is dict and "lower" in value and "upper" in value, "ANSWER_REFERENCE_ENCLOSURE")
        bounds = {"lower": value["lower"], "upper": value["upper"]}
        lower = reference_endpoint(bounds["lower"])
        if value.get("upper_unbounded") is not True or bounds["upper"] is not None:
            require(lower <= reference_endpoint(bounds["upper"]), "INTERVAL_ORDER")
        return {**metadata, "bounds": bounds}


@dataclass(frozen=True)
class IntervalSet:
    field: str
    point_values_field: str
    exact_kind_field: str = ""
    attainable_bounds_field: str = ""
    kind = "interval_set"

    def read(self, report):
        if report.get("status") == "RESOURCE_LIMIT":
            return None
        if self.attainable_bounds_field and self.attainable_bounds_field in report:
            return AttainableBounds(self.attainable_bounds_field).read(report)
        if (self.exact_kind_field and self.exact_kind_field in report
                and report[self.exact_kind_field] != "exact-attainable-set"):
            return None
        if self.field in report:
            return report[self.field]
        points = report.get(self.point_values_field)
        require(type(points) is list, "ANSWER_REFERENCE_INTERVAL_SET")
        return [[q, q] for q in points]


@dataclass(frozen=True)
class AttainableBounds:
    """A conditional interval-set answer when attainable and enclosing bounds coincide."""
    member: str
    phase: str = ""
    request_format: str | tuple[str, ...] = ""
    result_kind_field: str = ""
    kind = "interval_set"

    def read(self, report):
        if report.get("result_kind") == "unresolved" or report.get("status") == "RESOURCE_LIMIT":
            return None
        if self.phase:
            report = report.get(self.phase)
            if report is None:
                return None
            require(type(report) is dict, "ANSWER_REFERENCE_INTERVAL_SET")
            if self.member not in report:
                return None
        bounds = report.get(self.member)
        require(type(bounds) is dict and type(bounds.get("exact")) is bool, "ANSWER_REFERENCE_INTERVAL_SET")
        if not bounds["exact"]:
            return None
        lower = bounds.get("attainable_lower_bound")
        require(type(lower) is list and lower == bounds.get("attainable_upper_bound"), "ANSWER_REFERENCE_INTERVAL_SET")
        return lower
