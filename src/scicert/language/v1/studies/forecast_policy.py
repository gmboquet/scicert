"""Source-declared storm allocation, gauge interpretation and archive clock policy."""

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from fractions import Fraction
import re

from scicert.core.codec import canonical, raw_digest

from ..ast import LanguageError
from ..parser import DEFAULT_LIMITS, IDENTIFIER
from ..physical_source import _record, _text
from .archive_support import Sample, Trace, Window
from .balance import require
from .experiment import count, fields
from .workflow import literal

HOUR = 3600
_EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)


def _declared(cls, node, *values):
    """Keep constructor refusals located at the source policy that declared them."""
    try:
        return cls(*values)
    except LanguageError as error:
        raise LanguageError(error.code, error.message, node.span) from None


def _hours(node):
    return tuple(count(item, 0, 12) for item in _items(node))


def _items(node):
    require(node.kind == "array" and 0 < len(node["items"]) <= 128, "Supply a bounded nonempty list", node)
    return node["items"]


def _ratio(node):
    value = literal(node)
    require(node.kind in ("number", "binary") and type(value) in (str, int), "Use an exact rational literal", node)
    return Fraction(value)


def _time(node):
    text = _text(node)
    try:
        stamp = datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError:
        require(False, "Supply an exact UTC archive label in YYYY-MM-DDTHH:MM:SSZ form", node)
    require(stamp.strftime("%Y-%m-%dT%H:%M:%SZ") == text, "Use a canonical UTC archive label", node)
    return (stamp - _EPOCH) // timedelta(seconds=1)


def _valid_flags(names):
    return (type(names) is tuple and 0 < len(names) <= 128
            and all(type(name) is str and 0 < len(name) <= 32 and name.isprintable()
                    and name == name.strip() for name in names)
            and len(set(names)) == len(names))


def _flags(node):
    names = tuple(_text(item) for item in _items(node))
    require(_valid_flags(names), "Declare distinct native quality flags", node)
    return tuple(sorted(names))


@dataclass(frozen=True)
class ArchiveClock:
    cycle_hours: int
    gfs_valid_hours: tuple[int, int]
    decision_hours: tuple[int, ...]
    readiness_hours: tuple[int, ...]
    publication_reserve_s: int
    basis: str

    def __post_init__(self):
        # A schedule with similar fields is not an archive version proxy. Check
        # construction and dataclass replacement as strictly as source admission.
        groups = self.gfs_valid_hours, self.decision_hours, self.readiness_hours
        require(type(self.cycle_hours) is int and self.cycle_hours == 6
                and all(type(group) is tuple and all(type(hour) is int for hour in group) for group in groups)
                and groups == ((6, 12), (5, 6), (4, 5, 6))
                and type(self.publication_reserve_s) is int and 1 <= self.publication_reserve_s <= HOUR
                and type(self.basis) is str and self.basis == "archived_f012_version_proxy",
                "Name the supported catchment decision clock and F012 archive schema")

    @classmethod
    def from_source(cls, node):
        values = fields(node, "cycle_hours gfs_valid_hours decision_hours readiness_hours publication_reserve_s basis")
        return _declared(cls, node, count(values["cycle_hours"], 1, 12), _hours(values["gfs_valid_hours"]),
                         _hours(values["decision_hours"]), _hours(values["readiness_hours"]),
                         count(values["publication_reserve_s"], 1, HOUR), _text(values["basis"]))

    def wire(self):
        return {"cycle_hours": self.cycle_hours, "gfs_valid_hours": list(self.gfs_valid_hours),
                "decision_hours": list(self.decision_hours), "readiness_hours": list(self.readiness_hours),
                "publication_reserve_s": self.publication_reserve_s, "basis": self.basis}


LEGACY_CLOCK = ArchiveClock(6, (6, 12), (5, 6), (4, 5, 6), 900, "archived_f012_version_proxy")


@dataclass(frozen=True)
class StormAllocation:
    clock: ArchiveClock
    break_hours: tuple[int, ...]
    members: tuple[tuple[str, tuple[Fraction, ...]], ...]
    source_declared: bool = True

    def __post_init__(self):
        require(type(self.clock) is ArchiveClock, "Storm allocation requires the F012 archive clock")

    @classmethod
    def from_source(cls, node, clock):
        require(type(clock) is ArchiveClock, "Storm allocation requires the F012 archive clock", node)
        values = fields(node, "break_hours member_shares")
        breaks = _hours(values["break_hours"])
        rules = _record(values["member_shares"])
        require(2 <= len(breaks) <= clock.cycle_hours + 1 and breaks == tuple(sorted(set(breaks)))
                and breaks[0] == 0 and breaks[-1] == clock.cycle_hours and bool(rules),
                "Partition the complete six-hour original with ordered hour boundaries", node)
        found = []
        for name, fractions in rules.items():
            shares = tuple(_ratio(item) for item in _items(fractions))
            require(len(shares) == len(breaks) - 1 and all(0 <= share <= 1 for share in shares)
                    and sum(shares) == 1, "Allocate the entire accumulation once for each member", fractions)
            found.append((name, shares))
        return cls(clock, breaks, tuple(found))

    @classmethod
    def from_legacy(cls, shares):
        return cls(LEGACY_CLOCK, (0, 3, 6), tuple((name, (share, 1 - share)) for name, share in shares.items()), False)

    def supports(self, cycle, offset):
        start = self.clock.gfs_valid_hours[0]
        edges = tuple(start + place for place in self.break_hours)
        if offset < start:
            edges = (offset, *edges)
        return tuple((cycle + HOUR * a, cycle + HOUR * b) for a, b in zip(edges, edges[1:]))

    def wire(self):
        return {"contract": "scicert-source-storm-allocation/1", "clock": self.clock.wire(),
                "break_hours": list(self.break_hours), "closure": "constant_rate_within_each_source_interval",
                "member_shares": {name: [str(item) for item in portions] for name, portions in self.members}}

    @property
    def identity(self):
        return raw_digest(canonical(self.wire()))

    @classmethod
    def from_compiled(cls, rule):
        """Recover the declared F012 clock or the explicitly clockless native operation."""
        keys = {"contract", "break_hours", "closure", "member_shares"}
        require(type(rule) is dict and rule.get("closure") == "constant_rate_within_each_source_interval",
                "Expected a source storm allocation over complete intervals")
        if rule.get("contract") == "scicert-source-storm-allocation/1":
            require(rule.keys() == keys | {"clock"}, "The source storm allocation requires its declared clock")
            raw = rule["clock"]
            groups = ("gfs_valid_hours", "decision_hours", "readiness_hours")
            require(type(raw) is dict and raw.keys() == LEGACY_CLOCK.wire().keys()
                    and all(type(raw[k]) is list for k in groups), "Expected an exact F012 clock record")
            clock = ArchiveClock(raw["cycle_hours"], *(tuple(raw[k]) for k in groups),
                                 raw["publication_reserve_s"], raw["basis"])
        else:
            require(rule.get("contract") == "scicert-native-complete-storm/1" and rule.keys() == keys,
                    "Expected the native complete-storm operation without a clock override")
            clock = LEGACY_CLOCK
        breaks = rule["break_hours"]
        require(type(breaks) is list and 2 <= len(breaks) <= LEGACY_CLOCK.cycle_hours + 1
                and all(type(hour) is int for hour in breaks) and breaks == sorted(set(breaks))
                and breaks[0] == 0 and breaks[-1] == LEGACY_CLOCK.cycle_hours,
                "Partition the complete six-hour original with ordered hour boundaries")
        members = rule["member_shares"]
        require(type(members) is dict and members, "Supply source storm members")
        found = []
        for name, shares in members.items():
            require(type(name) is str and IDENTIFIER.fullmatch(name)
                    and type(shares) is list and len(shares) == len(breaks) - 1,
                    "Supply one share per interval and named storm member")
            # Source integer tokens are bounded. Never parse arbitrary decimal,
            # exponent or signed input through Fraction at the compiled boundary.
            require(all(type(text) is str and len(text) <= 2 * DEFAULT_LIMITS.max_numeric_digits + 1
                        and re.fullmatch(r"0|1|[1-9][0-9]*/[1-9][0-9]*", text) for text in shares),
                    "Expected canonical nonnegative storm fractions")
            portions = tuple(map(Fraction, shares))
            require([str(q) for q in portions] == shares and sum(portions) == 1,
                    "Allocate the entire accumulation once for each member")
            found.append((name, portions))
        return cls(clock, tuple(breaks), tuple(found))

    def split_amount(self, sample, portions, *, member, policy_sha256):
        """Enclose each allocated amount conditional on the exact storm shares."""
        if sample.sampling != "amount" or sample.support.end - sample.support.start != self.clock.cycle_hours * HOUR:
            raise ValueError("A storm allocation requires one complete native accumulation")
        for left, right, share in zip(self.break_hours, self.break_hours[1:], portions):
            support = Window(sample.support.start + left * HOUR, sample.support.start + right * HOUR)
            trace = Trace.record("source_declared_storm_amount", {"recipe_sha256": policy_sha256, "member": member,
                                 "fraction": str(share), "support_utc_s": support.wire(), "unit": sample.unit,
                                 "closure": "constant_rate_within_each_source_interval"}, (sample,))
            bounds = None if sample.bounds is None else tuple(value * share for value in sample.bounds)
            yield Sample(support, sample.location, sample.unit, "amount", bounds, sample.availability, trace, sample.reason)

    def hourly_fraction(self, start, end, weather_cycle, portions):
        start_valid = weather_cycle + HOUR * self.clock.gfs_valid_hours[0]
        for lower, upper, portion in zip(self.break_hours, self.break_hours[1:], portions):
            left, right = start_valid + lower * HOUR, start_valid + upper * HOUR
            if left <= start < end <= right:
                return portion / (right - left), (left, right)
        raise ValueError("Requested interval crosses a source storm allocation boundary")


@dataclass(frozen=True)
class GaugeRules:
    calibration_start: int
    calibration_end: int
    evaluation_start: int
    calibration_pair_hours: int
    event_separation_hours: int
    high_search_hours: int
    prior_clean_hours: int
    minimum_lead_s: int
    percentile: Fraction
    metadata_tolerance_mm_h: Fraction
    calibration_flags: tuple[str, ...]
    quiet_flags: tuple[str, ...]
    high_flags: tuple[str, ...]
    measurement_flags: tuple[str, ...]
    clock: ArchiveClock
    source_declared: bool = True

    def __post_init__(self):
        require(type(self.clock) is ArchiveClock and type(self.source_declared) is bool,
                "Gauge rules require the F012 archive clock")
        flags = self.calibration_flags, self.quiet_flags, self.high_flags, self.measurement_flags
        require(all(_valid_flags(group) for group in flags), "Declare distinct native quality flags")
        numbers = (self.calibration_start, self.calibration_end, self.evaluation_start,
                   self.calibration_pair_hours, self.event_separation_hours, self.high_search_hours,
                   self.prior_clean_hours, self.minimum_lead_s)
        require(all(type(value) is int for value in numbers)
                and 1 <= self.calibration_pair_hours <= 168
                and self.calibration_start + self.calibration_pair_hours * HOUR < self.calibration_end <= self.evaluation_start
                and self.minimum_lead_s == HOUR and 6 <= self.event_separation_hours <= 720
                and self.high_search_hours == 6 and 6 <= self.prior_clean_hours <= 168
                and type(self.percentile) is Fraction and 0 < self.percentile < 1
                and type(self.metadata_tolerance_mm_h) is Fraction
                and 0 < self.metadata_tolerance_mm_h <= Fraction(1, 10**12)
                and set(self.calibration_flags) <= set(self.quiet_flags) <= set(self.high_flags),
                "Gauge calibration, quality, and sampled lead must match the supported decision protocol")

    @classmethod
    def from_source(cls, node):
        values = fields(node, "calibration_start calibration_end evaluation_start calibration_pair_hours"
                        " event_separation_hours high_search_hours prior_clean_hours minimum_lead_s percentile"
                        " metadata_tolerance_mm_h calibration_flags quiet_flags high_flags measurement_flags clock"
                        " hourly_label_role quarter_label_role threshold_conversion percentile_method high_comparison")
        semantics = tuple(_text(values[name]) for name in ("hourly_label_role", "quarter_label_role",
                                                             "threshold_conversion", "percentile_method", "high_comparison"))
        require(semantics == ("interval_end", "native_point", "estimated_metadata_boundary_ceiling_l_s",
                              "linear_order_statistic", "at_or_above"),
                "Use the supported native gauge labels, threshold conversion, and inclusive high comparison", node)
        start, end, evaluation = (_time(values[key]) for key in
                                  ("calibration_start", "calibration_end", "evaluation_start"))
        pair, separation, search, prior, lead = (count(values[key], 1, bound) for key, bound in (
            ("calibration_pair_hours", 168), ("event_separation_hours", 720), ("high_search_hours", 6),
            ("prior_clean_hours", 168), ("minimum_lead_s", HOUR)))
        percentile, tolerance = (_ratio(values[key]) for key in ("percentile", "metadata_tolerance_mm_h"))
        calibration, quiet, high, measured = (_flags(values[key]) for key in
                                               ("calibration_flags", "quiet_flags", "high_flags", "measurement_flags"))
        return _declared(cls, node, start, end, evaluation, pair, separation, search, prior, lead,
                         percentile, tolerance, calibration, quiet, high, measured,
                         ArchiveClock.from_source(values["clock"]))

    def wire(self):
        return {"contract": "scicert-source-gauge-rules/1", "calibration_start": self.calibration_start,
                "calibration_end": self.calibration_end, "evaluation_start": self.evaluation_start,
                "calibration_pair_hours": self.calibration_pair_hours, "event_separation_hours": self.event_separation_hours,
                "high_search_hours": self.high_search_hours, "prior_clean_hours": self.prior_clean_hours,
                "minimum_lead_s": self.minimum_lead_s, "percentile": str(self.percentile),
                "metadata_tolerance_mm_h": str(self.metadata_tolerance_mm_h),
                "calibration_flags": list(self.calibration_flags), "quiet_flags": list(self.quiet_flags),
                "high_flags": list(self.high_flags), "measurement_flags": list(self.measurement_flags),
                "hourly_label_role": "interval_end", "quarter_label_role": "native_point",
                "threshold_conversion": "estimated_metadata_boundary_ceiling_l_s",
                "percentile_method": "linear_order_statistic", "high_comparison": "at_or_above",
                "clock": self.clock.wire()}

    @property
    def identity(self):
        return raw_digest(canonical(self.wire()))


def _utc(year):
    return (datetime(year, 10, 1, 9, tzinfo=timezone.utc) - _EPOCH) // timedelta(seconds=1)


LEGACY_GAUGE = GaugeRules(_utc(1991), _utc(2004), _utc(2010), 24, 72, 6, 6, HOUR,
                         Fraction(99, 100), Fraction(1, 10**12), ("000",), ("000",), ("000", "006", "009"),
                         ("000", "006", "009"), LEGACY_CLOCK, False)
