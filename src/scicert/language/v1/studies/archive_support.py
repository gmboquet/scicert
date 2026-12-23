"""Versioned, content-bound archive samples and conservative support operations."""

from dataclasses import dataclass
from fractions import Fraction

from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational


def _time(value):
    return type(value) is int and 0 <= value < 2**63


@dataclass(frozen=True)
class Window:
    """Half-open UTC seconds for an amount or mean, or an exact point if equal."""

    start: int
    end: int

    def __post_init__(self):
        require(_time(self.start) and _time(self.end) and self.start <= self.end, "ARCHIVE_TIME_SUPPORT")

    def wire(self):
        return [self.start, self.end]


@dataclass(frozen=True)
class OpenedArchive:
    raw: bytes
    source: Source
    availability: ClockWindow | None
    authority: tuple[str, ...] = ()

    def __post_init__(self):
        require(type(self.raw) is bytes and type(self.source) is Source and raw_digest(self.raw) == self.source.original,
                "ARCHIVE_ORIGINAL_BYTES")
        require(self.availability is None or (type(self.availability) is ClockWindow and self.authority
                and all(map(is_pin, self.authority))), "ARCHIVE_AVAILABILITY_SCOPE")

    def wire(self):
        return {"original": self.source.original, "version": self.source.version, "family": self.source.family,
                "source_contract_sha256": self.source.identity, "authority": list(self.authority),
                "role": self.source.role,
                "publication_proxy": None if self.source.archive_proxy is None else self.source.archive_proxy.wire(),
                "ready": None if self.availability is None else self.availability.wire()}


def open_prediction_archive(reader, node, source, *, cutoff):
    """Use an already enrolled Core phase reader for the actual original read."""
    require(callable(reader) and is_pin(node) and type(source) is Source and _time(cutoff),
            "ARCHIVE_PREDICTION_CAPABILITY")
    raw, note = reader(node)
    readiness = note.get("forecast_readiness")
    require(note.get("phase") == "predict" and note.get("node") == node and note.get("original") == source.original
            and type(readiness) is dict and readiness.get("source") == source.identity
            and readiness.get("roles") == [source.role] and readiness.get("reasons") == [],
            "ARCHIVE_PREDICTION_RECEIPT")
    available = ClockWindow.from_wire(readiness.get("latest_required_availability"))
    evidence = readiness.get("evidence")
    require(available.latest <= cutoff and type(evidence) is list and bool(evidence)
            and all(map(is_pin, evidence)), "ARCHIVE_PREDICTION_RECEIPT")
    return OpenedArchive(raw, source, available, tuple(evidence))


@dataclass(frozen=True)
class Trace:
    """Canonical operation witness. It links to original bytes and immutable parent identities."""

    payload: bytes

    @classmethod
    def record(cls, operation, details, parents=()):
        return cls(canonical({"format": "scicert-archive-value-trace/1", "operation": operation,
                              "details": details, "parents": [item.identity for item in parents]}))

    @property
    def identity(self):
        return raw_digest(self.payload)


def _clock(windows):
    return (None if any(window is None for window in windows)
            else ClockWindow(max(window.earliest for window in windows), max(window.latest for window in windows)))


@dataclass(frozen=True)
class Sample:
    support: Window
    location: str
    unit: str
    sampling: str
    bounds: tuple[Fraction, Fraction] | None
    availability: ClockWindow | None
    trace: Trace
    reason: str | None = None

    def __post_init__(self):
        require(type(self.support) is Window and type(self.location) is str and bool(self.location)
                and type(self.unit) is str and bool(self.unit) and self.sampling in {"amount", "mean", "point"}
                and (self.support.start == self.support.end) == (self.sampling == "point")
                and type(self.trace) is Trace and (self.availability is None or type(self.availability) is ClockWindow),
                "ARCHIVE_SAMPLE_SUPPORT")
        require((self.bounds is None and type(self.reason) is str and bool(self.reason)) or
                (type(self.bounds) is tuple and len(self.bounds) == 2 and all(type(x) is Fraction for x in self.bounds)
                 and self.bounds[0] <= self.bounds[1] and self.reason is None), "ARCHIVE_SAMPLE_BOUNDS")

    @property
    def identity(self):
        return raw_digest(canonical(self.wire()))

    def wire(self):
        return {"support": self.support.wire(), "location": self.location, "unit": self.unit,
                "sampling": self.sampling, "bounds": None if self.bounds is None else list(map(format_q, self.bounds)),
                "ready": None if self.availability is None else self.availability.wire(),
                "reason": self.reason, "trace": self.trace.identity}


@dataclass(frozen=True)
class AreaMap:
    """Registered disjoint intersection areas. Geometry warrant remains an independent premise."""

    grid: str
    target: str
    geometry_sha256: str
    target_area: Fraction
    intersections: tuple[tuple[int, Fraction], ...]

    def __post_init__(self):
        require(type(self.grid) is str and bool(self.grid) and type(self.target) is str and bool(self.target)
                and is_pin(self.geometry_sha256) and type(self.target_area) is Fraction and self.target_area > 0
                and type(self.intersections) is tuple and bool(self.intersections)
                and all(type(pair) is tuple and len(pair) == 2 and type(pair[0]) is int and pair[0] >= 0
                        and type(pair[1]) is Fraction and pair[1] > 0 for pair in self.intersections), "ARCHIVE_AREA_MAP")
        indices = [index for index, _ in self.intersections]
        require(indices == sorted(set(indices)) and sum(area for _, area in self.intersections) == self.target_area,
                "ARCHIVE_AREA_BALANCE")

    @classmethod
    def from_wire(cls, row):
        require(type(row) is dict and row.keys() == {"grid", "target", "geometry_sha256", "target_area_m2", "intersections_m2"}
                and type(row["intersections_m2"]) is list
                and all(type(pair) is list and len(pair) == 2 for pair in row["intersections_m2"]), "ARCHIVE_AREA_MAP")
        return cls(row["grid"], row["target"], row["geometry_sha256"], rational(row["target_area_m2"]),
                   tuple((i, rational(value)) for i, value in row["intersections_m2"]))

    def wire(self):
        return {"grid": self.grid, "target": self.target, "geometry_sha256": self.geometry_sha256,
                "target_area_m2": format_q(self.target_area),
                "intersections_m2": [[index, format_q(area)] for index, area in self.intersections]}


def area_mean(samples, area):
    """Project precomputed exact intersections with no filling or renormalization."""
    require(type(area) is AreaMap and type(samples) is dict
            and samples.keys() == {index for index, _ in area.intersections}, "ARCHIVE_AREA_SAMPLE_ROSTER")
    ordered = [samples[index] for index, _ in area.intersections]
    first = ordered[0]
    require(all(type(item) is Sample and item.support == first.support
                and item.sampling == first.sampling and item.unit == first.unit and item.location == f"{area.grid}:{index}"
                for (index, _), item in zip(area.intersections, ordered, strict=True)), "ARCHIVE_AREA_SOURCE_SUPPORT")
    ready = _clock([item.availability for item in ordered])
    trace = Trace.record("registered_intersection_area_mean",
                         {"area_map": area.wire(), "unit": first.unit}, ordered)
    if any(item.bounds is None for item in ordered):
        return Sample(first.support, area.target, first.unit, first.sampling, None, ready, trace, "missing_grid_cell")
    weights = [overlap / area.target_area for _, overlap in area.intersections]
    bounds = tuple(sum(weight * item.bounds[i] for weight, item in zip(weights, ordered, strict=True)) for i in (0, 1))
    return Sample(first.support, area.target, first.unit, first.sampling, bounds, ready, trace)


def aggregate(samples, *, support, location, unit, sampling):
    """Aggregate a complete partition, retaining gaps and input readiness."""
    samples = tuple(samples)
    require(type(support) is Window and support.start < support.end and sampling in {"mean", "amount"}
            and all(type(s) is Sample and s.location == location and s.unit == unit and s.sampling == sampling
                    and support.start <= s.support.start < s.support.end <= support.end for s in samples),
            "ARCHIVE_AGGREGATE_SUPPORT")
    require(all(first.support.end <= second.support.start for first, second in zip(samples, samples[1:])),
            "ARCHIVE_AGGREGATE_OVERLAP")
    complete = (bool(samples) and samples[0].support.start == support.start and samples[-1].support.end == support.end
                and all(first.support.end == second.support.start for first, second in zip(samples, samples[1:])))
    trace = Trace.record("sum_amounts" if sampling == "amount" else "duration_weighted_mean",
                         {"support": support.wire(), "location": location, "unit": unit,
                          "present_supports": [item.support.wire() for item in samples]}, samples)
    ready = _clock([item.availability for item in samples]) if complete else None
    if not complete or any(item.bounds is None for item in samples):
        reason = "missing_interval" if not complete else "missing_value"
        return Sample(support, location, unit, sampling, None, ready, trace, reason)
    duration = support.end - support.start
    weights = [Fraction(item.support.end - item.support.start, duration) if sampling == "mean" else Fraction(1)
               for item in samples]
    bounds = tuple(sum(weight * item.bounds[i] for weight, item in zip(weights, samples, strict=True)) for i in (0, 1))
    return Sample(support, location, unit, sampling, bounds, ready, trace)
