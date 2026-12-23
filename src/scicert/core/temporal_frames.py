"""Bounded source-facing temporal values over the owned scientific time semantics.

Coordinate-time conversion and non-temporal depth support are thin adapters over
``scientific_types``. Exact duration unit arithmetic uses ``measures``. Proper
time is explicitly worldline/frame/chart indexed: it has no calendar conversion
or global ordering. These host objects establish no native, physical or empirical
qualification.
"""
from __future__ import annotations

from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any

from . import measures
from .budget import Budget
from .codec import canonical, decode, digest, raw_digest
from .errors import require
from .scientific_types import (
    TemporalTarget,
    TimeAxis,
    _axis_to_canonical,
    convert_temporal_target,
    decode_declaration,
    domain_type,
    temporal_target,
    time_axis,
)
from .types import unit_type
from ..numerics.rational import format_q, rational

INSTANT_FORMAT = "scicert-physical-instant/0.1"
DURATION_FORMAT = "scicert-physical-duration/0.1"
SUPPORT_FORMAT = "scicert-temporal-support/0.1"
PROPER_TIME_FORMAT = "scicert-proper-time-model/0.1"
TRAJECTORY_FORMAT = "scicert-linear-time-trajectory/1"
WINDOW_OBSERVATION_FORMAT = "scicert-temporal-window-observation/1"

_TIME = (0, 0, 1, 0, 0, 0, 0)
_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_.:/-]{0,127}")


def _fields(value: Any, expected: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == expected, code)
    return value


def _identifier(value: Any, code: str = "TEMPORAL_IDENTIFIER") -> str:
    require(type(value) is str and _IDENTIFIER.fullmatch(value) is not None, code)
    return value


def ce_time_axis() -> dict[str, Any]:
    """Return the canonical CE-year axis used by the versioned epoch adapter."""
    return {
        "convention_id": "calendar-CE-year/v1",
        "canonical_meaning": "years-CE/v1",
        "unit": "year",
        "direction": "forward",
        "epoch_offset": "0/1",
        "source_digest": raw_digest(b"scicert-e2e/calendar-CE-year/v1"),
    }


def bp1950_time_axis(*, unit: str = "year") -> dict[str, Any]:
    """Return years before 1950 CE in years or kiloyears, with reverse orientation."""
    require(unit in {"year", "kiloyear"}, "TIME_AXIS_UNIT")
    return {
        "convention_id": "BP1950-kyr/v1" if unit == "kiloyear" else "BP1950-year/v1",
        "canonical_meaning": "years-CE/v1",
        "unit": unit,
        "direction": "reverse",
        "epoch_offset": "1950/1",
        "source_digest": raw_digest(b"scicert-e2e/BP1950/v1"),
    }


def _axis_payload(axis: TimeAxis | None) -> dict[str, Any] | None:
    if axis is None:
        return None
    return {
        "convention_id": axis.convention_id,
        "canonical_meaning": axis.canonical_meaning,
        "unit": axis.unit,
        "direction": axis.direction,
        "epoch_offset": axis.epoch_offset,
        "source_digest": axis.source_digest,
    }


def _unit_scale(unit: Any) -> Fraction:
    require(unit in {"year", "kiloyear"}, "TEMPORAL_UNIT")
    return rational("1000/1" if unit == "kiloyear" else "1/1")


def _duration_reading(unit: str, value: str) -> dict[str, Any]:
    return {
        "unit": {
            "type": {"kind": "difference", "dimension": list(_TIME)},
            "scale": format_q(_unit_scale(unit)),
            "offset": "0/1",
        },
        "value": value,
    }


def _interval(value: Any) -> tuple[Fraction, Fraction]:
    value = _fields(value, {"lower", "upper"}, "TEMPORAL_SUPPORT")
    lower, upper = rational(value["lower"]), rational(value["upper"])
    require(lower <= upper, "TEMPORAL_SUPPORT_ORDER")
    return lower, upper


@dataclass(frozen=True)
class ProperTimeModel:
    """A local proper-time model; labels do not establish a spacetime geometry."""

    identifier: str
    worldline: str
    observer_frame: str
    chart: str
    causal_relation: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": PROPER_TIME_FORMAT,
            "id": self.identifier,
            "worldline": self.worldline,
            "observer_frame": self.observer_frame,
            "chart": self.chart,
            "causal_relation": self.causal_relation,
        }


def proper_time_model(value: Any) -> ProperTimeModel:
    value = _fields(value, {
        "format", "id", "worldline", "observer_frame", "chart", "causal_relation",
    }, "PROPER_TIME_FIELDS")
    require(value["format"] == PROPER_TIME_FORMAT, "PROPER_TIME_FORMAT")
    return ProperTimeModel(*(
        _identifier(value[key], "PROPER_TIME_IDENTIFIER")
        for key in ("id", "worldline", "observer_frame", "chart", "causal_relation")
    ))


@dataclass(frozen=True)
class TemporalSupport:
    """Ordered support in one explicit coordinate, proper-time or depth model."""

    identifier: str
    model: str
    kind: str
    dimension: tuple[int, ...]
    scale: str
    axis: TimeAxis | None
    proper_time: ProperTimeModel | None
    unit: str | None
    support: dict[str, str]
    canonical_support: dict[str, str]
    identity: str
    target: TemporalTarget | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": SUPPORT_FORMAT,
            "id": self.identifier,
            "model": self.model,
            "kind": self.kind,
            "dimension": list(self.dimension),
            "scale": self.scale,
            "axis": _axis_payload(self.axis),
            "proper_time": None if self.proper_time is None else self.proper_time.to_dict(),
            "unit": self.unit,
            "support": deepcopy(self.support),
        }


def temporal_support(value: Any) -> TemporalSupport:
    value = _fields(value, {
        "format", "id", "model", "kind", "dimension", "scale", "axis",
        "proper_time", "unit", "support",
    }, "TEMPORAL_SUPPORT_FIELDS")
    require(value["format"] == SUPPORT_FORMAT, "TEMPORAL_SUPPORT_FORMAT")
    identifier = _identifier(value["id"])
    model = value["model"]
    kind = value["kind"]
    require(type(model) is str and type(kind) is str, "TEMPORAL_MODEL_KIND")
    proper = None if value["proper_time"] is None else proper_time_model(value["proper_time"])
    if model in {"coordinate-time", "non-temporal"}:
        kinds = {"physical-time", "nominal-age"} if model == "coordinate-time" else {"depth"}
        require(kind in kinds, "TEMPORAL_MODEL_KIND")
        require(proper is None and value["unit"] is None, "TEMPORAL_MODEL_FIELDS")
        target = temporal_target({
            "id": identifier,
            "kind": kind,
            "dimension": value["dimension"],
            "scale": value["scale"],
            "axis": value["axis"],
            "support": value["support"],
            "operator": None,
        })
        require((target.axis is not None) == (model == "coordinate-time"), "TEMPORAL_MODEL_AXIS")
        return TemporalSupport(
            identifier, model, kind, target.dimension, target.scale, target.axis, None, None,
            deepcopy(target.support), deepcopy(target.canonical_support), target.identity, target,
        )

    require(model == "proper-time" and kind == "proper-time", "TEMPORAL_MODEL_KIND")
    require(proper is not None and value["axis"] is None, "TEMPORAL_MODEL_AXIS")
    require(unit_type(value["dimension"]) == _TIME, "TEMPORAL_TIME_DIMENSION")
    scale = rational(value["scale"])
    require(scale > 0, "TEMPORAL_TARGET_SCALE")
    _unit_scale(value["unit"])
    lower, upper = _interval(value["support"])
    support = {key: format_q(item) for key, item in zip(("lower", "upper"), (lower, upper), strict=True)}
    identity = digest({
        "format": "scicert-proper-time-support/0.1",
        "id": identifier,
        "model": model,
        "kind": kind,
        "dimension": list(_TIME),
        "scale": format_q(scale),
        "unit": value["unit"],
        "canonical_support": support,
        "proper_time": proper.to_dict(),
    })
    return TemporalSupport(
        identifier, model, kind, _TIME, format_q(scale), None, proper, value["unit"],
        deepcopy(support), deepcopy(support), identity, None,
    )


def _bound_support(support: TemporalSupport) -> TemporalSupport:
    """Reconcile a caller-held support with its canonical meaning before use."""
    require(type(support) is TemporalSupport, "TEMPORAL_SUPPORT_REQUIRED")
    require(type(support.dimension) is tuple and (support.axis is None or type(support.axis) is TimeAxis)
            and (support.proper_time is None or type(support.proper_time) is ProperTimeModel),
            "TEMPORAL_SUPPORT_BINDING")
    original = temporal_support(support.to_dict())
    require(original == support, "TEMPORAL_SUPPORT_BINDING")
    return original


def convert_support(support: TemporalSupport, destination: TimeAxis | dict[str, Any]) -> TemporalSupport:
    """Explicitly convert only coordinate-time support through ``TemporalTarget``."""
    support = _bound_support(support)
    require(support.model == "coordinate-time" and support.target is not None,
            "TEMPORAL_MODEL_CONVERSION")
    converted = convert_temporal_target(support.target, destination)
    return temporal_support({
        "format": SUPPORT_FORMAT,
        "id": converted.identifier,
        "model": support.model,
        "kind": converted.kind,
        "dimension": list(converted.dimension),
        "scale": converted.scale,
        "axis": _axis_payload(converted.axis),
        "proper_time": None,
        "unit": None,
        "support": converted.support,
    })


def substitute_support(source: TemporalSupport, destination: TemporalSupport) -> str:
    source, destination = _bound_support(source), _bound_support(destination)
    require(source.kind == destination.kind and source.model == destination.model,
            "TEMPORAL_TARGET_KIND_SUBSTITUTION")
    require(source.identity == destination.identity, "TEMPORAL_TARGET_SUBSTITUTION")
    return source.identity


@dataclass(frozen=True)
class PhysicalInstant:
    """A degenerate support; nominal age remains distinct from physical time."""

    temporal_support: TemporalSupport

    def __post_init__(self) -> None:
        support = self.temporal_support
        require(type(support) is TemporalSupport, "TEMPORAL_SUPPORT_REQUIRED")
        require(support.kind in {"physical-time", "nominal-age", "proper-time"},
                "TEMPORAL_INSTANT_KIND")
        require(support.support["lower"] == support.support["upper"], "TEMPORAL_INSTANT_SUPPORT")

    @property
    def identifier(self) -> str:
        return self.temporal_support.identifier

    @property
    def model(self) -> str:
        return self.temporal_support.model

    @property
    def kind(self) -> str:
        return self.temporal_support.kind

    @property
    def axis(self) -> TimeAxis | None:
        return self.temporal_support.axis

    @property
    def proper_time(self) -> ProperTimeModel | None:
        return self.temporal_support.proper_time

    @property
    def unit(self) -> str | None:
        return self.temporal_support.unit if self.axis is None else self.axis.unit

    @property
    def value(self) -> str:
        return self.temporal_support.support["lower"]

    @property
    def canonical_value(self) -> str:
        return self.temporal_support.canonical_support["lower"]

    @property
    def identity(self) -> str:
        return self.temporal_support.identity

    def to_dict(self) -> dict[str, Any]:
        support = self.temporal_support.to_dict()
        value = support.pop("support")["lower"]
        support.update(format=INSTANT_FORMAT, value=value)
        return support


def physical_instant(value: Any) -> PhysicalInstant:
    value = _fields(value, {
        "format", "id", "model", "kind", "dimension", "scale", "axis",
        "proper_time", "unit", "value",
    }, "TEMPORAL_INSTANT_FIELDS")
    require(value["format"] == INSTANT_FORMAT, "TEMPORAL_INSTANT_FORMAT")
    point = {"lower": value["value"], "upper": value["value"]}
    return PhysicalInstant(temporal_support({
        key: deepcopy(value[key]) for key in (
            "id", "model", "kind", "dimension", "scale", "axis", "proper_time", "unit",
        )
    } | {"format": SUPPORT_FORMAT, "support": point}))


def _bound_instant(instant: PhysicalInstant) -> PhysicalInstant:
    require(type(instant) is PhysicalInstant, "TEMPORAL_INSTANT_REQUIRED")
    return PhysicalInstant(_bound_support(instant.temporal_support))


def convert_instant(instant: PhysicalInstant, destination: TimeAxis | dict[str, Any]) -> PhysicalInstant:
    require(type(instant) is PhysicalInstant, "TEMPORAL_INSTANT_REQUIRED")
    require(instant.model == "coordinate-time", "TEMPORAL_MODEL_CONVERSION")
    converted = convert_support(instant.temporal_support, destination)
    return PhysicalInstant(converted)


def substitute_instants(source: PhysicalInstant, destination: PhysicalInstant) -> str:
    source, destination = _bound_instant(source), _bound_instant(destination)
    return substitute_support(source.temporal_support, destination.temporal_support)


@dataclass(frozen=True)
class PhysicalDuration:
    """A signed exact duration in coordinate time or one proper-time model."""

    model: str
    unit: str
    value: str
    proper_time: ProperTimeModel | None
    canonical_value: str
    identity: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": DURATION_FORMAT,
            "model": self.model,
            "unit": self.unit,
            "value": self.value,
            "proper_time": None if self.proper_time is None else self.proper_time.to_dict(),
        }


def physical_duration(value: Any) -> PhysicalDuration:
    value = _fields(value, {"format", "model", "unit", "value", "proper_time"},
                    "TEMPORAL_DURATION_FIELDS")
    require(value["format"] == DURATION_FORMAT, "TEMPORAL_DURATION_FORMAT")
    model = value["model"]
    require(model in {"coordinate-time", "proper-time"}, "TEMPORAL_DURATION_MODEL")
    proper = None if value["proper_time"] is None else proper_time_model(value["proper_time"])
    require((proper is not None) == (model == "proper-time"), "TEMPORAL_DURATION_MODEL_FIELDS")
    unit = value["unit"]
    number = format_q(rational(value["value"]))
    # Measures owns affine difference typing and year/kiloyear magnitude conversion.
    reference = measures.reading(_duration_reading(unit, number))[1]
    identity = digest({
        "format": "scicert-physical-duration-identity/0.1",
        "model": model,
        "canonical_value": format_q(reference),
        "proper_time": None if proper is None else proper.to_dict(),
    })
    return PhysicalDuration(model, unit, number, proper, format_q(reference), identity)


def convert_duration(duration: PhysicalDuration, unit: str) -> PhysicalDuration:
    require(type(duration) is PhysicalDuration, "TEMPORAL_DURATION_REQUIRED")
    require(duration.proper_time is None or type(duration.proper_time) is ProperTimeModel,
            "TEMPORAL_DURATION_BINDING")
    require(physical_duration(duration.to_dict()) == duration, "TEMPORAL_DURATION_BINDING")
    scale = _unit_scale(unit)
    value = rational(duration.canonical_value) / scale
    return physical_duration({
        "format": DURATION_FORMAT,
        "model": duration.model,
        "unit": unit,
        "value": format_q(value),
        "proper_time": None if duration.proper_time is None else duration.proper_time.to_dict(),
    })


def duration_between(later: PhysicalInstant, earlier: PhysicalInstant) -> PhysicalDuration:
    """Subtract only already compatible axes/models; never mix epochs implicitly."""
    later, earlier = _bound_instant(later), _bound_instant(earlier)
    require(later.kind == earlier.kind == "physical-time" or
            later.kind == earlier.kind == "proper-time", "TEMPORAL_DURATION_KIND")
    require(later.model == earlier.model, "TEMPORAL_DURATION_MODEL")
    if later.model == "coordinate-time":
        require(later.axis == earlier.axis, "TEMPORAL_EPOCH_MISMATCH")
        sign = rational("-1/1" if later.axis.direction == "reverse" else "1/1")
    else:
        require(later.proper_time == earlier.proper_time, "PROPER_TIME_MODEL_MISMATCH")
        require(later.unit == earlier.unit, "TEMPORAL_UNIT_MISMATCH")
        sign = rational("1/1")
    value = sign * (rational(later.value) - rational(earlier.value))
    return physical_duration({
        "format": DURATION_FORMAT,
        "model": later.model,
        "unit": later.unit,
        "value": format_q(value),
        "proper_time": None if later.proper_time is None else later.proper_time.to_dict(),
    })


def compare_instants(left: PhysicalInstant, right: PhysicalInstant, *, ordering: str) -> int:
    """Compare coordinate instants only under an explicitly selected CE ordering."""
    left, right = _bound_instant(left), _bound_instant(right)
    require(ordering == "years-CE/v1", "TEMPORAL_ORDERING_MODEL")
    require(left.kind == right.kind == "physical-time" and
            left.model == right.model == "coordinate-time", "TEMPORAL_GLOBAL_ORDERING")
    first, second = rational(left.canonical_value), rational(right.canonical_value)
    return (first > second) - (first < second)


def _duration_at_or_above(start, end, width, threshold, budget):
    low, high = sorted((start, end))
    if low >= threshold:
        return width
    if high < threshold:
        return Fraction(0)
    return budget.fraction(width * (high - threshold) / (high - low))


def evaluate_window_observation(
    request: bytes, *, adopted_digest: str, attachments: Mapping[str, bytes], budget: Budget | None = None,
) -> dict[str, Any]:
    """Evaluate a uniform time-window map on an original scalar trajectory.

    The nominal samples define a piecewise affine model at a fixed source
    point. The supplied uniform error bounds the true value at every time in
    the window, in the same reading. Results are conditional on this premise.
    """
    budget = budget or Budget()
    require(type(request) is bytes and raw_digest(request) == adopted_digest
            and isinstance(attachments, Mapping), "TEMPORAL_WINDOW_REQUEST")
    value = _fields(decode(request, budget.limits), {
        "format", "id", "trajectory", "axis", "window", "operation", "loss",
    }, "TEMPORAL_WINDOW_REQUEST")
    require(value["format"] == WINDOW_OBSERVATION_FORMAT, "TEMPORAL_WINDOW_REQUEST")

    def original(pin):
        require(type(pin) is str and pin in attachments, "TEMPORAL_WINDOW_ORIGINAL")
        raw = attachments[pin]
        require(type(raw) is bytes and len(raw) <= budget.limits.bytes and raw_digest(raw) == pin,
                "TEMPORAL_WINDOW_ORIGINAL")
        return raw

    def number(raw):
        return budget.fraction(rational(raw, budget.limits.input_integer_bits))

    source = _fields(decode(original(value["trajectory"]), budget.limits), {
        "format", "field", "frame", "domain", "point", "dimension", "scale", "axis", "knots",
    }, "TEMPORAL_TRAJECTORY_FIELDS")
    require(source["format"] == TRAJECTORY_FORMAT, "TEMPORAL_TRAJECTORY_FORMAT")
    _identifier(source["field"], "TEMPORAL_TRAJECTORY_FIELD")
    frame = decode_declaration(original(source["frame"]), limits=budget.limits)
    domain = decode_declaration(original(source["domain"]), limits=budget.limits)
    domain_type(domain, frame)
    extent = domain.payload["extent"]
    point = _fields(source["point"], set(extent), "TEMPORAL_TRAJECTORY_POINT")
    require(all(number(bounds["lower"]) <= number(point[axis]) <= number(bounds["upper"])
                for axis, bounds in extent.items()), "TEMPORAL_TRAJECTORY_POINT")
    dimension = unit_type(source["dimension"])
    scale = number(source["scale"])
    require(scale > 0, "TEMPORAL_TRAJECTORY_SCALE")
    source_axis = time_axis(source["axis"])
    rows = source["knots"]
    require(type(rows) is list and len(rows) >= 2, "TEMPORAL_TRAJECTORY_KNOTS")
    knots = []
    for row in rows:
        _fields(row, {"time", "value"}, "TEMPORAL_TRAJECTORY_KNOT")
        knots.append((budget.fraction(_axis_to_canonical(source_axis, number(row["time"]))),
                      number(row["value"])))
    if source_axis.direction == "reverse":
        knots.reverse()
    require(all(left[0] < right[0] for left, right in zip(knots, knots[1:])), "TEMPORAL_TRAJECTORY_ORDER")
    if domain.payload["time"] is not False:
        clock_range = sorted(_axis_to_canonical(source_axis, endpoint)
                             for endpoint in _interval(domain.payload["time"]))
        require(clock_range[0] <= knots[0][0] < knots[-1][0] <= clock_range[1],
                "TEMPORAL_TRAJECTORY_DOMAIN_TIME")

    loss = _fields(value["loss"], {"kind", "absolute_error", "basis"}, "TEMPORAL_WINDOW_LOSS")
    require(loss["kind"] == "uniform-absolute-trajectory-error/v1", "TEMPORAL_WINDOW_LOSS")
    error = number(loss["absolute_error"])
    require(error >= 0, "TEMPORAL_WINDOW_LOSS")
    _identifier(loss["basis"], "TEMPORAL_WINDOW_LOSS")
    operation = value["operation"]
    require(type(operation) is dict, "TEMPORAL_WINDOW_OPERATION")
    event = operation.get("method") == "uniform-time-threshold-fraction/v1"
    _fields(operation, {"method", "threshold"} if event else {"method"}, "TEMPORAL_WINDOW_OPERATION")
    require(event or operation["method"] == "uniform-time-average/v1", "TEMPORAL_WINDOW_OPERATION")
    threshold = number(operation["threshold"]) if event else None

    # The source digest still binds exact bytes. The observation target instead
    # uses canonical knots, so changing only the declared time reading preserves it.
    trajectory = digest({
        "format": TRAJECTORY_FORMAT, "field": source["field"], "frame": source["frame"],
        "domain": source["domain"], "point": point, "dimension": list(dimension),
        "scale": format_q(scale), "canonical_knots": [[format_q(t), format_q(y)] for t, y in knots],
    }, budget.limits)
    target_data = {
        "id": value["id"], "kind": "averaged-state",
        "dimension": [0] * 7 if event else list(dimension), "scale": "1/1" if event else format_q(scale),
        "axis": value["axis"], "support": value["window"],
        "operator": {
            "id": "observation:" + operation["method"],
            "domain": digest({"trajectory": trajectory, "operation": operation}, budget.limits),
            "loss_contract": digest(loss, budget.limits),
        },
    }
    target = temporal_target(target_data)
    lower, upper = _interval(target.canonical_support)
    require(knots[0][0] <= lower < upper <= knots[-1][0], "TEMPORAL_WINDOW_OUTSIDE_TRAJECTORY")

    nominal = minimum = maximum = Fraction(0)
    for (t0, y0), (t1, y1) in zip(knots, knots[1:]):
        left, right = max(lower, t0), min(upper, t1)
        if left >= right:
            continue
        slope = budget.fraction((y1 - y0) / (t1 - t0))
        start = budget.fraction(y0 + slope * (left - t0))
        end = budget.fraction(y0 + slope * (right - t0))
        width = right - left
        if event:
            minimum = budget.fraction(minimum + _duration_at_or_above(start, end, width, threshold + error, budget))
            maximum = budget.fraction(maximum + _duration_at_or_above(start, end, width, threshold - error, budget))
            nominal = budget.fraction(nominal + _duration_at_or_above(start, end, width, threshold, budget))
        else:
            nominal = budget.fraction(nominal + (start + end) * width / 2)
    duration = upper - lower
    center = budget.fraction(nominal / duration)
    band = (minimum / duration, maximum / duration) if event else (center - error, center + error)
    return {
        "format": "scicert-temporal-window-observation-result/1",
        "request": adopted_digest, "trajectory_source": value["trajectory"], "trajectory_identity": trajectory,
        "support": {"frame": source["frame"], "domain": source["domain"], "point": point},
        "target": {**target_data, "identity": target.identity, "canonical_support": target.canonical_support},
        "operation": operation, "loss": loss, "nominal": format_q(center),
        "enclosure": {side: format_q(budget.fraction(bound)) for side, bound in zip(("lower", "upper"), band, strict=True)},
        "status": "CONDITIONAL_SUPPORT", "empirical_calibration_established": False,
    }


TemporalValue = ProperTimeModel | PhysicalInstant | PhysicalDuration | TemporalSupport


def serialize_temporal(value: TemporalValue) -> bytes:
    """Serialize one checked value with the shared strict canonical JSON codec."""
    require(type(value) in {ProperTimeModel, PhysicalInstant, PhysicalDuration, TemporalSupport},
            "TEMPORAL_VALUE_REQUIRED")
    return canonical(value.to_dict())


def parse_temporal(raw: bytes) -> TemporalValue:
    """Decode bounded strict JSON and reconstruct the declared temporal value type."""
    value = decode(raw)
    require(type(value) is dict, "TEMPORAL_VALUE_FIELDS")
    parsers = {
        PROPER_TIME_FORMAT: proper_time_model,
        INSTANT_FORMAT: physical_instant,
        DURATION_FORMAT: physical_duration,
        SUPPORT_FORMAT: temporal_support,
    }
    require(value.get("format") in parsers, "TEMPORAL_VALUE_FORMAT")
    return parsers[value["format"]](value)
