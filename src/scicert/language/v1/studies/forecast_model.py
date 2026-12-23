"""Run typed four-store forecast equations directly from a SciCert source prefix.

The source computes every transfer and the closing state. The adapter checks
units, the explicit-step domain, and the water ledger independently. A closed
discrete ledger by itself establishes neither truncation error nor field skill.
"""
from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction as Q
from types import MappingProxyType

from ..ast import LanguageError, Span
from ..checker import CheckedModule, check
from ..modules import ModuleIdentity
from ..parser import parse
from ..runtime import EnumValue, Limits, Quantity, RecordValue, _execute_checked
from ..types import RATIONAL, Type, quantity_type, unit_info


_DEPTH = quantity_type(unit_info("m")[0])
_FLUX = quantity_type(unit_info("m/s")[0])
_RATE = quantity_type(unit_info("1/s")[0])
_TIME = quantity_type(unit_info("s")[0])
_INPUTS = {"opening": "Stores", "selected": "Parameters", "forcing": "Weather"}
_FIELDS = {
    "Stores": dict.fromkeys(("soil", "fast", "groundwater", "channel"), _DEPTH),
    "Parameters": {
        "capacity": _DEPTH, "direct_fraction": RATIONAL, "drain": _RATE,
        "fast_release": _RATE, "base_release": _RATE, "channel_release": _RATE,
        "delivered_fraction": RATIONAL,
    },
    "Weather": {"precipitation": _FLUX, "potential_evaporation": _FLUX, "duration": _TIME},
    "Transfers": dict.fromkeys((
        "precipitation", "infiltration", "direct", "saturation", "evaporation",
        "recharge", "fast_to_channel", "base_to_channel", "outlet", "export",
    ), _DEPTH),
}
_LIMITS = Limits()
Magnitudes = Mapping[str, Q | int]


def _require(condition, code, message, span):
    if not condition:
        raise LanguageError(code, message, span)


def _bind(name, values, span):
    fields = _FIELDS[name]
    _require(isinstance(values, Mapping) and values.keys() == fields.keys(),
             "FORECAST_INPUT", f"{name} requires exactly {', '.join(fields)}", span)
    normalized, typed = {}, {}
    for key, field in fields.items():
        value = values[key]
        _require(type(value) in (int, Q), "FORECAST_INPUT",
                 f"Supply {name}.{key} as an exact SI magnitude", span)
        normalized[key] = amount = Q(value)
        typed[key] = amount if field == RATIONAL else Quantity(amount, field.args[0])
    return normalized, RecordValue(name, typed)


def _record(value, name, keys, span):
    _require(type(value) is RecordValue and value.name == name and not value.type_arguments
             and value.fields.keys() == keys, "FORECAST_RESULT", f"Expected {name}", span)
    return value.fields


def _depth(value, field, span):
    _require(type(value) is Quantity and value.dimension == _DEPTH.args[0],
             "FORECAST_RESULT", f"Expected water depth in {field}", span)
    return value.reference_value


def _amounts(value, name, span):
    fields = _record(value, name, _FIELDS[name].keys(), span)
    return MappingProxyType({k: _depth(v, f"{name}.{k}", span) for k, v in fields.items()})


def _admissible(s, p, w, span):
    """Audit the source guards before relying on a Recorded outcome."""
    cap, dt = p["capacity"], w["duration"]
    release = (p["fast_release"], p["base_release"], p["channel_release"])
    _require(0 <= s["soil"] <= cap and min(s.values()) >= 0 and cap > 0
             and 0 <= p["direct_fraction"] <= 1 and 0 <= p["delivered_fraction"] <= 1
             and min(*release, p["drain"]) > 0 and dt > 0
             and min(w["precipitation"], w["potential_evaporation"]) >= 0,
             "InvalidDomain", "Invalid opening stores, release rates, fractions or weather", span)
    # The source owns its discrete guards. A continuous bound additionally
    # requires nonnegative retention derived from the accepted state map.


def _ledger(s, p, w, closing, flux, reported, span):
    """Audit the returned quantities without advancing a second state."""
    def balance(ok, label):
        _require(ok, "FORECAST_BALANCE", label, span)

    rain = flux["precipitation"]
    routed = flux["outlet"] + flux["export"]
    balance(min(closing.values()) >= 0 and closing["soil"] <= p["capacity"],
            "Closing stores outside the physical domain")
    balance(min(flux.values()) >= 0, "A transfer has negative depth")
    balance(rain == w["precipitation"] * w["duration"], "Forcing and rainfall disagree")
    balance(rain == flux["infiltration"] + flux["direct"] + flux["saturation"],
            "Rain partition does not close")
    balance(flux["evaporation"] <= w["potential_evaporation"] * w["duration"],
            "Evaporation exceeds the available forcing")
    balance(flux["outlet"] == p["delivered_fraction"] * routed,
            "Channel delivery and export split disagree")
    for store, outgoing in (("soil", flux["evaporation"] + flux["recharge"]),
                            ("fast", flux["fast_to_channel"]),
                            ("groundwater", flux["base_to_channel"]), ("channel", routed)):
        balance(outgoing <= s[store], f"Removal exceeds opening {store} storage")
    change = {k: closing[k] - s[k] for k in s}
    balance(change["soil"] + flux["evaporation"] + flux["recharge"] == flux["infiltration"],
            "Soil balance does not close")
    balance(change["fast"] + flux["fast_to_channel"] == flux["direct"] + flux["saturation"],
            "Fast store balance does not close")
    balance(change["groundwater"] + flux["base_to_channel"] == flux["recharge"],
            "Groundwater balance does not close")
    balance(change["channel"] + routed == flux["fast_to_channel"] + flux["base_to_channel"],
            "Channel balance does not close")
    balance(sum(change.values()) - rain + flux["evaporation"] + routed == reported == 0,
            "Total water balance or reported residual is inconsistent")


@dataclass(frozen=True)
class SegmentWitness:
    opening: Mapping[str, Q]
    closing: Mapping[str, Q]
    transfers: Mapping[str, Q]
    residual: Q
    source_sha256: str

    @property
    def outlet(self) -> Q:
        """Delivered water depth over this segment, in metres."""
        return self.transfers["outlet"]


@dataclass(frozen=True)
class ForecastModel:
    identity: ModuleIdentity
    _checked: CheckedModule
    _spans: Mapping[str, Span]
    solver: str = "source_euler_with_error_transport"
    initial_state: str = "dated_stocks_and_complete_spinup"

    @property
    def stages(self):
        return 2 if self.solver == "source_ssprk2" else 1

    @property
    def source_sha256(self) -> str:
        return self.identity.source_sha256

    def step(self, opening: Magnitudes, selected: Magnitudes, forcing: Magnitudes) -> SegmentWitness:
        """Use SI magnitudes for Stores, Parameters and Weather, including seconds for duration."""
        s, state = _bind("Stores", opening, self._spans["opening"])
        p, parameters = _bind("Parameters", selected, self._spans["selected"])
        w, weather = _bind("Weather", forcing, self._spans["forcing"])
        inputs = {"opening": state, "selected": parameters, "forcing": weather}
        result = _execute_checked(self._checked, inputs, "result", _LIMITS).value
        span = self._spans["result"]
        _require(type(result) is EnumValue and result.enum_name == "Outcome",
                 "FORECAST_RESULT", "Expected the model's Outcome", span)
        if result.case in ("InvalidDomain", "StepTooLong"):
            message = ("The model rejected the state, parameters or weather" if result.case == "InvalidDomain"
                       else "Reduce the forcing duration to satisfy the storage limits")
            raise LanguageError(result.case, message, self._spans.get("advance", span))
        _require(result.case == "Recorded" and len(result.values) == 1,
                 "FORECAST_RESULT", "Expected one recorded segment", span)
        _admissible(s, p, w, span)
        fields = _record(result.values[0], "SegmentWitness",
                         {"opening", "closing", "transfers", "residual"}, span)
        initial = _amounts(fields["opening"], "Stores", span)
        _require(initial == s, "FORECAST_BALANCE", "The witness changed the opening stores", span)
        closing = _amounts(fields["closing"], "Stores", span)
        transfers = _amounts(fields["transfers"], "Transfers", span)
        residual = _depth(fields["residual"], "residual", span)
        _ledger(initial, p, w, closing, transfers, residual, span)
        return SegmentWitness(initial, closing, transfers, residual, self.source_sha256)

    __call__ = step

    def run(self, opening: Magnitudes, selected: Magnitudes,
            forcings: Iterable[Magnitudes]) -> tuple[SegmentWitness, ...]:
        """Advance in input order. Return a complete batch or report the first failed segment."""
        rows = []
        for index, forcing in enumerate(forcings, start=1):
            _require(index <= _LIMITS.max_elements, "RESOURCE_LIMIT",
                     "Too many forecast segments in one batch", self._spans["forcing"])
            try:
                row = self.step(opening, selected, forcing)
            except LanguageError as error:
                raise LanguageError(error.code, f"Segment {index} failed. {error.message}", error.span) from error
            rows.append(row)
            opening = row.closing
        _require(rows, "FORECAST_INPUT", "Supply at least one forcing segment", self._spans["forcing"])
        return tuple(rows)


def compile_model(raw: bytes) -> ForecastModel:
    """Bind one standalone V1 source prefix, type-checking all branches exactly once."""
    if type(raw) is not bytes:
        raise LanguageError("FORECAST_SOURCE", "Supply the exact model source bytes")
    module = parse(raw)
    identity = ModuleIdentity.from_module(module)
    checked = check(module)
    spans = {node["name"]: node.span for node in module.declarations}

    def schema(ok, name):
        _require(ok, "FORECAST_SCHEMA", f"Expected the four-store forecast interface for {name}",
                 spans.get(name, Span()))

    for name, fields in _FIELDS.items():
        schema(name in checked.inline_records and dict(checked.record_fields(checked.records[name])) == fields,
               name)
    records = checked.records
    schema("SegmentWitness" in checked.inline_records
           and dict(checked.record_fields(records["SegmentWitness"])) == {
               "opening": records["Stores"], "closing": records["Stores"],
               "transfers": records["Transfers"], "residual": _DEPTH,
           }, "SegmentWitness")
    schema(checked.enums.get("Outcome") == {
        "Recorded": (records["SegmentWitness"],), "InvalidDomain": (), "StepTooLong": (),
    }, "Outcome")
    schema(checked.input_types == {k: records[v] for k, v in _INPUTS.items()}, "opening")
    schema(checked.binding_types.get("result") == Type("Outcome"), "result")
    return ForecastModel(identity, checked, MappingProxyType(spans))
