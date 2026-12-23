"""Identify finite target values from measured channels with shared, bounded nuisance parameters."""

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import NamedTuple

from . import measurement_context
from ..core.budget import Budget, Limits
from ..core.codec import canonical
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics.rational import format_q, rational

FORMAT = "scicert-finite-world-measurement-model/1"
AFFINE_FORMAT = "scicert-finite-world-measurement-model/2"
FORWARD_FORMAT = "scicert-finite-world-measurement-model/3"
CONTINUOUS_FORMAT = "scicert-finite-world-measurement-model/4"
STAGED_CONTINUOUS_FORMAT = "scicert-finite-world-measurement-model/5"
# The original forward proof profile admits one affine law per world.
FORWARD_FORMATS = (FORWARD_FORMAT, CONTINUOUS_FORMAT)
TRAJECTORY_FORMATS = (*FORWARD_FORMATS, STAGED_CONTINUOUS_FORMAT)
DATED_FORMATS = (CONTINUOUS_FORMAT, STAGED_CONTINUOUS_FORMAT)
FORMATS = (FORMAT, AFFINE_FORMAT, *TRAJECTORY_FORMATS)
OBSERVATION = "scicert-bounded-channel-observation/1"


class IntervalObservation(NamedTuple):
    """An interval-only original, with its instrument width and compatible physical output range."""

    age: tuple[Fraction, Fraction]
    registered_scale: Fraction
    registered_offset: Fraction
    reported_interval: tuple[Fraction, Fraction]
    half_width: Fraction
    support_lower: Fraction
    support_upper: Fraction


@dataclass(frozen=True)
class PlannedInstrument:
    age: tuple[Fraction, Fraction]
    half_width: Fraction


def _fields(value, keys):
    require(type(value) is dict and set(value) == set(keys), "FINITE_WORLD_FIELDS")


def _name(value):
    return type(value) is str and 0 < len(value) <= 160 and value == value.strip()


def _interval(value):
    require(type(value) is list and len(value) == 2, "FINITE_WORLD_INTERVAL")
    lo, hi = (rational(q, 256) for q in value)
    require(lo <= hi, "FINITE_WORLD_INTERVAL")
    return lo, hi


def _inventory(value, minimum):
    require(type(value) is dict and minimum <= len(value) <= 64 and all(_name(k) for k in value),
            "FINITE_WORLD_INVENTORY")


def _read_channels(ref, attachment, budget, *, censored_channels=(), planned_channels=()):
    groups, channels = ref["nuisance_bounds"], ref["channels"]
    _inventory(groups, 1)
    _inventory(channels, 1)
    bounds = {k: _interval(v) for k, v in groups.items()}
    observations, sources = {}, set()
    grouped = ref["format"] == FORMAT
    timed = ref["format"] == FORWARD_FORMAT
    dated = ref["format"] in DATED_FORMATS
    censored_channels = frozenset(censored_channels)
    require(not censored_channels or (dated and censored_channels <= channels.keys()), "FINITE_WORLD_CENSORED_CHANNELS")
    planned_channels = frozenset(planned_channels)
    require(not planned_channels or (dated and planned_channels <= channels.keys() and planned_channels.isdisjoint(censored_channels)),
            "FINITE_WORLD_PLANNED_CHANNELS")
    for name, channel in channels.items():
        keys = {"quantity", "support", "unit", "source"}
        _fields(channel, keys | {"group"} if grouped else keys)
        group = channel.get("group")
        require(_name(channel["quantity"]) and _name(channel["support"])
                and (not grouped or (_name(group) and group in bounds)), "FINITE_WORLD_CHANNEL")
        chart, scale, offset = unit(channel["unit"], budget)
        raw = attachment(channel["source"])
        contextual = not dated and type(raw) is dict and (
            raw.get("format") == measurement_context.CHANNEL_FORMAT or (timed and "context" in raw))
        interval_only = (dated and name in censored_channels and type(raw) is dict
                         and raw.get("format") == measurement_context.INTERVAL_CHANNEL_FORMAT)
        planned = name in planned_channels
        fields = {"format", "channel", "quantity", "support", "unit", "absolute_error"}
        if not planned:
            fields.add("reported_interval" if interval_only else "value")
        if timed:
            fields.update(("time", "time_datum"))
        if dated:
            fields.update(("age", "time_datum", "time_unit"))
        _fields(raw, fields | {"context"} if contextual else fields)
        if timed:
            probe = ref["probes"]["channels"][name]
            require(raw["format"] == measurement_context.TIMED_CHANNEL_FORMAT and type(probe) is dict and
                    all(raw[k] == probe.get(k) for k in ("time", "time_datum", "support")),
                    "FINITE_WORLD_OBSERVATION_PROBE")
        if dated:
            probe = ref["probes"]["channels"][name]
            expected = measurement_context.INTERVAL_CHANNEL_FORMAT if interval_only else measurement_context.DATED_CHANNEL_FORMAT
            if planned:
                expected = measurement_context.PLANNED_CHANNEL_FORMAT
            require(raw["format"] == expected and raw["time_unit"] == "s"
                    and type(probe) is dict and all(raw[k] == probe.get(k) for k in ("time_datum", "support")),
                    "FINITE_WORLD_OBSERVATION_PROBE")
            group = _interval(raw["age"])
        if contextual:
            measurement_context.validate(raw["context"])
        require((timed or dated or contextual or raw["format"] == OBSERVATION) and raw["channel"] == name and
                all(raw[k] == channel[k] for k in ("quantity", "support")), "FINITE_WORLD_OBSERVATION_BINDING")
        observed_chart, measured_scale, measured_offset = unit(raw["unit"], budget)
        require(observed_chart == chart, "FINITE_WORLD_OBSERVATION_UNIT")
        error = rational(raw["absolute_error"], 256) * measured_scale
        require(error >= 0 and channel["source"] not in sources, "FINITE_WORLD_OBSERVATION")
        sources.add(channel["source"])
        if planned:
            require(error > 0, "CALIBRATED_PROXY_FUTURE_BANDWIDTH")
            observations[name] = PlannedInstrument(group, budget.fraction(error))
        elif interval_only:
            error = budget.fraction(error)
            require(error > 0, "CALIBRATED_PROXY_FUTURE_BANDWIDTH")
            reported = tuple(budget.fraction(budget.fraction(measured_scale * x) + measured_offset)
                             for x in _interval(raw["reported_interval"]))
            observations[name] = IntervalObservation(group, scale, offset, reported, error,
                                                      budget.fraction(reported[0] - error), budget.fraction(reported[1] + error))
        else:
            center = rational(raw["value"], 256) * measured_scale + measured_offset
            observations[name] = (group, scale, offset, center - error, center + error)
    if grouped:
        require({values[0] for values in observations.values()} == set(groups), "FINITE_WORLD_UNUSED_GROUP")
    return observations, bounds, sources


def _world(world_id, world, observations, bounds, target_scale, target_offset):
    _fields(world, ("target_value", "predictions"))
    predictions = world["predictions"]
    require(type(predictions) is dict and predictions.keys() == observations.keys(), "FINITE_WORLD_CHANNEL_COVERAGE")
    feasible = dict(bounds)
    individual, excluded = {}, []
    for name, (group, scale, offset, measured_lo, measured_hi) in observations.items():
        prediction = predictions[name]
        _fields(prediction, ("interval", "sensitivity"))
        lo, hi = _interval(prediction["interval"])
        # measured_lo <= predicted_hi + k*z and predicted_lo + k*z <= measured_hi.
        left = measured_lo - (hi * scale + offset)
        right = measured_hi - (lo * scale + offset)
        k = rational(prediction["sensitivity"], 256) * scale
        lower, upper = bounds[group]
        if k:
            first, last = sorted((left / k, right / k))
            lower, upper = max(lower, first), min(upper, last)
        elif not left <= 0 <= right:
            excluded.append(name)
            continue
        if lower > upper:
            excluded.append(name)
        else:
            individual[name] = (group, lower, upper)
            a, b = feasible[group]
            feasible[group] = max(a, lower), min(b, upper)
    joint = None
    for group, (lo, hi) in feasible.items():
        if lo > hi:
            left = next(name for name, (g, a, _) in individual.items() if g == group and a == lo)
            right = next(name for name, (g, _, b) in individual.items() if g == group and b == hi)
            joint = sorted((left, right))
            break
    return {"world_id": world_id, "baseline_compatible": True,
            "target_value": rational(world["target_value"], 256) * target_scale + target_offset,
            "excluded_by": sorted(excluded), "joint_exclusion": joint, "channel_bounds": individual,
            "feasible_nuisance": feasible if not excluded and joint is None else None}


def read_study(ref, task, attachment, budget, *, censored_channels=(), planned_channels=()):
    """Admit the target, probes, prior bounds and original readings before choosing an observation law."""
    profile = ref.get("format") if type(ref) is dict else None
    forward = profile in TRAJECTORY_FORMATS
    affine = forward or profile == AFFINE_FORMAT
    common = {"format", "model_id", "target_id", "target_coordinate", "nuisance_bounds", "channels", "worlds"}
    forecasting = profile == STAGED_CONTINUOUS_FORMAT and "forecast_channels" in ref
    _fields(ref, common | ({"nuisance_constraints"} if affine else set()) | ({"probes"} if forward else set())
            | ({"forecast_channels"} if forecasting else set()))
    if forecasting:
        roster = ref["forecast_channels"]
        require(type(roster) is list and all(_name(name) for name in roster)
                and roster == sorted(set(roster)) and not planned_channels, "STAGED_CONTINUOUS_FORECAST_CHANNELS")
        planned_channels = roster
    coord = ref["target_coordinate"]
    _fields(coord, ("canonical_meaning", "display_unit", "chart"))
    require(ref["format"] in FORMATS and _name(ref["model_id"]) and _name(ref["target_id"])
            and _name(coord["canonical_meaning"]) and _name(coord["display_unit"])
            and ref["target_id"] == task["target_id"] and canonical(coord) == canonical(task["target_coordinate"]),
            "IDENTIFICATION_REWARD_WRONG_TARGET")
    require(isinstance(budget, Budget), "FINITE_WORLD_BUDGET")
    target_chart = unit(coord["chart"], budget)
    if forward:
        _fields(ref["probes"], ("target", "channels"))
        require(type(ref["channels"]) is dict and type(ref["probes"]["channels"]) is dict
                and ref["probes"]["channels"].keys() == ref["channels"].keys(), "FINITE_WORLD_CHANNEL_COVERAGE")
    observations, bounds, sources = _read_channels(ref, attachment, budget, censored_channels=censored_channels,
                                                  planned_channels=planned_channels)
    _inventory(ref["worlds"], 2)
    return target_chart, observations, bounds, sources


def verify(ref, task, attachment, *, budget=None):
    """Intersect all channel constraints before projecting the surviving worlds onto their target."""
    budget = Budget(Limits(input_integer_bits=256)) if budget is None else budget
    (target_type, scale, offset), observations, bounds, sources = read_study(ref, task, attachment, budget)
    profile = ref["format"]
    if profile == STAGED_CONTINUOUS_FORMAT:
        from . import staged_continuous_worlds

        pins = set()
        for name, world in ref["worlds"].items():
            _fields(world, ("dynamics",))
            pin = world["dynamics"]
            require(type(pin) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", pin) and pin not in sources,
                    "STAGED_CONTINUOUS_WORLDS_LAW_ORIGINAL", path=name)
            pins.add(pin)
        originals = {pin: attachment(pin) for pin in sorted(pins)}
        try:
            return staged_continuous_worlds.evaluate(ref, observations, bounds, sources, target_type, originals.__getitem__, budget)
        except VerificationError as error:
            if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
                raise
            return {
                "status": "unresolved-physical-enclosure", "result_kind": "unresolved", "verification_status": error.status,
                "diagnostic": error.diagnostic(), "reference_format": profile, "retained_worlds": None,
                "model_identity": ref["model_id"], "study_sampling": "supplied-measurements",
                "simulation_digests": sorted(pins),
                **({"planned_instrument_digests": sorted(ref["channels"][name]["source"] for name in ref["forecast_channels"])}
                   if ref.get("forecast_channels") else {}),
            }, {name: {} for name in ref["worlds"]}, sorted(sources)
    if profile == CONTINUOUS_FORMAT:
        from . import continuous_forward_worlds
        return continuous_forward_worlds.evaluate(ref, observations, bounds, sources, target_type, attachment, budget)
    if profile == FORWARD_FORMAT:
        from . import forward_worlds
        return forward_worlds.evaluate(ref, observations, bounds, sources, target_type, attachment, budget)
    if profile == AFFINE_FORMAT:
        from . import affine_worlds
        return affine_worlds.evaluate(ref, observations, bounds, sources, scale, offset, budget)
    worlds = {w: _world(w, doc, observations, bounds, scale, offset) for w, doc in ref["worlds"].items()}
    retained = sorted(w for w, row in worlds.items() if row["feasible_nuisance"] is not None)
    values = sorted({worlds[w]["target_value"] for w in retained})
    status = "empty-world-class" if not retained else "point-model-conditional/v1" if len(values) == 1 else "set-model-conditional/v1"
    witnesses = {}
    for name, world in worlds.items():
        feasible = world["feasible_nuisance"]
        witnesses[name] = {"feasible_nuisance": None if feasible is None else {
            group: [format_q(lo), format_q(hi)] for group, (lo, hi) in feasible.items()},
            "excluded_by": world["excluded_by"], "joint_exclusion": world["joint_exclusion"]}
    return ({"status": status, "measurement_witnesses": witnesses, "retained_worlds": retained, "identified_target_values": values,
             "study_sampling": "supplied-measurements", "model_identity": ref["model_id"]}, worlds, sorted(sources))


def witnessed_joint_exclusion(world, observations):
    if "staged_cells" in world:
        from . import staged_continuous_worlds
        return staged_continuous_worlds.witnessed_joint_exclusion(world, observations)
    if "affine_rows" in world:
        from . import affine_worlds
        return affine_worlds.witnessed_joint_exclusion(world, observations)
    if len(observations) != 2:
        return False
    intervals = world.get("channel_bounds", {})
    if not all(o in intervals for o in observations):
        return False
    (g, lo, hi), (other, left, right) = (intervals[o] for o in observations)
    return g == other and (hi < left or right < lo)
