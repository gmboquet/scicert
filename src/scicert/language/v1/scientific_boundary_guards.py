"""Source-bound first-attainment guards for an observed scalar state."""

from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_schedule import ExactInterval, same_interval_clock
from .scientific_spatial import native_grid_edges
from .scientific_support import _coordinate, fields, label, need
from .types import unit_info


_SECONDS = list(unit_info("s")[0])


def scalar_state_space(footprint):
    return footprint["kind"] == "scalar" or (footprint["kind"] == "point" and "point" in footprint)


def state_threshold(node, interval, clock, ports, opening, model_space):
    spec = fields(node, {"state", "direction", "threshold", "maximum_time_width", "disposition"})
    selected = _expression_path(spec["state"])
    port = ports.get(selected[0]) if selected and len(selected) == 1 else None
    need(port is not None and port["role"] == "state" and port["unit"] is not None,
         "BOUNDARY_EVENT_STATE", "select one typed local model state", spec["state"])
    footprint = port["support"]["space"]
    need(scalar_state_space(footprint), "BOUNDARY_EVENT_SUPPORT",
         "a state guard needs an explicit scalar state or located state point", spec["state"])
    need(opening[selected[0]][1].get("space") == footprint, "BOUNDARY_EVENT_OPENING",
         "bind the guard's opening enclosure to the same scalar or located state", spec["state"])
    if footprint["kind"] == "point":
        for coordinate, axis in zip(footprint["point"], model_space["index"], strict=True):
            low, high = native_grid_edges(axis)
            need(low <= parse_rational(coordinate) <= high, "BOUNDARY_EVENT_SUPPORT",
                 "a state-guard point lies outside the native model lattice", spec["state"])
    state_time = port["support"]["time"]
    need(interval.left and same_interval_clock(state_time, clock) and ExactInterval.read(state_time).covers(interval),
         "BOUNDARY_EVENT_TIME", "first attainment needs an included start and a state covering the entire segment",
         spec["state"])
    direction = label(spec["direction"])
    need(direction in {"at-or-above", "at-or-below"}, "BOUNDARY_EVENT_DIRECTION",
         "select a closed state threshold direction", spec["direction"])
    threshold = _coordinate(spec["threshold"], port["unit"]["dimension"])
    width = _coordinate(spec["maximum_time_width"], _SECONDS)
    need(width >= 0, "BOUNDARY_EVENT_TOLERANCE", "event time tolerance must be nonnegative", spec["maximum_time_width"])
    need(label(spec["disposition"]) == "carry", "BOUNDARY_EVENT_DISPOSITION",
         "a conditional first-attainment switch needs an explicit carry disposition", spec["disposition"])
    return {
        "kind": "state_first_attainment", "state": selected[0], "state_support": port["support"],
        "direction": direction, "threshold_si": format_rational(threshold),
        "dimension": port["unit"]["dimension"], "maximum_time_width_s": format_rational(width),
        "disposition": "carry", "search_trajectory": "before_switch",
        "owner_at_first_attainment": "when_true", "after_attainment": "latch_to_segment_end",
    }


def opening_activity(guard, opening):
    level = parse_rational(guard["threshold_si"])
    low, high = opening[guard["state"]][0]
    if guard["direction"] == "at-or-above":
        if low >= level:
            return True
        if high < level:
            return False
    else:
        if high <= level:
            return True
        if low > level:
            return False
    return None
