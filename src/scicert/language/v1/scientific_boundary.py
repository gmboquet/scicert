"""Check explicit full-face schedules on an indexed Cartesian model."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from .ast import Node, export
from .exact_wire import format_rational
from .modules import _expression_path
from .scientific_boundary_guards import opening_activity, scalar_state_space, state_threshold
from .scientific_boundary_transitions import transition_contract
from .scientific_schedule import ExactInterval, quantity_bounds, require_partition, same_interval_clock, segment_interval, wire_bounds
from .scientific_support import _coordinate, elements, fields, label, need


@dataclass(frozen=True)
class _Alternative:
    bounds: tuple[Fraction, Fraction]
    trace: tuple[Fraction, Fraction] | None
    source: Node
    direction: str | None = None
    mixed: dict | None = None
    feasible: bool = True

    def wire(self):
        body = {"value_si": wire_bounds(self.bounds), "direction": self.direction, "at": export(self.source.span)}
        if self.mixed is not None:
            body["mixed"] = self.mixed
        if not self.feasible:
            body["status"] = "INFEASIBLE_MIXED_RELATION"
        return body


@dataclass(frozen=True)
class _Condition:
    span: ExactInterval
    source: Node
    clock: dict
    trigger: str | dict | None
    alternatives: tuple[tuple[bool | None, _Alternative], ...]
    inactive: bool = False

    def wire(self):
        if self.inactive:
            return {"time": self.clock, "activation": "inactive", "at": export(self.source.span)}
        if self.trigger is None:
            return {"time": self.clock, **self.alternatives[0][1].wire()}
        return {"time": self.clock, "at": export(self.source.span), "event": {
            "trigger": self.trigger, "status": "OPEN_EVENT_APPLICABILITY",
            "when_true": self.alternatives[0][1].wire(), "when_false": self.alternatives[1][1].wire(),
        }}


def _port(node, ports, role, code):
    path = _expression_path(node)
    roles = (role,) if isinstance(role, str) else role
    need(path is not None and len(path) == 1 and path[0] in ports
         and ports[path[0]]["role"] in roles and ports[path[0]]["unit"] is not None,
         code, f"select a local typed {' or '.join(roles)} port", node)
    return path[0]


def _opening(node, ports):
    opening = {}
    for raw in elements(node):
        row = fields(raw, {"state", "support", "value", "admissible"})
        state = _port(row["state"], ports, "state", "INITIAL")
        need(state not in opening, "INITIAL", f"repeated initial state {state}", row["state"])
        footprint = ports[state]["support"]["space"]
        selected = label(row["support"])
        identified = scalar_state_space(footprint) and selected == footprint["id"]
        need(identified or selected == "domain", "INITIAL",
             "name the declared scalar state support or select the full model domain", row["support"])
        dimension = ports[state]["unit"]["dimension"]
        band = quantity_bounds(row["value"], dimension, "INITIAL_STORAGE")
        validity = quantity_bounds(row["admissible"], dimension, "INITIAL_STORAGE")
        need(validity[0] <= band[0] <= band[1] <= validity[1], "INITIAL_STORAGE",
             f"opening enclosure of {state} lies outside its admissible range", row["value"])
        record = {"value_si": wire_bounds(band), "admissible_si": wire_bounds(validity), "at": export(raw.span)}
        if identified:
            record["space"] = footprint
        opening[state] = band, record
    need(opening.keys() == {name for name, port in ports.items() if port["role"] == "state"},
         "INITIAL", "declare an opening enclosure and admissible range for every state", node)
    return opening


def _faces(node, axes, ports):
    used, locations, faces = set(), set(), {}
    for raw in elements(node):
        row = fields(raw, {"id", "axis", "side", "ports"}, {"treatment"})
        name, axis, side = (label(row[key]) for key in ("id", "axis", "side"))
        need(axis in axes and side in {"lower", "upper"}, "BOUNDARY_FACE",
             "select a declared native axis and lower or upper grid face", row["side"])
        need(name not in faces and (axis, side) not in used, "BOUNDARY_FACE",
             "the exterior face and its identifier must be unique", row["id"])
        used.add((axis, side))
        conditions = {}
        traces = set()
        for binding in elements(row["ports"]):
            declaration = fields(binding, {"port", "kind"}, {"state"})
            kind = label(declaration["kind"])
            traced = kind in {"value", "mixed"}
            need(kind in {"value", "flux", "mixed", "interface"} and ("state" in declaration) == traced,
                 "BOUNDARY_CONDITION", "declare a trace, normal flux, mixed condition or interface", declaration["kind"])
            roles = ("input", "output") if kind == "interface" else ("input",)
            port = _port(declaration["port"], ports, roles, "BOUNDARY_PORT")
            selected = ports[port]
            value = selected["term"]["fields"].get("value")
            need(port not in locations, "BOUNDARY_PORT", "a boundary port belongs to one face", declaration["port"])
            if selected["role"] == "input":
                need(value is None, "BOUNDARY_PORT", "a boundary input has no second initializer", declaration["port"])
            else:
                need(value is not None, "BOUNDARY_INTERFACE_PORT",
                     "an interface flux output needs a defining expression", declaration["port"])
            state = None
            if traced:
                state = _port(declaration["state"], ports, "state", "BOUNDARY_PORT")
                need(state not in traces, "BOUNDARY_PORT", "a face needs one condition per state trace", declaration["state"])
                if kind == "value":
                    need(ports[state]["unit"]["dimension"] == ports[port]["unit"]["dimension"], "UNIT",
                         "a prescribed value needs the same dimension as its state", declaration["state"])
                traces.add(state)
            locations.add(port)
            conditions[port] = kind, state, declaration["port"]
        treatment = label(row["treatment"]) if "treatment" in row else None
        if treatment == "characteristic_schedule":
            need(bool(conditions) and all(rule[0] != "interface" for rule in conditions.values()),
                 "BOUNDARY_CHARACTERISTIC_ACTIVATION", "a characteristic schedule needs a roster of local condition inputs",
                 row["treatment"])
        elif treatment is not None:
            need(treatment == "characteristic_outflow" and not conditions,
                 "BOUNDARY_CHARACTERISTIC_OUTFLOW", "characteristic outflow has no imposed boundary ports", row["treatment"])
        else:
            need(bool(conditions), "BOUNDARY_UNCOVERED", f"face {name} needs an explicit condition", row["ports"])
        normal = -1 if side == "lower" else 1
        faces[name] = (axis, side, conditions, {"axis": axis, "side": side,
            "outward_native_sign": normal, "outward_cartesian_axis": axes[axis]["basis"],
            "outward_cartesian_sign": normal * axes[axis]["sign"], "at": export(raw.span)})
        if treatment is not None:
            faces[name][3]["treatment"] = treatment
    missing = {(axis, side) for axis in axes for side in ("lower", "upper")} - used
    need(not missing, "BOUNDARY_UNCOVERED",
         "uncovered exterior faces " + ", ".join(f"{axis} {side}" for axis, side in sorted(missing)), node)
    return faces


def _direction(node, bound, source):
    direction = label(node)
    need(direction == "signed" or (direction == "inflow" and bound[1] <= 0)
         or (direction == "outflow" and bound[0] >= 0), "BOUNDARY_SIGN",
         "an outward-positive flux interval must respect its declared direction", source)
    return direction


def _read_alternative(node, kind, port_dimension, state_dimension):
    extra = {"value": (), "flux": ("direction",), "mixed": ("coefficient", "outward_flux", "direction")}[kind]
    spec = fields(node, {"kind", "value", *extra})
    need(label(spec["kind"]) == kind, "BOUNDARY_CONDITION",
         "the condition must match the face declaration", spec["kind"])
    value = quantity_bounds(spec["value"], port_dimension, "BOUNDARY_CONDITION")
    if kind == "value":
        return _Alternative(value, value, spec["value"])
    if kind == "flux":
        return _Alternative(value, None, spec["value"], _direction(spec["direction"], value, spec["value"]))

    coefficient_dimension = [out - state for out, state in zip(port_dimension, state_dimension, strict=True)]
    coefficient = _coordinate(spec["coefficient"], coefficient_dimension)
    flux = quantity_bounds(spec["outward_flux"], port_dimension, "BOUNDARY_CONDITION")
    direction = _direction(spec["direction"], flux, spec["outward_flux"])
    # If F + c*u = R with independently bounded R and F, then c*u is
    # enclosed by R-F. Division by a signed c reverses the endpoints if c < 0.
    scaled = value[0] - flux[1], value[1] - flux[0]
    trace = tuple(sorted((scaled[0] / coefficient, scaled[1] / coefficient))) if coefficient else None
    feasible = trace is not None or scaled[0] <= 0 <= scaled[1]
    mixed = {"relation": "outward_flux_plus_coefficient_times_state_equals_value",
             "coefficient_si": format_rational(coefficient), "coefficient_dimension": coefficient_dimension,
             "outward_flux_si": wire_bounds(flux), "admissible_trace_si": None if trace is None else wire_bounds(trace)}
    return _Alternative(value, trace, spec["value"], direction, mixed, feasible)


def _read_condition(node, interval, clock, kind, port, state, ports, opening, model_space, scheduled):
    port_dimension = ports[port]["unit"]["dimension"]
    if kind == "interface":
        spec = fields(node, {"kind", "opening"})
        need(label(spec["kind"]) == "interface", "BOUNDARY_INTERFACE_PORT",
             "an interface requires a declared outward opening enclosure", spec["kind"])
        bounds = quantity_bounds(spec["opening"], port_dimension, "BOUNDARY_INTERFACE_OPENING")
        alternative = _Alternative(bounds, None, spec["opening"])
        return _Condition(interval, spec["opening"], clock, None, ((None, alternative),))
    state_dimension = ports[state]["unit"]["dimension"] if state is not None else None
    spec = fields(node, {"kind"}, {"value", "direction", "coefficient", "outward_flux",
                                   "trigger", "when_true", "when_false"})
    condition_kind = label(spec["kind"])
    if condition_kind == "inactive":
        need(scheduled, "BOUNDARY_CHARACTERISTIC_ACTIVATION",
             "an inactive condition needs an explicitly selected characteristic schedule", spec["kind"])
        fields(node, {"kind"})
        return _Condition(interval, node, clock, None, (), inactive=True)
    if condition_kind != "event":
        alternative = _read_alternative(node, kind, port_dimension, state_dimension)
        need(alternative.feasible, "BOUNDARY_MIXED_INCOMPATIBLE",
             "the zero coefficient leaves a prescribed value outside the admissible flux", alternative.source)
        return _Condition(interval, alternative.source, clock, None, ((None, alternative),))

    spec = fields(node, {"kind", "trigger", "when_true", "when_false"})
    trigger = spec["trigger"]
    if trigger.kind == "record_value":
        selector = state_threshold(trigger, interval, clock, ports, opening, model_space)
    else:
        selection = _expression_path(trigger)
        source = ports.get(selection[0]) if selection is not None and len(selection) == 1 else None
        need(source is not None and source["role"] == "input" and source["type"]["name"] == "Bool"
             and source["term"]["fields"].get("value") is None, "BOUNDARY_EVENT",
             "an event needs an explicit noninitialized local Boolean input or a state threshold", trigger)
        guard_clock = source["support"]["time"]
        need(same_interval_clock(guard_clock, clock) and ExactInterval.read(guard_clock).covers(interval),
             "BOUNDARY_EVENT_TIME", "the Boolean input must cover this entire guarded segment", trigger)
        selector = selection[0]
    arms = tuple((enabled, _read_alternative(spec[key], kind, port_dimension, state_dimension))
                 for enabled, key in ((True, "when_true"), (False, "when_false")))
    need(any(arm.feasible for _, arm in arms), "BOUNDARY_EVENT",
         "neither event branch has a feasible boundary relation", node)
    return _Condition(interval, node, clock, selector, arms)


def _read_schedules(node, model_clock, span, faces, ports, opening, model_space):
    schedules = {(name, port): [] for name, (_, _, required, _) in faces.items() for port in required}
    for raw in elements(node):
        declaration = fields(raw, {"port", "support", "interval", "condition"})
        name = label(declaration["support"])
        port = _port(declaration["port"], ports, ("input", "output"), "BOUNDARY_PORT")
        identity = name, port
        need(identity in schedules, "BOUNDARY_FACE", "the input is not declared on this face", declaration["support"])
        _, _, declared_ports, face = faces[name]
        kind, state, _ = declared_ports[port]
        interval, clock = segment_interval(declaration["interval"], model_clock, span, "BOUNDARY_TIME")
        scheduled = face.get("treatment") == "characteristic_schedule"
        schedules[identity].append(_read_condition(declaration["condition"], interval, clock, kind, port, state,
                                                   ports, opening, model_space, scheduled))
    return schedules


def _intersects(left, right):
    return left is None or right is None or max(left[0], right[0]) <= min(left[1], right[1])


def _same_exact_trace(left, right):
    return left is None or right is None or left[0] == left[1] == right[0] == right[1]


def _opening_corner(opening, condition, state):
    if condition.inactive:
        return True
    bounds = opening[state][0]
    active = opening_activity(condition.trigger, opening) if isinstance(condition.trigger, dict) else None
    compatible = [(enabled, arm) for enabled, arm in condition.alternatives
                  if active is None or active == enabled]
    need(any(arm.feasible and _intersects(arm.trace, bounds) for _, arm in compatible),
         "BOUNDARY_CORNER", f"opening and active boundary trace enclosures for {state} are disjoint", condition.source)
    return len(compatible) == 1 and _same_exact_trace(bounds, compatible[0][1].trace)


def _shared_corner(left, right, state):
    if left.inactive or right.inactive:
        return True
    same_selector = left.trigger is not None and left.trigger == right.trigger
    if isinstance(left.trigger, dict):
        same_selector = same_selector and left.span.start == right.span.start
    possible = any(
        first.feasible and second.feasible and _intersects(first.trace, second.trace)
        for left_value, first in left.alternatives for right_value, second in right.alternatives
        if not same_selector or left_value == right_value
    )
    need(possible, "BOUNDARY_CORNER",
         f"boundary traces for {state} are disjoint at a shared corner", right.source)
    return left.trigger is None and right.trigger is None and _same_exact_trace(
        left.alternatives[0][1].trace, right.alternatives[0][1].trace)


def _corner_schedule(first, second, state):
    a = b = 0
    all_exact = True
    while a < len(first) and b < len(second):
        left, right = first[a], second[b]
        if left.span.intersects(right.span):
            all_exact = _shared_corner(left, right, state) and all_exact
        # At equal labels, advance an open right endpoint first. Its following
        # segment can meet the other schedule's old, closed segment exactly there.
        if (left.span.end, left.span.right) <= (right.span.end, right.span.right):
            a += 1
        else:
            b += 1
    return all_exact


def boundary_contract(props, node, scope, ports, parameters=None):
    """Lower the opt-in full-face contract without supplying a missing condition."""
    chart, footprint, clock = (scope[key] for key in ("frame", "space", "time"))
    need(chart["kind"] == "cartesian" and "index" in footprint and clock["kind"] == "interval",
         "BOUNDARY_SUPPORT", "face schedules need an indexed Cartesian domain and an exact model interval", node)
    axes = {axis["id"]: axis for axis in chart["axes"]}
    span = ExactInterval.read(clock)
    faces = _faces(node, axes, ports)
    opening = _opening(props["initial"], ports)
    schedules = _read_schedules(props["boundary"], clock, span, faces, ports, opening, footprint)
    shared = {}
    exact = True
    has_events = False
    has_mixed = False
    has_interfaces = False
    has_outflow = False
    has_activation = False
    results = []
    for name, (axis, _, conditions, face) in faces.items():
        treatment = face.get("treatment")
        has_outflow |= treatment == "characteristic_outflow"
        has_activation |= treatment == "characteristic_schedule"
        rows = []
        for port, (kind, state, at) in conditions.items():
            schedule = schedules[name, port]
            require_partition(schedule, span, f"{name}.{port}", at, "BOUNDARY")
            has_events |= any(part.trigger is not None for part in schedule)
            has_mixed |= kind == "mixed"
            if kind == "interface":
                has_interfaces = True
                need(len(schedule) == 1 and span.left, "BOUNDARY_INTERFACE_TIME",
                     "an interface needs one full model interval with an included opening label", schedule[0].source)
                part = schedule[0]
                rows.append({"port_name": port, "kind": kind, "state_trace": None, "segments": [
                    {"time": part.clock, "opening_outward_flux_si": wire_bounds(part.alternatives[0][1].bounds),
                     "at": export(part.source.span)}]})
                continue
            if state is not None:
                shared.setdefault(state, []).append((axis, schedule))
                if span.left:
                    exact = _opening_corner(opening, schedule[0], state) and exact
            rows.append({"port_name": port, "kind": kind, "state_trace": state,
                         "segments": [part.wire() for part in schedule]})
        results.append({"face": name, **face, "conditions": rows})
    for state, traces in shared.items():
        for (axis, first), (other, second) in combinations(traces, 2):
            if axis != other:
                exact = _corner_schedule(first, second, state) and exact
    coverage = "OPEN_EVENT_APPLICABILITY" if has_events else (
        "OPEN_INTERFACE_BINDING" if has_interfaces else "COMPLETE")
    result = {"coverage": coverage, "corners": "MATCHED_EXACT" if exact else "OPEN_INTERVAL_COMPATIBILITY",
              "opening": {state: record for state, (_, record) in opening.items()}, "faces": results,
              "transitions": transition_contract(props.get("boundary_transitions"), clock, results, opening, ports, parameters)}
    if has_events or has_interfaces:
        result["schedule_coverage"] = "COMPLETE"
    if has_mixed:
        result["mixed_evaluation"] = "OPEN_MIXED_EVALUATION"
    if has_interfaces:
        result["interfaces"] = "OPEN_INTERFACE_BINDING"
    if has_activation:
        result["characteristic_activation"] = "OPEN_CHARACTERISTIC_ACTIVATION"
        result["schedule_coverage"] = "COMPLETE"
        if result["coverage"] == "COMPLETE":
            result["coverage"] = "OPEN_CHARACTERISTIC_ACTIVATION"
    if has_outflow:
        result["characteristic_outflow"] = "OPEN_CHARACTERISTIC_OUTFLOW"
        if coverage == "COMPLETE":
            result["coverage"] = "OPEN_CHARACTERISTIC_OUTFLOW"
    return result
