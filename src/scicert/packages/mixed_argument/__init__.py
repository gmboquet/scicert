"""Replay a scoped additive calibration, prediction and confirmation argument."""

from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational

from ..evidence import original_bytes


NAME = "mixed_argument"
VERSION = "1.0"
OPERATOR = "review"
CONSTRUCTORS = {OPERATOR: ("argument_sha256",)}
INFERENCE = set()
VALIDATION = {OPERATOR}

REQUEST = "scicert-mixed-argument-selection/1"
ARGUMENT = "scicert-mixed-argument/1"
TARGET = "scicert-mixed-argument-target/1"
LAW = "scicert-mixed-argument-law/1"
PREMISE = "scicert-mixed-argument-premise/1"
EVENT = "scicert-mixed-argument-event/1"
NODE = "scicert-mixed-argument-node/1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_LIMITS = Limits(bytes=131_072, depth=16, nodes=8192, input_integer_bits=256)
_MAX_ITEMS = 32
_MAX_TOTAL_BYTES = 4 * 1024 * 1024
_PARENTS = {"calibration": None, "prediction": "calibration", "confirmation": "prediction"}


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _name(value):
    return type(value) is str and 0 < len(value) <= 96 and bool(value.strip())


def _pins(value, code, *, minimum=0):
    require(type(value) is list and minimum <= len(value) <= _MAX_ITEMS
            and all(map(_pin, value)) and len(value) == len(set(value)), code)
    return value


def check_arguments(profile, value):
    require(profile == OPERATOR and isinstance(value, Mapping) and set(value) - {"format"} == {"argument_sha256"}
            and ("format" not in value or value["format"] == "scicert-language-review/1")
            and _pin(value["argument_sha256"]), "MIXED_ARGUMENT_ARGUMENTS")


def _row(raw, format_id, fields, code):
    result = decode(raw, _LIMITS)
    require(type(result) is dict and result.keys() == {"format", *fields} and result["format"] == format_id,
            code)
    return result


def _interval(value, q):
    require(type(value) is list and len(value) == 2, "MIXED_ARGUMENT_INTERVAL")
    lower, upper = map(q, value)
    require(lower <= upper, "MIXED_ARGUMENT_INTERVAL")
    return lower, upper


def _graph(plan, read, q):
    target_pin = plan["target_sha256"]
    target = _row(read(target_pin), TARGET,
                  ("quantity", "unit", "frame", "support", "population", "horizon"), "MIXED_ARGUMENT_TARGET")
    require(all(_name(target[name]) for name in ("quantity", "unit", "frame", "support", "population")),
            "MIXED_ARGUMENT_TARGET")
    _interval(target["horizon"], q)
    premises = plan["premises"]
    require(type(premises) is dict and 0 < len(premises) <= _MAX_ITEMS and all(map(_name, premises))
            and all(map(_pin, premises.values())) and len(set(premises.values())) == len(premises),
            "MIXED_ARGUMENT_PREMISE_ROSTER")
    for name, pin in premises.items():
        premise = _row(read(pin), PREMISE, ("name", "target_sha256", "statement"), "MIXED_ARGUMENT_PREMISE")
        require(premise["name"] == name and premise["target_sha256"] == target_pin and _name(premise["statement"]),
                "MIXED_ARGUMENT_PREMISE")
    law_pin = plan["law_sha256"]
    law = _row(read(law_pin), LAW, ("target_sha256", "name"), "MIXED_ARGUMENT_LAW")
    require(law["target_sha256"] == target_pin and _name(law["name"]), "MIXED_ARGUMENT_LAW")
    return target, premises


def _charges(plan, used, read, q, budget):
    roster = _pins(plan["events"], "MIXED_ARGUMENT_DUPLICATE_CHARGE", minimum=1)
    require(set(roster) == used, "MIXED_ARGUMENT_EVENT_ROSTER")
    events, accumulated = {}, Fraction(0)
    for pin in roster:
        entry = _row(read(pin), EVENT, ("name", "target_sha256", "law_sha256", "upper"),
                     "MIXED_ARGUMENT_EVENT")
        name = entry["name"]
        require(entry["target_sha256"] == plan["target_sha256"] and entry["law_sha256"] == plan["law_sha256"],
                "MIXED_ARGUMENT_EVENT_SCOPE")
        require(_name(name) and name not in events, "MIXED_ARGUMENT_DUPLICATE_CHARGE")
        upper = q(entry["upper"])
        require(0 <= upper <= 1, "MIXED_ARGUMENT_EVENT")
        events[name] = {"event_sha256": pin, "upper": format_q(upper)}
        accumulated = budget.fraction(min(Fraction(1), accumulated + upper))
    upper = accumulated
    require(upper == q(plan["reported_risk_upper"]), "MIXED_ARGUMENT_RISK")
    return events, format_q(upper)


def _nodes(plan, premises, read, q, budget):
    graph, intervals, origins, used_events, used_premises = {}, {}, {}, set(), set()
    calibration_origins, confirmation_origins = set(), set()
    for pin in _pins(plan["nodes"], "MIXED_ARGUMENT_NODE_ROSTER", minimum=3):
        node = _row(read(pin), NODE, ("role", "target_sha256", "premises", "parent_sha256",
                                    "origin_sha256", "source_lineage", "events", "interval"), "MIXED_ARGUMENT_NODE")
        role, parent = node["role"], node["parent_sha256"]
        require(type(role) is str and role in _PARENTS and node["target_sha256"] == plan["target_sha256"],
                "MIXED_ARGUMENT_TARGET")
        if _PARENTS[role] is None:
            require(parent is None, "MIXED_ARGUMENT_GRAPH")
        else:
            require(_pin(parent) and parent in graph and graph[parent]["role"] == _PARENTS[role],
                    "MIXED_ARGUMENT_GRAPH")
        selected = node["premises"]
        require(type(selected) is dict and bool(selected)
                and all(_pin(value) and premises.get(name) == value for name, value in selected.items()),
                "MIXED_ARGUMENT_PREMISE")
        used_premises.update(selected)
        used_events.update(_pins(node["events"], "MIXED_ARGUMENT_NODE_EVENTS"))
        require(_pin(node["origin_sha256"]), "MIXED_ARGUMENT_ORIGIN")
        own = {node["origin_sha256"]}
        own.update(_pins(node["source_lineage"], "MIXED_ARGUMENT_LINEAGE"))
        for original in sorted(own):
            read(original)
        if role == "calibration":
            calibration_origins.update(own)
        if role == "confirmation":
            require(own.isdisjoint(origins[parent] | confirmation_origins), "MIXED_ARGUMENT_CIRCULAR_VALIDATION")
            confirmation_origins.update(own)
        origins[pin] = own if parent is None else own | origins[parent]
        lower, upper = _interval(node["interval"], q)
        if role == "prediction":
            shift_lower, shift_upper = intervals[parent]
            lower, upper = budget.fraction(lower + shift_lower), budget.fraction(upper + shift_upper)
        intervals[pin] = lower, upper
        graph[pin] = node
    require(confirmation_origins and calibration_origins.isdisjoint(confirmation_origins),
            "MIXED_ARGUMENT_CIRCULAR_VALIDATION")
    require(used_premises == premises.keys(), "MIXED_ARGUMENT_PREMISE_ROSTER")
    used_nodes = {node["parent_sha256"] for node in graph.values() if node["parent_sha256"] is not None}
    require(used_nodes == {pin for pin, node in graph.items() if node["role"] != "confirmation"},
            "MIXED_ARGUMENT_UNUSED_NODE")
    return graph, intervals, used_events


def verify(profile, value, store, request):
    check_arguments(profile, value)
    argument = value["argument_sha256"]
    require(type(request) is bytes and decode(request, _LIMITS) == {"format": REQUEST, "argument_sha256": argument},
            "MIXED_ARGUMENT_REQUEST")
    originals, consumed = {}, len(request)

    def read(pin):
        nonlocal consumed
        require(_pin(pin), "MIXED_ARGUMENT_ORIGINAL")
        if pin not in originals:
            raw = original_bytes(store, pin, error_code="MIXED_ARGUMENT_ORIGINAL", nonempty=True)
            consumed += len(raw)
            require(len(raw) <= _LIMITS.bytes and consumed <= _MAX_TOTAL_BYTES, "MIXED_ARGUMENT_BYTE_LIMIT")
            originals[pin] = raw
        return originals[pin]

    budget = Budget(_LIMITS)

    def q(value):
        return budget.fraction(rational(value, max_bits=_LIMITS.input_integer_bits))

    plan = _row(read(argument), ARGUMENT, ("target_sha256", "law_sha256", "premises", "nodes", "events",
                                          "reported_risk_upper", "tolerance"), "MIXED_ARGUMENT_PLAN")
    target, premises = _graph(plan, read, q)
    tolerance = q(plan["tolerance"])
    require(tolerance >= 0, "MIXED_ARGUMENT_TOLERANCE")
    graph, intervals, used = _nodes(plan, premises, read, q, budget)
    charges, risk = _charges(plan, used, read, q, budget)
    comparisons = {}
    for pin, node in graph.items():
        if node["role"] != "confirmation":
            continue
        other = node["parent_sha256"]
        left, right = intervals[other], intervals[pin]
        difference = (
            max(Fraction(0), budget.fraction(left[0] - right[1]), budget.fraction(right[0] - left[1])),
            max(abs(budget.fraction(left[0] - right[1])), abs(budget.fraction(left[1] - right[0]))),
        )
        decision = "adverse" if difference[0] > tolerance else "within" if difference[1] <= tolerance else "unresolved"
        comparisons[pin] = {"prediction_sha256": other, "prediction_interval": list(map(format_q, left)),
                            "observation_interval": list(map(format_q, right)),
                            "absolute_difference": list(map(format_q, difference)), "decision": decision}
    adverse = [pin for pin, item in comparisons.items() if item["decision"] == "adverse"]
    return {
        "status": "REJECTED" if adverse else "OPEN",
        "mixed_argument": {
            "format": "scicert-mixed-argument-finding/1", "argument_sha256": argument,
            "request_sha256": raw_digest(request), "target": target, "target_sha256": plan["target_sha256"],
            "premises": premises, "nodes": graph, "comparisons": comparisons, "adverse": adverse,
            "tolerance": format_q(tolerance),
            "law_sha256": plan["law_sha256"], "event_charges": charges, "conditional_risk_upper": risk,
            "independence_assumed": False, "physical_source_authentication_established": False,
            "probability_model_established": False, "kernel_proof_established": False,
            "qualification_established": False,
        },
    }
