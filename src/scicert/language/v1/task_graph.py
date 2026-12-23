"""Compose pure source programs with typed value flow and independently selected originals."""
from graphlib import CycleError
import re

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.numerics.rational import rational

from .compiler import compile_source, decode_value
from .dependency_order import dependency_waves
from .affine import point_type
from .quantity_kinds import validate as validate_kinds
from .parser import parse
from .scheduler import (
    AUTHORIZED_PRODUCER_EXECUTION, DEFAULT_ENVIRONMENT, EXECUTION_PURPOSES,
    INDEPENDENT_REPLICATION, PROOF_REPLAY, REANALYSIS,
    CompiledTask, SchedulerLimits, decode_checkpoint, resume, schedule,
)
from .types import NUMERIC, Type, compatible, matches_value

SOURCE = "scicert-language-parallel-computation/1"
REQUEST = "scicert-parallel-computation-request/1"
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]{0,511}")
PIN = re.compile(r"sha256:[a-f0-9]{64}")
FIELDS = {"name", "source_digest", "imports", "binding", "data", "from_tasks"}
EXECUTION_FIELDS = {
    "purpose", "request_identity", "environment_identity", "approval_identity",
    "producer_bindings", "checkpoints", "cache",
}


def _matches(pattern, value):
    return type(value) is str and pattern.fullmatch(value) is not None


def _waves(tasks, target):
    edges = {t["name"]: set(t["from_tasks"].values()) for t in tasks}
    require(len(edges) == len(tasks) and target in edges, "TASK_GRAPH_NAMES")
    require(all(names <= edges.keys() for names in edges.values()), "TASK_GRAPH_UNKNOWN_PRODUCER")
    try:
        waves = dependency_waves(dict(sorted(edges.items())))
    except CycleError:
        raise VerificationError("TASK_GRAPH_CYCLE") from None
    needed, pending = set(), [target]
    while pending:
        node = pending.pop()
        if node not in needed:
            needed.add(node)
            pending.extend(edges[node])
    require(needed == edges.keys(), "TASK_GRAPH_UNUSED_TASK")
    for wave in waves:
        yield list(wave)


def _identity(value):
    return (type(value) is str and 0 < len(value) <= 4096 and value.isascii()
            and value == value.strip())


def _execution(value, wave_count):
    if "execution" not in value:
        return None
    supplied = value["execution"]
    require(type(supplied) is dict and set(supplied) <= EXECUTION_FIELDS
            and supplied.get("purpose", REANALYSIS) in EXECUTION_PURPOSES,
            "TASK_GRAPH_EXECUTION_PURPOSE")
    purpose = supplied.get("purpose", REANALYSIS)
    environment = supplied.get("environment_identity", DEFAULT_ENVIRONMENT)
    require(_identity(environment), "TASK_GRAPH_ENVIRONMENT")
    require("cache" not in supplied, "TASK_GRAPH_CACHE_REUSE")
    if purpose == REANALYSIS:
        require(set(supplied) <= {"purpose", "environment_identity"},
                "TASK_GRAPH_EXECUTION_EVIDENCE")
        return {"purpose": purpose, "environment_identity": environment}
    require(_matches(PIN, supplied.get("request_identity"))
            and _matches(PIN, supplied.get("approval_identity")),
            "TASK_GRAPH_EXECUTION_EVIDENCE")
    bindings = supplied.get("producer_bindings", {})
    require(type(bindings) is dict and all(_identity(name) and _identity(identity)
                                           for name, identity in bindings.items()),
            "TASK_GRAPH_PRODUCER_AUTHORIZATION")
    if purpose != AUTHORIZED_PRODUCER_EXECUTION:
        require(not bindings, "TASK_GRAPH_PRODUCER_AUTHORIZATION")
    result = {
        "purpose": purpose, "request_identity": supplied["request_identity"],
        "environment_identity": environment, "approval_identity": supplied["approval_identity"],
        "producer_bindings": bindings,
    }
    if purpose == PROOF_REPLAY:
        checkpoints = supplied.get("checkpoints")
        require(type(checkpoints) is list and 0 < len(checkpoints) <= wave_count
                and all(_matches(PIN, pin) for pin in checkpoints),
                "TASK_GRAPH_REPLAY_CHECKPOINT")
        result["checkpoints"] = checkpoints
    else:
        require("checkpoints" not in supplied, "TASK_GRAPH_FRESH_EXECUTION_REQUIRED")
    return result


def lower(value):
    """Admit exact graph pins and an optional independently evidenced execution contract."""
    require(type(value) is dict and set(value) <= {"format","tasks","target","workers","execution"}
            and {"format","tasks","target","workers"} <= set(value)
            and value["format"] == SOURCE, "TASK_GRAPH_SOURCE")
    tasks, target = value["tasks"], value["target"]
    workers = value["workers"]
    workers = workers if type(workers) is int else rational(workers)
    limits = SchedulerLimits()
    require(workers.denominator == 1 and 1 <= workers <= limits.max_parallelism, "TASK_GRAPH_WORKERS")
    require(type(tasks) is list and 0 < len(tasks) <= limits.max_tasks and _matches(NAME, target),
            "TASK_GRAPH_SOURCE")
    for task in tasks:
        require(type(task) is dict and set(task) == FIELDS and _matches(NAME, task["name"])
                and _matches(NAME, task["binding"]) and _matches(PIN, task["source_digest"]), "TASK_GRAPH_TASK")
        imports = task["imports"]
        require(type(imports) is list and all(_matches(PIN, p) for p in imports)
                and len(imports) == len(set(imports)) and task["source_digest"] not in imports, "TASK_GRAPH_IMPORTS")
        data, links = task["data"], task["from_tasks"]
        require(type(data) is dict and type(links) is dict and not (data.keys() & links.keys())
                and all(_matches(NAME, k) and _matches(PIN, v) for k,v in data.items())
                and all(_matches(NAME, k) and _matches(NAME, v) for k,v in links.items()), "TASK_GRAPH_INPUTS")
    wave_count = len(list(_waves(tasks, target)))
    plan = {"format":REQUEST, "tasks":tasks, "target":target, "workers":int(workers)}
    execution = _execution(value, wave_count)
    if execution is not None:
        plan["execution"] = execution
    return plan


def _value_type(wire):
    # Record and enum names are local to each module; they have no common
    # nominal identity across separately compiled modules in this profile.
    name, args = wire["name"], wire["arguments"]
    if name == "Array":
        return Type(name, (_value_type(args[0]), tuple(args[1]) if args[1] is not None else None))
    if name == "Quantity":
        if len(args) == 2:
            return Type(name,(tuple(args[0]),validate_kinds(tuple(tuple(f) for f in args[1]))))
        return Type(name, (tuple(args[0]),))
    if name == "AffinePoint":
        return point_type(args[0], args[1])
    require(name in NUMERIC or name in ("String", "Bool"), "TASK_GRAPH_PORT_TYPE")
    return Type(name)


def evaluate(value, store, request, *, scope=None, cache=None, previous=None):
    """Use only host-injected contexts for incremental reanalysis."""
    from copy import deepcopy
    if scope is not None or cache is not None or previous is not None:
        # Snapshot user-owned containers before consulting a mutable original store.
        value = deepcopy(value)
        from .incremental import preview
        reuse = preview(value, scope=deepcopy(scope), cache=cache, previous=previous)
    else:
        reuse = None
    plan = lower(value)
    require(canonical(decode(request)) == canonical(plan), "TASK_GRAPH_REQUEST_BINDING")

    def original(pin):
        raw = store.get(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, "TASK_GRAPH_ORIGINAL")
        return raw

    execution = plan.get("execution")
    if execution is not None and execution["purpose"] != REANALYSIS:
        # The request and approval originals are host-supplied evidence, not
        # candidate assertions embedded only in the graph source.
        original(execution["request_identity"])
        original(execution["approval_identity"])

    tasks = {t["name"]:t for t in plan["tasks"]}
    programs, ports, outputs, constants = {}, {}, {}, {}
    checked_sources = set()
    for name, task in tasks.items():
        src, deps = original(task["source_digest"]), tuple(original(pin) for pin in task["imports"])
        for raw in (src, *deps):
            if raw not in checked_sources:
                require(all(d.kind not in {"scientific","foreign"} for d in parse(raw).declarations),
                        "TASK_GRAPH_PURE_SOURCE")
                checked_sources.add(raw)
        artifact = compile_source(src, deps)
        programs[name] = src, deps, artifact
        signature = artifact["bindings"].get(task["binding"])
        require(signature is not None, "TASK_GRAPH_OUTPUT_BINDING")
        outputs[name] = _value_type(signature)
        ports[name] = {k:_value_type(s) for k,s in artifact["inputs"].items()}
        require(ports[name].keys() == task["data"].keys() | task["from_tasks"].keys(), "TASK_GRAPH_PORTS")
        constants[name] = {}
        for port, pin in task["data"].items():
            item = decode_value(decode(original(pin)))
            require(matches_value(ports[name][port], item), "TASK_GRAPH_INPUT_TYPE")
            constants[name][port] = item
    for name, task in tasks.items():
        for port, upstream in task["from_tasks"].items():
            require(compatible(outputs[upstream], ports[name][port]), "TASK_GRAPH_EDGE_TYPE")

    results, waves = {}, []
    schedule_identities, schedule_checkpoints = [], []
    outcome = "SUCCESS"
    for wave in _waves(plan["tasks"], plan["target"]):
        ready, parents = [], {}
        for name in wave:
            src, deps, artifact = programs[name]
            inputs = constants[name].copy()
            parents[name] = {}
            for port, upstream in tasks[name]["from_tasks"].items():
                inputs[port] = decode_value(results[upstream]["value"])
                parents[name][port] = {"producer":upstream, "receipt":results[upstream]["receipt"]}
            ready.append(CompiledTask(name, src, artifact, inputs, tasks[name]["binding"], module_dependencies=deps))
        options = {"mode":"parallel", "workers":min(len(ready), plan["workers"])}
        if execution is not None:
            options.update(purpose=execution["purpose"],
                           environment_identity=execution["environment_identity"])
        if execution is not None and execution["purpose"] == PROOF_REPLAY:
            checkpoint = decode_checkpoint(original(execution["checkpoints"][len(schedule_checkpoints)]))
            run = resume(checkpoint, ready, **options)
        else:
            if execution is not None and execution["purpose"] == AUTHORIZED_PRODUCER_EXECUTION:
                options["producer_authorization"] = {
                    "approval_identity":execution["approval_identity"],
                    "bindings":execution["producer_bindings"],
                }
            if reuse is None:
                run = schedule(ready, **options)
            else:
                run = cache._reanalysis_wave(ready, reuse["nodes"], parents, options)
                for name, item in run["results"].items():
                    reuse["nodes"][name]["origin"] = item["origin"]
                    reuse["nodes"][name]["receipt"] = (
                        item["receipt"]["identity"] if item["receipt"] is not None else None)
        waves.append(wave)
        schedule_identities.append(run["plan_identity"])
        schedule_checkpoints.append(run["checkpoint"])
        for name, item in run["results"].items():
            receipt = item["receipt"]
            results[name] = {"status":item["status"], "value":item["value"], "parents":parents[name],
                             "receipt":None if receipt is None else receipt["identity"], "diagnostic":item["diagnostic"]}
        if run["outcome"] != "SUCCESS":
            outcome = run["outcome"]
            break
    for name in tasks.keys() - results.keys():
        results[name] = {"status":"NOT_STARTED", "value":None, "parents":{}, "receipt":None, "diagnostic":None}
    result = {"format":"scicert-parallel-computation-result/1", "outcome":outcome, "waves":waves,
              "results":results, "target":plan["target"], "selected_value":results[plan["target"]]["value"],
              "verified_compilation":False, "scientific_qualification":False}
    if reuse is not None:
        for row in reuse["nodes"].values():
            row.setdefault("origin", None)
            row.setdefault("receipt", None)
        result["recomputation"] = reuse
    if execution is not None:
        result.update(
            execution=execution, schedule_identities=schedule_identities,
            schedule_checkpoints=schedule_checkpoints,
            proof_replay_established=False, independent_replication_established=False,
            producer_execution_qualification=False, lean_proof_established=False,
            cross_machine_qualification=False,
        )
    return result
