"""Pre-execution plans for pure calculations on previously released inputs.

Only the independent host supplies the scope. No access or risk ledger is
advanced by planning. The content-addressed cache is private to that host.
"""
from __future__ import annotations

from dataclasses import asdict

from scicert.core.errors import require

from .compiler import digest
from .runtime import Limits
from .scheduler import BoundedCache, DEFAULT_ENVIRONMENT, REANALYSIS, SCHEDULER_IMPLEMENTATION
from .task_graph import PIN, _matches, _waves, lower

BASIS = frozenset({"slices", "method", "risk_spending", "authority", "assumptions",
                   "effects", "exposure", "support"})
SESSION = frozenset({"isolation", "runtime", "audience"})


def _lineage(plan, scope):
    tasks = {t["name"]: t for t in plan["tasks"]}
    require(type(scope) is dict and scope.keys() == SESSION | {"nodes"}
            and all(_matches(PIN, scope[k]) for k in SESSION)
            and type(scope["nodes"]) is dict and scope["nodes"].keys() == tasks.keys(),
            "REUSE_SCOPE")
    execution = plan.get("execution", {"purpose": REANALYSIS, "environment_identity": DEFAULT_ENVIRONMENT})
    require(execution["purpose"] == REANALYSIS, "REUSE_REANALYSIS_ONLY")
    shared = {**{k: scope[k] for k in SESSION}, "execution": execution,
              "implementation": SCHEDULER_IMPLEMENTATION, "limits": asdict(Limits())}
    details = {}
    for wave in _waves(plan["tasks"], plan["target"]):
        for name in wave:
            basis = scope["nodes"][name]
            require(type(basis) is dict and basis.keys() == BASIS | {"access", "operation", "estimate_ms"}
                    and all(_matches(PIN, basis[k]) for k in BASIS)
                    and type(basis["estimate_ms"]) is int and 0 <= basis["estimate_ms"] <= 10**12,
                    "REUSE_BASIS")
            # A live opening, random sample, external action or risk debit must go
            # through its one-use authority. Even a miss may not repeat it.
            require(basis["access"] in ("public", "already_released")
                    and basis["operation"] == "pure", "REUSE_RESTRICTED")
            task = tasks[name]
            upstream = {p: details[producer]["lineage"] for p, producer in task["from_tasks"].items()}
            local = {**shared, **task, **{k: v for k, v in basis.items() if k != "estimate_ms"}}
            key = digest({"format": "scicert-pure-graph-node/1", "local": local, "parents": upstream})
            details[name] = {"lineage": key, "parents": upstream, "local": local,
                             "estimate_ms": basis["estimate_ms"]}
    return details


def preview(value, *, scope, cache, previous=None):
    """Compare original (graph, scope) to a proposed graph, without reading any input.

    An estimate is serial execution work. Cache capacity, concurrent eviction,
    a changed compiled identity or failed prerequisites can change actual cost.
    No cached value is disclosed. All scopes come from one trusted host.
    """
    require(type(cache) is BoundedCache, "REUSE_CACHE")
    current = _lineage(lower(value), scope)
    old = {} if previous is None else _lineage(lower(previous[0]), previous[1])
    keys = frozenset(cache.keys())
    items = {}
    for name, row in current.items():
        was = old.get(name)
        changes = ["new"] if was is None else [
            k for k in sorted(row["local"]) if row["local"][k] != was["local"][k]]
        parents = [] if was is None else sorted(
            p for p in row["parents"].keys() | was["parents"].keys()
            if row["parents"].get(p) != was["parents"].get(p))
        reasons = []
        if set(changes) & {"source_digest", "imports"}:
            reasons.append("Receipts bind whole source and imported originals, including editorial changes.")
        hit = row["lineage"] in keys
        if not hit and not changes and not parents:
            reasons.append("No retained successful receipt in this partition.")
        items[name] = {"lineage": row["lineage"], "parents": row["parents"],
                       "prior": was["lineage"] if was else None, "changed": changes,
                       "invalidated": bool(was and was["lineage"] != row["lineage"]),
                       "changed_parent_ports": parents, "reasons": reasons,
                       "action": "RECHECK_RECEIPT" if hit else "COMPUTE",
                       "estimate_ms": 0 if hit else row["estimate_ms"]}
    return {"format": "scicert-recomputation/1", "nodes": items,
            "removed": sorted(old.keys() - current.keys()),
            "estimated_serial_compute_ms": sum(x["estimate_ms"] for x in items.values()),
            "full_serial_compute_ms": sum(x["estimate_ms"] for x in current.values()),
            "grants_access": False, "spends_risk": False, "scientific_qualification": False}
