"""Run an explicit scientific prediction request. Planning and assessment stay independent."""
from __future__ import annotations

from fractions import Fraction as Q

from . import compiler, graph_inputs, graph_results
from .ast import LanguageError, Span, export
from .exact_wire import format_rational as wire
from .graph_arithmetic import evaluate
from .graph_dynamics import Dynamics, need
from .graph_trace import Paused, Trace
from .investigation_access import InvestigationInputs
from .scheduler import schedule_investigation
from .simulation_contract import MAX_SAMPLES

FORMAT = "scicert-investigation-simulation/1"
MAX_TOTAL_STEPS = 65_536
MAX_CELLS = 262_144
MAX_WINDOWS = 8192


class Work:
    """A logical charge never resets at a path, grid, early refusal or checkpoint."""
    def __init__(self, row):
        self.limit = row["fields"]["work"]
        self.work = self.denied = 0
        self.by_operation = {}
        self.site = {"stage": "setup"}
        self.last = row

    def __call__(self, row, amount=1):
        self.last = row
        if self.work + amount > self.limit:
            self.denied = amount
            need(row, False, "WORK", "The next operation exceeds the declared simulation work budget",
                 used=self.work, requested=amount, limit=self.limit)
        self.work += amount
        op = row["operation"]
        self.by_operation[op] = self.by_operation.get(op, 0) + amount

    def report(self):
        return {"work": self.work, "limit": self.limit, "denied": self.denied,
                "by_operation": dict(self.by_operation), "site": self.site,
                "unit": "charged graph operations including interval and sensitivity arithmetic"}


def _layout(model, graph):
    method = model.method
    f = method["fields"]
    request = model.request["fields"]
    horizon = Q(request["horizon"])
    selection = next((s for s in graph.get("method_selections", ()) if s["system"] == model.solve["identity"]), None)
    if selection:
        choice = selection["choice"]
        need(method, choice and selection["status"] == "CONDITIONAL_CHOICE", "SELECTION",
             "No admissible refinement pair. Inspect stability and error exclusions.",
             diagnostic=selection["diagnostic"])
        need(method, Q(selection["requested"]["horizon_s"]) == horizon, "HORIZON",
             "Recompute the stability and error bounds for this exact horizon")
        scheme = choice["scheme"]
        levels = (choice["level"] - 1, choice["level"])
    else:
        scheme = f["time"]
        need(method, scheme in ("euler", "backward_euler") and 2 <= f["levels"] <= 16,
             "SCHEME", "Select an explicit or implicit uniform grid with two to sixteen refinements")
        levels = range(f["levels"])
    tolerance = evaluate(f["tolerance"], {}, method, model.charge)
    specs = []
    steps = windows = 0
    for level in levels:
        step = Q(f["step"]) / 2**level
        count = horizon / step
        need(method, count.denominator == 1 and 1 <= count <= MAX_SAMPLES, "GRID",
             "Each grid must tile the simulation horizon in at most 4096 steps", step_s=wire(step))
        for row in model.summaries:
            window = row["fields"]["window"]
            width = horizon if window == "horizon" else Q(window)
            need(row, width % step == 0 and horizon % width == 0, "SUPPORT",
                 "Align all summary windows with the coarsest step and the horizon")
            windows += int(horizon / width) * request["paths"]
        steps += int(count) * request["paths"]
        specs.append((level, scheme, step, int(count)))
    need(method, steps <= MAX_TOTAL_STEPS and steps * len(model.summaries) <= MAX_CELLS
         and windows <= MAX_WINDOWS, "SIZE", "Reduce the number of paths, grids or summary windows",
         steps=steps, cells=steps * len(model.summaries), windows=windows)
    return specs, selection, tolerance.lo


def _base(plan, request, inventory):
    graph = plan["graph"]
    fields = request["fields"]
    if inventory is not None:
        need(request, type(inventory) is InvestigationInputs and inventory._compilation == plan["compilation"],
             "CUSTODY", "Use the inventory of this exact compiled source and dependencies")
    subject = {"format": FORMAT, "source_sha256": graph["source_sha256"], "graph": graph["identity"],
               "request": request["identity"], "binding": request["name"], "mode": fields["mode"],
               "compilation": plan["compilation"], "inventory": inventory.identity if inventory is not None else None,
               "comparison": graph["comparison"]}
    return {**subject, "subject": compiler.digest(subject),
            "authority": {"held_data_read": False, "scientific_qualification": False,
                          "production_delivery": False, "rsi_eligibility": False,
                          "proof_established": False, "execution_authorized": False}}


def _receipt_body(record):
    if type(record) is dict:
        body = {k: v for k, v in record.items() if k != "identity"}
        if record.get("identity") == compiler.digest(body):
            return body
    raise LanguageError("GRAPH_REPLAY", "The supplied record differs from its content identity")


def _expected(receipt, base, directory, resume, pause_after):
    if receipt is None:
        return None
    r = _receipt_body(receipt)
    if (any(r.get(k) != v for k, v in base.items()) or r.get("status") not in
            ("CONDITIONAL", "INCONCLUSIVE", "REFUSED") or resume is not None or pause_after is not None):
        raise LanguageError("GRAPH_REPLAY", "Select an unmodified completed calculation for this exact request")
    manifest = _receipt_body(r.get("trace"))
    if (directory is None) != (manifest.get("request") is None):
        raise LanguageError("GRAPH_REPLAY", "Replay with the original archive selection")
    return None if directory is None else r["trace"]["identity"]


def _diagnostic(error, work):
    return {"code": error.code, "message": error.message, "span": export(error.span),
            "source_sha256": getattr(error, "source_sha256", work.last["source_sha256"]),
            "site": work.site, "details": getattr(error, "evidence", {})}


def _seal(body):
    result = {**body, "identity": compiler.digest(body)}
    compiler.canonical(result)
    return result

def _run(graph, rows, request, work, inventory, access, journal, body, trace):
    work(request)
    model = Dynamics(graph, rows, request, work)
    specs, selection, tolerance = _layout(model, graph)
    body["selection"] = selection["identity"] if selection else None
    work.site = {"stage": "originals"}
    inputs, record = graph_inputs.acquire(graph, rows, request, work, inventory=inventory,
                                          access=access, journal=journal)
    body["inputs"] = {k: v for k, v in record.items() if k not in ("reads", "identity")}
    lag = Q(record["clock"]["reserve_s"]) + Q(request["fields"]["delivery"])
    body.update(delivery_lag_s=wire(lag), horizon_s=wire(Q(request["fields"]["horizon"])))
    trace.append({"operation": "originals", "selection": record["selection_identity"],
                  "work": work.work, "read_count": len(record["reads"])})
    dimensions = {name: r["dimension"] for name, r in rows.items()
                  if name in model.members and r["dimension"] is not None}
    body["dimensions"] = dimensions
    levels = body["levels"]
    for spec in specs:
        before = levels[-1] if levels else None
        result = graph_results.grid(model, inputs, lag, spec, trace, selection, before, tolerance)
        result["cumulative_work"] = work.work
        trace.append({"operation": "level", "level": spec[0], "identity": compiler.digest(result),
                      "work": work.work})
        levels.append(result)
        _reserve(body, journal)
    body["budgets"] = graph_results.audits(model, levels, selection)
    body.update(graph_results.conclusion(levels, body["budgets"], selection))
    _reserve(body, journal)


def _reads(journal):
    return journal[0].receipts if journal else []


def _reserve(body, journal):
    # Leave room for a refusal, the work account and final manifest.
    compiler.canonical([body, _reads(journal)], _policy={"bytes": compiler.MAX_WIRE_BYTES - 65536,
                       "nodes": compiler.MAX_ARTIFACT_NODES - 2000, "depth": compiler.MAX_ARTIFACT_DEPTH - 2})


def _replay(result, receipt):
    old = dict(receipt)
    fresh = dict(result)
    for item in (old, fresh):
        item.pop("identity")
        # Physical reconstructions depend on the interruption. Logical work
        # and the exact prefix and terminal evidence are always reproduced.
        account = item.pop("accounting", None)
        if (not {"events", "work"} <= item["trace"].keys() or type(account) is not dict or set(account) != {"reconstructed", "executed"}
                or any(type(v) is not dict or set(v) != {"events", "work"}
                       or any(type(x) is not int or x < 0 for x in v.values()) for v in account.values())
                or any(sum(v[k] for v in account.values()) != item["trace"][k] for k in ("events", "work"))):
            raise LanguageError("GRAPH_REPLAY", "Invalid reconstruction accounting")
        if item["mode"] == "custody":
            # Journal heads and read times are fresh host evidence. Never
            # accept a retained read receipt in place of rereading originals.
            reads = item.pop("reads", None)
            if type(reads) is not list or len(reads) != len(result["reads"]) or any(
                    type(r) is not dict or type(r.get("custody")) is not dict for r in reads):
                raise LanguageError("GRAPH_REPLAY", "Custody read roster changed")
            item["read_roster"] = [{k: v for k, v in record.items() if k != "custody"} for record in reads]
    if compiler.digest(old) != compiler.digest(fresh):
        raise LanguageError("GRAPH_REPLAY", "Recomputed inputs, trajectory, costs or conclusion changed")


def simulate(source, *, dependencies=(), binding=None, inventory=None, access=None, directory=None,
             resume=None, pause_after=None, segment_size=32, receipt=None):
    """Compute a source-selected simulation or reconstruct one against the original source.

    A scenario has no reader. Custody uses the host's prediction-only inventory
    and obtains fresh reads even on resume. A result never authorizes an assessment.
    """
    plan = schedule_investigation(source, dependencies=dependencies)
    graph = plan["graph"]
    rows = {r["name"]: r for r in graph["nodes"]}
    selected = [r for k, r in rows.items() if r["operation"] == "simulate" and binding in (None, k)]
    if len(selected) != 1:
        raise LanguageError("GRAPH_REQUEST", "Select one named simulate declaration", Span(**graph["span"]))
    request = selected[0]
    base = _base(plan, request, inventory)
    expected = _expected(receipt, base, directory, resume, pause_after)
    trace = Trace(base["subject"], directory=directory, resume=resume, expected_manifest=expected,
                  pause_after=pause_after, segment_size=segment_size)
    work, journal = Work(request), []
    body = {**base, "levels": [], "budgets": [], "decision": None}
    try:
        try:
            _run(graph, rows, request, work, inventory, access, journal, body, trace)
        except LanguageError as error:
            if error.code.startswith("GRAPH_TRACE_") or error.code in ("OUTPUT_EXISTS", "CHECKER_SOURCE_CHANGED"):
                raise
            if error.code == "ARTIFACT_RESOURCE_LIMIT":
                from .execution_refusal import fingerprint
                body = {**base, "partial_result": fingerprint(body), "levels": [], "budgets": []}
            body.update(status="REFUSED", decision=None, failure=_diagnostic(error, work))
        compiler._unchanged_implementation()
        body["cost"] = work.report()
        result_id = compiler.digest(body)
        trace.append({"operation": "disposition", "identity": result_id, "work": work.work})
        manifest = trace.finish(body["status"], result_id)
    except Paused as pause:
        return _seal({**base, "status": "PAUSED", "checkpoint": pause.checkpoint, "cost": work.report(),
                      "reads": _reads(journal), "decision": None})
    result = _seal({**body, "trace": manifest, "accounting": trace.accounting, "reads": _reads(journal)})
    if receipt is not None:
        _replay(result, receipt)
    return result
