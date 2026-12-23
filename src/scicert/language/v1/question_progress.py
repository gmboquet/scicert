"""Scoped, evidence-backed comparisons. No answer key or reward model is assumed."""
from __future__ import annotations

from dataclasses import dataclass

from ...campaign.resource_ledger import ResourceLedger
from ...campaign.resources import UNITS
from .compiler import decode_value, digest
from .question_identity import _pin
from .question_support import SupportReview, need


def _name(value):
    return type(value) is str and 0 < len(value.strip()) <= 1024


@dataclass(frozen=True)
class ProgressRules:
    comparison: str
    scope: str
    inputs: str
    artifact: bool = False
    mandatory: tuple[str, ...] = ()
    bounds: tuple[tuple[str, str], ...] = ()          # objective and finite domain
    possibilities: tuple[tuple[str, str], ...] = ()   # label and falsifiable proposition
    forecast_rule: str | None = None
    loss_table: str | None = None
    budget: str | None = None
    arms: tuple[str, ...] = ()

    def __post_init__(self):
        _pin(self.comparison)
        _pin(self.inputs)
        need(_name(self.scope) and type(self.artifact) is bool, "PROGRESS_SCOPE", "select a fixed scope")
        for labels in (self.mandatory, self.arms):
            need(type(labels) is tuple and all(map(_name, labels)) and len(set(labels)) == len(labels),
                 "PROGRESS_LABEL", "use distinct declared names")
        for pairs in (self.bounds, self.possibilities):
            need(type(pairs) is tuple and all(type(p) is tuple and len(p) == 2
                 and _name(p[0]) and _pin(p[1]) for p in pairs)
                 and len({p[0] for p in pairs}) == len(pairs), "PROGRESS_FRAME", "freeze distinct comparisons")
        need(len({p for _, p in self.possibilities}) == len(self.possibilities)
             and "unknown" not in dict(self.possibilities), "PROGRESS_FRAME", "unknown must remain possible")
        for pin in (self.forecast_rule, self.loss_table, self.budget):
            if pin is not None:
                _pin(pin)
        need(len(self.arms) == (2 if self.budget else 0) and (self.artifact or not self.mandatory),
             "PROGRESS_RULES", "select paired arms and bind mandatory decisions to an artifact")
        need(self.artifact or self.bounds or self.possibilities or self.forecast_rule or self.loss_table,
             "PROGRESS_RULES", "spending alone cannot establish progress")

    @property
    def identity(self):
        return digest({"format": "scicert-question-progress/1", "comparison": self.comparison,
                       "scope": self.scope, "inputs": self.inputs, "artifact": self.artifact,
                       "mandatory": list(self.mandatory), "bounds": [list(p) for p in self.bounds],
                       "possibilities": [list(p) for p in self.possibilities], "forecast": self.forecast_rule,
                       "utility": self.loss_table, "budget": self.budget, "arms": list(self.arms),
                       "order": "strict-pareto", "regression_allowance": 0})

    def scope_check(self, claim):
        need((claim["comparison"], claim["scope"], claim["inputs"]) ==
             (self.comparison, self.scope, self.inputs), "PROGRESS_SCOPE",
             "comparison, question inputs or domain changed")


@dataclass(frozen=True)
class Side:
    artifact: str | None = None
    bounds: tuple[str, ...] = ()


def _order(before, after, maximize):
    if before == after:
        return "SAME"
    return "GAIN" if (after > before) == maximize else "LOSS"


def _numeric(a, b, maximize):
    need({k: v for k, v in a.items() if k != "value"} == {k: v for k, v in b.items() if k != "value"},
         "PROGRESS_UNITS", "objective type, dimension, kind or origin changed")
    def scalar(wire):
        value = decode_value(wire)
        return getattr(value, "reference_value", value)
    return _order(scalar(a), scalar(b), maximize)


class _Comparison:
    def __init__(self, rules, previous, current):
        self.rules, self.previous, self.current = rules, previous, current
        self.rows = []
        self.resource_head = None
        self.artifact_attempts = None

    def add(self, kind, dimension, relation, before, after, evidence, **details):
        self.rows.append({"kind": kind, "dimension": dimension, "relation": relation,
                          "before": before, "after": after, "evidence": evidence, **details})

    def evidence(self, key, route, *, prior=False):
        if key is None:
            return None
        if prior:
            old = self.previous.read(_pin(key))
            need(old["current_edge"] == old["edge"], "PROGRESS_BASELINE",
                 "the chosen baseline was not current when selected")
        row = self.current.read(_pin(key))
        self.rules.scope_check(row["claim"])
        need(row["route"] == route, "PROGRESS_ROUTE", "wrong kind of supporting witness")
        return row

    def missing(self, kind, dimension, records, allowed=("SUPPORT",)):
        bad = [r for r in records if r is None or r["current_edge"] not in allowed]
        if not bad:
            return False
        conflict = any(r and (r["current_edge"] == "CONFLICT" or
                       any(i["code"] == "CONFLICT" for i in r["issues"])) for r in bad)
        self.add(kind, dimension, "CONFLICT" if conflict else "OPEN", None, None,
                 [r["id"] if r else None for r in records],
                 causes=[{"state": r["current_edge"], "issues": r["issues"]} if r else
                         {"state": "MISSING"} for r in bad])
        return True

    def artifacts(self, old, new):
        a, b = self.evidence(old, "artifact", prior=True), self.evidence(new, "artifact")
        if self.missing("artifact", "feasibility", [a, b], ("SUPPORT", "CONTRADICT")):
            return
        def valid(row):
            if row["current_edge"] == "CONTRADICT":
                return False
            decisions = row["detail"]["decisions"]
            need(set(self.rules.mandatory) <= decisions.keys(), "PROGRESS_DECISION", "missing mandatory decision")
            return all(decisions[d] for d in self.rules.mandatory)

        feasible = valid(a), valid(b)
        self.artifact_attempts = (a["attempt"], b["attempt"])
        evidence = [old, new]
        decision_guards = {k: v["met"] for k, v in b["detail"]["criteria"].items()
                           if v["target"] in self.rules.mandatory}
        relation = _order(*feasible, True) if any(feasible) else "OPEN"
        if relation == "GAIN" and not all(decision_guards.values()):
            relation = "OPEN"
        self.add("artifact", "feasibility", relation,
                 *feasible, evidence, failed=[a["detail"]["failed"], b["detail"]["failed"]],
                 decisions=[a["detail"]["decisions"], b["detail"]["decisions"]],
                 criteria=decision_guards)
        if not all(feasible):
            return
        x, y = a["detail"]["objectives"], b["detail"]["objectives"]
        need(x.keys() == y.keys(), "PROGRESS_OBJECTIVE", "objective list changed")
        for name in sorted(x):
            need(x[name]["direction"] == y[name]["direction"], "PROGRESS_OBJECTIVE", "direction changed")
            before, after = x[name]["value"], y[name]["value"]
            relation = _numeric(before, after, x[name]["direction"] == "maximize")
            guards = {k: v["met"] for k, v in b["detail"]["criteria"].items() if v["target"] == name}
            if relation == "GAIN" and not all(guards.values()):
                relation = "OPEN"
            self.add("artifact", name, relation, before, after, evidence, criteria=guards)

    def bound(self, objective, domain, old, new):
        a, b = self.evidence(old, "bound", prior=True), self.evidence(new, "bound")
        if self.missing("knowledge", objective, [a, b]):
            return
        x, y = (r["claim"]["predicate"] for r in (a, b))
        need(all((p["objective"], p["domain"]) == (objective, domain) for p in (x, y))
             and x["relation"] == y["relation"], "PROGRESS_BOUND", "bound must cover the same finite domain")
        relation = _numeric(x["bound"], y["bound"], x["relation"] == ">=")
        self.add("knowledge", objective, relation, x["bound"], y["bound"], [old, new],
                 domain=domain, direction=x["relation"])

    def identified(self):
        survivors = [{"unknown"}, {"unknown"}]
        evidence, conflicts = {}, []
        for name, pin in self.rules.possibilities:
            routes = []
            for i, view in enumerate((self.previous, self.current)):
                item = view.claim(pin) if view.contains_claim(pin) else None
                if item:
                    self.rules.scope_check(item["claim"])
                if item is None or item["status"] != "CONTRADICT":
                    survivors[i].add(name)
                if item and item["status"] == "CONFLICT":
                    conflicts.append(pin)
                routes.append([] if not item else [r["finding"] for r in item["routes"]
                                                   if r["current_edge"] == "CONTRADICT"])
            evidence[name] = routes
        a, b = survivors
        relation = ("CONFLICT" if conflicts else "GAIN" if b < a else "LOSS" if a < b else
                    "TRADEOFF" if a != b else "OPEN" if len(a) > 1 else "SAME")
        self.add("knowledge", "identified_set", relation, sorted(a), sorted(b), evidence,
                 excluded=sorted(a - b), restored=sorted(b - a), conflicts=conflicts)

    def prediction(self, key):
        r = self.evidence(key, "prediction_pair")
        if self.missing("prediction", "absolute_error", [r]):
            return
        need(r["claim"]["predicate"]["rule"] == self.rules.forecast_rule,
             "PROGRESS_PREDICTION", "forecast pair or assessment rule changed")
        need(not self.previous.has_original(r["original"]), "PROGRESS_EXPOSED",
             "the forecast observation was already available in the earlier history")
        d = r["detail"]
        a, b = d["before"], d["after"]
        relation = ("GAIN" if b[1] < a[0] else "LOSS" if a[1] < b[0] else
                    "SAME" if d["incumbent"] == d["prediction"] or a[0] == a[1] == b[0] == b[1] else "OPEN")
        self.add("prediction", "absolute_error", relation, a, b, [key], unit=d["unit"],
                 support=d["support"], meets_tolerance=b[1] <= d["tolerance"])

    def utility(self, key):
        r = self.evidence(key, "consequence")
        if self.missing("utility", "loss", [r], ("SUPPORT", "OPEN", "CONTRADICT")):
            return
        p, d = r["claim"]["predicate"], r["detail"]
        need(p["table"] == self.rules.loss_table, "PROGRESS_LOSS", "losses or possible states changed")
        for state, (lo, hi) in sorted(d["loss_reduction"].items()):
            relation = ("GAIN" if lo > 0 else "LOSS" if hi < 0 else "SAME" if lo == hi == 0 else "OPEN")
            self.add("utility", state, relation, p["baseline"], p["strict_loss_reduction_in_every_state"],
                     [key], unit=d["unit"], loss_reduction=[lo, hi])

    def costs(self, ledger):
        if ledger is None:
            self.add("resources", "ledger", "OPEN", None, None, [], reason="MISSING")
            return
        need(type(ledger) is ResourceLedger and ledger.plan.identity == self.rules.budget
             and set(self.rules.arms) <= set(ledger.plan.arms),
             "PROGRESS_BUDGET", "allocation or assigned arms changed")
        snap = ledger.snapshot()
        self.resource_head = snap["head"]
        if not snap["complete"]:
            self.add("resources", "ledger", "OPEN", None, None, [snap["head"]],
                     reason="OVERRUN" if snap["overrun"] else "INCOMPLETE")
            return
        pairs = {}
        for row in snap["slots"]:
            cell = row["slot"]
            if cell["arm"] in self.rules.arms:
                address = {k: v for k, v in cell.items() if k != "arm"}
                pairs.setdefault(digest(address), {})[cell["arm"]] = row
        def paired_result(pair):
            attempts = tuple(pair[arm]["attempt"] for arm in self.rules.arms)
            return (all(row["status"] == "SUCCESS" for row in pair.values())
                    and self.artifact_attempts in (None, attempts))

        if not any(paired_result(pair) for pair in pairs.values()):
            self.add("resources", "coverage", "OPEN", None, None, [snap["head"]], reason="NO_PAIRED_RESULT")
        for _, pair in sorted(pairs.items()):
            a, b = (pair[arm] for arm in self.rules.arms)
            address = {k: v for k, v in a["slot"].items() if k != "arm"}
            if a["status"] != b["status"]:
                self.add("resources", "coverage", "OPEN", a["status"], b["status"],
                         [a["attempt"], b["attempt"]], slot=address)
            for unit in UNITS:
                x, y = a["spent"][unit], b["spent"][unit]
                self.add("resources", unit, _order(x, y, False), x, y, [a["attempt"], b["attempt"]],
                         slot=address, outcomes=[a["status"], b["status"]])

    def report(self):
        rows = self.rows
        gains = [i for i, r in enumerate(rows) if r["relation"] in ("GAIN", "TRADEOFF")]
        harms = [i for i, r in enumerate(rows) if r["relation"] in ("LOSS", "TRADEOFF")]
        unknown = [i for i, r in enumerate(rows) if r["relation"] == "OPEN"]
        conflicts = [i for i, r in enumerate(rows) if r["relation"] == "CONFLICT"]
        substantive = sorted({rows[i]["kind"] for i in gains} - {"resources"})
        if conflicts:
            verdict = "CONFLICT"
        elif gains and harms:
            verdict = "INCOMPARABLE"
        elif unknown:
            verdict = "UNDERDETERMINED"
        elif harms:
            verdict = "REGRESSION"
        elif substantive:
            verdict = "IMPROVEMENT"
        elif gains:
            verdict = "SAVINGS_ONLY"
        else:
            verdict = "TIE"
        return {"format": "scicert-question-comparison/1", "rules": self.rules.identity,
                "scope": self.rules.scope, "comparison": self.rules.comparison,
                "status": verdict, "dimensions": rows, "gains": gains, "harms": harms,
                "conflicts": conflicts, "unresolved": unknown, "resource_head": self.resource_head,
                "progress": substantive if verdict == "IMPROVEMENT" else [],
                "reward": None, "solver_improvement_established": False, "promotion_authorized": False}


def compare(rules, *, adopted_digest, previous, current, incumbent=Side(), proposal=Side(),
            forecast=None, utility=None, resources=None):
    """Use current evidence for both sides, keeping a prior snapshot for knowledge changes."""
    need(type(rules) is ProgressRules and rules.identity == _pin(adopted_digest),
         "PROGRESS_RULES", "require the independently adopted comparison")
    need(type(current) is SupportReview and current.extends(previous),
         "PROGRESS_HISTORY", "preserve both histories, withdrawals and permissions")
    need(all(type(s) is Side and type(s.bounds) is tuple and len(s.bounds) <= len(rules.bounds)
             and (rules.artifact or s.artifact is None) for s in (incumbent, proposal))
         and (rules.forecast_rule or forecast is None) and (rules.loss_table or utility is None)
         and (rules.budget or resources is None), "PROGRESS_AXIS", "undeclared dimension")
    change = _Comparison(rules, previous, current)
    if rules.artifact:
        change.artifacts(incumbent.artifact, proposal.artifact)
    for i, (name, domain) in enumerate(rules.bounds):
        before, after = (s.bounds[i] if i < len(s.bounds) else None for s in (incumbent, proposal))
        change.bound(name, domain, before, after)
    if rules.possibilities:
        change.identified()
    if rules.forecast_rule:
        change.prediction(forecast)
    if rules.loss_table:
        change.utility(utility)
    if rules.budget:
        change.costs(resources)
    return change.report()
