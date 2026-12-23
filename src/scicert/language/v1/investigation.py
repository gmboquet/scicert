"""Read-only exploration of an author's source and a host-approved projection."""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import json
import shlex

from .ast import LanguageError, export
from .exact_wire import format_rational
from .modules import digest, source_digest
from .question_support import REPAIR, SupportReview
from .source_review import _SourceReview, _review_graph, diff_sources

FORMAT = "scicert-investigation/1"
READS = ("overview", "why", "dependencies", "unknown", "alternatives", "obligations",
         "counterexamples", "fields", "spend", "changes", "stale", "discrepancy", "affected")
VALID = {"OPEN", "SUPPORT", "CONTRADICT", "CONFLICT", "RESTRICTED", "WITHDRAWN", "STALE", "BLOCKED", "RETRACTED"}


def _need(value, message):
    if not value:
        raise LanguageError("INVESTIGATION", message)


def _text(value):
    return type(value) is str and 0 < len(value) <= 256 and value.isprintable()


@dataclass(frozen=True)
class Point:
    """A released measurement or model result, never a reference-store lookup."""
    name: str
    site: str
    time: int
    unit: str
    lo: Fraction
    hi: Fraction
    source: str
    original: str
    counterexample: bool = False

    def show(self):
        _need(all(_text(x) for x in (self.name, self.site, self.unit, self.original))
              and type(self.time) is int and type(self.counterexample) is bool
              and type(self.lo) in (int, Fraction) and type(self.hi) in (int, Fraction)
              and self.lo <= self.hi, "invalid released field or bounds")
        return {"field": self.name, "site": self.site, "time": self.time, "unit": self.unit,
                "interval": [format_rational(Fraction(x)) for x in (self.lo, self.hi)],
                "source": self.source, "original": self.original, "counterexample": self.counterexample}


@dataclass(frozen=True)
class Projection:
    """A host snapshot for one viewer and one exact source closure.

    Only independently released coordinates and opaque public aliases belong
    here. Never pass a reference store, key, unrestricted evidence book or
    arbitrary receipt text into the viewer.
    """
    audience: str
    closure: str
    fields: tuple[Point, ...] = ()
    costs: tuple[tuple[str, int], ...] = ()
    # Authored address, opaque public reference, released state and repair codes.
    facts: tuple = ()
    comparisons: tuple = ()


def public_finding(review, claim, *, address, alias):
    """For the host after release. Omit witness values, digests and free text."""
    _need(type(review) is SupportReview, "require a current support review")
    row = review.claim(claim)
    issues = []
    for route in row["routes"]:
        for issue in route["issues"]:
            code = issue["code"]
            kinds = tuple(n["kind"] if n["kind"] in {"finding", "condition", "claim", "original"}
                          else "dependency" for n in issue["path"])
            issues.append((code, kinds))
    return address, alias, row["status"], tuple(sorted(set(issues)))


def recorded_costs(folder, *, audience, expected, source, dependencies=()):
    """Host-only projection. The operator first selects an approved private record.

    This is separate from interactive reads. Never give a viewer arbitrary
    folder selection or expose receipt data, answer text or observation pins.
    """
    from .research_record import load
    from .compiler import decode_json
    from .modules import resolve
    _need(_text(audience) and _text(expected), "supply selected audience and record")
    bundle = load(folder, expected=expected)
    _need(bundle.sources() == (source, tuple(dependencies)), "timing belongs to a different source")
    data = decode_json(bundle.resolve("terminal"))
    costs = tuple((unit, data[unit]) for unit in ("elapsed_ns", "process_cpu_ns"))
    _need(all(type(n) is int and n >= 0 for _, n in costs), "invalid timing")
    return Projection(audience, digest(resolve(*bundle.sources()).lock), costs=costs)


def _obligation(block, member):
    role = member.get("role")
    if role == "distinguish":
        left, right = (ref["name"] for ref in member["pair"])
        return f"Compare {left} and {right} on the same eligible support. If equal within uncertainty, retain both."
    if role == "evidence":
        return f"Obtain independent {member['route']} evidence and justify its link to {member['target']['name']}."
    if role == "assume":
        return "Establish this premise for the actual population or bound the decision when it fails."
    if role == "unknown":
        return "Obtain an admissible witness or carry the feasible range through the decision."
    if role == "constraint":
        return "Check feasibility against the original constraints and retain any violating assignment."
    if block.get("category") == "model":
        return "Check units and residuals against the declared law on the same support and refine the step."
    return "Obtain independent support for this condition before using the result."


class Investigation:
    """Construct once, query many times. No tool, solver, credential or asset reader."""
    def __init__(self, source, dependencies=(), *, before=None, audience=None, released=None):
        self._source, self._deps = source, tuple(dependencies)
        review = _SourceReview(source, self._deps, None)
        self.closure = digest(review.lock)
        self._status = review.check["status"]
        self._error = review.check.get("diagnostic")
        self._scope = review.root.name + "@" + review.root.version + "."
        self._changes = None
        if before is not None:
            original, imports = before
            self._changes = diff_sources(original, source, before_dependencies=imports,
                                         after_dependencies=self._deps, preview=True)["recomputation"]
        _, self._edges = _review_graph(review)
        raw = {source_digest(b): b for b in (source, *self._deps)}
        self._nodes, self._children = {}, {}
        for key, node in review.nodes.items():
            pin = review.symbols[key]["source_sha256"]

            def entry(n, role, **details):
                return {"role": role, "source": pin, "span": export(n.span),
                        "text": raw[pin][n.span.start:n.span.end].decode(),
                        "next": _obligation(node, n), **details}

            self._nodes[key] = entry(node, node.get("category", node.kind))
            if node.get("category") == "investigation" and "investigation" in review.check:
                rows = {r["name"]: r for r in review.check["investigation"]["nodes"]}
                for m in node["members"]:
                    name = m["binding"]["name"]
                    address = key + "#" + name
                    row = rows[name]
                    obligations = list(row["requires"])
                    item = entry(m, row["operation"], identity=row["identity"],
                                 roles=row["roles"], obligations=obligations,
                                 source_map=row["source_map"], support=row["support"],
                                 contract_only=row["contract_only"])
                    if obligations:
                        item["next"] = "Establish " + ", ".join(obligations) + " for the declared support."
                    if row["operation"] == "source":
                        item["next"] = "Check the original, permitted role and delivery cutoff before use."
                    self._nodes[address] = item
            if node.get("category") == "question":
                for m in node["members"]:
                    ref = key + "#" + m["binding"]["name"]
                    self._nodes[ref] = entry(m, m["role"])
                    if m["role"] in {"distinguish", "evidence"}:
                        self._children.setdefault(key+"#"+m["target"]["name"], []).append(ref)
                    if m["role"] == "distinguish":
                        self._nodes[ref]["pair"] = [key+"#"+r["name"] for r in m["pair"]]
        self._facts, self._points, self._costs = {}, [], {}
        self._comparisons = []
        self.comparison_audience = None
        self._consumers = {}
        for owner, references in self._edges.items():
            for target in references:
                self._consumers.setdefault(target, set()).add(owner)
        for owner, references in self._children.items():
            for target in references:
                self._consumers.setdefault(target, set()).add(owner)
        if released is not None:
            _need(type(released) is Projection and _text(audience)
                  and audience == released.audience and self.closure == released.closure,
                  "no view for this audience and source")
            self.comparison_audience = audience
            from .scientific_discrepancy import Comparison
            _need(type(released.comparisons) is tuple and len(released.comparisons) <= 256,
                  "require a bounded immutable comparison projection")
            for comparison in released.comparisons:
                _need(type(comparison) is Comparison and comparison.source in self._nodes,
                      "unknown released comparison origin")
                report = comparison.report()
                self._comparisons.append({**report, "comparison_sha256": digest(report)})
            for p in released.fields:
                _need(type(p) is Point and p.source in self._nodes, "unknown field origin")
                self._points.append(p.show())
            for unit, spent in released.costs:
                _need(_text(unit) and unit not in self._costs and type(spent) is int and spent >= 0,
                      "invalid resource record")
                self._costs[unit] = spent
            for key, alias, state, issues in released.facts:
                _need(key in self._nodes and key not in self._facts and state in VALID and _text(alias),
                      "unknown or ambiguous finding")
                public = []
                for code, path in issues:
                    _need(code in REPAIR and all(k in {"claim", "original", "finding", "condition", "dependency"}
                                                 for k in path), "unreleased issue")
                    public.append({"reason": code, "via": list(path), "next": REPAIR[code]})
                self._facts[key] = {"original": alias, "state": state, "issues": public}
        self._stale = {k for k, r in self._facts.items()
                       if r["state"] in {"STALE", "WITHDRAWN", "RETRACTED", "RESTRICTED", "CONFLICT"}
                       or any(i["reason"] in {"WITHDRAWN", "RESTRICTED", "CONFLICT"} for i in r["issues"])}

    def _name(self, name):
        if name in self._nodes:
            return name
        if self._scope + name in self._nodes:
            return self._scope + name
        raise LanguageError("INSPECTION_NAME", "choose an authored address from overview")

    def _row(self, address):
        item = self._nodes[address]
        return {"address": address, **item, "requires": sorted(self._edges.get(address, ())),
                "finding": self._facts.get(address), "child_questions": self._children.get(address, [])}

    def _walk(self, start):
        queue, paths = deque([start]), {start: (None, 0)}
        while queue:
            key = queue.popleft()
            adjacent = set(self._edges.get(key, ()))
            # A named evidence obligation is a reason to inspect, even when
            # its result cannot enter the earlier decision's value expression.
            adjacent.update(self._children.get(key, ()))
            for other in sorted(adjacent):
                if other not in paths:
                    paths[other] = (key, paths[key][1] + 1)
                    queue.append(other)
        return paths

    def _affected(self, key):
        seen = {key}
        pending = [key]
        while pending:
            for consumer in self._consumers.get(pending.pop(), ()):
                if consumer not in seen:
                    seen.add(consumer)
                    pending.append(consumer)
        return sorted(seen - {key})

    def _comparisons_for(self, root, scope, field, site, start, end):
        rows = []
        for item in self._comparisons:
            key = item["source"]
            if (key not in scope or (field is not None and item["field"] != field)
                    or (site is not None and item["site"] != site)
                    or (start is not None and item["end"] < start)
                    or (end is not None and end < item["start"])):
                continue
            path, point = [], key
            while point is not None:
                node = self._nodes[point]
                path.append(dict(address=point, line=node["span"]["line"], source=node["source"]))
                point = scope[point][0] if root else None
            rows.append(dict(item, path=path[::-1], affected=self._affected(key)))
        # Select a leaf of the reported obstacles. A parent failure alone is not its own explanation.
        # Keep every other branch and give stable address and clock tie breaks.
        rows.sort(key=lambda r: (r["state"] == "JOINT_FEASIBILITY_OPEN", -len(r["path"]),
                                 r["source"], r["site"], r["start"], r["end"], r["field"], r["original"]))
        return dict(decision=root, rows=rows, first_unsupported=rows[0]["source"] if rows else None,
                    origin="released_coordinates_only", source_closure=self.closure,
                    causal_attribution="UNESTABLISHED",
                    empirical_qualification_established=False, joint_feasibility="UNESTABLISHED")

    def _why(self, root, paths):
        observed, missing = [], []
        for key, path in paths.items():
            fact = self._facts.get(key)
            if fact is not None and fact["state"] != "SUPPORT":
                observed.append((fact["state"] in {"OPEN", "BLOCKED"}, path[1], key))
            elif fact is None and self._nodes[key]["role"] in {"unknown", "constraint", "assume", "input", "source"}:
                missing.append((True, path[1], key))
        options = observed or missing
        focus = min(options)[2] if options else root
        chain, point = [], focus
        while point is not None:
            chain.append(point)
            point = paths[point][0]
        status = self._facts.get(root, {}).get("state", "OPEN")
        fact = self._facts.get(focus)
        return {"decision": root, "recorded_state": status,
                "counterexamples": [p for p in self._points if p["source"] in paths and p["counterexample"]],
                "static_diagnostic": self._error,
                "basis": "reported obstacle" if observed else "missing support" if missing else "no obstacle isolated",
                "path": [self._row(key) for key in reversed(chain)],
                "other_possible_obstacles": [k for _, _, k in sorted(observed + missing) if k != focus],
                "next": [i["next"] for i in fact["issues"]] if fact and fact["issues"]
                        else [REPAIR.get(fact["state"], self._nodes[focus]["next"])
                              if fact else self._nodes[focus]["next"]],
                "discriminators": [self._row(k) for name in paths for k in self._children.get(name, [])],
                "child_role": "tests of a proposal, applicability requires an established parent link",
                "causal_attribution": "UNESTABLISHED"}

    def preview(self, edited, *, dependencies=None):
        """No evaluation, sampling, package discovery or filesystem lookup."""
        diff = diff_sources(self._source, edited, before_dependencies=self._deps,
                            after_dependencies=self._deps if dependencies is None else dependencies, preview=True)
        return {"format": FORMAT, "operation": "preview", "diff": diff, "executed": False}

    def ask(self, op="overview", target=None, *, field=None, site=None, start=None, end=None):
        """Return only a detached JSON value. No expression or file evaluator."""
        from .compiler import canonical, decode_json
        _need(op in READS and (target is None or _text(target)), "choose a documented read operation")
        _need(all(x is None or _text(x) for x in (field, site))
              and all(x is None or type(x) is int for x in (start, end))
              and (start is None or end is None or start <= end), "bad field selection")
        root = self._name(target) if target is not None else None
        scope = self._walk(root) if root else self._nodes
        if op == "overview":
            value = {"status": self._status, "diagnostic": self._error, "operations": list(READS),
                     "addresses": [{"address": k, "role": self._nodes[k]["role"]} for k in sorted(scope)]}
        elif op == "why":
            _need(root is not None, "select a claim or decision")
            value = self._why(root, scope)
            evidence = self._comparisons_for(root, scope, field, site, start, end)
            if evidence["rows"]:
                value["comparisons"] = evidence
        elif op == "discrepancy":
            value = self._comparisons_for(root, scope, field, site, start, end)
        elif op == "affected":
            _need(root is not None, "select the operation whose consumers are in question")
            value = [self._row(k) for k in self._affected(root)]
        elif op == "changes":
            value = self._changes
        elif op in {"fields", "counterexamples"}:
            points = [p for p in self._points if p["source"] in scope
                      and (op == "fields" or p["counterexample"])
                      and (field is None or p["field"] == field) and (site is None or p["site"] == site)
                      and (start is None or start <= p["time"]) and (end is None or p["time"] <= end)]
            value = {"rows": sorted(points, key=lambda p: (p["field"], p["site"], p["time"])),
                     "coverage": "released coordinates only"}
            if op == "counterexamples":
                value["contradictions"] = [self._row(k) for k in sorted(scope)
                                           if self._facts.get(k, {}).get("state") == "CONTRADICT"]
        elif op == "spend":
            value = {"released_spend": self._costs or None,
                     "declared_limits": [self._row(k) for k in sorted(self._nodes)
                                         if self._nodes[k]["role"] == "budget"]}
        elif op == "stale":
            value = [self._row(k) for k in sorted(self._stale & scope.keys())]
        else:
            choices = set(scope)
            if op == "unknown":
                choices = {k for k in choices if self._nodes[k]["role"] in {
                    "unknown", "assume", "input", "source", "constraint", "claim", "decision", "evidence", "distinguish"}
                    and self._facts.get(k, {}).get("state") not in {"SUPPORT", "CONTRADICT"}}
            if op == "alternatives":
                choices = {k for k in choices if self._nodes[k]["role"] in {"alternative", "distinguish"}}
            if op == "obligations":
                choices = {k for k in choices if self._nodes[k]["role"] in {
                    "claim", "model_equation", "assume", "constraint", "decision",
                    "evidence", "distinguish", "progress", "revision", "study", "validation"}
                    or self._nodes[k].get("obligations")}
            value = [self._row(k) for k in sorted(choices)]
        return decode_json(canonical({"format": FORMAT, "operation": op, "target": root,
                            "view": value, "executed": False, "promotion_authorized": False}))


def describe(result):
    op, data = result["operation"], result["view"]
    def line(row):
        span = row["span"]
        state = (row["finding"] or {}).get("state", "no released finding")
        return f"{row['address']}  {row['role']}  line {span['line']}  {state}"
    if op == "overview":
        return "\n".join([data["status"], *[r["address"]+"  "+r["role"] for r in data["addresses"]],
                          "Queries  " + "  ".join(READS)])
    if op == "discrepancy":
        from .scientific_discrepancy import render
        return render(data)
    if op == "why":
        lines = [data["decision"] + "  " + data["recorded_state"], data["basis"]]
        if data["static_diagnostic"]:
            lines.append(data["static_diagnostic"]["code"])
        for row in data["path"]:
            lines.append(line(row))
            lines.append("  " + row["text"])
            if row["finding"]:
                lines.append("  Evidence  " + row["finding"]["original"])
        lines.extend("Next  " + step for step in data["next"])
        lines.extend("Distinguish  " + r["next"] for r in data["discriminators"])
        if "comparisons" in data:
            from .scientific_discrepancy import render
            lines.append(render(data["comparisons"]))
        return "\n".join([*lines, "Cause remains unestablished."])
    if type(data) is list:
        return "\n".join(line(r)+"\n  "+r["text"] for r in data) or "No released entries."
    if data is None:
        return "No earlier source supplied."
    return json.dumps(data, ensure_ascii=False, indent=2)


def interact(view, stream, output):
    """No command escapes, file reads, held labels or history writes."""
    print(describe(view.ask()), file=output)
    for raw in stream:
        if raw.strip() == "quit":
            return
        try:
            items = shlex.split(raw)
            _need(1 <= len(items) <= 6, "use a read operation and an optional target, or quit")
            if items[0] in {"fields", "counterexamples", "discrepancy", "why"}:
                args = dict(zip(("target", "field", "site", "start", "end"), items[1:]))
                args = {k: (int(v) if k in {"start", "end"} else v) for k, v in args.items() if v != "-"}
                answer = view.ask(items[0], **args)
            else:
                _need(len(items) <= 2, "use an operation and optional address")
                answer = view.ask(*items)
            print(describe(answer), file=output)
        except (LanguageError, ValueError) as err:
            print(getattr(err, "code", "INVESTIGATION"), file=output)
