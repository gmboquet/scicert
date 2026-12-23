"""Type the scientific layer over the common question and dependency scheduler."""
from __future__ import annotations

from fractions import Fraction
from graphlib import CycleError

from .ast import LanguageError, Node, export
from .checker import BUILTINS, RESERVED_TYPES, Symbol
from .compiler import digest
from .investigation_forms import EXPRESSIONS, FORMS, LITERALS, arguments, insist, literal, refs
from .investigation_access import read_slots
from .question_identity import Context, _References, _normalize
from .dependency_order import canonical_waves
from .types import NUMERIC, RATIONAL, REAL, compatible, quantity_product, quantity_type, unit_info

FORMAT = "scicert-scientific-investigation/1"
SECOND = quantity_type(unit_info("s")[0])
VALUES = NUMERIC | {"Quantity"}
HELD = {"score", "confirm"}


def _walk(node):
    if isinstance(node, Node):
        yield node
        for v in node.fields.values():
            yield from _walk(v)
    elif isinstance(node, tuple):
        for v in node:
            yield from _walk(v)


def _coherent(node):
    # Unit scales disappear in the pure quantity type. Inspect the original
    # syntax as well, before a conversion could become invisible.
    for term in _walk(node):
        if term.kind == "quantity":
            unit = term["unit"]
        elif term.kind == "type" and term["name"] == "Quantity" and term["args"]:
            unit = term["args"][0]
        else:
            continue
        try:
            _, scale = unit_info(unit)
        except LanguageError as exc:
            raise LanguageError("INVESTIGATION_UNIT", exc.message, term.span) from None
        insist(scale == 1, "UNIT", "declare coherent units and explicitly convert scaled measurements", term)


def _union(rows, key):
    return sorted({item for r in rows for item in r[key]})


def _closure(names, members):
    pending, seen = list(names), set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(members[name].get("dependencies", ()))
    return seen


def _check_expression(checker, node, environment, kind):
    _coherent(node)
    try:
        typ = checker.expr(node, environment)
    except LanguageError as exc:
        if exc.code in {"TYPE_MISMATCH", "UNIT_MISMATCH", "INVALID_UNIT", "UNIT_DIMENSION", "MEASURE_DIMENSION"}:
            raise LanguageError("INVESTIGATION_UNIT", exc.message, exc.span) from None
        raise
    allowed = {"scalar": NUMERIC, "tolerance": NUMERIC, "numeric": VALUES,
               "bool": {"Bool"}, "value": VALUES | {"Bool"}}
    insist(typ.name in allowed[kind], "TYPE", f"expected {kind}, got {typ}", node)
    if kind == "tolerance":
        if node.kind == "number":
            positive = Fraction(node["text"]) > 0
        else:
            positive = (node.kind == "binary" and node["op"] == "/"
                        and all(n.kind == "number" and Fraction(n["text"]) > 0
                                for n in (node["left"], node["right"])))
        insist(positive, "METHOD", "give a positive literal tolerance or ratio", node)
    return typ


class _Graph:
    def __init__(self, checker, resolution, block, question, original):
        self.checker, self.context = checker, Context(resolution)
        self.block, self.question = block, question
        self.module = resolution.root
        self.q = {r["name"]: r for r in question["members"]}
        self.unknowns = {m["binding"]["name"]: checker.resolve_type(m["type"])
                         for m in original["members"] if m["role"] == "unknown"}
        self.members, self.ops, self.args, self.parents = {}, {}, {}, {}
        self.rows, self.types, self.env = {}, {}, {}
        self.answers, self.states, self.bindings = {}, {}, {}
        self.footprint = self.proposals = 0
        self.selected = {}
        from .scientific_components import application

        self.components = checker.components(resolution)
        self.component_work = 0
        self.applications = {}
        from .investigation_requirements import Requirements
        self.requirements = Requirements(self, original)
        forbidden = set(checker.declarations) | set(self.q) | BUILTINS | RESERVED_TYPES
        forbidden.update(n["name"] for n in resolution.module.declarations if n.kind == "scientific")
        for member in block["members"]:
            name = member["binding"]["name"]
            insist(name not in forbidden and name not in self.members, "NAME",
                   f"ambiguous investigation name {name}", member["binding"])
            member, binding = application(self, member)
            if binding:
                self.applications[name] = binding
            self.members[name] = member
            self.ops[name], self.args[name] = arguments(member)
        for name in self.members:
            self.parents[name] = self._at_call(name, self._dependencies)

    def _at_call(self, name, action):
        try:
            return action(name)
        except LanguageError as error:
            if name in self.applications:
                self.applications[name].annotate(self, error)
            raise

    def _dependencies(self, name):
        op, edges = self.ops[name], {}
        for key, node in self.args[name].items():
            kind = FORMS[op].fields[key].lstrip("?")
            if kind in LITERALS:
                continue
            if kind.startswith("@"):
                target, = refs(kind, node)
                insist(target in self.q and self.q[target]["role"] == kind[1:], "NAME",
                       f"{op}.{key} needs a question {kind[1:]}", node)
                continue
            if kind in EXPRESSIONS:
                values = self.checker.free_names(node)
                unexpected = values - self.members.keys() - self.checker.declarations.keys() - BUILTINS
                insist(not unexpected, "NAME", f"undeclared value in {op}.{key}: {sorted(unexpected)}", node)
                members = sorted(values & self.members.keys())
            else:
                members = refs(kind, node)
                target = kind.removeprefix("many:")
                for ref in members:
                    insist(ref in self.members, "NAME", f"undeclared prerequisite {ref}", node)
                    insist(FORMS[self.ops[ref]].result == target, "TYPE", f"{ref} must be a {target}", node)
            edges[key] = members
        return edges

    def _fields(self, name):
        op = self.ops[name]
        typed, values, links = {}, {}, []
        linker = _References(self.context.module, self.context.symbols)
        for key, node in sorted(self.args[name].items()):
            kind = FORMS[op].fields[key].lstrip("?")
            if kind in LITERALS:
                values[key] = literal(op, key, kind, node)
            elif kind in EXPRESSIONS:
                for ref in self.parents[name][key]:
                    insist(ref in self.env, "TYPE", f"{ref} is a record, not a scalar", node)
                typed[key] = _check_expression(self.checker, node, self.env, kind)
                values[key] = _normalize(linker.expression(node))
            elif kind.startswith("@"):
                values[key] = node["name"]
            else:
                refs_for_key = self.parents[name][key]
                values[key] = refs_for_key if kind.startswith("many:") else refs_for_key[0]
            for ref in self.parents[name].get(key, ()):
                links.append({"field": key, "name": ref, "identity": self.rows[ref]["identity"]})
        return values, typed, links, self.context.closure(linker.used)

    def _requirements(self, name, values):
        decision = values["decision"]
        assignments = set(values["answers"])
        for goal in values.get("requires", ()):
            assignments.update(self.bindings[goal])
        needed = _closure([decision, *(k for k, row in self.q.items()
                                       if row["role"] in {"assume", "constraint"})], self.q)
        targets = {self.rows[a]["fields"]["target"] for a in assignments}
        missing = (needed & self.unknowns.keys()) - targets
        insist(not missing, "REQUIREMENT", f"{decision} needs bindings for {sorted(missing)}",
               self.args[name]["answers"])
        self.bindings[name] = assignments

    def _type(self, name, values, types):
        member, op, args = self.members[name], self.ops[name], self.args[name]

        def demand(condition, suffix, message, field):
            insist(condition, suffix, message, args[field])

        def row(field):
            return self.rows[values[field]]

        if op == "source":
            _coherent(member["type"])
            typ = self.checker.resolve_type(member["type"])
            insist(typ.name in VALUES, "TYPE", "a source needs a physical or numeric type", member["type"])
            return typ
        if op == "stock":
            demand(row("initial")["fields"]["role"] == "initial", "INITIAL",
                   "state needs an initial original", "initial")
            return self.types[values["initial"]]
        if op == "law":
            return types["value"]
        if op == "exponential":
            return REAL
        if op == "balance":
            field = self.types[values["field"]]
            expected = quantity_product(field, SECOND, -1, member.span)
            demand(types["rate"] == expected, "RATE", f"expected a rate of {expected}", "rate")
        elif op == "method":
            demand(values["levels"] >= 2, "METHOD", "provide at least two refinement levels", "levels")
        elif op == "solve":
            fields = [self.rows[k]["fields"]["field"] for k in values["equations"]]
            demand(len(set(fields)) == len(fields) and set(fields) == self.states[name], "COUPLING",
                   "each referenced state requires exactly one balance in this solve", "equations")
            demand(row("method")["fields"]["time"] != "euler" or values["iterations"] == 1,
                   "METHOD", "explicit Euler requires one simultaneous update", "iterations")
        elif op == "summary":
            value_states = set().union(*(self.states[k] for k in self.parents[name]["value"]))
            demand(value_states <= self.states[values["solution"]], "COUPLING",
                   "observable reads states outside its trajectory", "value")
            demand(not any(self.rows[k]["sort"] in {"Observable", "Probability", "DecisionValue"}
                           for k in self.parents[name]["value"]), "SUPPORT", "cannot summarize a summary", "value")
            if values["mode"] == "integral":
                return quantity_product(types["value"], SECOND, 1, member.span)
            return types["value"]
        elif op == "crossing":
            demand(types["level"] == self.types[values["series"]], "CROSSING",
                   "threshold and series units must agree", "level")
            demand(self.types[values["weights"]].name in NUMERIC and row("weights")["fields"]["role"] in
                   {"fixed", "issue"}, "CROSSING", "supply scalar joint path weights", "weights")
            return RATIONAL
        elif op == "warning_benefit":
            from .error_terms import _amount
            for field in ("false_alarm", "miss", "late"):
                demand(_amount(args[field]) >= 0, "COST", "Use a nonnegative literal loss", field)
            return RATIONAL
        elif op == "sensor":
            return self.types[values["readings"]]
        elif op == "observe":
            demand(self.types[values["prediction"]] == self.types[values["sensor"]], "OBSERVATION",
                   "prediction and reading must have the same units", "sensor")
            expected = "instant" if values["operator"].endswith("_instant") else "mean"
            demand(row("prediction")["fields"]["mode"] == expected, "OBSERVATION",
                   f"match a {expected} prediction to its measurement", "operator")
            return self.types[values["sensor"]]
        elif op == "infer":
            demand(all(self.rows[v]["fields"]["role"] == "fit" for v in values["variables"]),
                   "INFERENCE", "only fit parameters may vary", "variables")
            demand(all(self._role(o) == "fit" for o in values["observations"]),
                   "INFERENCE", "only fit observations may constrain the set", "observations")
        elif op == "answer":
            target = values["target"]
            demand(target not in self.answers, "ANSWER", f"duplicate answer for {target}", "target")
            demand(compatible(types["value"], self.unknowns[target]), "ANSWER",
                   f"{target} needs {self.unknowns[target]}", "value")
            self.answers[target] = name
            return types["value"]
        elif op == "requirement":
            self._requirements(name, values)
        elif op == "assess":
            demand(all(self._role(o) in HELD for o in values["observations"]),
                   "VALIDATION", "use independent scoring or confirmation originals", "observations")
        elif op == "remeasure":
            from .cycle_contract import instrument
            instrument(self, name, values)
        elif op == "revise":
            site = values["site"]
            demand(types["value"] == self.types[site], "REVISION", "replacement changes the closure type", "value")
            ancestors = self._ancestors(self.parents[name]["value"])
            demand(site not in ancestors, "CYCLE", "replacement depends on the law it replaces", "value")
            demand(site in self._ancestors([values["comparison"]]), "REVISION",
                   "the changed closure does not affect the selected assessment", "site")
            demand(values["expect"] != values["contrary"], "REVISION", "give a distinct contrary result", "contrary")
            self.proposals += values["rounds"] * values["slots"]
            demand(self.proposals <= self.question["budgets"].get("proposals", 0),
                   "LIMIT", "change exceeds the declared proposal budget", "slots")
        return None

    def _role(self, match):
        sensor = self.rows[match]["fields"]["sensor"]
        original = self.rows[sensor]["fields"]["readings"]
        return self.rows[original]["fields"]["role"]

    def _ancestors(self, start):
        pending, seen = list(start), set()
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(link["name"] for link in self.rows[key]["dependencies"])
        return seen

    def _support(self, name, values, links):
        op, args = self.ops[name], self.args[name]
        region = frame = clock = None
        windows = set()
        evolving = False
        for edge in links:
            parent = self.rows[edge["name"]]
            support = parent["support"]
            key = edge["field"]
            if support["region"] is not None:
                insist(region in (None, support["region"]), "SUPPORT",
                       f"{op}.{key} mixes {region} and {support['region']} without alignment", args[key])
                region, frame, clock = support["region"], support["frame"], support["clock"]
            if op == "crossing" and key == "weights":
                continue  # joint weights live on paths, not sample times
            if (op, key) in {("simulate", "projections"), ("infer", "held")}:
                continue  # only the declared projection operator, never an observed value
            if op in {"remeasure", "revise"} and key == "comparison":
                continue  # frozen comparison contract, never feedback data
            windows.update(support["windows"])
            evolving |= support["temporal"] in {"instant", "trajectory"}
        if op == "region":
            region = name
            frame = self.rows[values["frame"]]["spatial"]["target"]
            clock = self.rows[values["clock"]]["identity"]
        if op in {"law", "exponential", "answer", "crossing"}:
            insist(len(windows) <= 1 and not (windows and evolving), "SUPPORT",
                   f"{op} requires a common time window or an explicit alignment", self.members[name])
        if op in {"balance", "guard", "boundary", "summary", "revise", "rival"}:
            insist(not windows, "SUPPORT", f"{op} cannot consume an aggregated series", self.members[name])
        temporal = "window" if windows else ("instant" if evolving else "constant")
        if op == "source":
            temporal = {"initial": "opening", "issue": "instant", "score": "measurement",
                        "confirm": "measurement"}.get(values["role"], "constant")
        elif op == "stock":
            temporal = "instant"
        elif op == "solve":
            temporal = "trajectory"
        elif op == "summary":
            if values["mode"] == "instant":
                windows, temporal = {"point@" + values["window"]}, "forecast_point"
            else:
                windows, temporal = {values["window"]}, "window"
        elif op == "sensor":
            temporal = "measurement"
        elif op == "crossing":
            temporal = "path_probability"
        elif op in {"requirement", "assess", "infer"}:
            temporal = "contract"
        return {"region": region, "frame": frame, "clock": clock,
                "windows": sorted(windows), "temporal": temporal}

    def _roles(self, name, values, links):
        op = self.ops[name]
        if op == "remeasure":
            return []  # Only the measurement contract is available to a proposal.
        if op == "source":
            return [values["role"]]
        roles = set()
        allowed = {"sensor": "readings", "observe": "sensor", "assess": "observations",
                   "revise": "comparison"}
        for edge in links:
            if (op, edge["field"]) in {("simulate", "projections"), ("infer", "held")}:
                continue
            if op == "cycle" and edge["field"] == "change":
                continue  # the pair receives only an authored edit, never an assessment read
            prior = self.rows[edge["name"]]["roles"]
            insist(not HELD.intersection(prior) or allowed.get(op) == edge["field"], "EFFECT",
                   f"{op}.{edge['field']} cannot read held evidence via {edge['name']}",
                   self.args[name][edge["field"]])
            roles.update(prior)
        return sorted(roles)

    def _loop(self, name, values):
        op = self.ops[name]
        if op == "solve":
            method = self.rows[values["method"]]["fields"]
            return {"kind": "simultaneous", "states": sorted(self.states[name]),
                    "step_seconds": method["step"], "levels": method["levels"],
                    "iterations_per_step": values["iterations"], "horizon": method.get("horizon", "requires_clock"),
                    **({"step_role": "coarsest_candidate", "selection_required": True}
                       if "horizon" in method else {})}
        if op == "infer":
            return {"kind": "feasible_set", "evaluations": values["budget"]}
        if op in {"revise", "remeasure"}:
            return {"kind": "proposal", "parent": self.rows[values["site"]]["identity"],
                    "rounds": values["rounds"], "slots": values["slots"],
                    "comparison_results_visible": False}
        return None

    def _node(self, name):
        member, op = self.members[name], self.ops[name]
        form = FORMS[op]
        values, typed, links, helpers = self._fields(name)
        inputs = [self.rows[edge["name"]] for edge in links]
        self.states[name] = set().union(*(self.states[edge["name"]] for edge in links))
        if op == "stock":
            self.states[name].add(name)
        roles = self._roles(name, values, links)
        reads = read_slots(op, values, roles, self.args[name])
        for selection in reads:
            prior = self.selected.setdefault(selection["slot"], selection)
            insist(prior == selection, "EFFECT", f"conflicting uses of {selection['slot']}",
                   self.args[name][selection["field"]])
        support = self._support(name, values, links)
        from .investigation_frames import lower_spatial
        spatial = lower_spatial(op, values, self.args[name], self.rows, support)
        binding = self.applications.get(name)
        if binding:
            component = binding.check(self, support, roles)
            helpers.update(binding.definition.report["helpers"])
        typ = self._type(name, values, typed)
        if binding:
            if typ is not None:
                insist(typ == binding.definition.output, "TYPE", "result differs from the declared port", member)
            typ = binding.definition.output
        if typ is not None:
            self.types[name] = typ
            if form.result in {"Original", "State", "Closure", "Observable", "Probability", "DecisionValue"}:
                self.env[name] = Symbol(typ)
        timing = self.checker.measurement(self, name, values, typed, support, typ)
        if timing:
            self.footprint += len(timing.get("widths_s", ()))
        effects = set(_union(inputs, "effects")) | {form.effect}
        uncertainty = set(_union(inputs, "uncertainty"))
        if binding:
            uncertainty.add(name + "." + component["uncertainty"])
        for obligation in form.obligations:
            if obligation.endswith(("_error", "_enclosure")) or obligation in {
                    "uncertainty", "calibration_window", "error_dependence", "remaining_set"}:
                uncertainty.add(name + "." + obligation)
        prerequisites = sorted({claim["identity"] for row in inputs for claim in row["obligations"]})
        self.footprint += sum(map(len, (helpers, self.states[name], uncertainty, prerequisites, links)))
        insist(self.footprint <= 100_000, "LIMIT", "dependency metadata exceeds the graph budget", member)
        dimension = None
        if typ is not None and typ.name in VALUES:
            dimension = list(typ.args[0]) if typ.name == "Quantity" else [0] * 7
        record = {
            "format": FORMAT, "module": self.context.root, "investigation": self.block["name"],
            "name": name, "operation": op, "sort": form.result, "fields": values,
            "field_types": {k: t.export() for k, t in typed.items()},
            "type": typ.export() if typ else None, "dimension": dimension,
            "unit_scale": "1" if dimension is not None else None,
            "support": support, "roles": roles, "local_effect": form.effect, "reads": reads,
            "effects": sorted(effects - {"pure"} or {"pure"}), "uncertainty": sorted(uncertainty),
            "dependencies": links, "helpers": helpers, "prerequisite_claims": prerequisites,
            "contract_only": ["comparison"] if op == "revise" else [],
            "requires": list(form.obligations), "loop": self._loop(name, values),
        }
        if op == "warning_benefit":
            from .error_terms import _amount
            record["losses"] = {k: str(_amount(self.args[name][k])) for k in ("false_alarm", "miss", "late")}
        if op in {"source", "boundary", "sensor", "simulate"}:
            from .simulation_contract import lower as lower_simulation
            lower_simulation(self, record, typ, typed)
        if op in {"infer", "rival", "sensor"}:
            from .inference_contract import lower as lower_inverse
            lower_inverse(self, record, typ, typed)
        if op in {"error_term", "reference_band", "error_budget"}:
            from .error_terms import lower as lower_error
            record["error_contract"] = lower_error(self, name, values, typed)
        if op in {"source", "method"}:
            from .affine_selection import bounds, request
            if op == "source":
                interval = bounds(member, typ, values, typed, self.args[name])
                if interval is not None:
                    record["range_si"] = interval
                    record["requires"].append("original_in_range")
            else:
                proposal = request(member, values, self.args[name])
                if proposal is not None:
                    record["selection_request"] = proposal
        if timing:
            record["measurement"] = timing
            record["requires"].append("clock_registration")
            if op == "source":
                record["requires"].extend(("native_coverage", "actual_receipt"))
            if op in {"sensor", "observe"}:
                record["requires"].append("response_calibration")
        if binding:
            record["component"] = component
            record["requires"].extend(("component.applicability", "component.missing_policy"))
            record["requires"].extend("component.evidence." + key for key in component["evidence"])
        if spatial is not None:
            record["spatial"] = spatial
        if op in {"answer", "requirement", "assess", "revise"}:
            record["comparison"] = self.question["comparison_identity"]
        if op in {"revise", "remeasure"}:
            record["procedure"] = self.question["procedure_identity"]
        if op == "remeasure":
            record["contract_only"] = ["comparison", "sensor", "site"]
        if op == "cycle":
            from .cycle_contract import lower as lower_cycle
            lower_cycle(self, record)
        details, positions = self.requirements.lower(name, values, typed)
        if details is not None:
            record["requirements"] = details
        identity = digest(record)
        call = (binding.original if binding else member)["value"]
        locations = {"name": export(member["binding"].span), "operation": export(call["callee"].span),
                     "annotation": export(member["type"].span) if member["type"] else None,
                     "arguments": {a["name"]: export(a.span) for a in call["arguments"]}}
        if timing and op == "observe":
            sensor = self.rows[values["sensor"]]
            original = self.rows[sensor["fields"]["readings"]]
            predicted = self.rows[values["prediction"]]
            locations["support"] = {
                "observation": {"source_sha256": original["source_sha256"], "span": original["span"]},
                "prediction": {"source_sha256": predicted["source_sha256"], "span": predicted["span"]},
            }
        if binding:
            locations["component"] = binding.sites()
        if positions:
            locations["conditions"] = positions
        self.rows[name] = {
            **record, "identity": identity, "source_sha256": self.module.source_sha256,
            "span": export(member.span), "source_map": locations,
            "obligations": [{"kind": kind, "identity": digest({"node": identity, "obligation": kind}),
                             "status": "OPEN"} for kind in record["requires"]],
        }

    def build(self):
        edges = {key: {ref for group in fields.values() for ref in group}
                 for key, fields in self.parents.items()}
        try:
            waves = canonical_waves(edges)
        except CycleError as exc:
            path = exc.args[1]
            error = LanguageError("INVESTIGATION_CYCLE", "circular prerequisite " + " -> ".join(path),
                                  self.members[path[0]].span)
            for name in path:
                if name in self.applications:
                    self.applications[name].annotate(self, error)
                    break
            raise error from None
        for wave in waves:
            for name in wave:
                self._at_call(name, self._node)
        insist(self.bindings, "REQUIREMENT", "bind a question decision with requirement", self.block)
        roots = sorted(self.rows[n]["identity"] for n in self.members.keys() - set().union(*edges.values()))
        by_id = {node["identity"]: node for node in self.rows.values()}
        ordered = canonical_waves({key: {edge["identity"] for edge in row["dependencies"]}
                                    for key, row in by_id.items()})
        graph = {"format": FORMAT, "module": self.context.root, "name": self.block["name"],
                 "question": self.question["name"], "comparison": self.question["comparison_identity"],
                 "roots": roots, "waves": ordered}
        from .affine_selection import select_all
        if selections := select_all(self):
            graph["method_selections"] = selections
        from .error_budgets import lower_all
        if budgets := lower_all(self, selections):
            graph["error_budgets"] = budgets
        if "simulate" in self.ops.values():
            from .simulation_contract import helper_expressions
            graph["simulation_helpers"] = helper_expressions(self)
        return {**graph, "identity": digest(graph), "span": export(self.block.span),
                "source_sha256": self.module.source_sha256,
                "nodes": [by_id[key] for wave in ordered for key in wave],
                "status": "OPEN", "authority": {"reads": False, "candidate_validity": False,
                "reward_eligibility": False, "measured_improvement": False, "promotion": False}}


def lower(checker, resolution, questions):
    blocks, block = {}, None
    for node in resolution.module.declarations:
        if node.get("category") == "investigation":
            block = node
            continue
        if node.get("category") == "question":
            blocks[node["name"]] = node
        if node.kind in {"foreign", "input"} or (node.kind == "function" and node["effects"] != ("pure",)):
            raise LanguageError("INVESTIGATION_EFFECT", "use a declared source for every read", node.span)
        if node.get("category") != "component":
            _coherent(node)
    if block is None:
        raise LanguageError("INVESTIGATION_FORM", "declare an investigation")
    target = block["target"]["name"]
    insist(target in blocks, "NAME", f"undeclared question {target}", block["target"])
    question = next(q for q in questions if q["name"] == target)
    return _Graph(checker, resolution, block, question, blocks[target]).build()
