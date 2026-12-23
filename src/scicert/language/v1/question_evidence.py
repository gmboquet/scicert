"""Independent host checks for one preselected question and one proposed artifact.

Source, inputs, inventory, current authority and exposure come from the evaluator.
The proposer supplies only candidate bytes. No caller-provided verdict is accepted.
"""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

from ...core.codec import raw_digest
from .ast import LanguageError, Node
from .checker import Checker
from .compiler import _prepare, decode_json, decode_value, digest
from .question_findings import Findings, Original, need
from .question_identity import Attempt, _pin
from .runtime import Limits, _Runner, encode_value


def _object(raw, fields):
    obj = decode_json(raw)
    need(type(obj) is dict and set(obj) == set(fields), "EVIDENCE_FIELDS",
         "supply exactly the fields selected by the evaluator")
    return obj


def _band(value):
    need(type(value) is list and len(value) == 2 and all(type(x) is int and abs(x) < 2**60 for x in value)
         and value[0] <= value[1], "INTERVAL", "expected ordered integer endpoints in the registered unit")
    return value


def _executable(module, block):
    # Independent re-elaboration. Incoming assignments cannot replace a helper,
    # decision, assumption, input from the evaluator or computed objective.
    declarations = list(module.declarations)
    roles = {}
    for row in block["members"]:
        name, role = row["binding"]["name"], row["role"]
        roles[name] = role
        if role == "unknown":
            declarations.append(Node("input", {"name": name, "type": row["type"]}, row.span))
        elif role == "distinguish":
            left, right = (Node("name", {"name": ref["name"]}, ref.span) for ref in row["pair"])
            value = Node("binary", {"op": "!=", "left": left, "right": right}, row.span)
            declarations.append(Node("let", {"name": name, "type": None, "value": value}, row.span))
        elif role in {"assume", "constraint", "decision", "minimize", "maximize",
                      "alternative", "evidence", "progress", "revision"}:
            declarations.append(Node("let", {"name": name, "type": None, "value": row["value"]}, row.span))
    checked = Checker(replace(module, declarations=tuple(declarations))).run()
    return checked, roles


class QuestionReview:
    """One in-process review. The host must select originals outside the candidate."""

    def __init__(self, source, *, name, comparison, inputs, candidate, authority, proposer,
                 scope, custody, prior_ledger, ordinal, exposed, inventory=(), dependencies=(),
                 book, premises=(), depends=(), expected_lock=None):
        need(type(candidate) is bytes and 0 < len(candidate) <= 16_000_000, "CANDIDATE", "missing candidate")
        need(type(scope) is str and 0 < len(scope.strip()) <= 1024, "SCOPE", "register the scope")
        need(_pin(authority) != _pin(proposer), "SELF_REVIEW", "require a distinct evaluator")
        linked, pure, artifact, module = _prepare(source, dependencies, expected_lock=expected_lock)
        matches = [q for q in artifact.get("questions", ()) if q["name"] == name]
        need(len(matches) == 1 and matches[0]["comparison_identity"] == _pin(comparison),
             "COMPARISON", "supply the question and comparison selected by the evaluator")
        block = next(n for n in linked.module.declarations if n.get("category") == "question" and n["name"] == name)
        self._checked, self._roles = _executable(module, block)
        self._inputs = {n: decode_value(v) for n, v in _object(inputs, pure.input_types).items()}
        self._unknowns = {n for n, r in self._roles.items() if r == "unknown"}
        self._candidate, self._content = candidate, raw_digest(candidate)
        self._authority, self._proposer = authority, proposer
        self._source = raw_digest(source)
        need(type(book) is Findings, "HISTORY", "select the evaluator's shared finding history")
        self._book = book
        self._rules = {m["name"]: m for m in matches[0]["members"] if m["role"] == "evidence"}
        self._criteria = {m["name"]: m["target"] for m in matches[0]["members"] if m["role"] == "progress"}
        self._subquestions = {q["name"]: q for q in matches[0]["subquestions"]}
        self._triggers = {m["name"]: m["target"] for m in matches[0]["members"] if m["role"] == "revision"}
        self._depends = tuple(_pin(x) for x in depends)
        self._seen = frozenset(_pin(x) for x in exposed) | {self._content, raw_digest(inputs), self._source}
        self._inventory = {}
        for item in inventory:
            need(type(item) is Original and item.content not in self._inventory
                 and set(item.parents) <= self._inventory.keys(), "ANCESTRY",
                 "supply each original once after its complete parent inventory")
            self._inventory[item.content] = item
        # A derived training input also exposes the originals that generated it.
        seen = set(self._seen)
        for item in reversed(tuple(self._inventory.values())):
            if item.content in seen:
                seen.update(item.parents)
        self._seen = frozenset(seen)
        self._attempt = Attempt.bind(matches[0], content=self._content, custody=custody,
                                     ledger=prior_ledger, ordinal=ordinal)
        self._custody = custody
        self._limit = matches[0]["budgets"]["observations"]
        self._premises = {self._content, comparison, custody, prior_ledger, raw_digest(inputs),
                          artifact["identity"], self._attempt.identity, self._attempt.candidate,
                          *(m["source_sha256"] for m in linked.lock["modules"]),
                          *(_pin(p) for p in premises)}
        self._scope = {
            "scope": scope, "question": name, "version": linked.root.version, "module": linked.root.name,
            "comparison": comparison, "source": self._source, "inputs": raw_digest(inputs),
            "assumptions": [n for n, r in self._roles.items() if r == "assume"],
            "constraints": [n for n, r in self._roles.items() if r == "constraint"],
        }

    @property
    def attempt(self):
        return self._attempt

    @property
    def book(self):
        return self._book

    def progress_rules(self, **selection):
        """Bind host-selected axes to this compiled question, scope and exact inputs."""
        from .question_progress import ProgressRules

        rules = ProgressRules(self._attempt.comparison, self._scope["scope"], self._scope["inputs"], **selection)
        need(all(self._roles.get(n) == "decision" for n in rules.mandatory)
             and all(self._roles.get(n) in {"minimize", "maximize"} for n, _ in rules.bounds),
             "PROGRESS_RULES", "select declared decisions and objectives")
        return rules

    def _inventory_path(self, pin, kind):
        root = self._inventory.get(_pin(pin))
        need(root is not None and root.kind == kind, "ORIGINAL_ROLE", "missing independently selected original")
        todo, ancestry = [pin], set()
        while todo:
            key = todo.pop()
            if key in ancestry:
                continue
            node = self._inventory[key]
            need(node.kind in {kind, "raw"} and node.producer != self._proposer
                 and key not in {self._content, self._attempt.candidate, self._attempt.identity},
                 "DEPENDENT", "candidate-derived, synthetic or correlated evidence")
            if kind == "measurement":
                need(node.producer != self._authority, "SELF_REVIEW", "measurement producer must be independent")
            ancestry.add(key)
            todo.extend(node.parents)
        return ancestry

    def _file(self, route, predicate, edge, detail, establishes, leaves_open, *,
              ancestry=(), extra=(), original=None, exposure=()):
        return self._book._record(
            claim={**self._scope, "predicate": predicate}, route=route, edge=edge,
            detail=detail, establishes=establishes, leaves_open=leaves_open,
            premises=self._premises | set(extra) | {self._inventory[k].producer for k in ancestry},
            depends=self._depends, attempt=self._attempt, original=original or self._content,
            source=self._source, authority=self._authority, ancestry=ancestry, exposure=self._seen.union(exposure),
        )

    def _evaluate(self, values, target, *, work=None):
        need(type(values) is dict and set(values) == self._unknowns,
             "ASSIGNMENT", "assign every unknown once and no original or score")
        supplied = {**self._inputs, **{name: decode_value(value) for name, value in values.items()}}
        limits = Limits() if work is None else Limits(max_steps=work.limit - work.used)
        evaluator = _Runner(self._checked, supplied, limits)

        def evaluate(name):
            return evaluator.global_value(name, evaluator.declarations[name])

        try:
            for premise in (*self._scope["assumptions"], *self._scope["constraints"]):
                if evaluate(premise) is not True:
                    return premise, None
            if type(target) is tuple:
                return None, tuple(evaluate(t) for t in target)
            return None, evaluate(target)
        except (RecursionError, OverflowError) as error:
            raise LanguageError("QUESTION_RESOURCE", "evaluation limit reached") from error
        finally:
            if work is not None:
                work.spend(evaluator.steps)

    def challenge(self, policy, *, adopted_digest, resources, planning, handlers):
        """Choose and seal one discriminating action before authorizing its handler."""
        from .question_challenge import challenge

        return challenge(self, policy, adopted_digest=adopted_digest, resources=resources,
                         planning=planning, handlers=handlers)

    def revision_trigger(self, name):
        """Return the checked source guard and the child that can diagnose it."""
        need(name in self._triggers, "REVISION", "select a declared revision trigger")
        failed, value = self._evaluate(decode_json(self._candidate), name)
        return {"trigger": name, "child": self._triggers[name], "recurs": failed is None and value is True,
                "failed": failed}

    def reason(self, name, *, resources, request):
        """Investigate a declared child without acquiring an observation."""
        from .question_subgoals import reason

        return reason(self, name, resources=resources, request=request)

    def artifact(self):
        """Evaluate every source objective and progress guard on a complete assignment."""
        names = tuple(n for n, role in self._roles.items()
                      if role in {"minimize", "maximize", "decision", "progress"})
        failed, results = self._evaluate(decode_json(self._candidate), names)
        values = dict(zip(names, results)) if failed is None else {}
        objectives = {n: {"direction": self._roles[n], "value": encode_value(v)}
                      for n, v in values.items() if self._roles[n] in {"minimize", "maximize"}}
        decisions = {n: v for n, v in values.items() if self._roles[n] == "decision"}
        criteria = {n: {"target": self._criteria[n], "met": v}
                    for n, v in values.items() if n in self._criteria}
        edge = ("SUPPORT" if failed is None else
                "OPEN" if self._roles[failed] == "assume" else "CONTRADICT")
        return self._file(
            "artifact", {"feasible_assignment": self._attempt.candidate}, edge,
            {"failed": failed, "objectives": objectives, "decisions": decisions, "criteria": criteria},
            "Assignment checked against declared assumptions and constraints.",
            "Progress requires a distinct comparison with the actual incumbent.",
        )

    def assignment(self, decision, *, counterexample=False):
        """A witness supports existence. A counterexample contradicts universality."""
        need(self._roles.get(decision) == "decision" and type(counterexample) is bool,
             "DECISION", "select a declared decision")
        failed, value = self._evaluate(decode_json(self._candidate), decision)
        wanted = not counterexample
        qualifies = failed is None and value is wanted
        edge = ("CONTRADICT" if counterexample else "SUPPORT") if qualifies else "OPEN"
        claim = {"decision": decision, "quantifier": "all" if counterexample else "exists"}
        return self._file(
            "counterexample" if counterexample else "witness", claim, edge,
            {"first_failed_premise": failed, "decision_value": value},
            ("One admissible assignment falsifies the universal claim." if counterexample else
             "One admissible assignment satisfies the decision.") if qualifies else
            "This assignment supplies no witness of the requested kind.",
            "Other assignments, optimality, the physical premises and transfer remain open.",
        )

    def _domain(self, domain):
        pin = raw_digest(domain)
        ancestry = self._inventory_path(pin, "finite_domain")
        cases = decode_json(domain)
        need(type(cases) is list and 0 < len(cases) <= 4096, "DOMAIN", "supply a bounded finite domain")
        return pin, ancestry, cases

    def necessary(self, rule, *, domain):
        """Check an explicit decision-to-condition link on a separately fixed finite set."""
        row = self._rules.get(rule)
        need(row is not None and row["route"] == "deduction" and self._roles[row["target"]] == "decision",
             "NECESSARY", "select a deduction for a decision")
        pin, ancestry, cases = self._domain(domain)
        admissible = triggered = 0
        counterexample = None
        for index, case in enumerate(cases):
            failed, values = self._evaluate(case, (row["target"], rule))
            if failed is not None:
                continue
            admissible += 1
            if values[0]:
                triggered += 1
                if not values[1] and counterexample is None:
                    counterexample = index
        edge = "CONTRADICT" if counterexample is not None else "SUPPORT" if triggered else "OPEN"
        return self._file(
            "finite_deduction", {"domain": pin, "if": row["target"], "then": rule, "given": row["given"]},
            edge, {"admissible": admissible, "antecedent_true": triggered, "counterexample": counterexample},
            {"SUPPORT": "Every registered admissible case meeting the decision satisfies the condition.",
             "CONTRADICT": "A registered case meets the decision and violates the proposed condition.",
             "OPEN": "No admissible case exercised the implication."}[edge],
            "Sufficiency, unlisted cases and unrestricted deduction remain open.",
            ancestry=ancestry, original=pin,
        )

    def bound(self, objective, *, domain):
        """Bound an exact scalar optimum on every admissible row of an adopted finite domain."""
        direction = self._roles.get(objective)
        need(direction in {"minimize", "maximize"}, "OBJECTIVE", "select a declared objective")
        pin, ancestry, cases = self._domain(domain)
        proposed = decode_value(_object(self._candidate, {"bound"})["bound"])
        need(type(proposed) is Fraction, "BOUND_TYPE", "select an exact scalar bound")
        optimum, witness, admissible = None, None, 0
        for index, case in enumerate(cases):
            failed, value = self._evaluate(case, objective)
            if failed is not None:
                continue
            need(type(value) is Fraction, "BOUND_TYPE", "the finite bound route requires a scalar")
            admissible += 1
            if optimum is None or (value < optimum if direction == "minimize" else value > optimum):
                optimum, witness = value, index
        supported = optimum is not None and (optimum >= proposed if direction == "minimize" else optimum <= proposed)
        return self._file(
            "bound", {"domain": pin, "objective": objective, "relation": ">=" if direction == "minimize" else "<=",
                      "bound": encode_value(proposed)},
            "OPEN" if optimum is None else "SUPPORT" if supported else "CONTRADICT",
            {"rows": len(cases), "admissible": admissible, "extremum_index": witness,
             "extremum": None if optimum is None else encode_value(optimum)},
            "Exact extremum over admissible registered rows." if admissible else "No admissible registered row.",
            "Completeness beyond the selected finite domain and general solver quality remain open.",
            ancestry=ancestry, original=pin,
        )

    def derivation(self, *, request, attachments, proof_backend=None, limits=None):
        """The selected certificate root is a distinct claim, with no automatic parent implication."""
        from ...core.general_verifier import verify_question_derivation

        pin = raw_digest(request)
        ancestry = self._inventory_path(pin, "proof_request")
        checked = verify_question_derivation(
            self._candidate, request=request, request_pin=pin, attachments=attachments,
            proof_backend=proof_backend, limits=limits,
        )
        native = "original_root_proof" in checked
        basis = [x["digest"] for x in checked["dependencies"]]
        for category in ("proof_assumptions", "validation_assumptions"):
            basis.extend(checked["conditions"][category])
        if native:
            basis.extend(pin for name, pin in checked["original_root_proof"].items() if name.endswith("_sha256"))
        return self._file(
            "derivation", {"conditional_root": checked["root"], "claim": checked["claim"]},
            "SUPPORT" if native else "OPEN", checked,
            "Kernel-checked conditional root." if native else "Host proof graph only. Native proof pending.",
            "See conditions. The link to a parent decision and application validity remain open.",
            ancestry=ancestry, extra=basis,
        )

    def observe_selected(self, *, inventory, slot, rule, access, retain):
        """Open only the signed measurement selected for this exact attempt."""
        from ...campaign.input_custody import InputInventory

        need(type(inventory) is InputInventory and callable(retain), "CUSTODY", "select the host inventory")
        comparison, scope, selection, pin, parties = inventory.measurement(slot, trust=access["trust"])
        need((comparison, scope, selection) == (self._attempt.comparison, self._scope["scope"], self._custody),
             "CUSTODY", "measurement permission belongs to another selection")
        need(pin in self._inventory and parties == (self._proposer, self._authority, self._inventory[pin].producer),
             "CUSTODY", "assessment and custody parties differ")
        request = {**access, "exposed": self._seen.union(access["exposed"])}
        basis = set()

        def reader(expected):
            need(expected == pin, "CUSTODY", "measurement differs from the selection")
            raw, receipt = inventory.open(slot, **request)
            retain(receipt)
            basis.update(receipt["basis"])
            basis.update((receipt["trust"], receipt["access_head"]))
            return raw

        return self._observe(rule, pin, reader, basis, selected=inventory.requirement(slot).claim)

    def observe(self, *, rule, measurement_pin, read_original, access_basis=()):
        """Compare an already committed forecast with one new, independently supplied interval."""
        return self._observe(rule, measurement_pin, read_original, access_basis, selected=None)

    def _observe(self, rule, measurement_pin, read_original, access_basis, *, selected):
        registered = raw_digest(rule)
        specification = self._inventory_path(registered, "observation_rule")
        evidence = self._inventory_path(measurement_pin, "measurement")
        need(evidence.isdisjoint(self._seen | specification), "EXPOSED",
             "a measurement ancestor was available before the prediction")
        # The evaluator can preregister several instruments for one measurand.
        # Only the *same* registered rule, forecast, support and scope can conflict.
        adopted = decode_json(rule)
        fields = {"support", "unit", "tolerance"}
        paired = type(adopted) is dict and "pair" in adopted
        if paired:
            need(selected == registered and adopted["pair"] == self._content and "measurement" in adopted,
                 "FORECAST_PAIR", "require a preregistered pair and independently sealed observation")
            fields.add("pair")
        need(type(adopted) is dict and set(adopted) in (fields | {"measurement"}, fields | {"measurements"}),
             "EVIDENCE_FIELDS", "select one original or a fixed set of co-measurements")
        pins = adopted.get("measurements", [adopted.get("measurement")])
        need(type(pins) is list and 0 < len(pins) <= 4096 and all(_pin(p) for p in pins)
             and len(set(pins)) == len(pins), "RULE", "register distinct measurement originals")
        tolerance = adopted["tolerance"]
        need(measurement_pin in pins and type(tolerance) is int and 0 <= tolerance < 2**60
             and all(type(adopted[k]) is str and adopted[k].strip() for k in ("support", "unit")),
             "RULE", "bind the support, unit, selected measurement and nonnegative tolerance")
        # Equal values are admissible. Distinct record roles keep a copied
        # measurement from being used verbatim as the precommitted prediction.
        forecast_fields = {"support", "unit", "prediction"}
        prediction = _object(self._candidate, forecast_fields | {"incumbent"} if paired else forecast_fields)

        def matching(data, field):
            need(all(data[key] == adopted[key] for key in ("support", "unit")),
                 "SUPPORT", "observation support or units differ")
            return _band(data[field])

        low, high = matching(prediction, "prediction")
        if paired:
            old_low, old_high = matching(prediction, "incumbent")
        need(callable(read_original), "READER", "require an authorized original reader")
        self._book._reserve(self._attempt.identity, evidence, self._limit, self._scope["scope"],
                            self._premises | specification | set(self._depends), self._seen | specification)
        raw = read_original(measurement_pin)
        need(type(raw) is bytes and raw_digest(raw) == measurement_pin,
             "SUBSTITUTION", "the supplied measurement differs from the registered original")
        left, right = matching(_object(raw, {"support", "unit", "reading"}), "reading")
        minimum = max(0, left - high, low - right)
        maximum = max(abs(high - left), abs(right - low))
        if paired:
            old_error = [max(0, left - old_high, old_low - right),
                         max(abs(old_high - left), abs(right - old_low))]
            return self._file(
                "prediction_pair", {"pair": self._content, "rule": registered}, "SUPPORT",
                {"support": adopted["support"], "unit": adopted["unit"], "tolerance": tolerance,
                 "incumbent": [old_low, old_high], "prediction": [low, high], "observation": [left, right],
                 "before": old_error, "after": [minimum, maximum]},
                "Absolute error ranges for the registered pair against one sealed interval.",
                "A strict gain, calibration and transfer require separate judgments.",
                ancestry=specification | evidence, original=measurement_pin, exposure=evidence, extra=access_basis,
            )
        edge = "SUPPORT" if maximum <= tolerance else "CONTRADICT" if minimum > tolerance else "OPEN"
        return self._file(
            "observation", {"candidate": self._attempt.candidate, "rule": registered,
                            "absolute_error_at_most": tolerance}, edge,
            {"support": adopted["support"], "unit": adopted["unit"],
             "absolute_error": [minimum, maximum], "observation": [left, right], "prediction": [low, high],
             "signed_selection": self._custody if selected is not None else None},
            {"SUPPORT": "Every pair in these intervals meets the tolerance.",
             "CONTRADICT": "No pair in these intervals meets the tolerance.",
             "OPEN": "Both outcomes are possible under the registered intervals."}[edge],
            "Calibration, population skill, mechanism and independent replication remain open.",
            ancestry=specification | evidence, original=measurement_pin, exposure=evidence, extra=access_basis,
        )

    def consequence(self, *, table):
        """Strict loss reduction for every allowed state and uncertainty realization."""
        pin = raw_digest(table)
        ancestry = self._inventory_path(pin, "loss_table")
        data = _object(table, {"baseline", "unit", "states"})
        action = _object(self._candidate, {"action"})["action"]
        baseline, states = data["baseline"], data["states"]
        need(all(type(x) is str and x.strip() for x in (baseline, action, data["unit"])) and action != baseline
             and type(states) is dict and 0 < len(states) <= 4096,
             "LOSS_TABLE", "supply distinct actions, loss units and all registered states")
        changes = {}
        for state, losses in states.items():
            need(state.strip() and type(losses) is dict and {action, baseline} <= losses.keys(),
                 "LOSS_TABLE", "every registered state needs both losses")
            old_l, old_h = _band(losses[baseline])
            new_l, new_h = _band(losses[action])
            changes[state] = [old_l - new_h, old_h - new_l]
        adverse = [s for s, (_, high) in changes.items() if high <= 0]
        unresolved = [s for s, (low, high) in changes.items() if low <= 0 < high]
        edge = "CONTRADICT" if adverse else "OPEN" if unresolved else "SUPPORT"
        return self._file(
            "consequence", {"strict_loss_reduction_in_every_state": action, "baseline": baseline,
                            "table": pin}, edge,
            {"loss_reduction": changes, "unit": data["unit"], "adverse": adverse, "ambiguous": unresolved},
            {"SUPPORT": "Strict improvement in every registered state under the adopted loss table.",
             "CONTRADICT": "At least one state precludes strict improvement.",
             "OPEN": "At least one state has insufficient loss separation."}[edge],
            "Unlisted states, realized utility and transfer of the procedure remain open.",
            ancestry=ancestry, original=pin,
        )
