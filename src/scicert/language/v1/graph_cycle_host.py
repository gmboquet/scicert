"""Private evaluator for complete, preselected populations of paired forecasts.

Only the host possesses the live clock, journals, signed originals and private
outputs. Calling the scenario API never constructs this object.
"""
from scicert.campaign.input_custody import CustodyJournal
from scicert.core.errors import VerificationError, require

from . import compiler, graph_cycle, graph_prospective, graph_scoring
from .ast import LanguageError
from .graph_cycle_store import CycleStore
from .graph_inference import _rows
from .graph_registration import check_opportunities, review_registration
from .graph_runtime import _reads, _seal
from .investigation_access import PRIVATE


def _lineage(inventory, held):
    pins = set()
    for key, slot in inventory._slots.items():
        if (slot["use"] in PRIVATE) == held:
            asset = inventory._assets[key]
            pins.update(asset.lineage())
            if asset.location:
                pins.add(asset.location)
    return pins


def _population(reg, items):
    members = []
    for key, item in items.items():
        manifest = item.manifest()
        by_stage = {True: {}, False: {}}
        for slot, data in item._slots.items():
            by_stage[data["use"] in PRIVATE][slot] = manifest["originals"][slot]
        ancestry = _lineage(item, False) | _lineage(item, True)
        members.append({"member": key, "information": compiler.digest({"prediction": by_stage[False]}),
                        "evidence": compiler.digest({"held": by_stage[True]}),
                        "ancestry": sorted(ancestry | {key})})
    req = reg["request"]
    return {"question": req["comparison"], "policy": req["policy_identity"],
            "registration": reg["identity"], "issue_utc_s": reg["issue_utc_s"], "members": members}


def _refused(procedure, limits, failure):
    # Recovery cannot reconstruct unobserved CPU work. Never credit an
    # interrupted reservation with free capacity or report it as measured.
    return _seal({"procedure": procedure, "status": "REFUSED", "failure": failure,
                  "cost": {**limits, "attempts": 1, "memory": limits["memory_limit"],
                           "work": limits["limit"], "accounting": "reserved_upper_bound"}})


def _summarize(member, issue, score, procedures, limits):
    pair = issue["pair"]
    arms = {}
    for name, rule in procedures.items():
        if pair is None:
            arm = _refused(rule, limits, issue["failure"])
        else:
            arm = pair["arms"][name]
        arms[name] = {k: arm[k] for k in ("identity", "procedure", "status", "cost", "prediction_inputs")
                      if k in arm}
        arms[name]["route_within"] = arm.get("route", {}).get("within")
    changed = bool(pair and pair["edit"] and pair["edit"]["effect"] == "CHANGED")
    status, verdict = score["status"], score["verdict"]
    if status == "PAIRED" and not changed and verdict != "TIED":
        status, verdict = "INCONCLUSIVE", "UNRESOLVED"
    return {**member, "arms": arms, "seal": issue["seal"], "assessment": score.get("identity"),
            "exposed": any(record.get("failure") == "CYCLE_EXPOSED" for record in (issue, score)),
            "failure": issue["failure"] or score.get("failure"), "changed": changed,
            "status": status, "verdict": verdict, "route_established": False}


class CycleHost:
    """Supply fresh registration options and the last independently retained store head on restart."""

    def __init__(self, source, binding, *, store, clock, inventories, registration, retain_head=None):
        require(retain_head is None or callable(retain_head), "CYCLE_HOST")
        self.retain_head = retain_head
        require(type(store) is CycleStore and callable(clock), "CYCLE_HOST")
        self.source, self.binding, self.store, self.clock = source, binding, store, clock
        self.options = dict(registration)
        self.options.pop("now", None)
        self.deps, self.plan, self.row = graph_cycle.prepare(source, self.options.get("dependencies", ()), binding)
        self.options["dependencies"] = self.deps
        self.rows = _rows(self.plan["graph"])
        self.items = check_opportunities(self._review(), inventories)
        fields = self.row["fields"]
        run, change = self.rows[fields["run"]], self.rows[fields["change"]]["fields"]
        timeline, = [self.rows[k]["measurement"] for k in run["simulation"]["members"]
                     if self.rows[k]["operation"] == "timeline"]
        self.deadline = timeline["issue_utc_s"] + timeline["reserve_s"]
        self.limits = {"limit": min(fields["work"], run["fields"]["work"]),
                       "memory_limit": fields["memory"], "slots": change["slots"] * change["rounds"]}

    def _review(self):
        return review_registration(self.source, self.binding, **self.options, now=self.clock())

    def register(self, *, expected_head):
        reg = self._review()
        check_opportunities(reg, self.items)
        require(self.clock() < reg["issue_utc_s"], "CYCLE_LATE_REGISTRATION")
        return self.store.register(reg, expected_head=expected_head)

    def _state(self, expected_head):
        reg = self._review()
        check_opportunities(reg, self.items)
        state = self.store.snapshot(reg["trial"], expected_head=expected_head)
        require(state["identity"] == reg["identity"] and state["members"] == reg["members"],
                "CYCLE_REGISTRATION_CHANGED")
        return reg, state

    def population(self, *, expected_head):
        reg, state = self._state(expected_head)
        require(not state["issue"] and state["pending"] is None
                and self.clock() < reg["issue_utc_s"], "CYCLE_LATE_POPULATION")
        return _population(reg, self.items)

    def _reserve(self, member, phase, expected_head, *, acquisition=None):
        reg, state = self._state(expected_head)
        require(state["next"] == {"member": member, "phase": phase}, "CYCLE_ORDER")
        now = self.clock()
        require(now >= reg["issue_utc_s"] and all(now >= item.get("completed_at", 0)
                for key in ("issue", "assessment") for item in state[key].values()), "CYCLE_CLOCK")
        head = self.store.reserve(reg["trial"], member, phase, expected_head=expected_head, acquisition=acquisition)
        if self.retain_head is not None:
            # No physical contact until the independent anchor has been saved.
            self.retain_head(head)
        return reg, state, now, head

    def _access(self, member, access, *, issue, completion=None):
        require(access is not None, "CYCLE_MISSING")
        request = dict(access)
        journal = request["journal"]
        require(type(journal) is CustodyJournal, "CYCLE_ACCESS")
        head, seen, revoked = journal.snapshot()
        require(request["expected_head"] == head, "CUSTODY_STALE_HISTORY")
        request["exposed"] = tuple(request["exposed"])
        held = _lineage(self.items[member], True)
        if completion is not None:
            from .investigation_access import InvestigationInputs
            require(type(completion) is InvestigationInputs, "PROSPECTIVE_TYPE")
            held.update(_lineage(completion, True))
        predictors = set().union(*(_lineage(item, False) for item in self.items.values()))
        if issue:
            held = set().union(*(_lineage(item, True) for item in self.items.values()))
        require(held.isdisjoint(seen | predictors | set(request["exposed"])), "CYCLE_EXPOSED")
        require(revoked.isdisjoint(held | predictors | {member}), "CUSTODY_REVOKED")
        return {**request, "clock": self.clock, "trust": self.options["trust"], "max_age": self.options["max_age"]}

    def issue(self, member, *, access, expected_head):
        reg, _, started, head = self._reserve(member, "issue", expected_head)
        readers = []
        item = self.items[member]
        result = {"member": member, "status": "UNAVAILABLE", "pair": None, "seal": None,
                  "failure": None, "started_at": started}
        try:
            require(started <= self.deadline, "CYCLE_LATE_ISSUE")
            access = self._access(member, access, issue=True)
            journal = access["journal"]
            pair = graph_cycle.issue_pair(self.source, self.deps, self.plan, self.row, inventory=item,
                                          access=access, registration=reg, journal=readers)
            result["pair"] = pair
            require(pair["status"] != "ROLLBACK", "CYCLE_REFUSED")
            reads = _reads(readers)
            require(reads and self._review()["identity"] == reg["identity"], "CYCLE_PREDICTION")
            current, _, revoked = journal.snapshot()
            require(current == reads[-1]["custody"]["access_head"] and all(
                revoked.isdisjoint(r["custody"]["basis"]) for r in reads), "CYCLE_CUSTODY")
            candidate = compiler.canonical(pair)
            seal = item.seal(candidate, journal=journal, clock=self.clock, expected_head=current)
            result["seal"] = seal
            stage = reg["request"]["stage"]
            body, _ = item.release_statement(candidate, seal=seal, stage=stage, journal=journal)
            _, _, selected = graph_scoring._selection(self.plan["graph"], self.rows, self.row, stage)
            graph_scoring._issued(self.rows, selected, item, body["sealed_at"])
            require(body["sealed_at"] >= max(started, reads[-1]["custody"]["checked_at"]), "CYCLE_CLOCK")
            result.update(status="ISSUED", sealed_at=body["sealed_at"])
        except (LanguageError, VerificationError, KeyError, TypeError, ValueError, OSError) as error:
            result["failure"] = getattr(error, "code", "CYCLE_ACCESS")
        result.update(reads=_reads(readers), completed_at=self.clock())
        return self.store.finish(reg["trial"], member, "issue", result, expected_head=head)

    def _readings(self, stage):
        _, _, selected = graph_scoring._selection(self.plan["graph"], self.rows, self.row, stage)
        return {source["fields"]["asset"] for _, source, _ in selected.values()}

    def release_statement(self, member, *, journal, expected_head, completion=None):
        reg, state = self._state(expected_head)
        require(len(state["issue"]) == len(state["members"]) and member in self.items
                and member not in state["assessment"] and state["pending"] is None, "CYCLE_ORDER")
        issue = state["issue"][member]
        require(issue["status"] == "ISSUED", "CYCLE_UNAVAILABLE")
        stage = reg["request"]["stage"]
        return graph_prospective.release_statement(
            self.items[member], compiler.canonical(issue["pair"]), seal=issue["seal"], stage=stage,
            journal=journal, completion=completion, selected=self._readings(stage), now=self.clock())

    def assess(self, member, *, access, authorization, expected_head, completion=None):
        from .investigation_access import InvestigationInputs
        acquisition = None
        acquired = []
        if type(completion) is InvestigationInputs:
            stage = self.row["cycle"]["stage"]
            slots = self._readings(stage)
            if slots <= graph_prospective._slots(completion, stage):
                acquired = graph_prospective.realized(completion, stage, slots)
            acquisition = {"completion": completion.identity, "acquired": acquired}
        reg, state, started, head = self._reserve(member, "assessment", expected_head, acquisition=acquisition)
        item, issue = self.items[member], state["issue"][member]
        score = None
        try:
            require(issue["status"] == "ISSUED", "CYCLE_UNAVAILABLE")
            if completion is not None:
                require(acquisition is not None and acquired, "PROSPECTIVE_TYPE")
            # A custodian may use separate physical journals. Check every
            # previously attempted selection and the rest of the frozen roster.
            prior = set()
            for other, record in state["assessment"].items():
                prior.update(record.get("acquired", ()))
            for other, frozen in self.items.items():
                if other != member:
                    prior.update(_lineage(frozen, True))
            require(prior.isdisjoint(acquired), "CYCLE_EXPOSED")
            access = self._access(member, access, issue=False, completion=completion)
            require(authorization is not None and authorization["issued_at"] >= max(
                row.get("completed_at", 0) for row in state["issue"].values()), "CYCLE_EARLY_RELEASE")
            score = graph_scoring.assess_pair(
                self.plan["graph"], self.rows, self.row, issue["pair"], inventory=item, seal=issue["seal"],
                stage=reg["request"]["stage"], authorization=authorization, access=access, completion=completion)
            require(self._review()["identity"] == reg["identity"], "CYCLE_REGISTRATION_CHANGED")
            result = {"member": member, "seal": issue["seal"], "score": score,
                      **{k: score[k] for k in ("status", "verdict", "failure")}}
        except (LanguageError, VerificationError, KeyError, TypeError, ValueError, OSError) as error:
            result = {"member": member, "seal": issue["seal"], "score": score, "status": "UNAVAILABLE",
                      "verdict": "UNRESOLVED", "failure": getattr(error, "code", "CYCLE_ACCESS")}
        if acquisition is not None:
            result.update(acquisition)
        result.update(started_at=started, completed_at=self.clock())
        return self.store.finish(reg["trial"], member, "assessment", _seal(result), expected_head=head)

    def recover(self, *, reason, expected_head):
        reg, state = self._state(expected_head)
        slot = state["pending"]
        require(slot is not None, "CYCLE_PENDING")
        now = self.clock()
        require(now >= reg["issue_utc_s"] and all(now >= record["completed_at"]
                for phase in ("issue", "assessment") for record in state[phase].values()), "CYCLE_CLOCK")
        return self.store.recover(reg["trial"], **slot, reason=reason, expected_head=expected_head, completed_at=now)

    def report(self, *, expected_head):
        """Reduce sealed scores only after every slot is terminal. Never update the authoring state."""
        reg, state = self._state(expected_head)
        require(state["complete"], "CYCLE_INCOMPLETE")
        population = _population(reg, self.items)
        procedures = reg["request"]["procedures"]
        members = []
        for member in population["members"]:
            key = member["member"]
            issue, score = state["issue"][key], state["assessment"][key]
            entry = _summarize(member, issue, score, procedures, self.limits)
            stage = reg["request"]["stage"]
            if graph_prospective.waiting(self.items[key], stage).intersection(self._readings(stage)):
                entry["realized_ancestry"] = score.get("acquired", [])
            members.append(entry)
        require(all("completed_at" in record for phase in ("issue", "assessment")
                    for record in state[phase].values()), "CYCLE_CLOCK")
        completed = max(record["completed_at"]
                        for group in ("issue", "assessment") for record in state[group].values())
        require(reg["issue_utc_s"] <= completed <= self.clock(), "CYCLE_CLOCK")
        return _seal({**population, "format": "scicert-private-cycle/1", "members": members,
                      "trial": reg["trial"], "procedures": procedures, "selected_at": reg["issued_at"],
                      "completed_at": completed, "head": expected_head,
                      "exposed": any(m["exposed"] for m in members),
                      "scope": "reported measurement comparison on the selected support",
                      "feedback_authorized": False, "risk_established": False, "promotion": False})
