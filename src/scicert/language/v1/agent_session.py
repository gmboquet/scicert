"""Bounded author requests against a single host-selected view and revision."""
from __future__ import annotations

from dataclasses import replace
import re
from time import monotonic_ns

from ...campaign.database import Database
from .ast import LanguageError, export
from .compiler import canonical, decode_json, digest, implementation_identity
from .investigation import Investigation, READS
from .modules import source_digest
from .parser import parse
from .questions import semantic_tree
from .source_review import _SourceReview

REQUEST = "scicert-author-request/1"
RESPONSE = "scicert-author-response/1"
ACTIONS = ("discover", "inspect", "propose", "preview", "outcome")
NAME = re.compile(r"[A-Za-z0-9_.-]{1,96}")
MAX_REQUEST = 96_000
MAX_ANSWER = 2_000_000


def need(condition, code, description):
    if not condition:
        raise LanguageError("AGENT_" + code, description)


def _name(value):
    return type(value) is str and NAME.fullmatch(value) is not None


def _site(root, site):
    """Locate one expression. Return syntax with a hole for a structural comparison."""
    name, split, part = site.partition("#")
    nodes = list(root.declarations)
    for i, node in enumerate(nodes):
        if node.get("name") != name:
            continue
        if node.kind == "let" and not split:
            expression = node["value"]
            nodes[i] = replace(node, fields={**node.fields, "value": None})
            return expression, semantic_tree(tuple(nodes))
        if node.get("category") == "investigation" and split:
            # A host may expose one constitutive law. Neither its constructor,
            # data sources, decision rule nor the assessment are editor ports.
            members = list(node["members"])
            for j, member in enumerate(members):
                call = member["value"]
                if (member["binding"]["name"] != part or call["callee"].kind != "name"
                        or call["callee"]["name"] != "law"):
                    continue
                args = list(call["arguments"])
                if len(args) != 1 or args[0]["name"] != "value":
                    break
                expression = args[0]["value"]
                args[0] = replace(args[0], fields={**args[0].fields, "value": None})
                hole = replace(call, fields={**call.fields, "arguments": tuple(args)})
                members[j] = replace(member, fields={**member.fields, "value": hole})
                nodes[i] = replace(node, fields={**node.fields, "members": tuple(members)})
                return expression, semantic_tree(tuple(nodes))
        if node.get("category") == "question" and split:
            members = list(node["members"])
            for j, member in enumerate(members):
                if member["binding"]["name"] == part and member["role"] in {"alternative", "revision"}:
                    expression = member["value"]
                    members[j] = replace(member, fields={**member.fields, "value": None})
                    nodes[i] = replace(node, fields={**node.fields, "members": tuple(members)})
                    return expression, semantic_tree(tuple(nodes))
    raise LanguageError("AGENT_SITE", "select an approved root binding, proposal or revision expression")


def _interfaces(review):
    need(review.check["status"] in {"TYPED_QUESTIONS", "TYPED_INVESTIGATION", "CHECKED"},
         "TYPING", "the edit must preserve the checked pure or question interface")
    for node in review.nodes.values():
        need(node.kind != "foreign" and (node.kind != "function" or node["effects"] == ("pure",)),
             "EFFECT", "this editable surface accepts only original pure functions")
    shapes = [(q["name"], [(m["name"], m["role"], m["type"]) for m in q["members"]])
              for q in review.check.get("questions", ())]
    graph = review.check.get("investigation", {})
    # A revised law may add existing decision-time parents, e.g. a
    # pressure-dependent permeability. Recompute inherited support and roles
    # in the checker. Only the declared sources and read contract stay fixed.
    interface = {row["name"]: (row["operation"], row["type"], row["local_effect"], row["reads"],
                               row["support"] if row["operation"] == "source" else None)
                 for row in graph.get("nodes", ())}
    return review.types, shapes, interface


def _flat(text, limit):
    return type(text) is str and text.strip() and len(text.encode("utf-8")) <= limit


def _envelope(request, identity, revision, state, *, code=None, result=None, span=None, charged=0):
    return {"format": RESPONSE, "status": state, "request": request, "identity": identity,
            "revision": revision, "code": code, "span": span, "result": result,
            "charge": {"attempt_units": charged, "basis": "unique admitted envelope"},
            "observation_opened": False, "verification_granted": False, "retained": False}


class AgentSession:
    """A trusted host creates this scope. Callers receive only request methods.

    The host owns the path, source, audience, released snapshot, sites and budget.
    Never accept a journal path or release policy inside an agent request.
    """

    def __init__(self, journal, source, dependencies=(), *, sites=(), budget=32,
                 audience="local-author", released=None, before=None, diagnosis=None):
        self._source = source
        self._dependencies = tuple(dependencies)
        if before is not None:
            before = before[0], tuple(before[1])
        self._review = _SourceReview(source, self._dependencies, None)
        self._view = Investigation(source, self._dependencies, audience=audience, released=released, before=before)
        self.revision = self._view.closure
        need(type(budget) is int and 1 <= budget <= 4096 and _name(audience), "LIMIT", "invalid session limits")
        self._budget = budget
        need(type(sites) is tuple and len(sites) <= 128 and all(_flat(x, 512) for x in sites)
             and len(set(sites)) == len(sites), "SITE", "select distinct edit sites")
        self._sites = sites
        if diagnosis is not None:
            from .scientific_diagnostic_proposals import DiagnosisProposalScope

            need(type(diagnosis) is DiagnosisProposalScope, "DIAGNOSIS_SCOPE",
                 "use an independently adopted diagnostic proposal scope")
            diagnosis.bind(parent=self.revision, audience=audience, budget=budget, sites=sites)
        self._diagnosis = diagnosis
        for key in sites:
            _site(self._review.root, key)
        body = {"format": REQUEST, "audience": audience, "revision": self.revision,
                "implementation": digest(dict(implementation_identity())), "sites": sorted(sites),
                "budget": budget, "projection": {
                    "facts": self._view._facts, "points": self._view._points,
                    "comparisons": self._view._comparisons,
                    "costs": self._view._costs, "changes": self._view._changes}}
        if diagnosis is not None:
            body["diagnosis"] = diagnosis.identity
        self.identity = digest(body)
        from pathlib import Path
        path = Path(journal)
        need(str(path) != ":memory:" and not path.is_symlink()
             and (not path.exists() or path.is_file()), "JOURNAL", "use a private regular journal file")
        self._store = Database(path)
        with self._store.transaction() as con:
            con.execute("CREATE TABLE IF NOT EXISTS author_policy (id INTEGER PRIMARY KEY, policy TEXT NOT NULL)")
            con.execute("CREATE TABLE IF NOT EXISTS author_attempt (name TEXT PRIMARY KEY, request TEXT NOT NULL, "
                        "envelope BLOB NOT NULL, answer BLOB NOT NULL, elapsed_ns INTEGER NOT NULL)")
            con.execute("CREATE TABLE IF NOT EXISTS author_refusal (pin TEXT PRIMARY KEY, answer BLOB NOT NULL)")
            con.execute("INSERT OR IGNORE INTO author_policy VALUES (1, ?)", (self.identity,))
            self._guard(con)

    def _guard(self, con):
        need(con.execute("SELECT policy FROM author_policy WHERE id=1").fetchone() == (self.identity,),
             "SCOPE", "use the original host view, revision and budget or a fresh authorized journal")

    def prepare(self, action, request_id, **arguments):
        """Host SDK. No protocol documents, source digests or evidence files to write."""
        return canonical({"format": REQUEST, "session": self.identity, "revision": self.revision,
                          "id": request_id, "action": action, "arguments": arguments})

    def ask(self, action, request_id, **arguments):
        try:
            raw = self.prepare(action, request_id, **arguments)
        except LanguageError:
            # Invalid local wire data never reaches the private view.
            return self.handle(b"")
        return self.handle(raw)

    def _patch(self, args):
        need(set(args) == {"site", "expression", "prediction", "adverse"}
             and args["site"] in self._sites, "SITE", "use an exposed edit site and state a contrary outcome")
        need(_flat(args["expression"], 65536) and _flat(args["prediction"], 2048)
             and _flat(args["adverse"], 2048) and args["prediction"].strip() != args["adverse"].strip(),
             "PREDICTION", "state a bounded expression, predicted effect and a distinct adverse observation")
        old, rest = _site(self._review.root, args["site"])
        start, end = old.span.start, old.span.end
        replacement = args["expression"].encode("utf-8")
        changed = self._source[:start] + replacement + self._source[end:]
        replacement_node, surroundings = _site(parse(changed), args["site"])
        need(rest == surroundings and semantic_tree(old) != semantic_tree(replacement_node)
             and replacement_node.span.start >= start and replacement_node.span.end <= start + len(replacement),
             "SURROUNDINGS", "edit exactly one expression and leave the surrounding study unchanged")
        revised = _SourceReview(changed, self._dependencies, None)
        need(_interfaces(self._review) == _interfaces(revised), "INTERFACE", "preserve all checked interfaces")
        return {"parent": self.revision, "site": args["site"], "span": export(old.span),
                "expression": args["expression"], "prediction": args["prediction"], "adverse": args["adverse"],
                "source": changed.decode("utf-8"), "source_sha256": source_digest(changed),
                "candidate": digest(revised.lock), "tested": False, "accepted": False}

    def _dispatch(self, action, args, con):
        if action == "discover":
            need(not args, "FIELDS", "discovery takes no additional input")
            from .registry import session_metadata

            review = self._review
            return {"editor": session_metadata(), "actions": list(ACTIONS), "reads": list(READS), "editable": list(self._sites),
                    "attempt_limit": self._budget, "request_bytes": MAX_REQUEST, "response_bytes": MAX_ANSWER,
                    "source": self._view.ask(), "inputs": [
                        {"name": key, "type": review.types.get(key), "span": review.symbols[key]["span"]}
                        for key, node in review.nodes.items() if node.kind == "input"],
                    "unknowns": [{"question": q["name"], "name": m["name"], "type": m["type"],
                                  "span": m["span"]} for q in review.check.get("questions", ())
                                 for m in q["members"] if m["role"] == "unknown"],
                    "patch_fields": ["site", "expression", "prediction", "adverse"] if self._diagnosis is None
                    else ["option", "expression"], "external_actions": [], "can_open_evidence": False,
                    **({} if self._diagnosis is None else {"diagnosis": self._diagnosis.view()})}
        if action == "inspect":
            need("operation" in args and set(args) <= {"operation", "target", "field", "site", "start", "end"}
                 and args["operation"] in READS, "ACCESS", "only listed read operations are available")
            return self._view.ask(args["operation"], **{k: v for k,v in args.items() if k != "operation"})
        if action == "propose":
            if self._diagnosis is None:
                return self._patch(args)
            patch, evidence = self._diagnosis.proposal(args)
            result = {"parent": self.revision, "tested": False, "accepted": False, "source": None}
            if patch is not None:
                result = self._patch(patch)
            return {**result, "diagnosis": evidence}
        need(action in {"preview", "outcome"}, "CAPABILITY", "unknown or unauthorized operation")
        need(set(args) == {"prior"} and _name(args["prior"]), "FIELDS", "select an earlier attempt by id")
        previous = con.execute("SELECT answer FROM author_attempt WHERE name=?", (args["prior"],)).fetchone()
        need(previous is not None, "ACCESS", "no such visible attempt in this session")
        row = decode_json(previous[0])
        if action == "outcome":
            prior_result = row["result"]
            return {"attempt": row["identity"], "status": row["status"], "code": row["code"],
                    "original_charge": row["charge"], "scoped_result": prior_result if row["status"] == "PROPOSED"
                    or (type(prior_result) is dict and prior_result.get("operation") in READS) else None,
                    "measured_improvement": False}
        need(row["status"] == "PROPOSED" and row["revision"] == self.revision,
             "STALE", "select a proposal against this revision")
        if row["result"]["source"] is None:
            return {"planned_observation": row["result"]["diagnosis"], "evaluation_authorized": False}
        return self._view.preview(row["result"]["source"].encode("utf-8"))

    def handle(self, raw):
        from .author_effort import MEASURING
        answer = self._answer(raw)
        meter = MEASURING.get()
        if meter is not None:
            receipt = digest(answer)
            meter.attempt("agent", answer["identity"], receipt)
            if answer["status"] == "REFUSED":
                meter.notice("failed_call", receipt)
            if answer["status"] == "PROPOSED":
                meter.notice("proposal", receipt)
        return answer

    def _answer(self, raw):
        """One transaction per bounded pure operation. No external effects to replay."""
        need(type(raw) is bytes, "WIRE", "transport requires bytes")
        bounded = len(raw) <= MAX_REQUEST
        pin = source_digest(raw) if bounded else digest({"oversized": len(raw), "prefix": source_digest(raw[:1024])})
        with self._store.transaction() as con:
            self._guard(con)

            def reject(code):
                response = _envelope(None, pin, self.revision, "REFUSED", code=code)
                # Keep the journal itself finite under unsolicited ingress.
                if con.execute("SELECT count(*) FROM author_refusal").fetchone()[0] < self._budget + 64:
                    con.execute("INSERT OR IGNORE INTO author_refusal VALUES (?, ?)", (pin, canonical(response)))
                return response

            if not bounded:
                return reject("AGENT_SIZE")
            try:
                value = decode_json(raw)
            except LanguageError:
                return reject("AGENT_WIRE")
            if (type(value) is not dict or set(value) != {"format", "id", "session", "revision", "action", "arguments"}
                    or value["format"] != REQUEST or not _name(value["id"]) or type(value["arguments"]) is not dict
                    or type(value["action"]) is not str):
                return reject("AGENT_WIRE")
            pin = digest(value)
            if value["revision"] != self.revision:
                return reject("AGENT_STALE")
            if value["session"] != self.identity:
                return reject("AGENT_ACCESS")
            key = value["id"]
            old = con.execute("SELECT request, answer FROM author_attempt WHERE name=?", (key,)).fetchone()
            diagnostic_view = self._diagnosis is not None and value["action"] in ("discover", "propose", "preview", "outcome")
            if old:
                if old[0] != pin:
                    return reject("AGENT_ID_CONFLICT")
                if diagnostic_view:
                    try:
                        self._diagnosis.check()
                    except LanguageError as error:
                        return reject(error.code)
                return decode_json(old[1])
            if con.execute("SELECT count(*) FROM author_attempt").fetchone()[0] >= self._budget:
                return reject("AGENT_EXHAUSTED")
            start = monotonic_ns()
            try:
                if diagnostic_view and value["action"] in ("preview", "outcome"):
                    self._diagnosis.check()
                result = self._dispatch(value["action"], value["arguments"], con)
                if diagnostic_view:
                    self._diagnosis.check()
                state = "PROPOSED" if value["action"] == "propose" else "REPORTED"
                record = _envelope(key, pin, self.revision, state, result=result, charged=1)
                need(len(canonical(record)) <= MAX_ANSWER, "OUTPUT_LIMIT", "narrow the query")
            except LanguageError as error:
                record = _envelope(key, pin, self.revision, "REFUSED", code=error.code,
                                   span=export(error.span), charged=1)
            con.execute("INSERT INTO author_attempt VALUES (?, ?, ?, ?, ?)",
                        (key, pin, canonical(value), canonical(record), monotonic_ns()-start))
            return record

    def accounting(self):
        with self._store.read_transaction() as con:
            self._guard(con)
            count, elapsed = con.execute("SELECT count(*), coalesce(sum(elapsed_ns),0) FROM author_attempt").fetchone()
            return {"session": self.identity, "attempt_units": count, "limit": self._budget,
                    "local_service_ns": elapsed, "remaining": self._budget-count,
                    "refusals_before_admission": con.execute("SELECT count(*) FROM author_refusal").fetchone()[0]}
