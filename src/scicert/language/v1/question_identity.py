"""Semantic identities for questions, independent of locations and import spellings."""
from __future__ import annotations

from collections import ChainMap
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
import re

from .ast import LanguageError, Node
from .compiler import digest
from .exact_wire import format_rational
from .modules import _Linker
from .types import unit_info


def _key(kind, **fields):
    return digest({"format": "scicert-question-identity/1", "kind": kind, **fields})


def _normalize(value):
    """Use exact base quantities. Strings, conversion operations and type kinds stay explicit."""
    if isinstance(value, Node):
        if value.kind == "quantity":
            dimension, scale = unit_info(value["unit"])
            magnitude = format_rational(Fraction(value["text"]) * scale)
            return {"quantity": magnitude, "dimension": list(dimension)}
        if value.kind == "number":
            literal = value["text"]
            kind = "Integer" if literal.isdigit() else "Rational"
            return {"number": format_rational(Fraction(literal)), "type": kind}
        if value.kind == "type" and value["name"] == "Quantity":
            dimension, _ = unit_info(value["args"][0])
            return {"quantity_dimension": list(dimension), "nominal": _normalize(value["args"][1:])}
        return {"kind": value.kind, "fields": _normalize(value.fields)}
    if isinstance(value, Mapping):
        return {key: _normalize(item) for key, item in value.items()}
    if isinstance(value, tuple):
        return [_normalize(item) for item in value]
    return value


class _References(_Linker):
    """Reuse the linker's lexical scopes. Never substitute matching string literals."""

    def __init__(self, module, symbols):
        self.local = {}
        self.used = set()
        super().__init__(module, ChainMap(self.local, symbols), {}, {})

    def reference(self, name, locals, node):
        resolved = super().reference(name, locals, node)
        root = resolved.partition(".")[0]
        if root.startswith("$global"):
            self.used.add(root)
        return resolved


class Context:
    """One dependency index for all questions in the resolved module."""

    def __init__(self, resolution):
        self.module = resolution.module
        lock = resolution.lock
        self.root = {"name": self.module.name, "version": self.module.version,
                     "language": self.module.language}
        # Linked names contain original-byte hashes. Replace them with the
        # public module, version and exported name before hashing definitions.
        self.symbols = {
            origin["linked_name"]: "$global" + _key(
                "symbol", module=origin["module"], version=origin["version"],
                name=origin["original_name"])
            for origin in lock["symbols"] if origin["kind"] != "scientific"
        }
        self.interfaces = sorted({
            edge["package_interface_sha256"] for module in lock["modules"]
            for edge in module["imports"] if "package_interface_sha256" in edge
        })
        linker = _References(self.module, self.symbols)
        self.helpers = {}
        for decl in self.module.declarations:
            if decl.kind == "scientific":
                continue
            linker.used.clear()
            linked = linker.declaration(decl)
            self.helpers[linked["name"]] = (digest(_normalize(linked)), frozenset(linker.used))

    def closure(self, references):
        pending = list(references)
        helpers = {}
        while pending:
            symbol = pending.pop()
            if symbol not in helpers:
                definition, used = self.helpers[symbol]
                helpers[symbol] = definition
                pending.extend(used)
        return helpers

    def identities(self, block, budgets):
        # Distinct ordinal spaces keep an added revision from shifting the
        # question's binders. Resource names are public, never alpha-renamed.
        linker = _References(self.module, self.symbols)
        groups = {"question": [], "evaluator": [], "procedure": []}
        uses = {key: set() for key in groups}
        predictions = {}
        for member in block["members"]:
            role, name = member["role"], member["binding"]["name"]
            if role == "budget":
                continue
            group = ("procedure" if role == "revision" else
                     "evaluator" if role in {"progress", "evidence", "distinguish"} else "question")
            item = {"role": role}
            linker.used.clear()
            if "type" in member.fields:
                item["type"] = _normalize(linker.annotation(member["type"]))
            if "value" in member.fields:
                item["expression"] = _normalize(linker.expression(member["value"]))
            if "target" in member.fields:
                item["target"] = linker.local[member["target"]["name"]]
            if role == "evidence":
                item["route"] = member["route"]
                item["given"] = sorted(linker.local[ref["name"]] for ref in member.get("given", ()))
            if role == "distinguish":
                item["pair"] = [linker.local[ref["name"]] for ref in member["pair"]]
            if role == "alternative":
                predictions[name] = item["expression"]
            linker.local[name] = f"${group}{len(groups[group])}"
            groups[group].append(item)
            uses[group].update(linker.used)

        result = {}
        for kind, members in groups.items():
            result[kind + "_identity"] = _key(
                kind, module=self.root, name=block["name"], members=members,
                helpers=self.closure(uses[kind]), interfaces=self.interfaces,
            )
        result["budget_identity"] = _key("budget", limits={"observations": 0, **budgets})
        result["comparison_identity"] = _key(
            "comparison", question=result["question_identity"], evaluator=result["evaluator_identity"],
            budget=result["budget_identity"],
        )
        return result, predictions


def _pin(value):
    if type(value) is not str or re.fullmatch(r"sha256:[0-9a-f]{64}", value) is None:
        raise LanguageError("QUESTION_IDENTITY", "expected a SHA-256 content identity")
    return value


@dataclass(frozen=True)
class Attempt:
    """Names for a single trial. These identifiers grant no access or credit."""

    comparison: str
    procedure: str
    candidate: str
    identity: str

    @classmethod
    def bind(cls, question, *, content, custody, ledger, ordinal):
        """Bind a candidate to an immutable problem, pre-attempt exposure and cost history."""
        if type(ordinal) is not int or not 0 <= ordinal < 2**63:
            raise LanguageError("QUESTION_ATTEMPT", "expected a nonnegative attempt index")
        comparison = _pin(question["comparison_identity"])
        procedure = _pin(question["procedure_identity"])
        candidate = _key("candidate", comparison=comparison, content=_pin(content))
        identity = _key("attempt", comparison=comparison, procedure=procedure, candidate=candidate,
                        custody=_pin(custody), prior_ledger=_pin(ledger), ordinal=ordinal)
        return cls(comparison, procedure, candidate, identity)

    def evidence(self, *, original, source, authority):
        """Address an observation or proof for this attempt, preserving its exact producer."""
        return _key("evidence", attempt=self.identity, original=_pin(original),
                    source=_pin(source), authority=_pin(authority))

    def require_comparison(self, question):
        if self.comparison != _pin(question["comparison_identity"]):
            raise LanguageError("QUESTION_COMPARISON", "result belongs to a different comparison")
