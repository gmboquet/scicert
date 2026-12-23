"""Frozen, typed editing of one SciCert binding by a source-defined proposer."""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace
import re

from ...core.codec import raw_digest
from .ast import LanguageError
from .compiler import canonical, compile_source, decode_json, decode_value, digest, run_source
from .parser import parse
from .questions import semantic_tree
from .runtime import Limits


def demand(condition, code, reason):
    if not condition:
        raise LanguageError("EDIT_" + code, reason)


def pin(value):
    demand(type(value) is str and re.fullmatch("sha256:[0-9a-f]{64}", value),
           "IDENTITY", "expected an original content identity")
    return value


@dataclass(frozen=True)
class Program:
    """Content shared by independent clones. Parentage belongs to the transition."""

    role: str
    source: bytes
    dependencies: tuple[bytes, ...] = ()
    memory: bytes = b"{}"

    def __post_init__(self):
        demand(self.role in ("editor", "solver", "artifact", "scientific-model", "evidence-model") and type(self.source) is bytes
               and type(self.dependencies) is tuple and all(type(v) is bytes for v in self.dependencies),
               "PROGRAM", "select original program and dependencies")
        demand(type(decode_json(self.memory)) is dict, "MEMORY", "expected named memory inputs")

    @property
    def manifest(self):
        return {"format": "scicert-edit-program/1", "role": self.role, "code": raw_digest(self.source),
                "library": [raw_digest(v) for v in self.dependencies], "memory": raw_digest(self.memory)}

    @property
    def identity(self):
        return digest(self.manifest)

    def checked_study(self):
        """Bind both phases. An editor cannot add inputs, memory or equation originals."""
        from .scientific_proposals import evidence_study
        from .studies.evidence_program import lower_study, selected_sources

        demand(self.role == "evidence-model" and not decode_json(self.memory),
               "PROFILE", "Use an evidence study with no editor memory")
        root = parse(self.source)
        study = evidence_study(root)
        demand(study is not None, "PROFILE", "Select one evidence study")
        demand(selected_sources(root, self.dependencies) == self.dependencies,
               "SOURCE", "Bind the complete staged source closure")
        return root, lower_study(root, study, dependencies=self.dependencies, editable=True)

    def checked(self, *, phase=None):
        """Type the selected interface. Only explicit assessment exposes later inputs."""
        if self.role == "evidence-model":
            demand(phase is None or phase in ("prediction", "assessment"),
                   "PHASE", "Select prediction or assessment for an evidence study")
            root, study = self.checked_study()
            selected = study.evaluator if phase == "assessment" else study.predictor
            return root, selected[1]
        demand(phase is None, "PHASE", "Only an evidence study has separate checking phases")
        root = parse(self.source)
        scientific = self.role == "scientific-model"
        if scientific:
            from .scientific_study_graph import selected_study

            demand(selected_study(root) is not None, "PROFILE", "select an ordinary scientific-rsi study")
        for module in (root, *(parse(raw) for raw in self.dependencies)):
            for node in module.declarations:
                forbidden = (node.kind == "foreign" or node.kind == "scientific" and not (scientific and module is root)
                             or node.kind == "function" and node["effects"] != ("pure",))
                if forbidden:
                    raise LanguageError("EDIT_EFFECT", "Use pure code and declare any scientific graph in its model root",
                                        node.span)
        result = compile_source(self.source, self.dependencies)
        if scientific:
            from .scientific_study_graph import FORMAT

            demand(result.get("scientific", {}).get("format") == FORMAT, "PROFILE",
                   "the model half must lower to the ordinary scientific study graph")
        demand(set(decode_json(self.memory)) <= result["inputs"].keys(),
               "MEMORY", "memory must bind declared inputs")
        return root, result


@dataclass(frozen=True)
class EditPolicy:
    """Host-adopted commitments. No field here is a patch site."""

    comparison: str
    task: str
    judge: str
    verifier: str
    retention: str
    custody: str
    budget: str
    tools: str
    instructions: str
    sites: tuple[str, ...]
    limits: Limits

    def __post_init__(self):
        for value in (self.comparison, self.task, self.judge, self.verifier, self.retention,
                      self.custody, self.budget, self.tools, self.instructions):
            pin(value)
        demand(type(self.sites) is tuple and 0 < len(self.sites) <= 128
               and all(type(name) is str and re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", name) for name in self.sites)
               and len(set(self.sites)) == len(self.sites) and type(self.limits) is Limits,
               "POLICY", "declare unique editable binding names and exact runtime limits")

    @property
    def manifest(self):
        return {**asdict(self), "format": "scicert-edit-policy/1", "sites": sorted(self.sites)}

    @property
    def identity(self):
        return digest(self.manifest)


def _site(root, name):
    for node in root.declarations:
        if node.kind == "let" and node["name"] == name:
            return node["value"]
    raise LanguageError("EDIT_SITE", "the selected original has no such editable let binding")


def _surroundings(root, name):
    # Leave a hole at exactly one expression. No new declarations, changes
    # to existing annotations or consumed suffixes may survive reparsing.
    return semantic_tree(tuple(
        replace(n, fields={**n.fields, "value": None})
        if n.kind == "let" and n["name"] == name else n for n in root.declarations
    ))


def _edit_interface(target):
    if target.role == "evidence-model":
        root, lowered = target.checked_study()
        programs = (lowered.predictor[1], lowered.evaluator[1])
    else:
        root, program = target.checked()
        programs = (program,)
    return root, tuple((program["bindings"], program["inputs"]) for program in programs)


def _apply_expression(target, site, expression):
    """Replay the same immutable one-expression change for preview and host adoption."""
    root, before = _edit_interface(target)
    if target.role == "evidence-model":
        from .scientific_proposals import evidence_site

        demand(site == evidence_site(root), "SITE", "Change only the declared prediction switch")
    old = _site(root, site)
    start, end = old.span.start, old.span.end
    raw = expression.encode("utf-8")
    demand(0 < len(raw) <= 65536, "SIZE", "missing or oversized replacement expression")
    child = replace(target, source=target.source[:start] + raw + target.source[end:])
    updated, after = _edit_interface(child)
    new = _site(updated, site)
    demand(_surroundings(root, site) == _surroundings(updated, site) and before == after,
           "INTERFACE", "patch changes the surrounding program or a binding type")
    demand(semantic_tree(old) != semantic_tree(new), "UNCHANGED", "no change to the selected expression")
    return child


@dataclass(frozen=True)
class Patch:
    target: str
    policy: str
    site: str
    expression: str

    @classmethod
    def decode(cls, value):
        demand(type(value) is dict and value.get("kind") == "record" and value.get("type") == "Edit",
               "OUTPUT", "return an Edit record")
        fields = value["fields"]
        demand(set(fields) == {"target", "policy", "site", "expression"}
               and all(fields[key]["kind"] == "string" for key in ("target", "policy", "site")),
               "OUTPUT", "Edit requires target, policy and site strings plus an expression")
        replacement = fields["expression"]
        expression = replacement["value"] if replacement["kind"] == "string" else None
        if replacement["kind"] == "number" and replacement["value"].endswith("/1"):
            expression = replacement["value"][:-2]
        demand(expression is not None, "OUTPUT", "expected expression text or an exact integer")
        return cls(*(fields[key]["value"] for key in ("target", "policy", "site")), expression)

    @property
    def identity(self):
        return digest({"format": "scicert-source-edit/1", **asdict(self)})

    def apply(self, target, policy):
        demand(self.target == target.identity, "TARGET", "patch names a different original")
        demand(self.policy == policy.identity, "POLICY", "patch changes the frozen policy")
        demand(self.site in policy.sites, "SITE", "binding is outside the adopted edit sites")
        return _apply_expression(target, self.site, self.expression)


def invoke_editor(editor, target, policy, material, *, _meter=None):
    """Run the actual retained bytes. The caller cannot choose output or override memory."""
    demand(editor.role == "editor", "PROPOSER", "proposals require a source editor")
    feedback, state = decode_json(material), decode_json(editor.memory)
    reserved = {"edit_target": target.identity, "edit_policy": policy.identity}
    demand(type(feedback) is dict and not feedback.keys() & state.keys()
           and not reserved.keys() & (feedback.keys() | state.keys()),
           "INPUTS", "development inputs cannot replace the active editor's state or target")
    inputs = {k: decode_value(v) for k, v in {**state, **feedback, **reserved}.items()}
    return run_source(editor.source, dependencies=editor.dependencies, inputs=inputs,
                      limits=policy.limits, _meter=_meter)


@dataclass(frozen=True)
class Proposal:
    """Retain failed attempts as well as the original output and derived child."""

    request: str
    producer: str
    target: str
    policy: str
    execution: bytes | None
    patch: Patch | None
    candidate: Program | None
    status: str

    @property
    def manifest(self):
        return {"format": "scicert-proposal/1", "request": self.request,
                "producer": self.producer, "target": self.target, "policy": self.policy,
                "receipt": raw_digest(self.execution) if self.execution is not None else None,
                "patch": self.patch.identity if self.patch else None,
                "candidate": self.candidate.identity if self.candidate else None, "status": self.status}

    @property
    def identity(self):
        return digest(self.manifest)


def propose(request, editor, target, policy, material, *, _meter=None):
    """Only successful, independently retyped source outputs are eligible for retention."""
    if _meter is not None:
        _meter.clear()  # A refusal before the evaluator starts has no runtime ticks.
    execution = patch = candidate = None
    try:
        receipt = invoke_editor(editor, target, policy, material, _meter=_meter)
        execution = canonical(receipt)
        status = receipt["outcome"]
        if status == "SUCCESS":
            patch = Patch.decode(receipt["value"])
            candidate = patch.apply(target, policy)
            status = "PROPOSED"
    except LanguageError as error:
        status = error.code
    return Proposal(request, editor.identity, target.identity, policy.identity,
                    execution, patch, candidate, status)
