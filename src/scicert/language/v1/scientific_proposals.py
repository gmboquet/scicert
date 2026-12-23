"""One source, isolated model and strategy, finite changes, no agent-written code."""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import asdict, dataclass
from fractions import Fraction as Q
from itertools import islice

from ...campaign.resources import label, natural
from ...core.codec import raw_digest
from .ast import LanguageError, Span, export
from .compiler import canonical, decode_json, digest, implementation_identity, invoke_compiled
from .edits import EditPolicy, Patch, Program, _apply_expression, _site, demand
from .parser import parse
from .runtime import Limits, RecordValue
from .scientific_study_graph import selected_study
from .types import BOOL, INTEGER, STRING, array_type

PROFILE = "bounded-science/1"
HEADER = b'language "1.0";\nmodule rsi.selection.policy version "1";\n'
KINDS = ("refinement", "parameter", "state", "closure", "process", "observation", "warning", "procedure")
LIMITS = Limits(max_steps=20000, max_depth=48, max_elements=4096, max_bits=4096,
                max_calls=1024, max_trace_events=20000)


@dataclass(frozen=True)
class Option:
    node: str
    kind: str
    value: int
    component: str
    alternative: str

    def __post_init__(self):
        demand(label(self.node) and label(self.component) and label(self.alternative)
               and self.kind in KINDS and natural(self.value), "OPTION", "invalid change specification")


def _partition(root, markers):
    names = [n["name"] for n in root.declarations if n.get("name")]
    demand(len(names) == len(set(names)), "DUPLICATE", "use distinct model and procedure names")
    demand(len(markers) == 1 and markers[0]["value"].kind == "string"
           and markers[0]["value"]["value"] == PROFILE, "BOUNDARY", "mark the isolated policy")
    pos = markers[0].span.start
    for node in root.declarations:
        if node.span.start >= pos and node.kind in {"scientific", "foreign", "input", "import"}:
            raise LanguageError("EDIT_EFFECT", "Keep the proposal procedure self-contained and pure", node.span)
    return root.source[:pos], root.source[pos:]


def _markers(root):
    return [n for n in root.declarations if n.kind == "let" and n["name"] == "proposal_control"]


def evidence_study(root):
    """Select a single evidence charter before granting an edit site."""
    from .studies.evidence_program import selected

    study = selected(root)
    if study is not None:
        demand(sum(d.get("category") == "study" for d in root.declarations) == 1,
               "PROFILE", "Select one evidence study")
    return study


def evidence_site(root):
    study = evidence_study(root)
    demand(study is not None, "PROFILE", "Select an evidence study")
    fields = [p["value"] for p in study["members"] if p.kind == "property" and p["name"] == "edit"]
    demand(len(fields) == 1 and fields[0].kind == "string", "SITE", "Declare the editable prediction switch")
    return fields[0]["value"]


def study_model_source(source, *, root=None):
    """Take the same model half at the ordinary study ingress, without invoking the procedure."""
    root = parse(source) if root is None else root
    markers = _markers(root)
    if markers and (selected_study(root) is not None or evidence_study(root) is not None):
        model, _ = _partition(root, markers)
        return model
    return source


def _source_span(source, start, end):
    preceding = source[:start].decode("utf-8")
    return Span(start, end, preceding.count("\n") + 1, len(preceding.rsplit("\n", 1)[-1]) + 1)


@contextmanager
def _authored_location(prefix, procedure):
    try:
        yield
    except LanguageError as error:
        if len(HEADER) <= error.span.start <= error.span.end <= len(procedure):
            offset = len(prefix) - len(HEADER)
            authored = prefix + procedure[len(HEADER):]
            raise LanguageError(error.code, error.message,
                                _source_span(authored, offset + error.span.start, offset + error.span.end)) from None
        raise


def _literal(root, site):
    expr = _site(root, site)
    if not (expr.kind == "number" and expr["text"].isdecimal() and len(expr["text"]) <= 18):
        raise LanguageError("EDIT_CHOICE", "use a named bounded integer switch", expr.span)
    return int(expr["text"])


def _available(root, model, policy, compiled):
    result = invoke_compiled(policy.source, compiled, binding="choices", arguments={}, limits=LIMITS)
    demand(type(result.value) is tuple and 1 <= len(result.value) <= 64,
           "MENU", "declare one to 64 distinct legal alternatives")
    options, seen, kinds, state = [], set(), {}, {}
    for row in result.value:
        demand(type(row) is RecordValue and row.name == "Choice" and
               set(row.fields) == {"node", "kind", "value", "component", "alternative"},
               "MENU", "return an array of Choice records")
        x = row.fields["value"]
        demand(type(x) is Q and x.denominator == 1 and 0 <= x < 10**18, "MENU", "use an integer mode")
        item = Option(**dict(row.fields, value=int(x)))
        key = item.node, item.value
        demand(key not in seen and kinds.setdefault(item.node, item.kind) == item.kind and
               not item.node.startswith("proposal_"), "SITE", "ambiguous or reserved site")
        seen.add(key)
        if item.kind == "procedure":
            with _authored_location(model.source, policy.source):
                state[item.node] = _literal(root, item.node)
        else:
            state[item.node] = _literal(model, item.node)
        options.append(item)
    demand(all((site, value) in seen for site, value in state.items()),
           "MENU", "keep each original mode available for rollback")
    return tuple(options), canonical(state), result.steps


@dataclass(frozen=True)
class PolicySource:
    model: Program
    procedure: Program
    executable: bytes
    choices: tuple[Option, ...]
    state: bytes
    attempts: int
    menu_steps: int

    @property
    def source(self):
        return self.model.source + self.procedure.source[len(HEADER):]

    @property
    def manifest(self):
        return dict(profile=PROFILE, source=raw_digest(self.source), model=self.model.identity,
                    procedure=self.procedure.identity, table=[asdict(x) for x in self.choices],
                    current=decode_json(self.state), attempts=self.attempts, steps=self.menu_steps,
                    limits=asdict(LIMITS), implementation=digest(implementation_identity()))

    @property
    def identity(self):
        return digest(self.manifest)

    def call(self, binding, **arguments):
        result = invoke_compiled(self.procedure.source, self.executable, binding=binding,
                                 arguments=arguments, limits=LIMITS)
        allowed = {"open_slot": ("ASK", "INSPECT", "DECLINE"), "respond": ("ACCEPT", "DECLINE", "AGAIN")}
        demand(result.value in allowed[binding], "ACTION", "unrecognized source decision")
        return result.value, result.steps

    def _part(self, option):
        demand(type(option) is Option and option in self.choices, "CHOICE", "undeclared scientific edit")
        return self.procedure if option.kind == "procedure" else self.model

    def _rejoin(self, option, changed):
        strategy = option.kind == "procedure"
        child = prepare(self.model.source + changed.source[len(HEADER):] if strategy
                        else changed.source + self.procedure.source[len(HEADER):], self.model.dependencies)
        demand(child.choices == self.choices and child.attempts == self.attempts
               and (self.model.identity == child.model.identity) == strategy
               and (self.procedure.identity == child.procedure.identity) != strategy,
               "BOUNDARY", "change one model or procedure switch only")
        return child

    def preview(self, option):
        original = self._part(option)
        if option.kind == "procedure":
            with _authored_location(self.model.source, original.source):
                changed = _apply_expression(original, option.node, str(option.value))
        else:
            changed = _apply_expression(original, option.node, str(option.value))
        return self._rejoin(option, changed)

    def candidate(self, option, controls):
        original = self._part(option)
        demand(type(controls) is EditPolicy and controls.task == self.identity and controls.limits == LIMITS
               and option.node in controls.sites, "ADOPTION", "the host must adopt this exact change domain")
        patch = Patch(original.identity, controls.identity, option.node, str(option.value))
        if option.kind == "procedure":
            with _authored_location(self.model.source, original.source):
                changed = patch.apply(original, controls)
        else:
            changed = patch.apply(original, controls)
        return self._rejoin(option, changed), patch


def _graph_policy_signatures(root, compiled):
    limits = {
        "open_slot": dict(position=INTEGER, remaining=INTEGER, common=INTEGER, signals=array_type(INTEGER)),
        "respond": dict(position=INTEGER, remaining=INTEGER, kind=STRING, node=STRING, proposed=INTEGER,
                        direction=INTEGER, common=INTEGER, admissible=BOOL),
    }
    entries = {node["name"]: node for node in root.declarations if node.kind == "function"}
    for name, params in limits.items():
        signature = compiled["bindings"][name]
        expected = {key: typ.export() for key, typ in params.items()}
        if signature["name"] == "Function":
            parameters, output, effects, names = signature["arguments"]
            if dict(zip(names, parameters, strict=True)) == expected and output == STRING.export() and effects == ["pure"]:
                continue
        raise LanguageError("EDIT_POLICY_SIGNATURE", f"Use the bounded {name} argument and result types", entries[name].span)


def check_procedure(prefix, suffix, *, signatures=True):
    """Check the isolated source without evaluating choices or opening a slot."""
    procedure = Program("editor", HEADER + suffix)
    with _authored_location(prefix, procedure.source):
        policy_root, compiled = procedure.checked()
        attempts = _literal(policy_root, "proposal_attempts")
        demand(not compiled["inputs"] and 1 <= attempts <= 64 and
               {"open_slot", "respond", "choices"} <= {n["name"] for n in policy_root.declarations
                                                       if n.kind == "function"},
               "POLICY", "declare bounded attempts, choices, open_slot and respond")
        if signatures:
            _graph_policy_signatures(policy_root, compiled)
            signature = compiled["bindings"]["choices"]
            if signature["name"] == "Function":
                params, output, effects, _ = signature["arguments"]
                if (not params and effects == ["pure"] and output["name"] == "Array"
                        and output["arguments"][0]["name"] == "Choice"):
                    return procedure, policy_root, compiled, attempts
            entry = next(n for n in policy_root.declarations if n["name"] == "choices")
            raise LanguageError("EDIT_POLICY_SIGNATURE", "Declare pure choices() returning an array of Choice records",
                                entry.span)
    return procedure, policy_root, compiled, attempts


def _checked_procedure(prefix, suffix, *, typed):
    """Compatibility entry point for the staged procedure reader."""
    return check_procedure(prefix, suffix, signatures=typed)


def static_control(authored, model):
    """Bind the isolated program without evaluating even the choices function."""
    demand(authored.startswith(model) and len(authored) > len(model), "BOUNDARY", "Supply the authored model prefix")
    procedure, _, compiled, attempts = check_procedure(model, authored[len(model):], signatures=True)
    return {"profile": PROFILE, "status": "STATIC_ONLY", "authored_source_sha256": raw_digest(authored),
            "model_source_sha256": raw_digest(model), "procedure": procedure.identity,
            "procedure_source_sha256": raw_digest(procedure.source), "compilation": compiled["identity"],
            "attempts": attempts, "limits": asdict(LIMITS)}


def prepare(source, dependencies=()):
    try:
        deps = tuple(islice(dependencies, 65))
    except TypeError:
        raise LanguageError("EDIT_SOURCE", "Supply original source dependencies") from None
    demand(type(source) is bytes and len(source) <= 1_000_000 and len(deps) <= 64
           and all(type(d) is bytes for d in deps) and sum(map(len, deps)) <= 8_000_000,
           "SOURCE", "bounded source and pure dependencies required")
    root = parse(source)
    model_source, procedure_source = _partition(root, _markers(root))
    from .studies import evidence_program

    staged = evidence_study(root)
    if staged is not None:
        deps = evidence_program.selected_sources(parse(model_source), deps)
        model = Program("evidence-model", model_source, deps)
    else:
        model = Program("scientific-model" if selected_study(root) is not None else "solver", model_source, deps)
    model_root, _ = model.checked(phase="prediction") if staged is not None else model.checked()
    procedure, policy_root, compiled, attempts = check_procedure(
        model.source, procedure_source, signatures=model.role in ("scientific-model", "evidence-model"))
    options, state, steps = _available(policy_root, model_root, procedure, compiled)
    if staged is not None:
        edit = evidence_site(model_root)
        demand({x.node for x in options if x.kind != "procedure"} == {edit},
               "SITE", "declare the charter's single prediction switch and optional procedure modes")
    return PolicySource(model, procedure, canonical(compiled), options, state, attempts, steps)
