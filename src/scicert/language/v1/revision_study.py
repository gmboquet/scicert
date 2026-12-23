"""A single authored development source with an immutable reviewer and an isolated editor."""
from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
from time import monotonic_ns, process_time_ns

from ...campaign.resources import Plan, Resources, Tool
from ...campaign.self_revision import ARMS, Signal, Study, VERDICTS, _literals
from ...core.codec import raw_digest
from ...core.errors import require
from .ast import export
from .compiler import canonical, compile_source, decode_json, digest, implementation_identity, invoke_compiled
from .edits import Program
from .parser import parse
from .runtime import Limits, RecordValue, encode_value

PROFILE = "scicert-native-development/1"
HEADER = b'language "1.0";\nmodule revisions.procedure version "1";\n'
MAX_CPU_MS = 300_000
OPTIONS = ("study_editor", "study_prediction", "study_adverse")


def _declared(module):
    return {d["name"]: d["value"] for d in module.declarations if d.kind == "let"}


def _sites(root):
    return _literals(root, "study_rules") + _literals(root, "study_memory")


def _scalar(value):
    require(value.kind == "number" and value["text"].isdecimal() and len(value["text"]) <= 18,
            "NATIVE_SCALAR")
    return int(value["text"])


def values(program, sites):
    data = _declared(parse(program.source))
    return [_scalar(data[name]) for name in sites]


@dataclass(frozen=True)
class Bundle:
    original: bytes
    dependencies: tuple[bytes, ...]
    assessor: Program
    editor: Program
    artifact: Program
    sites: tuple[str, ...]
    selection: bytes
    compiled: bytes

    @property
    def identity(self):
        return raw_digest(self.selection)

    def call(self, binding, **args):
        start = process_time_ns()
        tick = monotonic_ns()
        result = invoke_compiled(self.assessor.source, self.compiled, dependencies=self.dependencies,
                                 binding=binding, arguments={k: tuple(v) if type(v) is list else v
                                                            for k,v in args.items()}, limits=Limits())
        require(type(result.value) is RecordValue, "NATIVE_OUTPUT")
        event = {"selection": self.identity, "binding": binding, "arguments": args,
                 "result": encode_value(result.value), "steps": result.steps}
        cost = {"cpu_ns": process_time_ns()-start, "wall_ns": monotonic_ns()-tick}
        require(cost["cpu_ns"] <= MAX_CPU_MS*1_000_000, "NATIVE_COMPUTE")
        return result.value, event, cost


def prepare(source, dependencies=()):
    """Compile separate closures. The procedure has no reviewer imports or ambient observations."""
    deps = tuple(dependencies)
    require(type(source) is bytes and len(deps) <= 64 and all(type(x) is bytes for x in deps)
            and sum(map(len, deps)) <= 8_000_000, "NATIVE_INPUTS")
    root = parse(source)
    markers = [n for n in root.declarations if n.kind == "let" and n["name"] == OPTIONS[0]]
    require(len(markers) == 1, "NATIVE_BOUNDARY")
    boundary = markers[0].span.start
    prefix, procedure = source[:boundary], HEADER + source[boundary:]
    review = Program("solver", prefix, deps)
    study, compiled = review.checked()
    require(not compiled["inputs"] and {"diagnose","compare"} <= {
        d["name"] for d in study.declarations if d.kind == "function"}, "NATIVE_REVIEW")
    module = parse(procedure)
    literals = _declared(module)
    require(all(k in literals and literals[k].kind == "string"
                and 0 < len(literals[k]["value"].strip()) <= 2048 for k in OPTIONS),
            "NATIVE_PREDICTION")
    mode, prediction, adverse = (literals[k]["value"] for k in OPTIONS)
    require(mode == "bounded/1" and prediction.strip() != adverse.strip(), "NATIVE_PREDICTION")
    sites = _sites(module)
    require(set(sites) <= literals.keys() and len(set(sites)) == len(sites)
            and not any(s.startswith("study_") for s in sites), "NATIVE_SITES")
    initial = {s: _scalar(literals[s]) for s in sites}
    memory = canonical({"carry_" + s: x for s,x in initial.items()})
    editor = Program("editor", procedure, memory=memory)
    _, tool = editor.checked()
    names = {"edit_target","edit_policy","common","generation","round_index","slot_index",
             "stream","informed","diagnostic", *decode_json(memory)}
    require(set(tool["inputs"]) == names and "result" in literals, "NATIVE_EDITOR_INPUTS")
    body = ['language "1.0";', 'module revisions.artifact version "1";']
    body += [f"let {s} = {x};" for s,x in initial.items()]
    artifact = Program("artifact", ("\n".join(body)+"\n").encode())
    artifact.checked()
    selection = {"format": PROFILE, "source": raw_digest(source),
                 "dependencies": [raw_digest(x) for x in deps], "review": review.manifest,
                 "review_compilation": digest(compiled), "editor": editor.manifest,
                 "artifact": artifact.manifest, "prediction": prediction, "adverse": adverse,
                 "boundary": boundary, "generated_header_bytes": len(HEADER),
                 "sites": [{"name": s, "initial": val, "original": export(_declared(root)[s].span)}
                           for s,val in initial.items()],
                 "implementation": digest(implementation_identity()),
                 "controls": "during-development/2", "cpu_ms_per_call": MAX_CPU_MS,
                 "limits": asdict(Limits()), "signals": 32, "opportunities_per_arm": 32,
                 "claims": "development only"}
    return Bundle(source, deps, review, editor, artifact, sites, canonical(selection), canonical(compiled))


def _int(x):
    require(type(x) in (Fraction,int) and int(x) == x and abs(x) < 2**60, "NATIVE_INTEGER")
    return int(x)


def signal(result, event):
    row = result.fields
    require(result.name == "Signal" and set(row) == {"common","diagnostic","stratum","released","cutoff"}
            and type(row["stratum"]) is str and row["stratum"].strip(), "NATIVE_SIGNAL")
    require(_int(row["released"]) <= _int(row["cutoff"]), "NATIVE_LATE_INFORMATION")
    return Signal(digest(row["stratum"]), canonical({"common": _int(row["common"])}),
                  _int(row["diagnostic"]), digest(event))


def judgment(result):
    row = result.fields
    require(result.name == "Judgment" and set(row) == {"outcome", "admissible", "veto", "reason",
                                                        "prior_loss", "revised_loss", "uncertainty"}
            and type(row["reason"]) is str and row["reason"].strip()
            and type(row["admissible"]) is type(row["veto"]) is bool and row["outcome"] in VERDICTS,
            "NATIVE_JUDGMENT")
    x, y, u = (row[k] for k in ("prior_loss","revised_loss","uncertainty"))
    require(all(type(z) in (Fraction,int) and z >= 0 for z in (x, y, u)), "NATIVE_LOSS")
    state = row["outcome"]
    require((state != "BETTER" or x-y > u) and (state != "WORSE" or y-x > u)
            and (state != "TIE" or x == y), "NATIVE_CONTRADICTION")
    return state, row["admissible"], row["veto"]


def allocation(bundle, signals):
    """Original plan for the local, pure source intervention, zero external model/tool access."""
    cap = Resources(tool_calls=1, cpu_ms=MAX_CPU_MS)
    window = Resources(tool_calls=16, cpu_ms=16*MAX_CPU_MS)
    total = Resources(tool_calls=32, cpu_ms=32*MAX_CPU_MS)
    plan = Plan(bundle.identity, "self-revision", ARMS, (bundle.editor.identity, bundle.artifact.identity),
                (0,), 2, 4, 4, "local-pure", digest("no-model"), 32768,
                (Tool("scicert.edit", digest(implementation_identity()), 0),), 0, cap, window, total, total)
    p = bundle.identity
    study = Study(bundle.editor, bundle.artifact, p, digest([p,"paired"]), bundle.assessor.identity,
                  digest([p,"released-development-only"]), digest([p,"screen"]), digest([p,"stream"]),
                  Limits(), tuple(signals), controls="during-development/2")
    return study, plan
