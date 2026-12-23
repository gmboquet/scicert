"""Bounded, read-only comparison of existing documentary records."""
from scicert.core.codec import raw_digest
from ..compiler import _prepare
from ..physical_source import _text
from ..source_review import _SourceReview, _reachable
from . import REVIEW, _base
from .balance import require
from .evidence_program import _execute, DEFAULTS
from .table_inputs import decode_table, table_specs
from .workflow import literal

PROFILE = "documentary-review/1"


def lower(module, study, dependencies):
    props = {p["name"]: p["value"] for p in study["members"] if p.kind == "property"}
    require(study is module.declarations[-1] and len(props) == len(study["members"])
            and props.keys() == {"assurance", "libraries", "question", "scope", "records", "max_steps"}
            and _text(props["libraries"]) == "adjacent",
            "Declare the documentary question, scope, records, libraries and step budget", study)
    for d in module.declarations[:-1]:
        require(d.kind not in ("foreign", "scientific") and (d.kind != "import" or "only" in d.fields),
                "Read-only reviews select only pure source declarations", d)
    text = {k: _text(props[k]) for k in ("question", "scope")}
    require(all(0 < len(x.strip()) <= 2048 for x in text.values()), "Specify the review scope", study)
    budget = literal(props["max_steps"])
    require(type(budget) is int and 1 <= budget <= 1000000, "Bound documentary computation", study)
    source = module.source[:study.span.start]
    _, checked, compiled, _ = _prepare(source, dependencies)
    tables = table_specs(props["records"], predict=False, module=module, checked=checked)
    require(tables and tables.keys() == checked.input_types.keys() and
            len({t["file"] for t in tables.values()}) == len(tables),
            "Bind every documentary original once", study)
    review = _SourceReview(source, dependencies, None)
    key = module.name+"@"+module.version+"."
    require(key+"result" in review.nodes and review.nodes[key+"result"].kind == "let"
            and {key+k for k in tables} <= set(_reachable([key+"result"], review.edges)),
            "Include each declared record in the documentary result", study)
    contract = {**text, "records": tables, "compilation": compiled["identity"],
                "options": {"max_steps": budget}, "defaults": {"max_steps": DEFAULTS["max_steps"]},
                "module_lock": compiled["lock"], "authority": "read-only"}
    return contract, (source, compiled), props["records"]


def review(module, study, dependencies, asset):
    spec, pair, block = lower(module, study, dependencies)
    inputs, seen = {}, set()
    for key, desc in spec["records"].items():
        original = asset(desc["file"], block)
        pin = raw_digest(original)
        require(pin not in seen, "Aliased documentary originals", block)
        seen.add(pin)
        inputs[key] = decode_table(original, desc, block)
    receipt = _execute(pair, inputs, ["result"], spec["options"], dependencies)["result"]
    return {**_base(module, REVIEW), "profile": PROFILE, "status": "DOCUMENTARY_ONLY",
            "contract": spec, "review": receipt, "authority": "read-only",
            "independent_improvement": False, "eligible_for_training": False,
            "promotion_authorized": False, "approval": False}
