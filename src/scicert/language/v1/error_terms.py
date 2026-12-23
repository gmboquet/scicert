"""Typed declarations for conditional investigation error budgets.

A label identifies an evidence requirement. It never proves the corresponding
bound. Missing effects stay unknown, including in a shared group.
"""
from fractions import Fraction
from unicodedata import normalize

from .exact_wire import format_rational
from .investigation_forms import insist
from .scientific_support import DATUM_PLACEHOLDERS
from .types import NUMERIC, compatible, unit_info


CAUSES = ("discretization", "timing", "measurement", "parameter", "initial_state",
          "approximation", "structural", "roundoff", "iteration")
MAX_TERMS = 128
MAX_REFERENCES = 16


def _bounded(value, node):
    insist(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
           "LIMIT", "Use smaller exact error amounts", node)
    return value


def _amount(node):
    sign, literal = 1, node
    if node.kind == "unary" and node["op"] in ("+", "-"):
        sign = -1 if node["op"] == "-" else 1
        literal = node["operand"]
    insist(literal.kind in ("quantity", "number"), "ERROR_TERM",
           "Supply an exact signed literal. Omit an unknown effect.", node)
    scale = unit_info(literal["unit"])[1] if literal.kind == "quantity" else 1
    return _bounded(sign * Fraction(literal["text"]) * scale, node)


def _label(value, node, *, required=True):
    # Preserve original spelling in the record. Casing, whitespace and Unicode
    # compatibility variants cannot create independent copies of one original.
    key = " ".join(normalize("NFKC", value).casefold().split())
    insist(value.isprintable() and key and (not required or key not in DATUM_PLACEHOLDERS),
           "ERROR_TERM", "Identify the evidence or comparison explicitly", node)
    return key


def _budget(graph, name, fields):
    args = graph.args[name]
    terms, references = fields["terms"], fields.get("references", [])
    insist(0 < len(terms) <= MAX_TERMS, "LIMIT", "Use one to 128 error terms", args["terms"])
    if references:
        insist(len(references) <= MAX_REFERENCES, "LIMIT",
               "Use at most 16 reference bands", args["references"])
    design = graph.rows[fields["design"]]["fields"]
    assigned = {graph.rows[item]["fields"]["binding"] for item in design["components"]}
    factors = {}
    for group, selected in (("terms", terms), ("references", references)):
        for ref, site in zip(selected, args[group]["items"] if selected else (), strict=True):
            contract = graph.rows[ref]["error_contract"]
            binding = contract["binding"]
            insist(binding in assigned, "ERROR_BUDGET",
                   f"{ref} must use an assignment covered by {fields['design']}", site)
            insist(contract["dimension"] == graph.rows[binding]["dimension"], "UNIT",
                   f"{ref} has the wrong units for {binding}", site)
            if group == "terms":
                key = _label(contract["evidence"], site, required=contract["effect_si"] is not None)
                factor = contract["factor"]
                insist(factors.setdefault(key, factor) == factor, "ERROR_BUDGET",
                       "Repeated evidence must use the same shared factor", site)
    _label(fields["probe"], args["probe"])
    return {"design": fields["design"], "terms": list(terms),
            "references": list(references), "probe": fields["probe"]}


def lower(graph, name, fields, types):
    """Bind terms and references to a checked assignment without reading observations."""
    op = graph.ops[name]
    if op == "error_budget":
        return _budget(graph, name, fields)
    if op not in ("error_term", "reference_band"):
        return None
    args = graph.args[name]
    binding = fields["binding"]
    assignment = graph.rows[binding]
    target = assignment["fields"]["target"]
    expected = graph.unknowns[target]
    insist(expected.name in NUMERIC or expected.name == "Quantity", "UNIT",
           "Select a numeric answer for an error budget", args["binding"])
    for key, actual in types.items():
        insist(compatible(actual, expected), "UNIT",
               f"{key} must have the units and quantity kind of {target}", args[key])

    common = {"name": name, "binding": binding, "dimension": list(assignment["dimension"])}
    if op == "error_term":
        insist(fields["cause"] in CAUSES, "ERROR_TERM",
               "Select an error cause from " + ", ".join(CAUSES), args["cause"])
        effect = _amount(args["effect"]) if "effect" in args else None
        _label(fields["evidence"], args["evidence"], required=effect is not None)
        if "shared" in fields:
            _label(fields["shared"], args["shared"])
            insist(len(fields["shared"]) <= 505, "LIMIT",
                   "Leave room for the shared factor prefix", args["shared"])
        factor = "shared:" + fields["shared"] if "shared" in fields else "local:" + name
        return {**common, "cause": fields["cause"], "evidence": fields["evidence"],
                "effect_si": None if effect is None else format_rational(effect), "factor": factor}

    _label(fields["basis"], args["basis"])
    center, radius = (_amount(args[key]) for key in ("center", "radius"))
    insist(radius >= 0, "ERROR_TERM", "Use a nonnegative reference radius", args["radius"])
    bounds = [format_rational(_bounded(value, args["radius"])) for value in (center - radius, center + radius)]
    return {**common, "bounds_si": bounds, "basis": fields["basis"]}
