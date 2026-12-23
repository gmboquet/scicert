"""Conditional local range propagation on the same DAG as the proof request."""

from operator import add, mul, sub, truediv

from .ast import LanguageError
from .exact_wire import parse_rational
from .scientific_schedule import wire_bounds

_OPS = {"+": add, "-": sub, "*": mul, "/": truediv}


def boxes(model):
    """Admissible boxes are hypotheses over an interior, never observations."""
    domain = model["inventory_domain"] if "inventory_domain" in model else model["boundary_contract"]
    bounds = {("state", name): item["admissible_si"] for name, item in domain["opening"].items()}
    for item in model.get("parameter_contracts", ()):
        bounds["parameter", item["port_name"]] = item["admissible_si"]
    for law in model["conservation"]:
        for term in law["terms"]:
            if term.get("flux_kind") == "flux" and term.get("rate_calendar"):
                bands = [list(map(parse_rational, row["value_si"])) for row in term["rate_calendar"]]
                bounds["input", term["port_name"]] = wire_bounds((min(b[0] for b in bands), max(b[1] for b in bands)))
    return bounds


def enclose(expression, guards, domain):
    from .studies.enclosure import Interval, Unresolved, point

    values, assumptions, missing = [], [], []
    try:
        for index, term in enumerate(expression["terms"]):
            op = term["op"]
            if op == "literal":
                value = point(parse_rational(term["value_si"]))
            elif op == "variable":
                key = term["role"], term["name"]
                band = domain.get(key)
                if band is None:
                    value = None
                    missing.append(index)
                else:
                    value = Interval(*map(parse_rational, band))
                    assumptions.append({"variable": index, "range_si": band})
            else:
                a, b = (values[i] for i in term["operands"])
                value = None if a is None or b is None else _OPS[op](a, b)
            values.append(value)
            if index in guards and (value is None or value.lo <= 0 <= value.hi):
                return {"status": "OPEN_DIVISOR_SEPARATION", "at": guards[index]["at"],
                        "term": index, "roots_si": None, "partials_si": None}
    except (Unresolved, LanguageError) as exc:
        return {"status": "OPEN_RANGE_ARITHMETIC", "at": term["at"],
                "reason": str(exc), "roots_si": None, "partials_si": None}

    def band(i):
        cell = values[i]
        return None if cell is None else wire_bounds((cell.lo, cell.hi))

    return {"status": "CONDITIONAL_LOCAL_RANGES", "boxes": assumptions, "unbounded_inputs": missing,
            "roots_si": [band(i) for i in expression["roots"]],
            "partials_si": [{"variable": col["variable"], "partials": [band(i) for i in col["partials"]]}
                            for col in expression["columns"]],
            "applicability": "OPEN_FULL_INTERVAL_AND_PHYSICAL_ASSUMPTIONS"}
