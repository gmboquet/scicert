"""Resolve a bounded inverse design without access to any confirmation readings."""
from dataclasses import dataclass
from fractions import Fraction
from math import prod

from ..physical_source import _record, _text
from .balance import require
from .enclosed import _axes
from .equations import LENGTH, SCALAR, TIME, System
from .experiment import count, fields, ref
from .inverse import number
from .portable import valid_path

PROFILE = "bounded-inverse/v1"


@dataclass(frozen=True)
class Plan:
    system: System
    study: object
    use: str
    axes: dict
    widths: dict
    roles: dict
    constraints: dict
    fit: dict
    reserved: dict
    confirmation: str
    penalty: str
    weight: Fraction
    gap: Fraction
    cutoff: Fraction
    steps: int
    refinements: int
    splits: int
    budget: int


def design(module):
    blocks = {x.get("category"): x for x in module.declarations if x.kind == "scientific"}
    require(len(module.declarations) == 2 and set(blocks) == {"model", "study"},
            "Declare one physical model and one bounded inverse study")
    model, study = blocks["model"], blocks["study"]
    system = System(model)
    props = fields(study, "assurance use model unknowns roles restrict fit cutoff reserve confirmation "
                          "objective resources")
    ref(props["model"], model["name"])
    use = _text(props["use"]).strip()
    require(model["name"] != study["name"] and use and _text(props["assurance"]) == PROFILE,
            "Name a distinct study and the decision affected by the inverse", study)
    cutoff = number(props["cutoff"], TIME)
    axes, widths = _axes(props["unknowns"], system, {})
    roles = {k: _text(v) for k, v in _record(props["roles"]).items()}
    require(axes and roles.keys() == axes.keys() and prod(map(len, axes.values())) <= 128,
            "Declare one scientific role per prior and at most 128 discrete combinations", study)
    for k, role in roles.items():
        require(role in {"opening", "forcing", "shape", "mixture", "connectivity", "closure"},
                "Unknown inverse input role", props["roles"])
        if role in {"mixture", "connectivity"}:
            require(system.inputs[k] == SCALAR and all(0 <= v.lo <= v.hi <= 1 for v in axes[k]),
                    "Mixture and connection fractions must be in [0,1]", props["unknowns"])
        if role == "connectivity":
            require(all(v.lo == v.hi and v.lo in (0, 1) for v in axes[k]),
                    "Use discrete 0 or 1 edges for topology", props["unknowns"])
        if role == "shape":
            require(system.inputs[k] == LENGTH, "Use dimensional shape coordinates", props["roles"])

    def binding(row):
        target = row["target"]
        require(target.kind == "field" and target["name"] in system.outputs,
                "Expected one declared physical output", target)
        key = target["name"]
        ref(target, model["name"], key)
        when = number(row["at"], TIME)
        require(not system.states or system.start <= when <= system.end,
                "Observation outside the integration domain", row["at"])
        return key, system.dimensions[key], when

    constraints = {}
    for name, declaration in _record(props["restrict"]).items():
        row = fields(declaration, "target at lower upper")
        key, dim, when = binding(row)
        a, b = (number(row[x], dim) for x in ("lower", "upper"))
        require(a <= b, "Reversed physical constraint", declaration)
        constraints[name] = dict(target=key, at=when, lower=a, upper=b,
                                 dimension=list(dim), line=declaration.span.line)

    fit, reserved = {}, {}
    samples, lineages, supports = set(), set(), set()
    for kind, rows in (("fit", fit), ("reserve", reserved)):
        entries = _record(props[kind])
        require(1 <= len(entries) <= 16, "Give 1–16 distinct observation supports", props[kind])
        for name, declaration in entries.items():
            members = "target at original lineage tolerance"
            row = fields(declaration, members + (" value radius scale available" if kind == "fit" else ""))
            key, dim, when = binding(row)
            original, lineage = (_text(row[k]) for k in ("original", "lineage"))
            require(original.strip() == original and lineage.strip() == lineage and original and lineage
                    and original not in samples and lineage not in lineages and (key, when) not in supports,
                    "Use distinct originals, independent lineages and unique observation supports", declaration)
            samples.add(original)
            lineages.add(lineage)
            supports.add((key, when))
            tolerance = number(row["tolerance"], dim)
            require(tolerance >= 0, "Negative agreement tolerance", declaration)
            rows[name] = dict(target=key, at=when, original=original, lineage=lineage,
                              dimension=list(dim), tolerance=tolerance, line=declaration.span.line)
            if kind == "fit":
                available = number(row["available"], TIME)
                value, radius, scale = (number(row[x], dim) for x in ("value", "radius", "scale"))
                require(when <= available <= cutoff and radius >= 0 and scale > 0,
                        "Fit requires an available reading, nonnegative radius and positive scale", declaration)
                rows[name].update(value=value, radius=radius, scale=scale, available=available)
    require(len(constraints) <= 16 and len(constraints) + len(fit) + len(reserved)
            == len(set(constraints) | set(fit) | set(reserved)),
            "Give distinct names to constraints, fitting and reserved observations", study)
    filename = _text(props["confirmation"])
    require(valid_path(filename) and filename.endswith(".csv") and "/" not in filename and "\\" not in filename,
            "Name a separate confirmation CSV", props["confirmation"])
    objective = fields(props["objective"], "loss penalty weight gap")
    penalty = objective["penalty"]
    require(_text(objective["loss"]) == "maximum_scaled_excess" and penalty.kind == "field"
            and system.dimensions.get(penalty["name"]) == SCALAR, "Declare a dimensionless penalty output", penalty)
    ref(penalty, model["name"], penalty["name"])
    weight, gap = (number(objective[k], SCALAR) for k in ("weight", "gap"))
    require(min(weight, gap) >= 0, "Use a nonnegative weight and gap", props["objective"])
    resources = fields(props["resources"], "steps refinements splits boxes")
    steps = count(resources["steps"], 1, 256)
    levels = count(resources["refinements"], 0, 6)
    splits = count(resources["splits"], 0, 16)
    budget = count(resources["boxes"], 1, 512)
    require((system.states or (steps, levels) == (1, 0)) and (not splits or widths)
            and (steps << levels) <= 512, "Invalid time or subdivision budget", props["resources"])
    return Plan(system, study, use, axes, widths, roles, constraints, fit, reserved,
                filename, penalty["name"], weight, gap, cutoff, steps, levels, splits, budget)
