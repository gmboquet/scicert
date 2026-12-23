"""Cell-wise transfer of scientific decisions across registered physical measurement contexts."""
from fractions import Fraction
from math import prod

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence import measurement_context as context
from ..numerics.rational import format_q, rational
from . import decision_sampling

RULE = "protected-factorial-decision-comparison/v1"
THRESHOLDS = {"minimum_mean_utility_gain", "maximum_mean_brier_increase", "minimum_informative_success_fraction"}


def custody_checkpoint(protocol):
    """Prospective holdouts bind the known parent before the fitted child exists."""
    return protocol["baseline"] if "decision_transfer" in protocol else protocol["candidate"]


def _bins(axis):
    ty, scale, offset = context.chart(axis["unit"])
    levels = axis["levels"]
    require(type(levels) is dict and levels and all(context.label(k) for k in levels), "DECISION_TRANSFER_LEVELS")
    bounds = []
    for name, pair in levels.items():
        require(type(pair) is list and len(pair) == 2, "DECISION_TRANSFER_BINS")
        lo, hi = (rational(v, 256) * scale + offset for v in pair)
        require(lo < hi, "DECISION_TRANSFER_BINS")
        bounds.append((lo, hi, name))
    bounds.sort()
    require(all(left[1] <= right[0] for left, right in zip(bounds, bounds[1:])), "DECISION_TRANSFER_BINS")
    return ty, bounds


def validate(p):
    d = p["decision_transfer"]
    required = {"rule", "axes", "sites", "cells"}
    require(type(d) is dict and set(d) in (required, required | {"case_conditions"}) and d["rule"] == RULE
            and p["decision_scoring"]["rule"] == "exact-threshold-tree-identification/v1", "DECISION_TRANSFER_DESIGN")
    axes, cells, sites = d["axes"], d["cells"], d["sites"]
    require(type(axes) is dict and 1 <= len(axes) <= 32 and all(context.label(k) for k in axes)
            and type(cells) is list and 2 <= len(cells) <= len(p["cases"]), "DECISION_TRANSFER_DESIGN")
    for axis in axes.values():
        require(type(axis) is dict and context.label(axis.get("channel")), "DECISION_TRANSFER_AXIS")
        if axis.get("kind") == "quantity":
            require(set(axis) == {"kind", "channel", "levels", "unit"}, "DECISION_TRANSFER_AXIS")
            _bins(axis)
        else:
            require(set(axis) == {"kind", "channel", "levels"} and axis["kind"] == "category"
                    and type(axis["levels"]) is list and axis["levels"] and all(context.label(k) for k in axis["levels"])
                    and len(set(axis["levels"])) == len(axis["levels"]), "DECISION_TRANSFER_AXIS")
    require(type(sites) is dict and sites.keys() == set(p["cases"]) and all(type(site) is dict and
            set(site) == {"channel", "support"} and all(context.label(k) for k in site.values()) for site in sites.values()),
            "DECISION_TRANSFER_SITES")
    require(prod(len(v["levels"]) for v in axes.values()) == len(cells), "DECISION_TRANSFER_GRID")
    seen, assigned = set(), set()
    for cell in cells:
        require(type(cell) is dict and set(cell) == {"levels", "cases", *THRESHOLDS}, "DECISION_TRANSFER_CELL")
        levels, cases = cell["levels"], cell["cases"]
        require(type(levels) is dict and levels.keys() == axes.keys() and
                all(context.label(v) and v in axes[k]["levels"] for k, v in levels.items()), "DECISION_TRANSFER_GRID")
        coords = tuple(levels[k] for k in sorted(axes))
        require(coords not in seen, "DECISION_TRANSFER_GRID")
        seen.add(coords)
        require(type(cases) is list and cases and all(context.label(c) for c in cases)
                and len(set(cases)) == len(cases) and assigned.isdisjoint(cases), "DECISION_TRANSFER_CASES")
        assigned.update(cases)
        require(0 <= rational(cell["minimum_mean_utility_gain"], 128) <= 1 and
                -1 <= rational(cell["maximum_mean_brier_increase"], 128) <= 1 and
                0 <= rational(cell["minimum_informative_success_fraction"], 128) <= 1, "DECISION_TRANSFER_THRESHOLD")
    require(assigned == set(p["cases"]), "DECISION_TRANSFER_CASES")
    decision_sampling.validate(p)
    if "case_conditions" in d:
        from . import decision_campaign
        decision_campaign.validate_case_conditions(p)


def assess_protocol(p, cases):
    """Use the signed full design for population bounds and the opened rows for observations."""
    if decision_sampling.partial(p):
        return decision_sampling.assess(p, cases)
    return assess(p["decision_transfer"], cases)


def physical_bins(design):
    return {name: _bins(axis) for name, axis in design["axes"].items() if axis["kind"] == "quantity"}


def measured_site(design, case, levels, sources, files, *, bins=None):
    """Resolve every grouping coordinate from a measurement actually used by the identification verifier."""
    channels = {}
    for pin in sources:
        doc = decode(files[pin])
        if doc["format"] in (context.CHANNEL_FORMAT, context.TIMED_CHANNEL_FORMAT,
                             context.DATED_CHANNEL_FORMAT, context.HISTORICAL_FORMAT):
            name = doc["observation_id"] if doc["format"] == context.HISTORICAL_FORMAT else doc["channel"]
            require(name not in channels, "DECISION_TRANSFER_CHANNEL")
            channels[name] = (doc, pin)
    site = design["sites"][case]
    require(site["channel"] in channels and channels[site["channel"]][0]["support"] == site["support"],
            "DECISION_TRANSFER_SITE_BINDING")
    coordinates = {}
    for name, axis in design["axes"].items():
        require(axis["channel"] in channels, "DECISION_TRANSFER_CHANNEL")
        original, pin = channels[axis["channel"]]
        require(original["support"] == site["support"], "DECISION_TRANSFER_SITE_BINDING")
        dated = original["format"] == context.DATED_CHANNEL_FORMAT
        if dated and name == "age" and axis["kind"] == "quantity":
            value = {k: original[k] for k in ("age", "time_unit", "time_datum")}
            require(value["time_unit"] == "s", "DECISION_TRANSFER_CONTEXT_UNIT")
            measured_type = ("point", (0, 0, 1, 0, 0, 0, 0), value["time_datum"])
            lo, hi = (rational(q, 256) for q in value["age"])
        elif dated and name == "support" and axis["kind"] == "category":
            value = original["support"]
        else:
            require(name in original.get("context", {}), "DECISION_TRANSFER_CONTEXT")
            value = original["context"][name]
            if axis["kind"] == "quantity":
                measured_type, lo, hi = context.interval(value)
        if axis["kind"] == "category":
            require(value == levels[name], "DECISION_TRANSFER_LEVEL_BINDING")
        else:
            unit_type, bounds = _bins(axis) if bins is None else bins[name]
            require(measured_type == unit_type, "DECISION_TRANSFER_CONTEXT_UNIT")
            matching = [level for i, (a, b, level) in enumerate(bounds) if a <= lo and
                        (hi < b or (i == len(bounds)-1 and hi == b))]
            require(matching == [levels[name]], "DECISION_TRANSFER_LEVEL_BINDING")
        coordinates[name] = {"level": levels[name], "value": value, "source": pin}
    return {"support": site["support"], "source": channels[site["channel"]][1], "coordinates": coordinates}


def _mean(values):
    total = Fraction()
    for value in values:
        total += value
        require(max(total.numerator.bit_length(), total.denominator.bit_length()) <= 2048, "PROMOTION_ARITHMETIC_LIMIT")
    return total / len(values)


def assess(design, cases):
    by_name = {row["case"]: row for row in cases}
    cells = []
    for cell in design["cells"]:
        rows = [by_name[c] for c in cell["cases"]]
        gain = _mean([rational(r["candidate_utility"], 2048) - rational(r["baseline_utility"], 2048) for r in rows])
        brier = _mean([rational(r["candidate_uncertainty_loss"], 2048) - rational(r["baseline_uncertainty_loss"], 2048) for r in rows])
        answerable = [r for r in rows if r["informative_opportunity"]]
        correct = sum(r["candidate"]["criterion_satisfied"] and r["candidate"]["answer"]["action"] != "abstain"
                      and rational(r["candidate_utility"], 2048) > 0 for r in answerable)
        fraction = Fraction(correct, len(answerable)) if answerable else None
        minimum = rational(cell["minimum_informative_success_fraction"])
        checks = {"mean_utility_gain": gain >= rational(cell["minimum_mean_utility_gain"]),
                  "mean_brier_increase": brier <= rational(cell["maximum_mean_brier_increase"]),
                  "informative_success": fraction >= minimum if fraction is not None else minimum == 0}
        cells.append({**cell, "mean_utility_gain": format_q(gain), "mean_brier_increase": format_q(brier),
                      "informative_opportunities": len(answerable), "informative_successes": correct,
                      "informative_success_fraction": None if fraction is None else format_q(fraction),
                      "checks": checks, "met": all(checks.values())})
    return {"design": raw_digest(canonical(design)), "axes": design["axes"], "cells": cells,
            "all_cells_meet_requirements": all(c["met"] for c in cells),
            "scope": "equal-weight protected families in the registered measurement cells"}


def conditions(design):
    return {"axes": design["axes"], "rule": design["rule"], "cells": sorted((
        {"levels": c["levels"], **{k: c[k] for k in THRESHOLDS}, "family_count": len(c["cases"])}
        for c in design["cells"]), key=canonical)}
