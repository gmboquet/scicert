"""Explain conditional budget failures without treating a proposal as a measurement."""
from fractions import Fraction as Q

from .diagnostic_report import finding, interval, unit
from .error_budgets import COVERED, OUTSIDE
from .exact_wire import format_rational as wire


def _sites(*rows):
    """Include component definitions as well as their application sites."""
    sites = []
    for row in rows:
        for item in (row, row["source_map"].get("component")):
            if item:
                site = {"span": item["span"], "source_sha256": item["source_sha256"]}
                if site not in sites:
                    sites.append(site)
    return sites


def _causes(enclosure):
    """Keep competing explanations visible even when no ranking is justified."""
    return [cause for cause, item in enclosure["by_cause"].items()
            if item["radius_si"] is None or Q(item["radius_si"]) > 0]


def _reference_pairs(reference):
    """A reference can disagree with the calculation or with another reference."""
    bands = reference["bands"]
    for band in bands:
        if band["comparison"] == "DISJOINT":
            yield band, reference["mathematical_enclosure_si"], None, band["gap_si"]
    if len(bands) > 1:
        left = min(bands, key=lambda b: Q(b["bounds_si"][1]))
        right = max(bands, key=lambda b: Q(b["bounds_si"][0]))
        gap = Q(right["bounds_si"][0]) - Q(left["bounds_si"][1])
        if gap > 0:
            yield left, right["bounds_si"], right, wire(gap)


class _Budget:
    def __init__(self, rows, report):
        self.rows, self.report = rows, report
        self.audit = rows[report["name"]]
        self.design = rows[report["design"]]
        self.goal = rows[self.design["fields"]["goal"]]
        self.decision = self.goal["fields"]["decision"]
        self.parts = {rows[key]["fields"]["binding"]: rows[key]
                      for key in self.design["fields"]["components"]}
        self.items = {}

    def add(self, code, key, level, site, message, *, links=(), span=None, evidence=None, **details):
        # Keep the fine result when both grids have the same problem. Distinct
        # causes, claims and failures confined to the coarser grid still surface.
        if (code, key) in self.items:
            return
        info = {"budget": self.report["name"], "grid": level,
                "center_source": self.report["center_source"], **(evidence or {})}
        primary = span or site["span"]
        related = [s for s in _sites(site, *links, self.goal, self.audit)
                   if s["span"] != primary or s["source_sha256"] != site["source_sha256"]]
        phase = "evidence" if code == "CONFLICTING_REFERENCE" else "uncertainty"
        self.items[code, key] = finding(
            code, phase, f"{level.capitalize()} grid, {info['center_source']} centers. {message}",
            span=primary, source_sha256=site["source_sha256"], related=related,
            evidence=info, next_step=self.report["probe"], **details)

    def answer(self, name, answer, level):
        row, part = self.rows[name], self.parts[name]
        quantity = row["fields"]["target"]
        units = unit(answer["dimension"])
        claims = [self.decision, self.goal["name"], quantity]
        total = answer["enclosure"]
        center, radius = Q(answer["proposed_center_si"]), Q(answer["allocated_si"])
        allowed = interval(center - radius, center + radius)
        for band, bounds, other, gap in _reference_pairs(answer["reference"]):
            subject = other["basis"] if other else "the numerical enclosure"
            detail = {"binding": name, "reference": band["name"], "basis": band["basis"],
                      "compared_to": other["name"] if other else "numerical", "gap_si": gap}
            links = [row, part]
            if other:
                links.append(self.rows[other["name"]])
            explanations = ["different inputs or time support", "incorrect reference bound"]
            if not other:
                explanations.append("incorrect numerical center or error bound")
            self.add("CONFLICTING_REFERENCE", (band["name"], detail["compared_to"]), level,
                     self.rows[band["name"]], f"{band['basis']} is disjoint from {subject}.",
                     quantity=quantity, units=units, required=interval(*band["bounds_si"]),
                     observed=interval(*bounds), claims=claims, alternatives=explanations,
                     evidence=detail, links=links)
        for term in total["terms"]:
            if term["effect_si"] is not None:
                continue
            key, cause = term["name"], term["cause"]
            site = self.rows.get(key, self.audit)
            if key.startswith("grid."):
                solve = self.rows[self.report["methods"][name]["solve"]]
                site = self.rows[solve["fields"]["method"]]
            self.add("UNIDENTIFIED_EFFECT", key, level, site,
                     f"The {cause} contribution to {quantity} has no bound.",
                     quantity=quantity, units=units, required=allowed, observed=None,
                     claims=claims, alternatives=_causes(total), links=[row, part],
                     evidence={"binding": name, "term": key, "cause": cause, "factor": term["factor"]})
        if answer["within_allocation"] is False:
            explanations = _causes(total)
            if Q(total["center_si"]) != center:
                explanations.append("center displacement")
            self.add("MISSED_ALLOWANCE", name, level, part,
                     f"The combined enclosure exceeds the proposed allowance for {quantity}.",
                     quantity=quantity, units=units, required=allowed,
                     observed=interval(*total["bounds_si"]), claims=claims, alternatives=explanations,
                     evidence={"binding": name, "remaining_si": answer["remaining_si"]}, links=[row])

    def condition(self, key, condition, level):
        if condition["status"] == COVERED:
            return
        margin = condition.get("margin")
        if margin and margin["unidentified"]:
            # The missing terms already have source-specific findings.
            return
        names = self.goal["requirements"]["conditions"][key]["assignments"]
        claims = list(dict.fromkeys([self.decision, self.goal["name"], key]))
        links = [self.design, *(self.rows[n] for n in names)]
        span = self.goal["source_map"]["conditions"][key]
        if not margin:
            self.add("OPEN_THRESHOLD", key, level, self.goal,
                     f"The current allocation cannot bound the predicate {key}.",
                     span=span, quantity=f"{key} margin", units=unit(None), claims=claims,
                     alternatives=["unbounded answer", "unsupported decision map"],
                     links=links, evidence={"predicate": key, "reason": condition["reason"]})
            return
        protected = condition["threshold_status"] == COVERED
        required = condition["required_margin_si"] if protected else "0/1"
        label = "reserve" if protected else "threshold"
        excluded = condition["status"] == OUTSIDE
        code = "EXCLUDED_THRESHOLD" if excluded else "OPEN_THRESHOLD"
        message = (f"The conditional margin excludes {key}." if excluded else
                   f"The margin does not establish the {label} for {key}.")
        self.add(code, (key, label), level, self.goal, message, span=span,
                 quantity=f"{key} margin", units=unit(margin["dimension"]),
                 required=interval(required, None, strict=condition["strict"]),
                 observed=interval(*margin["bounds_si"]), claims=claims, links=links,
                 alternatives=_causes(margin), evidence={
                     "predicate": key, "threshold_status": condition["threshold_status"],
                     "reserve_status": condition["reserve_status"], "required_margin_si": condition["required_margin_si"],
                     "assignments": names})

    def issues(self):
        for level in ("fine", "coarse"):
            stage = self.report[level]
            if stage:
                for key, answer in stage["answers"].items():
                    self.answer(key, answer, level)
                for key, condition in stage["conditions"].items():
                    self.condition(key, condition, level)
        return self.items.values()


def findings(graph):
    """Report numerical contradictions before interpreting physical decision margins."""
    rows = {row["name"]: row for row in graph["nodes"]}
    items = [issue for report in graph.get("error_budgets", ())
             for issue in _Budget(rows, report).issues()]
    order = ("CONFLICTING_REFERENCE", "UNIDENTIFIED_EFFECT", "OPEN_THRESHOLD",
             "EXCLUDED_THRESHOLD", "MISSED_ALLOWANCE")
    return sorted(items, key=lambda item: order.index(item["code"]))
