"""Closed signatures of the investigation amendment. No data readers are invoked here."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from .ast import LanguageError
from .types import unit_info


@dataclass(frozen=True)
class Form:
    result: str
    fields: dict[str, str]
    obligations: tuple[str, ...]
    effect: str = "pure"


# '?' marks an optional argument. '@' refers to a question member.
# A sort name refers to one graph member. 'many:' preserves reference order.
FORMS = {
    "timeline": Form("Clock", dict(epoch="label", schedule="label", reserve="delay",
                                    origin="?seconds", issue="?seconds"),
                     ("release_and_receipt", "clock_order"), "read"),
    "frame": Form("Frame", dict(axes="label", datum="label", unit="label", handedness="?label",
                                vertical="?label", epoch="?label", first="?indices", count="?indices",
                                precision="?distance"), ("orientation", "datum", "coordinate_error")),
    "transform": Form("Frame", dict(frame="Frame", to="Frame", method="label", parity="label",
                                    shift="coordinates", error="distance"),
                      ("frame_registration", "orientation", "coordinate_error")),
    "position": Form("Location", dict(frame="Frame", coordinates="coordinates", error="distance"),
                     ("coordinate_error", "point_support")),
    "cell": Form("Location", dict(frame="Frame", index="indices", lower="coordinates", upper="coordinates",
                                  error="distance"), ("coordinate_error", "measure_error", "cell_coverage")),
    "region": Form("Region", dict(frame="Frame", clock="Clock", geometry="label", support="label"),
                   ("geometry_original", "measure_and_support"), "read"),
    "source": Form("Original", dict(asset="label", role="label", on="Region", use="?label",
                                    origin="?seconds", sampling="?label", start="?seconds", stop="?seconds",
                                    issued="?seconds", widths="?widths", lag="?seconds", missing="?label",
                                    lower="?numeric", upper="?numeric", samples="?samples", highs="?samples",
                                    fit_at="?seconds", representation="?label"),
                   ("original", "availability", "permission", "uncertainty"), "read"),
    "stock": Form("State", dict(initial="Original"), ("opening_support", "initial_error")),
    "law": Form("Closure", dict(value="numeric"), ("closure_domain", "constitutive_error")),
    "exponential": Form("Closure", dict(argument="scalar"), ("transcendental_enclosure",)),
    "guard": Form("Applicability", dict(test="bool"), ("domain_invariance",)),
    "balance": Form("Evolution", dict(field="State", rate="numeric"),
                    ("signed_balance", "dimensions", "initial_condition")),
    "boundary": Form("Boundary", dict(on="Region", part="label", family="label", value="numeric",
                                    inventory="?numeric", residual="?numeric"),
                     ("boundary_support", "trace_units", "orientation")),
    "method": Form("Method", dict(space="label", time="label", step="duration", levels="count",
                                  tolerance="tolerance", horizon="?duration", work="?count"), ("applicability", "consistency")),
    "solve": Form("Trajectory", dict(equations="many:Evolution", boundaries="many:Boundary",
                                     guards="many:Applicability", method="Method", iterations="count"),
                  ("boundary_coverage", "existence", "stability", "coupling", "refinement",
                   "spatial_error", "time_error", "iteration_error", "roundoff", "conservation"), "solver"),
    "summary": Form("Observable", dict(solution="Trajectory", value="numeric", mode="label", window="window"),
                    ("aggregation_support", "propagated_error"), "solver"),
    "crossing": Form("Probability", dict(series="Observable", level="numeric", weights="Original",
                                         direction="label"), ("joint_weights", "first_crossing", "timing")),
    "warning_benefit": Form("DecisionValue", dict(event="Probability", false_alarm="scalar",
                                                  miss="scalar", late="scalar"),
                            ("action_losses", "matched_opportunities", "timely_delivery")),
    "sensor": Form("Instrument", dict(readings="Original", calibration="label", errors="label",
                                     support="label", at="?Location", response="?label", scale="?numeric",
                                     calibration_lower="?numeric", calibration_upper="?numeric",
                                     noise="?numeric", bias="?numeric", shared="?label"),
                   ("calibration_window", "error_dependence", "measurement_support"), "read"),
    "observe": Form("Match", dict(prediction="Observable", sensor="Instrument", operator="label"),
                    ("alignment", "discrepancy", "observation_error"), "read"),
    "simulate": Form("Simulation", dict(solution="Trajectory", goal="Goal", horizon="duration",
                                        paths="count", work="count", delivery="delay", mode="label",
                                        projections="?many:Match", budgets="?many:ErrorBudget",
                                        safe_prefix="?Observable"),
                     ("solver_error", "boundary_residual", "measurement_support"), "solver"),
    "rival": Form("Rival", dict(site="Closure", value="numeric"),
                  ("comparable_mechanism", "applicability", "independent_contrast")),
    "infer": Form("Inference", dict(variables="many:Original", observations="many:Match", family="label",
                                   budget="count", run="?Simulation", depth="?count", work="?count",
                                   rivals="?many:Rival", held="?many:Match"), ("identifiability", "fit_split", "remaining_set"), "solver"),
    "answer": Form("Assignment", dict(target="@unknown", value="value"), ("enclosure",)),
    "requirement": Form("Goal", dict(decision="@decision", answers="many:Assignment",
                                     requires="?many:Goal", lead="?duration"),
                        ("assumptions", "constraints", "threshold_separation")),
    "allowance": Form("Allowance", dict(binding="Assignment", center="numeric", tolerance="numeric",
                                        shared="?label", sensitivity="?numeric"),
                      ("component_enclosure", "shared_source")),
    "allocation": Form("Allocation", dict(goal="Goal", components="many:Allowance", reserve="?numeric"),
                       ("coverage", "margin", "joint_attainability")),
    "error_term": Form("ErrorTerm", dict(binding="Assignment", cause="label", effect="?numeric",
                                        evidence="label", shared="?label"),
                       ("effect_enclosure", "dependence_evidence")),
    "reference_band": Form("ReferenceBand", dict(binding="Assignment", center="numeric", radius="numeric",
                                                basis="label"), ("reference_independence", "reference_error")),
    "error_budget": Form("ErrorBudget", dict(design="Allocation", terms="many:ErrorTerm",
                                           references="?many:ReferenceBand", probe="label"),
                         ("complete_error_budget", "threshold_separation")),
    "hazard": Form("Hazard", dict(components="many:Allowance", bound="scalar"),
                   ("joint_failure_bound", "population_support")),
    "ultimate": Form("Ultimate", dict(goal="Goal", designs="many:Allocation", hazards="many:Hazard",
                                      population="label", risk="scalar"),
                     ("target_adoption", "denominator", "risk_budget", "preselection")),
    "assess": Form("Assessment", dict(goal="Goal", observations="many:Match", groups="label", protocol="label",
                                      reference="label", inference="?Inference"),
                   ("sealed_prediction", "coverage", "independence", "comparator", "uncertainty"), "read"),
    "cycle": Form("Cycle", dict(run="Simulation", change="Proposal", policy="Ultimate",
                                design="Allocation", route="count", work="count", memory="count"),
                  ("preselection", "preserved_population", "matched_resources", "independent_assessment"), "solver"),
    "remeasure": Form("Proposal", dict(site="Match", sensor="Instrument", trigger="@revision",
                                      comparison="Assessment", expect="label", contrary="label",
                                      rounds="count", slots="count"),
                      ("locked_support", "calibration", "cost", "paired_comparison", "rollback"), "solver"),
    "revise": Form("Proposal", dict(site="Closure", value="numeric", trigger="@revision", comparison="Assessment",
                                   expect="label", contrary="label", rounds="count", slots="count"),
                   ("locked_parent", "development_only", "cost", "paired_comparison", "rollback"), "solver"),
}
LABELS = {
    ("source", "representation"): ("REPRESENTATION", {"native"}),
    ("source", "sampling"): ("SUPPORT", {"instant", "mean", "forecast"}),
    ("source", "missing"): ("MISSING", {"open", "refuse"}),
    ("sensor", "response"): ("RESPONSE", {"identity", "quadratic"}),
    ("source", "role"): ("ROLE", {"fixed", "fit", "initial", "issue", "score", "confirm"}),
    ("source", "use"): ("EFFECT", {"predict", "develop", "validate", "confirm"}),
    ("boundary", "family"): ("BOUNDARY", {"value", "flux", "ledger"}),
    ("method", "space"): ("METHOD", {"lumped", "finite_volume"}),
    ("method", "time"): ("METHOD", {"automatic", "euler", "backward_euler"}),
    ("summary", "mode"): ("SUPPORT", {"mean", "instant", "minimum", "maximum", "max_abs", "integral"}),
    ("crossing", "direction"): ("CROSSING", {"up", "down"}),
    ("observe", "operator"): ("OBSERVATION", {"outlet_mean", "well_mean", "outlet_instant", "well_instant"}),
    ("infer", "family"): ("INFERENCE", {"feasible_set"}),
    ("assess", "protocol"): ("VALIDATION", {"first_crossing", "joint_limits"}),
}
EXPRESSIONS = {"value", "scalar", "numeric", "bool", "tolerance"}
LITERALS = {"samples", "seconds", "widths", "label", "duration", "window", "delay", "count", "indices", "distance", "coordinates"}


def insist(ok, code, message, node):
    if not ok:
        raise LanguageError("INVESTIGATION_" + code, message, node.span)


def arguments(member):
    call = member["value"]
    insist(call["callee"].kind == "name", "OPERATION", "Resolve the operation before use", call["callee"])
    op = call["callee"]["name"]
    insist(op in FORMS, "OPERATION", f"unavailable scientific operation {op}", call["callee"])
    form = FORMS[op]
    args = {}
    for arg in call["arguments"]:
        key = arg["name"]
        insist(key in form.fields and key not in args, "FIELDS", f"unexpected or repeated {op} field {key}", arg)
        args[key] = arg["value"]
    missing = sorted(k for k, kind in form.fields.items() if not kind.startswith("?") and k not in args)
    insist(not missing, "FIELDS", f"{op} needs {', '.join(missing)}", call)
    insist((member["type"] is not None) == (op == "source"), "TYPE",
           "give an explicit value type on each source and only on a source", member)
    return op, args


def literal(op, key, kind, node):
    if kind == "samples":
        from .simulation_contract import samples
        return samples(node)
    if kind in {"seconds", "widths"}:
        from .measurement_clock import time_literal
        return time_literal(kind, node)
    if kind in {"indices", "distance", "coordinates"}:
        from .investigation_frames import literal_vector
        return literal_vector(kind, node)
    if kind == "label":
        insist(node.kind == "string" and 0 < len(node["value"]) <= 512
               and node["value"] == node["value"].strip(), "FIELDS", f"{op}.{key} needs a label", node)
        value = node["value"]
        if (op, key) in LABELS:
            code, allowed = LABELS[op, key]
            insist(value in allowed, code, f"unsupported {op}.{key} {value}", node)
        if op == "frame" and key == "axes":
            axes = value.split(",")
            insist(1 <= len(axes) <= 3 and len(set(axes)) == len(axes)
                   and all(part and part == part.strip() for part in axes), "FRAME", "declare ordered axes", node)
        if op == "frame" and key == "unit":
            try:
                units = unit_info(value)
            except LanguageError as exc:
                raise LanguageError("INVESTIGATION_FRAME", exc.message, node.span) from None
            insist(units[0] == unit_info("m")[0] and value in {"m", "cm", "mm", "km"},
                   "FRAME", "use an explicit metre, centimetre, millimetre or kilometre chart", node)
        return value
    if kind == "count":
        insist(node.kind == "number" and node["text"].isdigit() and 0 < int(node["text"]) < 2**31,
               "LIMIT", f"{op}.{key} needs a bounded positive integer", node)
        return int(node["text"])
    if kind == "window" and node.kind == "string" and node["value"] == "horizon":
        return "horizon"
    insist(node.kind == "quantity" and node["unit"] == "s", "CLOCK", f"express {key} in seconds", node)
    value = Fraction(node["text"])
    insist(0 <= value < 2**63 and (kind == "delay" or value > 0), "CLOCK", "invalid duration", node)
    return str(value)


def refs(kind, node):
    many = kind.startswith("many:")
    if many:
        insist(node.kind == "array" and node["items"], "FIELDS", "expected a nonempty reference list", node)
    members = node["items"] if many else (node,)
    insist(all(ref.kind == "name" for ref in members), "TYPE", "use named declarations here", node)
    names = [ref["name"] for ref in members]
    insist(len(set(names)) == len(names), "FIELDS", "repeated reference", node)
    return names
