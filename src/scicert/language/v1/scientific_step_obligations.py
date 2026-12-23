"""Generate conditional real-valued step and sample decisions from the chosen grid."""

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read

MODULE = "GeoLean.Numerics.DecisionStep"
GOAL = "conditional_step_transfer_and_sample_sides"
SOURCE = {"path": "lean/GeoLean/Numerics/DecisionStep.lean",
          "revision": "314c0b6a51858b5a082d866b7ad19b12580ccedc", "sha256": "sha256:2882988e1de3c62a80b4dd90085de74282f17dc508c992ca5f57c31dbaf8c8bc"}


def _rows(time, comparisons):
    implicit = time["scheme"] == "backward_euler"
    plan = time["plan"]
    steps, checks = [], []
    for position in plan["accepted"]:
        step = plan["attempts"][position]
        gain = read(step["amplification"])
        defect = read(step["local_defect_si"])
        entry = {key: step[key] for key in ("identity", "parent", "start_value_si", "start_error_si",
                 "candidate_si", "end_error_si", "amplification", "step_s", "local_defect_si")}
        entry["flow_defect_si"] = wire(gain * defect if implicit else defect)
        entry["solve_radius_si"] = step["iterations"][-1]["algebraic_error_si"] if implicit else "0/1"
        entry["residual_si"] = step["iterations"][-1]["residual_si"] if implicit else "0/1"
        steps.append(entry)
    samples = {row["time_s"]: row for row in time["projection"]["samples"]}
    for event in time["events"]:
        if event["kind"] == "sampled":
            for row in comparisons(samples, event):
                if row["judgment"] != "open":
                    continue
                case = "spansBelow" if event["direction"] == "at_or_below" else "spansAbove"
                checks.append({"event": event["id"], "threshold_si": event["threshold_si"],
                               "case": case, **samples[row["time_s"]]})
    return {"scheme": time["scheme"], "domain_si": plan["domain_si"], "slope": plan["slope_s_inverse"],
            "curvature_si": plan["curvature_bound_si"], "state_limit_si": time["state_error_si"],
            "conclusion": "conditional_endpoint_radius_and_indeterminacy_from_the_interval_alone",
            "steps": steps, "samples": checks}


def obligations(experiment, missing, comparisons):
    time = experiment.get("temporal")
    selection = experiment.get("method_selection")
    result = []
    if selection is not None and selection["choice"] is None:
        result.append(missing({"selection": selection["identity"]}, "no_applicable_method",
                              ("qualified_solver",), {"eligibility": selection["candidates"]}))
    if not time or time["scheme"] not in {"forward_euler", "backward_euler"}:
        return result
    plan = time["plan"]
    subject = {k: time[k] for k in ("identity", "model", "state", "law", "request", "clock", "scheme",
                                     "state_error_si", "events", "samples_s", "update_identity")}
    subject["selection"] = selection["identity"] if selection else None
    result.extend([
        missing(subject, "domain_admissibility", ("initial_state_in_domain", "vector_field_inward",
                "piecewise_smooth", "guarded_divisors"), {"domain_si": plan.get("domain_si"),
                "relation": "solution_remains_in_box_for_entire_clock"}, empirical=("adopted_regime",)),
        missing(subject, "exact_step_map", ("law_jacobian_enclosure", "unique_stage_on_domain",
                "rate_curvature_enclosure", "exact_or_bounded_algebraic_residual"),
                {"relation": "derive_stability_local_defect_and_solve_premises_for_every_step",
                 "steps": [s["identity"] for s in plan["attempts"]], "status": plan["status"]}),
        missing(subject, "observation_correspondence", ("accepted_grid_chain", "opening_error",
                "linear_interpolation_remainder", "one_sided_limit_ownership"),
                {"relation": "true_sample_within_projected_radius", "target": digest(time["projection"])},
                empirical=("calibrated_operator", "instrument_time_support")),
    ])
    if plan["status"] != "CONDITIONAL_COMPLETE_GRID" or not plan["accepted"]:
        return result
    statement = _rows(time, comparisons)
    names = {"transfer", *(check["case"] for check in statement["samples"])}
    record = {"goal": GOAL, "subject": subject, "statement": statement, "proof_source": SOURCE,
              "declarations": [MODULE + "." + label for label in sorted(names)],
              "formal_premises": ["opening_error", "stable_exact_step_map", "local_flow_defect",
                                  "stage_error", "sample_enclosure"],
              "empirical_assumptions": [], "status": "PENDING_NAMED_KERNEL_REPLAY"}
    return [*result, {**record, "identity": digest(record)}]


def _rat(value):
    q = read(value)
    return f"(({q.numerator} : ℝ) / {q.denominator})"


def render(obligation):
    """Use only checked rational fields and fixed identifiers in the Lean fragment."""
    rows = obligation["statement"]
    lines, names = [], []
    for i, step in enumerate(rows["steps"]):
        u, v, a, e, d, r, b, h, defect, residual = (_rat(step[key]) for key in (
            "start_value_si", "candidate_si", "amplification", "start_error_si", "flow_defect_si",
            "solve_radius_si", "end_error_si", "step_s", "local_defect_si", "residual_si"))
        left, right = map(_rat, rows["slope"])
        lo, hi = map(_rat, rows["domain_si"])
        limit, curvature = _rat(rows["state_limit_si"]), _rat(rows["curvature_si"])
        if rows["scheme"] == "backward_euler":
            stability = (f"0 < 1 - {h} * {right} ∧ {a} * (1 - {h} * {right}) = 1 ∧ "
                         f"{d} = {a} * {defect} ∧ {r} = {a} * {residual}")
        else:
            stability = (f"|1 + {h} * {left}| ≤ {a} ∧ |1 + {h} * {right}| ≤ {a} ∧ "
                         f"{d} = {defect} ∧ {r} = 0")
        lines += [f"theorem bounds_{i} : {lo} ≤ {v} ∧ {v} ≤ {hi} ∧ {b} ≤ {limit} ∧",
                  f"    {defect} = {h} * {h} * {curvature} / 2 ∧ {stability} := by norm_num",
                  f"theorem transport_{i} (F : ℝ → ℝ) (x y : ℝ)",
                  f"    (opening : |x - {u}| ≤ {e})",
                  f"    (stable : |F x - F {u}| ≤ {a} * |x - {u}|)",
                  f"    (defect : |y - F x| ≤ {d}) (solve : |F {u} - {v}| ≤ {r}) :",
                  f"    |y - {v}| ≤ {b} := by",
                  f"  exact {MODULE}.transfer (F := F) (a := {a}) (by norm_num) opening stable defect solve",
                  "    (by norm_num)"]
        names.extend((f"bounds_{i}", f"transport_{i}"))
    for i, sample in enumerate(rows["samples"]):
        c, r, t = (_rat(sample[key]) for key in ("value_si", "radius_si", "threshold_si"))
        low, high, lemma = (("≤", "<", "spansBelow") if sample["case"] == "spansBelow"
                            else ("<", "≤", "spansAbove"))
        lines += [f"theorem undecided_{i} : ∃ a b : ℝ, |a - {c}| ≤ {r} ∧ |b - {c}| ≤ {r} ∧",
                  f"    a {low} {t} ∧ {t} {high} b := by",
                  f"  exact {MODULE}.{lemma} (c := {c}) (r := {r}) (t := {t}) (by norm_num) (by norm_num)"]
        names.append(f"undecided_{i}")
    return lines, ["SciCert.GeneratedMethodProof." + name for name in names]
