"""Bind a dissipative reference path and its mean to one original fitted ODE world."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.numerics.coupled_history import DISSIPATIVE_FORMAT, TREND_FORMAT
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import joint_identification_native as joint


NAMESPACE = "SciCertDissipativeWindow"
CALCULUS = "SciCert.UQ.DissipativeWindowMean"
MODULE = "SciCert.UQ.DissipativeWindowOriginals"
TREND = "SciCert.UQ.DissipativeTrendWindow"
RATE = "SciCert.UQ.DissipativeWindowRate"
MODULES = (CALCULUS, MODULE, TREND)
METHODS = (CALCULUS + ".decay", CALCULUS + ".window_mean", MODULE + ".equilibrium_identity",
           MODULE + ".initial_distance", MODULE + ".mean_error", MODULE + ".mean_enclosed",
           TREND + ".mean_error", TREND + ".mean_enclosed")
IMPORTS = (MODULE, TREND)
BINDING = "DISSIPATIVE_WINDOW_NATIVE_BINDING"


def _form(form, axes, budget):
    budget.tick()
    require(type(form) is dict and form.keys() == {"affine_constant", "affine_coefficients"}
            and type(form["affine_coefficients"]) is dict and form["affine_coefficients"].keys() == set(axes), BINDING)
    coeffs = joint._list(polygon._q(form["affine_coefficients"][axis], budget) for axis in axes)
    return f"⟨{polygon._q(form['affine_constant'], budget)},{coeffs}⟩"


def _report(reduction, axes, budget):
    strings = ("dynamics_format", "state", "support", "time_datum", "time_unit")
    factors = ("weighted_dissipation_margin", "initial_scaled_distance_bound", "spin_up_factor",
               "time_averaging_factor", "transient_error", "solver_error")
    require(type(reduction) is dict and reduction.get("dynamics_format") in (DISSIPATIVE_FORMAT, TREND_FORMAT), BINDING)
    trending = reduction["dynamics_format"] == TREND_FORMAT
    regions = ("reference_initial", "reference_velocity") if trending else ("equilibrium",)
    range_field = "window_reference_box_range" if trending else "equilibrium_box_range"
    required = {*strings, *factors, *regions, range_field, "unit", "horizon", "window", "state_order",
                "state_scales", "nuisance_bounds", "mean_box_enclosure"}
    if trending:
        required.add("window_reference")
    require(reduction.keys() == required, BINDING)
    states = reduction["state_order"]
    require(type(states) is list and states and all(type(s) is str for s in states) and len(set(states)) == len(states)
            and all(type(reduction[k]) is str for k in strings) and reduction["state"] in states
            and all(type(reduction[k]) is dict for k in (*regions, "state_scales", "nuisance_bounds"))
            and all(reduction[k].keys() == set(states) for k in (*regions, "state_scales"))
            and reduction["nuisance_bounds"].keys() == set(axes), BINDING)

    def q(x):
        return polygon._q(x, budget)

    initial, *slopes = ([_form(reduction[key][state], axes, budget) for state in states] for key in regions)
    target_index = states.index(reduction["state"])
    selected = _form(reduction["window_reference"], axes, budget) if trending else initial[target_index]
    box = joint._list(polygon._band(reduction["nuisance_bounds"][axis], budget) for axis in axes)
    values = [*(joint._string(reduction[k]) for k in strings),
              *(polygon._band(reduction[k], budget) for k in ("horizon", "window")),
              flow.strings(states), joint._list(q(reduction["state_scales"][s]) for s in states), box,
              *(q(reduction[k]) for k in factors),
              *(polygon._band(reduction[k], budget) for k in (range_field, "mean_box_enclosure"))]
    # The coupled decoder admits canonical difference units for physical states.
    unit = reduction["unit"]
    require(type(unit) is dict and unit.keys() == {"type", "scale", "offset"} and type(unit["type"]) is dict
            and unit["type"].keys() == {"kind", "dimension"} and unit["type"]["kind"] == "difference", BINDING)
    dimension = unit["type"]["dimension"]
    require(type(dimension) is list and len(dimension) == 7
            and all(type(x) is int and -127 <= x <= 127 for x in dimension), BINDING)
    chart = "⟨.difference ⟨" + ",".join(map(str, dimension)) + f"⟩,{q(unit['scale'])},{q(unit['offset'])}⟩"
    return (joint._list(initial), joint._list(slopes[0]) if slopes else None, target_index,
            selected, "⟨" + ",".join(values) + "⟩", chart)


def emit_world(lines, audits, i, name, pin, axes, reduction, budget, *, window="window", rate=None):
    """Emit inside SciCertDissipativeWindow after its adopted requestValue and window."""
    forms, velocities, index, selected, report, chart = _report(reduction, axes, budget)
    n = len(axes)
    child = flow.NAMESPACE
    source = f"{child}.checkedWorld{i}"
    state = joint._string(reduction["state"])
    pin_literal = joint._string(pin)
    base = f"w {window} referenceInitial{i}"
    lines.append(f"def referenceInitial{i} : List {flow.FORM} := {forms}")
    if velocities is None:
        method = MODULE
        arguments = base
        center = f"{MODULE}.coordinate referenceInitial{i} w.targetProbe.state"
    else:
        method = TREND
        lines.append(f"def referenceVelocity{i} : List {flow.FORM} := {velocities}")
        arguments = f"{base} referenceVelocity{i} {index}"
        center = f"{method}.center {arguments}"
    equalities = (f"{method}.admitted {arguments} = true ∧ "
                  f"{method}.view {arguments} = reduction{i} ∧ "
                  f"{center} = meanReference{i}")
    lines.extend([f"def meanReference{i} : {flow.FORM} := {selected}",
                  f"def reduction{i} : {MODULE}.Report := {report}",
                  f"def stateChart{i} : SciCert.Scientific.Measures.Unit := {chart}",
                  f"def transient{i} : ℚ := reduction{i}.transientError",
                  f"def enclosure{i} : ℚ × ℚ := reduction{i}.meanEnclosure"])

    def audit(label):
        lines.append(f"#print axioms {label}")
        audits.append(f"{NAMESPACE}.{label}")

    def checked(label, statement):
        lines.append(f"theorem {label} : {statement} := " + kernel_decision(statement, BINDING))
        audit(label)

    lines.append(f"theorem registeredWorld{i} : {source} = {child}.recoverWorld {child}.requestValue "
                 f"{child}.originalValues {joint._string(name)} {pin_literal} := rfl")
    audit(f"registeredWorld{i}")
    checked(f"registeredAxes{i}", f"{MODULE}.axes? requestValue {child}.originalValues = some {flow.strings(axes)}")
    checked(f"registeredUnit{i}", f"({MODULE}.stateUnit? {child}.originalValues {pin_literal} {state}).bind "
            f"(SciCert.Scientific.MeasureSource.unit? 256) = some stateChart{i}")
    checked(f"checkedReduction{i}", f"{source}.map (fun w => decide ({equalities})) = some true")
    world = f"(w : {flow.ORIGINALS}.World {n}) (hw : {source} = some w)"
    point = f"(z : Fin {n} → ℝ)"
    feasible = f"(hz : SciCert.Statistics.AffineFeasibility.Fits {n} w.prior z)"
    trajectory = "(Y : ℝ → Fin w.states.length → ℝ)"
    solution = "(sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y)"
    mean = f"{MODULE}.actualMean w {window} Y"

    lines.extend([f"theorem originalReduction{i} {world} : {equalities} := by",
                  f"  simpa [hw] using checkedReduction{i}",
                  f"theorem meanError{i} {world} {point} {feasible} {trajectory} {solution} :",
                  f"    |{mean} - meanReference{i}.value z| ≤ (transient{i} : ℝ) := by",
                  f"  obtain ⟨admission,fields,selected⟩ := originalReduction{i} w hw",
                  f"  have radius : {method}.transient {base} = transient{i} :=",
                  f"    congrArg {MODULE}.Report.transientError fields",
                  f"  simpa only [selected,radius] using {method}.mean_error {arguments} admission z hz Y sol",
                  f"theorem originalWindowMean{i} {world} {point} {feasible} {trajectory} {solution} :",
                  f"    SciCert.UQ.ProxyCalibration.inside enclosure{i} ({mean}) := by",
                  f"  obtain ⟨admission,fields,_⟩ := originalReduction{i} w hw",
                  f"  have bounds : {method}.enclosure {arguments} = enclosure{i} :=",
                  f"    congrArg {MODULE}.Report.meanEnclosure fields",
                  f"  simpa only [bounds] using {method}.mean_enclosed {arguments} admission z hz Y sol",
                  f"theorem fittedWindowMean{i} {world} {point} {trajectory} (y : ℝ) (hy : w.realizableAt true z Y y) :",
                  f"    SciCert.UQ.ProxyCalibration.inside enclosure{i} ({mean}) :=",
                  f"  originalWindowMean{i} w hw z hy.1 Y (({child}.physicalEquation{i} w hw z Y).mp hy.2.1)"])
    for label in ("originalReduction", "meanError", "originalWindowMean", "fittedWindowMean"):
        audit(f"{label}{i}")

    if rate is not None:
        require(type(rate) is dict and rate.keys() == {"reference", "transient_error"}, BINDING)
        if velocities is None:
            rate_center = f"{RATE}.steadyReference {n}"
            margin = "w.law.margin"
            radius = f"{MODULE}.initialRadius w referenceInitial{i}"
            rate_bound = "steady_bound"
        else:
            rate_center = f"{RATE}.trendReference referenceVelocity{i} {index}"
            margin = f"({TREND}.residual w referenceInitial{i}).margin"
            radius = f"{TREND}.radius w referenceInitial{i}"
            rate_bound = "trend_bound"
        fields = (f"{rate_center} = rateReference{i} ∧ "
                  f"{RATE}.transient {margin} ({radius}) (w.law.scale w.targetProbe.state) w.start {window} = rateError{i} ∧ "
                  f"w.start ≤ {window}.lower ∧ {window}.lower < {window}.upper ∧ {window}.upper ≤ w.finish")
        lines.extend([f"def rateReference{i} : {flow.FORM} := {_form(rate['reference'], axes, budget)}",
                      f"def rateError{i} : ℚ := {polygon._q(rate['transient_error'], budget)}",
                      f"theorem rateErrorNonnegative{i} : 0 ≤ rateError{i} := by decide +kernel"])
        checked(f"checkedRateFields{i}", f"{source}.map (fun w => decide ({fields})) = some true")
        lines.extend([
            f"theorem originalRateFields{i} {world} : {fields} := by",
            f"  simpa [hw] using checkedRateFields{i}",
            f"theorem netRateError{i} {world} {point} {feasible} {trajectory} {solution} :",
            f"    |{RATE}.actualRate w {window} Y - rateReference{i}.value z| ≤ (rateError{i} : ℝ) := by",
            f"  obtain ⟨reference,err,_,_,_⟩ := originalRateFields{i} w hw",
            f"  simpa only [reference,err] using {RATE}.{rate_bound} {arguments}",
            f"    (originalReduction{i} w hw).1 z hz Y sol",
            f"theorem rateBalance{i} : {RATE}.Balance {source} {window} := by",
            "  intro w hw z Y sol",
            f"  obtain ⟨_,_,lo,lt,hi⟩ := originalRateFields{i} w hw",
            f"  exact {RATE}.mean_original_rhs w {window} z Y sol lo lt hi",
        ])
        for label in ("originalRateFields", "netRateError", "rateBalance"):
            audit(f"{label}{i}")
