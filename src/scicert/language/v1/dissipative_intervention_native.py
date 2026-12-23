"""Bind a paired forcing perturbation to the original physical study."""

from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import dissipative_window_cases as cases, joint_identification_native as joint


MODULE = "SciCert.UQ.DissipativeForcingIntervention"
METHODS = (MODULE + ".bound", MODULE + ".registered_pair")
BINDING = "DISSIPATIVE_INTERVENTION_NATIVE_BINDING"


def _audit(lines, audits, label):
    lines.append(f"#print axioms {label}")
    audits.append(f"{cases.NAMESPACE}.{label}")


def _checked(lines, audits, label, claim):
    lines.append(f"theorem {label} : {claim} := " + kernel_decision(claim, BINDING))
    _audit(lines, audits, label)


def registration(lines, audits, finding, budget):
    spec = finding["intervention"]
    fields = {"state", "start", "forcing_multiplier"}
    if type(spec) is dict and "stop" in spec:
        fields.add("stop")
    require(type(spec) is dict and spec.keys() == fields, BINDING)
    stop = f"some ({polygon._q(spec['stop'], budget)})" if "stop" in spec else "none"
    lines.append(f"def intervention : {MODULE}.Registration := "
                 f"⟨{joint._string(spec['state'])},{polygon._q(spec['start'], budget)},"
                 f"{polygon._q(spec['forcing_multiplier'], budget)},{stop}⟩")
    _checked(lines, audits, "originalIntervention", f"{MODULE}.read? requestValue = some intervention")


def emit_world(lines, audits, index, row, axes, finding, budget):
    i = index
    reduction = row["reduction"]
    effect = row["intervention_effect"]
    states = reduction["state_order"]
    intervention = finding["intervention"]
    source, target = intervention["state"], reduction["state"]
    fields = {"equilibrium", "transient_error"}
    if "stop" in intervention:
        fields.add("reference")
    require(type(effect) is dict and effect.keys() == fields
            and type(effect["equilibrium"]) is dict and effect["equilibrium"].keys() == set(states)
            and source in states and target in states, BINDING)
    shift, selected = states.index(source), states.index(target)
    forms = [cases._form(effect["equilibrium"][state], axes, budget) for state in states]
    reference = cases._form(effect["reference"], axes, budget) if "stop" in intervention else forms[selected]
    context = f"intervention window sourceState{i} effectState{i}"
    center = f"{MODULE}.center {len(axes)} intervention window effectEquilibrium{i} effectState{i}"
    original = f"{flow.NAMESPACE}.checkedWorld{i}"
    lines.extend([
        f"def sourceState{i} : Nat := {shift}",
        f"def effectState{i} : Nat := {selected}",
        f"def effectEquilibrium{i} : List {flow.FORM} := {joint._list(forms)}",
        f"def effectReference{i} : {flow.FORM} := {reference}",
        f"def effectError{i} : ℚ := {polygon._q(effect['transient_error'], budget)}",
        f"theorem effectErrorNonnegative{i} : 0 ≤ effectError{i} := by decide +kernel",
    ])
    _checked(lines, audits, f"effectInputs{i}",
             f"{original}.map (fun w => {MODULE}.admitted w {context} effectEquilibrium{i}) = some true")
    _checked(lines, audits, f"effectReduction{i}",
             f"{original}.map (fun w => decide ({MODULE}.transient w {context} effectEquilibrium{i} = effectError{i} ∧ "
             f"{center} = effectReference{i})) = some true")
    world = f"(w : {flow.ORIGINALS}.World {len(axes)}) (hw : {original} = some w)"
    lines.extend([
        f"theorem interventionBound{i} {world} (z : Fin {len(axes)} → ℝ)",
        "    (hz : SciCert.Statistics.AffineFeasibility.Fits _ w.prior) :",
        f"    |{MODULE}.actualEffect w {context} z - effectReference{i}.value z| ≤ (effectError{i} : ℝ) := by",
        f"  have admitted : {MODULE}.admitted w {context} effectEquilibrium{i} = true := by",
        f"    simpa [hw] using effectInputs{i}",
        f"  have fields : {MODULE}.transient w {context} effectEquilibrium{i} = effectError{i} ∧",
        f"      {center} = effectReference{i} := by",
        f"    simpa [hw] using effectReduction{i}",
        f"  simpa only [fields.1,fields.2] using {MODULE}.bound w {context} effectEquilibrium{i} admitted z hz",
        f"theorem originalPair{i} : {MODULE}.RegisteredPair {original} {context} :=",
        f"  {MODULE}.registered_pair {context} effectEquilibrium{i} effectInputs{i}",
    ])
    for label in ("interventionBound", "originalPair"):
        _audit(lines, audits, f"{label}{i}")
