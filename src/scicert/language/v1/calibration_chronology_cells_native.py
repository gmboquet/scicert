"""Render source-bound certificates for the normalized cells of a chronology study."""
from scicert.core.errors import require
from scicert.evidence import calibration_chronology_posterior as evidence, calibration_mixture_posterior as mixture
from scicert.evidence import continuous_history as history
from . import calibrated_posterior_native as polygon, joint_identification_native as joint


MODULE = "SciCert.UQ.CalibrationChronologyCells"
JOINT_MODULE = "SciCert.UQ.CalibrationChronologyJointSources"
JOINT_METHODS = tuple(JOINT_MODULE + "." + name for name in ("Inputs.certify", "all_original", "row_bounds"))
METHODS = (MODULE + ".certify", MODULE + ".Inputs.certify",
           "SciCert.UQ.CoupledChronologyPrior.conditional_bounds")
AUDIT = "originalWindowCells"
BINDING = "CALIBRATION_CHRONOLOGY_CELL_BINDING"


WINDOW_FLAGS = "recoveredWindowFlags"


def cell_term(volume, masses, budget):
    def band(field):
        return polygon._band(masses[field], budget)

    def triple(fields):
        return "⟨" + ",".join(band(key) for key in fields) + "⟩"

    fitted, fresh, orders = "none", "none", "none"
    if masses is not None:
        fitted = f"(some {triple(mixture.MASS_FIELDS)})"
        if "future_event" in masses:
            fresh = "(some " + triple(("evidence", *evidence.FORECAST_MASSES)) + ")"
        if "joint_future_event" in masses:
            fresh = "(some " + triple(("evidence", *evidence.JOINT_FORECAST_MASSES)) + ")"
        if "order" in masses:
            pairs = ",".join(f"({band(k)},{band(k + '_complement')})" for k in evidence.ORDER_OUTPUTS)
            orders = f"(some ⟨{pairs}⟩)"
    return f"⟨{polygon._q(volume, budget)},{fitted},{fresh},{orders}⟩"


def _child_cell(row, mode, forecast, ordered, budget, *, rectangle=False):
    token = history._budget.set(budget)
    try:
        masses, volume = evidence._component(row, mode, forecast, budget, ordered=ordered, joint=rectangle)
        report = None if masses is None else {k: history._wire(v) for k, v in masses.items()}
        return cell_term(history._text_q(volume), report, budget)
    finally:
        history._budget.reset(token)


def emit(src, *, forecast, ordered, rectangle=False):
    finding, budget = src.finding, src.budget
    windows = sorted(finding["chronology_prior"]["windows"])
    require(finding["histories"].keys() == src.laws.keys(), BINDING)
    forecast_query = [
        "  let fresh ← futureRegistration r docs",
        f"  let query : Option {MODULE}.Forecast := some ⟨fresh.channel,publishedFutureWidth,fresh.interval⟩",
    ] if forecast else [f"  let query : Option {MODULE}.Forecast := none"]
    inputs = JOINT_MODULE if rectangle else MODULE
    row = f"⟨history,q.withheld,q.event,q.first,q.second,window,query,{str(ordered).lower()}⟩"
    if rectangle:
        forecast_query.extend([
            "  let selected ← futureRegistration r docs",
            "  let rectangle := SciCert.UQ.CoupledJointPrediction.instruments selected publishedChronologyJointWidths",
        ])
        row = f"⟨{row},rectangle⟩"
    src.lines.extend([
        "def recoveredWindowCell (r : Value) (docs : Materials) (world mode : String) :",
        f"    Option ({inputs}.Inputs {len(src.axes)}) := do",
        "  let q ← declaredPrior r docs",
        "  let law ← q.roster.lookup world",
        "  let window ← q.windows.lookup mode",
        *forecast_query,
        "  let history ← mixtureWorld r docs world law",
        f"  return {row}",
    ])
    flags = (f"x.fit.ordered = {str(ordered).lower()}" if rectangle else
             f"x.forecast.isSome = {str(forecast).lower()} ∧ x.ordered = {str(ordered).lower()}")
    src.lines.extend([
        f"theorem {WINDOW_FLAGS} (r : Value) (docs : Materials) (w m : String)"
        f" (x : {inputs}.Inputs {len(src.axes)})",
        "    (found : recoveredWindowCell r docs w m = some x) :",
        f"    {flags} := by",
        "  unfold recoveredWindowCell at found",
        "  obtain ⟨q,_,found⟩ := Option.bind_eq_some_iff.mp found",
        "  obtain ⟨law,_,found⟩ := Option.bind_eq_some_iff.mp found",
        "  obtain ⟨band,_,found⟩ := Option.bind_eq_some_iff.mp found",
        *(["  obtain ⟨query,_,found⟩ := Option.bind_eq_some_iff.mp found"] if forecast or rectangle else []),
        "  obtain ⟨history,_,found⟩ := Option.bind_eq_some_iff.mp found",
        "  cases Option.some.inj found",
        "  rfl" if rectangle else "  exact ⟨rfl,rfl⟩",
    ])
    src.audit(WINDOW_FLAGS)
    entries, claims = [], []
    for i, (world, row) in enumerate(sorted(finding["histories"].items())):
        require(row["component_masses"].keys() == set(windows), BINDING)
        if forecast:
            require(row["component_future_reading_masses"].keys() == set(windows), BINDING)
        if rectangle:
            require(row["component_joint_future_reading_masses"].keys() == set(windows), BINDING)
        if ordered:
            require(row["component_order_masses"].keys() == set(windows), BINDING)
        for j, mode in enumerate(windows):
            stem = f"windowCell{i}_{j}"
            world_key, mode_key = joint._string(world), joint._string(mode)
            key = f"({world_key},{mode_key})"
            term = _child_cell(row, mode, forecast, ordered, budget, rectangle=rectangle)
            src.lines.append(f"def {stem} : {MODULE}.Cell := {term}")
            entries.append(f"({key},{stem})")
            claims.append((stem, key, world_key, mode_key))
    src.lines.extend([
        f"def publishedWindowCells : List ((String × String) × {MODULE}.Cell) := {joint._list(entries)}",
        f"def windowCellSound (r : Value) (docs : Materials) (entry : (String × String) × {MODULE}.Cell) : Prop :=",
        "  ∃ original, recoveredWindowCell r docs entry.1.1 entry.1.2 = some original ∧ original.Sound entry.2",
    ])
    for stem, key, world, mode in claims:
        selected = f"recoveredWindowCell requestValue originalValues {world} {mode}"
        proof = stem + "Checks"
        src.checked(proof, f"(({selected}).map (fun input => input.checked {stem})) = some true")
        src.lines.extend([
            f"theorem {stem}Sound : windowCellSound requestValue originalValues ({key},{stem}) := by",
            f"  obtain ⟨cell,bound,good⟩ := Option.map_eq_some_iff.mp {proof}",
            f"  exact ⟨cell,bound,cell.certify (by decide) {stem} good⟩",
        ])
        src.audit(stem + "Sound")
    src.lines.extend([
        f"theorem {AUDIT} : ∀ x ∈ publishedWindowCells, windowCellSound requestValue originalValues x := by",
        "  unfold publishedWindowCells",
        *(f"  refine List.forall_mem_cons.mpr ⟨{stem}Sound,?_⟩" for stem, *_ in claims),
        "  intro x impossible; cases impossible",
    ])
    src.audit(AUDIT)
    return AUDIT, "(∀ x ∈ publishedWindowCells, windowCellSound r docs x)"
