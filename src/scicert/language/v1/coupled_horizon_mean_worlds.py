"""Bind fitted and prior mean ranges to the registered state of a single physical world."""
from types import SimpleNamespace

from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import calibrated_posterior_native as polygon, calibrated_projection_native as projection
from . import coupled_attainment_native as attained, coupled_history_native as flow
from . import coupled_mesh_refinement_bounds as brackets, joint_identification_native as joint


NAMESPACE = "SciCertCoupledHorizonMean"
MODULE = "SciCert.UQ.CoupledHorizonMean"
SUBWINDOW_MODULE = "SciCert.UQ.CoupledSubwindowMean"
BRACKETS = brackets.MODULE
CHILD = flow.NAMESPACE
AT = f"{CHILD}.requestValue {CHILD}.originalValues"
PARAMS = f"(req : Value) (docs : {CHILD}.Materials)"
BINDING = "COUPLED_HORIZON_MEAN_NATIVE_BINDING"
COVERS = attained.COVERS
STATE = f"{CHILD}.checkedWorld"


def audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def checked(lines, audits, name, prop):
    lines.append(f"theorem {name} : {prop} := " + kernel_decision(prop, BINDING))
    audit(lines, audits, name)


def conjunction(lines, audits, name, terms):
    claim = " ∧ ".join(f"({prop})" for prop, _ in terms)
    proofs = ",".join(proof for _, proof in terms)
    lines.extend([f"def {name} {PARAMS} : Prop := {claim}",
                  f"theorem {name}Checked : {name} {AT} := ⟨{proofs}⟩"])
    audit(lines, audits, name + "Checked")


def bracket_claim(lines, audits, label, record, pred, proof):
    bands = label.replace("Exact", "Bounds", 1)
    expected = str(record["exact"]).lower()
    eq_test = f"decide ({bands}.lower = {bands}.upper) = {expected}"
    checked(lines, audits, label + "Flag", eq_test)
    terms = [(f"{BRACKETS}.Brackets ({pred}) {bands}", proof), (eq_test, label + "Flag")]
    if record["exact"]:
        actual = pred.replace("req docs", AT)
        lines.extend([
            f"theorem {label} (y : ℝ) : ({actual}) y ↔ {COVERS} y {bands}.upper :=",
            f"  {BRACKETS}.exact_range {proof} (of_decide_eq_true {label}Flag) y",
        ])
        audit(lines, audits, label)
        terms.append((f"∀ y, ({pred}) y ↔ {COVERS} y {bands}.upper", label))
    return terms


def _registration(lines, audits, i, name, row, child, axes, budget, subwindow):
    pin, state_mean = row["dynamics"], row["state_mean"]
    trace = child["ode_traces"][pin]
    require(state_mean.keys() == {"state", "affine_constant", "affine_coefficients", "solver_error"}
            and state_mean["affine_coefficients"].keys() == set(axes) and
            state_mean["state"] == trace["target"]["state"] and row["dynamics"] == child["worlds"][name]["dynamics"], BINDING)
    src = SimpleNamespace(axes=axes, budget=budget)
    form = flow._affine_form(src, state_mean, lambda x: polygon._q(x, budget))
    state = joint._string(state_mean["state"])
    module = SUBWINDOW_MODULE if subwindow else MODULE
    world = "w window" if subwindow else "w"
    lines.extend([
        f"def source{i} {PARAMS} := {CHILD}.recoverWorld req docs {joint._string(name)} {joint._string(pin)}",
        f"def physical{i} {PARAMS} (fit : Bool) (y : ℝ) : Prop :=",
        f"  ∃ w, source{i} req docs = some w ∧ {module}.possible {world} fit y",
        f"def meanForm{i} : {flow.FORM} := {form}",
        f"def meanRadius{i} : ℚ := {polygon._q(state_mean['solver_error'], budget)}",
        f"def registeredMean{i} (w : {flow.ORIGINALS}.World {len(axes)}) : Prop :=",
        f"  {module}.admitted w window = true ∧ (w.states.get w.targetProbe.state).name = {state} ∧",
        f"    {module}.response {world} = (meanForm{i},meanRadius{i})",
        f"def sourceMean{i} (w : {flow.ORIGINALS}.World {len(axes)}) : Prop :=",
        f"  registeredMean{i} w ∧ {module}.SourceMeans w window ∧ ∀ fit y, {module}.possible {world} fit y ↔",
    ])
    if subwindow:
        lines.append(f"    {module}.originalPossible w window fit y")
    else:
        lines.extend([
            f"    ∃ z Y, SciCert.Statistics.AffineFeasibility.Fits {len(axes)} w.prior z ∧",
            "      w.law.Equation ((window.upper-window.lower : ℚ) : ℝ) z Y ∧",
            "      (fit = true → ∀ c ∈ w.channels, c.originalCompatible z Y) ∧",
            "      y = SciCert.UQ.DissipativeWindowOriginals.actualMean w window Y",
        ])
    # Expand the transparent proposition when the kernel builds its decision procedure.
    test = (f"{module}.admitted w window = true ∧ (w.states.get w.targetProbe.state).name = {state} ∧ "
            f"{module}.response {world} = (meanForm{i},meanRadius{i})")
    checked(lines, audits, f"meanData{i}", f"{STATE}{i}.map (fun w => decide ({test})) = some true")
    lines.extend([
        f"theorem originalMeanData{i} : ∃ w, {STATE}{i} = some w ∧ sourceMean{i} w := by",
        f"  obtain ⟨w,hw,_⟩ := {CHILD}.priorAttainmentOriginal{i}",
        f"  change {STATE}{i} = some w at hw",
        f"  have good : registeredMean{i} w := by simpa [registeredMean{i},hw] using meanData{i}",
        f"  exact ⟨w,hw,good,{module}.source_means w window good.1,{module}.possible_original_iff w window good.1⟩",
    ])
    terms = [(f"∃ w, source{i} req docs = some w ∧ sourceMean{i} w", f"originalMeanData{i}"),
             (f"{CHILD}.originalWorldReadings{i} req docs", f"{CHILD}.sharedReadingRealization{i}")]
    if "interaction_model" in trace:
        terms.append((f"{CHILD}.originalProductClaims{i} (source{i} req docs)", f"{CHILD}.originalProductAndMean{i}"))
    elif "forcing_trend_model" in trace:
        terms.append((f"{flow.TREND_ORIGINALS}.Certified {flow.strings(trace['physical_state_order'])} (source{i} req docs)",
                      f"{CHILD}.trendWorld{i}"))
    elif "finite_horizon_error_rule" in trace:
        terms.append((f"{CHILD}.nonexpansiveClaim{i} (source{i} req docs)", f"{CHILD}.originalNonexpansive{i}"))
    return terms


def emit(lines, audits, i, name, row, child, raw, projected, attainment, budget, *, subwindow=False):
    axes = child["nuisance_axes"]
    terms = _registration(lines, audits, i, name, row, child, axes, budget, subwindow)
    module = SUBWINDOW_MODULE if subwindow else MODULE
    world = "w window" if subwindow else "w"
    admitted_world = "w window sourceMean.1.1" if subwindow else "w"
    source_proof = "sourceMean" if subwindow else "_"
    src = SimpleNamespace(axes=axes, budget=budget)
    ordered = sorted(projected["channels"], key=lambda k: (len(projected["channels"][k]["nominal_bands"]), k))
    for phase, key, flag in (("prior", "prior_mean", "false"), ("fit", "conditioned_mean", "true")):
        before = phase == "prior"
        record = row[key]
        bs, tree, b = (phase + suffix + str(i) for suffix in ("Branches", "Tree", "Bounds"))
        tree_literal = (projection._leaf(projected["prior_projection"], budget) if before else
                        projection._tree(lines, i, tuple(raw[0]), projected, ordered, budget))
        items = [attainment["prior_branch"]] if before else attainment["attained_branches"]
        if not before:
            require(record["attainable_lower_bound"] == attainment["attainable_lower_bound"], BINDING)
        lines.extend([
            f"def {bs} : List {attained.MODULE}.Branch := " +
            joint._list(attained._branch(src, [] if before else ordered, v) for v in items),
            f"def {tree} : {projection.TREE}.Tree := {tree_literal}",
        ])
        brackets._bounds(lines, b, record, budget)
        inner = f"{bs}.all ({module}.branchOK {world} {flag}) = true"
        upper = f"{module}.project {world} {flag} {tree} = some {b}.upper"
        good = phase + "Certificates" + str(i)
        checked(lines, audits, good, f"{STATE}{i}.map (fun w => decide ({inner} ∧ {upper})) = some true")
        checked(lines, audits, bs + "Union", f"{attained.MODULE}.intervals {bs} = {b}.lower")
        pred = f"physical{i} req docs {flag}"
        lines.extend([
            f"theorem {b}Sound : {BRACKETS}.Brackets (physical{i} {AT} {flag}) {b} := by",
            f"  obtain ⟨w,hw,{source_proof}⟩ := originalMeanData{i}",
            f"  have cert : {inner} ∧ {upper} := by simpa [hw] using {good}",
            "  constructor",
            "  · intro y member",
            f"    exact ⟨w,hw,{module}.lower_sound {admitted_world} {flag} {bs} cert.1 y ({bs}Union.symm ▸ member)⟩",
            "  · rintro y ⟨v,hv,hit⟩",
            f"    change {STATE}{i} = some v at hv",
            "    have same : w = v := Option.some.inj (hw.symm.trans hv)",
            "    subst v",
            f"    exact {module}.outer_sound {admitted_world} {flag} {tree} {b}.upper cert.2 y hit",
        ])
        terms.extend(bracket_claim(lines, audits, phase + "Exact" + str(i), record, pred, b + "Sound"))
        if items:
            proof = phase + "Inhabited" + str(i)
            lines.extend([
                f"theorem {proof} : ∃ y, physical{i} {AT} {flag} y := by",
                f"  obtain ⟨w,hw,_⟩ := originalMeanData{i}",
                f"  have cert : {inner} ∧ {upper} := by simpa [hw] using {good}",
                f"  have present : ∃ branch, branch ∈ {bs} := ⟨_,List.Mem.head _⟩",
                "  obtain ⟨branch,member⟩ := present",
                f"  obtain ⟨y,hy⟩ := {module}.branch_inhabited {world} {flag} branch ((List.all_eq_true.mp cert.1) branch member)",
                "  exact ⟨y,w,hw,hy⟩",
            ])
            audit(lines, audits, proof)
            terms.append((f"∃ y, ({pred}) y", proof))
    status = row["fit_status"]
    require(status in ("inhabited", "excluded", "unresolved") and
            (status == "inhabited") == bool(attainment["attained_branches"]), BINDING)
    lines.append(f"def fitStatus{i} := {joint._string(status)}")
    rule = f"{BRACKETS}.fitStatus (!fitBranches{i}.isEmpty) fitBounds{i} = fitStatus{i}"
    checked(lines, audits, f"classified{i}", rule)
    terms.append((rule, f"classified{i}"))
    if status == "excluded":
        terms.append((f"¬ ∃ y, physical{i} req docs true y", f"{BRACKETS}.empty_range fitBounds{i}Sound (by decide +kernel)"))
    conjunction(lines, audits, f"worldClaim{i}", terms)
