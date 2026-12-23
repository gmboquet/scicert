"""Bind inclusive threshold decisions to the reported upper components and original physical witnesses."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.numerics.closed_intervals import endpoint

from . import joint_identification_native as joint

MODULE = "SciCert.UQ.WindowEvent"
NAMESPACE = "SciCertWindowHistory"
METHODS = [f"{MODULE}.may_sound", f"{MODULE}.verifies_sound"]


def audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def checked(lines, audits, name, statement, code):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, code))
    audit(lines, audits, name)


def _witness(lines, audits, stem, i, name, phase, truth, witness, raw, axes, budget):
    key = "Yes" if truth else "No"
    label = stem + key
    side = str(truth).lower()
    fit = phase == "fit"
    require(witness["world"] == name and witness["endpoint"] in ("lower", "upper"), "WINDOW_NATIVE_WITNESS")
    index = witness["branch_index"]
    if fit:
        require(type(index) is int and 0 <= index < len(raw["branches"]), "WINDOW_NATIVE_WITNESS_BRANCH")
        branch = raw["branches"][index]["projection"]
    else:
        require(index is None, "WINDOW_NATIVE_WITNESS_BRANCH")
        branch = raw["prior_projection"]
    q, point, _ = branch[witness["endpoint"]]
    require(endpoint(witness["value"]) == q and set(witness["nuisance"]) == set(axes)
            and tuple(endpoint(witness["nuisance"][k]) for k in axes) == tuple(point), "WINDOW_NATIVE_ENDPOINT")
    lines.extend([f"def {label}Value : ℚ := {feasibility._rational(q, budget)}",
                  f"def {label}Point : List ℚ := {feasibility._numbers(point, budget)}"])
    upper = str(witness["endpoint"] == "upper").lower()
    depth = len(raw["channels"]) if fit else 0
    checked(lines, audits, label + "Leaf",
            f"({MODULE}.endpoints {depth} {upper} {phase}Tree{i})[{index if fit else 0}]? "
            f"= some ({label}Value,{label}Point)", "WINDOW_NATIVE_WITNESS_BRANCH")
    channels = "c.base.sensors" if fit else "[]"
    flag = str(fit).lower()
    verify = (f"{MODULE}.verifies {len(axes)} c.base.prior {channels} c.target.base c.target.coefficients "
              f"{label}Point {label}Value")
    checked(lines, audits, label + "Verified", f"checkedWorld{i}.map (fun c => {verify}) = some true",
            "WINDOW_NATIVE_PHYSICAL_WITNESS")
    side_proof = f"{MODULE}.side registeredAtLeast {side} registeredThreshold ({label}Value : ℝ)"
    lines.extend([f"theorem {label}Side : {side_proof} := by",
                  f"  norm_num [{MODULE}.side, {MODULE}.holds, registeredAtLeast, registeredThreshold, {label}Value]",
                  f"theorem {label}Assignment : ∃ c, checkedWorld{i} = some c ∧ c.realizableAt {flag}",
                  f"    (fun j => ({feasibility.MODULE}.entry {label}Point j : ℝ)) ({label}Value : ℝ) := by",
                  f"  cases hc : checkedWorld{i} with",
                  f"  | none => have bad := {label}Verified; simp [hc] at bad",
                  "  | some c =>",
                  f"    have hv : {verify} = true := by simpa [hc] using {label}Verified",
                  f"    have ex : c.exact = true := by simpa [hc] using worldKind{i}",
                  f"    have facts := {MODULE}.verifies_sound hv",
                  f"    have real := c.at_exact {flag} _ facts.1 ex",
                  "    rw [facts.2] at real",
                  "    exact ⟨c, rfl, real⟩",
                  f"theorem {label}Witness : physical{phase.title()}{i} ({label}Value : ℝ) ∧ {side_proof} := by",
                  f"  obtain ⟨c,hc,real⟩ := {label}Assignment",
                  f"  exact ⟨⟨c,hc,_,real⟩,{label}Side⟩"])
    audit(lines, audits, label + "Assignment")
    audit(lines, audits, label + "Witness")
    return label + "Value", label + "Witness"


def _assessment(lines, audits, stem, report, ranges, pred, upper, witnesses):
    status = report["status"]
    yes, no = witnesses
    flags = [str(report[k]).lower() for k in ("event_possible_in_enclosure", "complement_possible_in_enclosure")]
    yes_may, no_may = (f"{MODULE}.may registeredAtLeast {b} registeredThreshold {ranges}" for b in ("true", "false"))
    checked(lines, audits, stem + "Sides", f"({yes_may}, {no_may}) = ({flags[0]}, {flags[1]})", "WINDOW_NATIVE_THRESHOLD_SIDES")
    evidence = f"{str(yes is not None).lower()} {str(no is not None).lower()}"
    checked(lines, audits, stem + "Status",
            f"{MODULE}.classify registeredAtLeast registeredThreshold {ranges} {evidence} = {joint._string(status)}",
            "WINDOW_NATIVE_THRESHOLD_STATUS")
    lines.append(f"theorem {stem}Conclusion : {MODULE}.conclusion {joint._string(status)} ({pred}) "
                 "registeredAtLeast registeredThreshold := by")
    if status == "empty-world-class":
        lines.append(f"  exact fun y hy => {upper} y hy")
    elif status == "contingent":
        require(yes is not None and no is not None, "WINDOW_NATIVE_CONTINGENCY")
        lines.append(f"  exact ⟨⟨_,{yes[1]}⟩,⟨_,{no[1]}⟩⟩")
    elif status in ("forced", "excluded"):
        forced = status == "forced"
        witness = yes if forced else no
        require(witness is not None, "WINDOW_NATIVE_EVENT_EXISTENCE")
        may, selector, positive = (no_may, "snd", "false") if forced else (yes_may, "fst", "true")
        lines.extend([f"  refine ⟨⟨_,{witness[1]}.1⟩, ?_⟩", "  intro y hy",
                      "  by_contra h" if forced else "  intro h",
                      f"  have impossible : {may} = false := congrArg Prod.{selector} {stem}Sides",
                      f"  have hit : {may} = true := {MODULE}.may_sound (ge := registeredAtLeast) (yes := {positive})",
                      f"    (threshold := registeredThreshold) ({upper} y hy) h",
                      "  exact Bool.noConfusion (hit.symm.trans impossible)"])
    else:
        require(status == "inconclusive", "WINDOW_NATIVE_THRESHOLD_STATUS")
        lines.append("  exact rfl")
    audit(lines, audits, stem + "Conclusion")


def world(lines, audits, i, name, phase, report, raw, axes, exact, budget):
    stem = phase + "Event" + str(i)
    witnesses = []
    for truth, key in ((True, "satisfying_witness"), (False, "violating_witness")):
        witness = report[key]
        require(witness is None or exact, "WINDOW_NATIVE_OUTER_WITNESS")
        witnesses.append(None if witness is None else
                         _witness(lines, audits, stem, i, name, phase, truth, witness, raw, axes, budget))
    pred = f"physical{phase.title()}{i}"
    upper = f"{stem}Upper"
    ranges = f"{phase}Set{i}"
    proof = f"({phase}Range{i} y).mp" if exact else f"{phase}Range{i} y"
    lines.extend([f"theorem {upper} (y : ℝ) : {pred} y → {projection.MODULE}.covers y {ranges} :=",
                  f"  {proof}"])
    _assessment(lines, audits, stem, report, ranges, pred, upper, witnesses)
    return witnesses


def aggregate(lines, audits, phase, report, world_specs, finding, exact):
    field = "event" if phase == "fit" else "prior_event"
    stem = phase + "Event"
    witnesses = []
    for truth, key in ((True, "satisfying_witness"), (False, "violating_witness")):
        w = report[key]
        if w is None:
            require(all(entry[field][key] is None for entry in finding["worlds"].values()), "WINDOW_NATIVE_AGGREGATE_WITNESS")
            witnesses.append(None)
            continue
        name = w["world"]
        require(name in finding["worlds"] and finding["worlds"][name][field][key] == w, "WINDOW_NATIVE_AGGREGATE_WITNESS")
        i, entry = next((i, s) for i, s in enumerate(world_specs) if s["world_id"] == name)
        value, proof = entry[field][0 if truth else 1]
        label = stem + ("Yes" if truth else "No") + "Witness"
        hm = "List.mem_cons.mpr (Or.inl rfl)"
        for _ in range(i):
            hm = f"List.mem_cons_of_mem _ ({hm})"
        lines.extend([f"theorem {label} : {phase}Original ({value} : ℝ) ∧",
                      f"    {MODULE}.side registeredAtLeast {str(truth).lower()} registeredThreshold ({value} : ℝ) := by",
                      f"  refine ⟨({phase}OriginalLink _).mp ?_, {proof}.2⟩",
                      f"  exact ⟨⟨{joint._string(name)},physical{phase.title()}{i},{phase}Set{i}⟩,{hm},{proof}.1⟩"])
        audit(lines, audits, label)
        witnesses.append((value, label))
    upper = stem + "Upper"
    projected = (f"({phase}Projection y).mp" if exact else f"{phase}Projection y")
    lines.extend([f"theorem {upper} (y : ℝ) (h : {phase}Original y) : {projection.MODULE}.covers y {phase}Published :=",
                  f"  {projected} (({phase}OriginalLink y).mpr h)"])
    _assessment(lines, audits, stem, report, phase + "Published", phase + "Original", upper, witnesses)
