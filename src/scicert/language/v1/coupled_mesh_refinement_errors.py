"""Bind the two error reports to the same original physical target and dated instruments."""
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import calibrated_posterior_native as polygon, joint_identification_native as joint


MODULE = "SciCert.UQ.CoupledHistoryErrors"
METHODS = ()
BINDING = "COUPLED_MESH_REFINEMENT_ERRORS"


def _target(row, budget):
    values = [joint._string(row["state"]), polygon._band(row["age_bounds"], budget)]
    values.extend(polygon._q(row[k], budget) for k in ("solver_error", "chronology_error", "reduction_error", "structural_error"))
    return "⟨" + ",".join(values) + "⟩"


def _reading(row, budget):
    values = [polygon._q(row[k], budget) for k in ("solver_error", "chronology_error", "structural_error",
                                                     "calibration_output_discrepancy")]
    values.extend((polygon._band(row["reading_bounds"], budget), joint._string(row["reading_digest"]),
                   joint._string(row["calibration_digest"])))
    ages = [polygon._band(row[k], budget) for k in ("age_bounds", "reading_age_bounds")]
    return "⟨⟨" + ",".join(values) + "⟩," + ",".join(ages) + "⟩"


def emit(lines, audits, finding, namespace, children, budget):
    worlds = {}
    for name, row in sorted(finding["worlds"].items()):
        worlds.setdefault(row["dynamics"], name)
    wrapper = joint._string(finding["model_digest"])
    docs = children["coarse"] + ".originalValues"
    conditions, checked = [], []
    for phase in ("coarse", "fine"):
        mesh, child = finding["meshes"][phase], children[phase]
        targets, sensors = mesh["target_error_bounds"], mesh["reading_error_bounds"]
        require(targets.keys() == sensors.keys() == worlds.keys(), BINDING)
        for i, (pin, name) in enumerate(worlds.items()):
            budget.tick()
            stem = phase + "Errors" + str(i)
            rows = polygon._quoted_map(sensors[pin], lambda row: _reading(row, budget))
            lines.append(f"def {stem} : {MODULE}.TargetError × List (String × {MODULE}.DatedReadingError) := "
                         f"({_target(targets[pin], budget)},{rows})")
            named_law = f"{joint._string(name)} {joint._string(pin)}"
            def proposition(req, originals):
                return (f"({child}.recoverWorld {req} {originals} {named_law}).bind "
                        f"(fun w => {MODULE}.errorReport w {originals} {wrapper}) = some {stem}")
            conditions.append(proposition(phase + "Req", "docs"))
            claim = proposition(child + ".requestValue", docs)
            proof = stem + "Checked"
            lines.append(f"theorem {proof} : {claim} := " + kernel_decision(claim, BINDING))
            lines.append(f"#print axioms {proof}")
            audits.append(f"{namespace}.{proof}")
            checked.append(proof)
    require(conditions, BINDING)
    conjunction = " ∧ ".join(conditions)
    lines.append(f"def documentedMeshErrors (coarseReq fineReq : SciCert.Wire.Value) "
                 f"(docs : {children['coarse']}.Materials) : Prop := {conjunction}")
    lines.append(f"theorem originalMeshErrors : documentedMeshErrors {children['coarse']}.requestValue "
                 f"{children['fine']}.requestValue {docs} := ⟨" + ",".join(checked) + "⟩")
    lines.append("#print axioms originalMeshErrors")
    audits.append(f"{namespace}.originalMeshErrors")
