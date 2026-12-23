"""Certify values gained by a lower bound or ruled out by a tighter outer bound."""
from scicert.core.errors import require
from . import calibrated_posterior_native as polygon, coupled_mesh_refinement_bounds as bounds


MODULE = "SciCert.UQ.ProxyDiscrimination"
METHODS = (MODULE + ".contains_iff", bounds.MODULE + ".change_sound")


def emit(lines, audits, finding, children, budget):
    claims, proofs = [], []
    coarse = children["coarse"]
    for mesh, child in children.items():
        report = finding["meshes"][mesh]
        for phase, key, flag, inner, outer in (
                ("prior", "prior_target", "false", "priorInner", "priorOuter"),
                ("fit", "conditioned_target", "true", "attainedLower", "attainedUpper")):
            combined = phase + "Bounds"
            original = f"{coarse}.physicalSet coarse docs {flag}"
            at_input = f"{coarse}.physicalSet {coarse}.requestValue {coarse}.originalValues {flag}"
            prefix = mesh + phase.capitalize()
            previous = report[key]
            require(type(previous.get("exact")) is bool, bounds.BINDING)
            bounds._bounds(lines, prefix, previous, budget)
            binding = (f"{prefix}.lower = {child}.{inner} ∧ {prefix}.upper = {child}.{outer} ∧ "
                       f"decide ({prefix}.lower = {prefix}.upper) = {str(previous['exact']).lower()}")
            label = prefix + "Original"
            bounds.checked(lines, audits, label, binding)
            claims.append(binding)
            proofs.append(label)
            effects = report["refinement_effects"][key]
            for field, name, included, excluded, positive in (
                    ("newly_attained_value", "Gained", combined + ".lower", prefix + ".lower", True),
                    ("newly_excluded_value", "Removed", prefix + ".upper", combined + ".upper", False)):
                value = effects[field]
                value_term = "none" if value is None else f"some ({polygon._q(value, budget)})"
                witness = prefix + name
                lines.append(f"def {witness} : Option ℚ := {value_term}")
                checked = witness + "Checked"
                args = f"{included} {excluded} {witness}"
                bounds.checked(lines, audits, checked, f"{bounds.MODULE}.checkChange {args} = true")
                physical = f"({original})" if positive else f"(fun y => ¬ {original} y)"
                actual = f"({at_input})" if positive else f"(fun y => ¬ {at_input} y)"
                meaning = witness + "Meaning"
                consequence = (f"fun y hit _ => {combined}Sound.1 y hit" if positive
                               else f"fun y _ miss member => miss ({combined}Sound.2 y member)")
                lines.append(f"theorem {meaning} : {bounds.MODULE}.changeMeaning {actual} {args} := "
                             f"{bounds.MODULE}.change_sound _ _ _ _ ({consequence}) {checked}")
                bounds.audit(lines, audits, meaning)
                claims.append(f"{bounds.MODULE}.changeMeaning {physical} {args}")
                proofs.append(meaning)
    lines.append(f"def meshEffects (coarse : SciCert.Wire.Value) (docs : {coarse}.Materials) : Prop := "
                 + " ∧ ".join(f"({claim})" for claim in claims))
    lines.append(f"theorem originalMeshEffects : meshEffects {coarse}.requestValue {coarse}.originalValues := "
                 + "⟨" + ",".join(proofs) + "⟩")
    bounds.audit(lines, audits, "originalMeshEffects")
