import CommonProgram

namespace SciCert.Scientific.Shared
open SciCert.Scientific.Objects

/- These tests quantify over arbitrary scientific goals and contexts. They are
   proofs of the composition/effect properties, not a runtime Boolean oracle. -/
theorem self_cut_keeps_assumption (reference : AssumptionId) :
    reference∈Logic.cutEffects [reference] [reference] reference :=
  Logic.cut_preserves_self _ _ _ (by simp)

theorem closed_native_output {context p} (certificate : IntervalOutput.Certificate p) (world : Claims.World) :
    Logic.meaning (atomMeaning context) (.atom (.output (OutputGoal.ofData p))) world :=
  (Logic.ProofDAG.registered (r:=registry context) (.output certificate)).closed world

theorem validation_does_not_add_active_effects {context claim other ids validation}
    (main : Logic.ProofDAG (registry context) claim ids)
    (checked : Logic.ProofDAG (registry context) other validation) :
    Nonempty (Logic.ProofDAG (registry context) claim ids) := ⟨.validate main checked⟩

theorem source_context_prevents_interpretation_change {p} (a b : OutputContext p) : a.holds ↔ b.holds := by
  have same := outputContext_unique a b
  rw [same]

theorem native_declaration_cannot_hide_legacy (r : TypedRef "statement") (conclusion : Formula) :
    ¬NativeTyped (.implication (.atom (.legacyStatement r)) conclusion) := fun h => h.1

theorem native_declaration_checks_false_antecedent (r : TypedRef "statement") :
    ¬NativeTyped (.implication .falsity (.atom (.legacyStatement r))) := fun h => h.2

theorem legacy_effect_has_no_native_invariance_authority (context : Context) (r : TypedRef "assumption") :
    ¬NativeEffect context (.legacy r) := id

theorem unknown_native_effect_has_no_invariance_authority (context : Context) (r : Ref03 "assumption")
    (missing : context.nativeDeclaration r=none) : ¬NativeEffect context (.native r) := by
  rintro ⟨declaration,found⟩
  rw [missing] at found
  contradiction

#print axioms legacy_effect_has_no_native_invariance_authority
#print axioms unknown_native_effect_has_no_invariance_authority
#print axioms self_cut_keeps_assumption
#print axioms closed_native_output
#print axioms validation_does_not_add_active_effects
#print axioms source_context_prevents_interpretation_change
#print axioms native_declaration_cannot_hide_legacy
#print axioms native_declaration_checks_false_antecedent
end SciCert.Scientific.Shared
