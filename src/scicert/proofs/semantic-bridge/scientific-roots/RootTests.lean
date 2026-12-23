import ProofConstruction
namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

theorem cut_removes_only_exact_identity (source replacement : List (TypedRef "assumption"))
    (discharged other : TypedRef "assumption") (different : other ≠ discharged) (member : other ∈ source) :
    other ∈ cutClosure source replacement discharged := by
  apply (mem_canonicalRefs _ _).mpr
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨member,by simpa using different⟩)

theorem cut_discharges_independent_replacement (source replacement : List (TypedRef "assumption"))
    (discharged : TypedRef "assumption") (independent : discharged ∉ replacement) :
    discharged ∉ cutClosure source replacement discharged := by
  simpa [cutClosure,mem_canonicalRefs] using independent

theorem active_premise_is_declared {entries approval reference}
    (view : CertificateView entries approval reference) (premise : TypedRef "certificate") (used : premise ∈ view.active) :
    premise ∈ view.header.payload.value.premises := view.activeDeclared premise used

theorem smaller_risk_is_preferred (first second : RiskAtomData) (smaller : first.failure.value < second.failure.value) :
    preferredRisk first second = true := by simp [preferredRisk,smaller]

theorem tied_risks_use_certificate_identity (first second : RiskAtomData)
    (same : first.failure.value = second.failure.value) :
    preferredRisk first second = decide (first.bound.raw.digest ≤ second.bound.raw.digest) := by simp [preferredRisk,same]

theorem unsupported_mean_cannot_be_a_primitive_leaf {entries Γ input}
    (unique : Graph.UniqueEntries entries) (atom : CoreAtom entries Γ input)
    (experiment : TypedRef "experiment") (enclosure tail : TypedRef "certificate") (procedure : TypedRef "procedure") :
    (certifyCoreLeaf unique (.mean experiment enclosure procedure tail) atom).isNone = true := by cases atom <;> rfl

theorem zero_fuel_has_no_derivation {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") : (buildProof unique approval 0 reference).isNone = true := rfl

theorem conjunction_cannot_hide_physical_head {entries Γ input rest}
    (head : TypedProposition entries Γ input) (tail : TypedPropositions entries Γ rest)
    (arity : 2 ≤ (input::rest).length) (physical : mathematical head = false) :
    mathematical (.conjunction arity (.cons head tail)) = false := by simp [mathematical,mathematicalChildren,physical]

theorem implication_cannot_hide_physical_conclusion {entries Γ a b}
    (premise : TypedProposition entries Γ a) (conclusion : TypedProposition entries Γ b)
    (physical : mathematical conclusion = false) : mathematical (.implication premise conclusion) = false := by
  simp [mathematical,physical]

#print axioms cut_removes_only_exact_identity
#print axioms cut_discharges_independent_replacement
#print axioms active_premise_is_declared
#print axioms smaller_risk_is_preferred
#print axioms tied_risks_use_certificate_identity
#print axioms unsupported_mean_cannot_be_a_primitive_leaf
#print axioms zero_fuel_has_no_derivation
#print axioms conjunction_cannot_hide_physical_head
#print axioms implication_cannot_hide_physical_conclusion
end SciCert.Scientific.Roots
