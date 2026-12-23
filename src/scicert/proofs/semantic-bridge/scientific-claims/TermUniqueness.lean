import ClaimTerms

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects

theorem wireTerm_unique {input first second} (a : WireTerm input first) (b : WireTerm input second) : first = second := by
  let fuel := max first.height second.height + 1
  obtain ⟨av,ap,ae⟩ := decodeRaw_complete a fuel (by dsimp [fuel]; omega)
  obtain ⟨bv,bp,be⟩ := decodeRaw_complete b fuel (by dsimp [fuel]; omega)
  have same : av = bv := Option.some.inj (ap.symm.trans bp)
  exact ae.symm.trans ((congrArg Subtype.val same).trans be)

theorem typedTerm_source_unique {Γ firstType secondType input}
    (first : Term Γ firstType) (second : Term Γ secondType)
    (a : WireTerm input (erase first)) (b : WireTerm input (erase second)) :
    (⟨firstType,first⟩ : (τ : Ty) × Term Γ τ) = ⟨secondType,second⟩ := by
  have source := wireTerm_unique a b
  have da := elaborate_complete first
  have db := elaborate_complete second
  rw [source] at da
  exact Option.some.inj (da.symm.trans db)

theorem checkedTerm_unique {Γ τ} (first second : CheckedTerm Γ τ) (same : first.input = second.input) : first = second := by
  rcases first with ⟨fi,ft,fs,fg⟩
  rcases second with ⟨si,st,ss,sg⟩
  dsimp only at same
  subst si
  have typed := typedTerm_source_unique ft st fs ss
  have terms : ft = st := eq_of_heq (Sigma.mk.inj typed).2
  subst st
  rfl

theorem quantity_source_meaning {Γ firstUnit secondUnit} (first : CheckedTerm Γ (.quantity firstUnit))
    (second : CheckedTerm Γ (.quantity secondUnit)) (same : first.input = second.input) (ρ : Env realModel Γ) :
    quantityDenote ρ first = quantityDenote ρ second := by
  have secondSource : WireTerm first.input (erase second.term) := same ▸ second.source
  have terms := typedTerm_source_unique first.term second.term first.source secondSource
  have units : firstUnit = secondUnit := Ty.quantity.inj (congrArg Sigma.fst terms)
  subst secondUnit
  have equal := checkedTerm_unique first second same
  subst second
  rfl

theorem typedRef_raw_injective {kind} {first second : TypedRef kind} (same : first.raw = second.raw) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem modelView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : ModelView entries reference) : first = second :=
  Option.some.inj ((resolveModel_complete unique first).symm.trans (resolveModel_complete unique second))
theorem procedureView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : ProcedureView entries reference) : first = second :=
  Option.some.inj ((resolveProcedure_complete unique first).symm.trans (resolveProcedure_complete unique second))
theorem matrixView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : MatrixView entries reference) : first = second :=
  Option.some.inj ((resolveMatrix_complete unique first).symm.trans (resolveMatrix_complete unique second))
theorem vectorView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : VectorView entries reference) : first = second :=
  Option.some.inj ((resolveVector_complete unique first).symm.trans (resolveVector_complete unique second))
theorem experimentView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : ExperimentView entries reference) : first = second :=
  Option.some.inj ((resolveExperiment_complete unique first).symm.trans (resolveExperiment_complete unique second))

theorem boundObject_unique {entries kind α} {codec : Codec α} {reference}
    (unique : Graph.UniqueEntries entries) (first second : BoundObject entries kind codec reference) : first = second :=
  Option.some.inj ((resolveObject_complete unique first).symm.trans (resolveObject_complete unique second))

#print axioms wireTerm_unique
#print axioms typedTerm_source_unique
#print axioms checkedTerm_unique
#print axioms quantity_source_meaning
#print axioms typedRef_raw_injective
#print axioms modelView_unique
#print axioms procedureView_unique
#print axioms matrixView_unique
#print axioms vectorView_unique
#print axioms experimentView_unique
#print axioms boundObject_unique
end SciCert.Scientific.Claims
