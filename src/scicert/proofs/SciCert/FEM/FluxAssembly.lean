import SciCert.FEM.FacetGreen

/-! Actual finite-mesh Green identities with complete facet accounting.
All cells and facets occur once in the finite sum. Geometric vertex matches
and actual trace equalities cancel internal pairs; boundary terms remain. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

theorem Cell.pushFlux_continuous {n : Nat} (cell : Cell n)
    {q : Coordinates n → Coordinates n} (continuous : Continuous q) :
    Continuous (cell.pushFlux q) :=
  continuous_const.smul (cell.linear.continuous.comp (continuous.comp cell.homeomorph.symm.continuous))

theorem divergence_continuous {n : Nat} {q : Coordinates n → Coordinates n}
    (smooth : ContDiff ℝ 1 q) : Continuous (divergence q) := by
  unfold divergence
  apply continuous_finset_sum
  intro i _
  apply coordinateDerivative_continuous
  exact (contDiff_apply ℝ ℝ i).comp smooth

theorem Cell.pushDivergence_continuous {n : Nat} (cell : Cell n)
    {q : Coordinates n → Coordinates n} (smooth : ContDiff ℝ 1 q) :
    Continuous (cell.pushDivergence q) :=
  continuous_const.mul ((divergence_continuous smooth).comp cell.homeomorph.symm.continuous)

abbrev FacetSlot (n count : Nat) := Fin count × Fin (n+2)

def SeparatedMesh.flux {n count : Nat} (mesh : SeparatedMesh n count)
    (q : Fin count → Coordinates n → Coordinates n) : Coordinates n → Coordinates n :=
  mesh.field (fun i => (mesh.cell i).pushFlux (q i))

def SeparatedMesh.fluxDivergence {n count : Nat} (mesh : SeparatedMesh n count)
    (q : Fin count → Coordinates n → Coordinates n) : Coordinates n → ℝ :=
  mesh.field (fun i => (mesh.cell i).pushDivergence (q i))

def SeparatedMesh.facetContribution {n count : Nat} (mesh : SeparatedMesh (n+1) count)
    (q : Fin count → Coordinates (n+1) → Coordinates (n+1))
    (f : Coordinates (n+1) → ℝ) (slot : FacetSlot n count) : ℝ :=
  (mesh.cell slot.1).facetIntegral (q slot.1) slot.2 f

theorem SeparatedMesh.assembled_green {n count : Nat} (mesh : SeparatedMesh (n+1) count)
    {q : Fin count → Coordinates (n+1) → Coordinates (n+1)} {f : Coordinates (n+1) → ℝ}
    (smooth : ∀ i,ContDiff ℝ 1 (q i)) (scalar : ContDiff ℝ 1 f) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y)=
      ∑ slot : FacetSlot n count,mesh.facetContribution q f slot := by
  let localIntegrand (i : Fin count) (y : Coordinates (n+1)) : ℝ :=
    fderiv ℝ f y ((mesh.cell i).pushFlux (q i) y)+(mesh.cell i).pushDivergence (q i) y*f y
  have agrees (i : Fin count) :
      (fun y => fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y)
        =ᵐ[volume.restrict (mesh.cell i).domain] localIntegrand i := by
    filter_upwards [mesh.field_ae_cell (fun i => (mesh.cell i).pushFlux (q i)) i,
      mesh.field_ae_cell (fun i => (mesh.cell i).pushDivergence (q i)) i] with y fluxEq divEq
    change fderiv ℝ f y (mesh.field _ y)+mesh.field _ y*f y=_
    rw [fluxEq,divEq]
  have integrable (i : Fin count) : IntegrableOn (localIntegrand i) (mesh.cell i).domain := by
    apply ContinuousOn.integrableOn_compact (mesh.cell i).domain_compact
    apply Continuous.continuousOn
    exact ((scalar.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk ((mesh.cell i).pushFlux_continuous (smooth i).continuous))).add
      (((mesh.cell i).pushDivergence_continuous (smooth i)).mul scalar.continuous)
  rw [mesh.integral_sum _ (fun i => (integrable i).congr (agrees i).symm)]
  trans ∑ i : Fin count,∫ y in (mesh.cell i).domain,localIntegrand i y
  · exact Finset.sum_congr rfl (fun i _ => integral_congr_ae (agrees i))
  · simp_rw [show ∀ i,(∫ y in (mesh.cell i).domain,localIntegrand i y)=
        ∑ face : Fin (n+2),(mesh.cell i).facetIntegral (q i) face f from
          fun i => (mesh.cell i).canonical_green (smooth i) scalar]
    simp only [SeparatedMesh.facetContribution,Fintype.sum_prod_type]

/-- Every facet slot is either fixed (a retained boundary slot) or belongs to
a checked involutive internal pair. No submitted facet list can omit a slot. -/
structure FacetPairing {n count : Nat} (mesh : SeparatedMesh (n+1) count) where
  mate : Equiv.Perm (FacetSlot n count)
  involution : ∀ slot,mate (mate slot)=slot
  matching : ∀ slot,mate slot ≠ slot →
    FacetMatch (mesh.cell slot.1) slot.2 (mesh.cell (mate slot).1) (mate slot).2

def FacetPairing.single {n count : Nat} (mesh : SeparatedMesh (n+1) count)
    (left right : FacetSlot n count) (_different : left ≠ right)
    (matching : FacetMatch (mesh.cell left.1) left.2 (mesh.cell right.1) right.2) : FacetPairing mesh where
  mate := Equiv.swap left right
  involution slot := Equiv.swap_apply_self left right slot
  matching slot internal := by
    by_cases isLeft : slot=left
    · subst slot
      simpa using matching
    by_cases isRight : slot=right
    · subst slot
      simpa using matching.symm
    · exact (internal (Equiv.swap_apply_of_ne_of_ne isLeft isRight)).elim

def FacetPairing.boundarySum {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (q : Fin count → Coordinates (n+1) → Coordinates (n+1))
    (f : Coordinates (n+1) → ℝ) : ℝ :=
  ∑ slot : FacetSlot n count,if pairing.mate slot=slot then mesh.facetContribution q f slot else 0

theorem FacetPairing.cancel_internal {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) {q : Fin count → Coordinates (n+1) → Coordinates (n+1)}
    {f : Coordinates (n+1) → ℝ} (continuous : ∀ i,Continuous (q i)) (scalar : Continuous f)
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) (x : Coordinates n),
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x+
        (mesh.cell (pairing.mate slot).1).facetFlux (q (pairing.mate slot).1) (pairing.mate slot).2
          (permuteSimplex (pairing.matching slot internal).permutation x)=0) :
    (∑ slot : FacetSlot n count,mesh.facetContribution q f slot)=pairing.boundarySum q f := by
  classical
  let contribution := mesh.facetContribution q f
  let boundary (slot : FacetSlot n count) := if pairing.mate slot=slot then contribution slot else 0
  have pairwiseSum (slot : FacetSlot n count) :
      contribution slot+contribution (pairing.mate slot)=2*boundary slot := by
    by_cases fixed : pairing.mate slot=slot
    · simp only [boundary,if_pos fixed,fixed]
      ring
    · have cancel := (pairing.matching slot fixed).cancel_continuous
        (continuous slot.1) (continuous (pairing.mate slot).1) scalar (traces slot fixed)
      change contribution slot+contribution (pairing.mate slot)=0 at cancel
      simpa only [boundary,if_neg fixed,mul_zero] using cancel
  have reindex : (∑ slot : FacetSlot n count,contribution (pairing.mate slot))=∑ slot,contribution slot :=
    Equiv.sum_comp pairing.mate contribution
  have twice : 2*(∑ slot : FacetSlot n count,contribution slot)=2*(∑ slot,boundary slot) := by
    calc
      2*(∑ slot : FacetSlot n count,contribution slot)=
          ∑ slot : FacetSlot n count,(contribution slot+contribution (pairing.mate slot)) := by
        rw [Finset.sum_add_distrib,reindex]
        ring
      _ = ∑ slot : FacetSlot n count,2*boundary slot := Finset.sum_congr rfl (fun slot _ => pairwiseSum slot)
      _ = _ := by rw [Finset.mul_sum]
  change (∑ slot : FacetSlot n count,contribution slot)=∑ slot,boundary slot
  linarith

theorem FacetPairing.green {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) {q : Fin count → Coordinates (n+1) → Coordinates (n+1)}
    {f : Coordinates (n+1) → ℝ} (smooth : ∀ i,ContDiff ℝ 1 (q i)) (scalar : ContDiff ℝ 1 f)
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) (x : Coordinates n),
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x+
        (mesh.cell (pairing.mate slot).1).facetFlux (q (pairing.mate slot).1) (pairing.mate slot).2
          (permuteSimplex (pairing.matching slot internal).permutation x)=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y)=
      pairing.boundarySum q f := by
  rw [mesh.assembled_green smooth scalar]
  exact pairing.cancel_internal (fun i => (smooth i).continuous) scalar.continuous traces

theorem FacetPairing.boundarySum_zero_of_product {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (q : Fin count → Coordinates (n+1) → Coordinates (n+1))
    (f : Coordinates (n+1) → ℝ)
    (vanishes : ∀ slot,pairing.mate slot=slot → ∀ x ∈ reference n,
      f ((mesh.cell slot.1).facetMap slot.2 x)*(mesh.cell slot.1).facetFlux (q slot.1) slot.2 x=0) :
    pairing.boundarySum q f=0 := by
  classical
  apply Finset.sum_eq_zero
  intro slot _
  by_cases fixed : pairing.mate slot=slot
  · rw [if_pos fixed]
    change (∫ x in reference n,f ((mesh.cell slot.1).facetMap slot.2 x)*
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x)=0
    trans ∫ x in reference n,(0 : ℝ)
    · apply setIntegral_congr_fun (reference_closed n).measurableSet
      intro x hx
      exact vanishes slot fixed x hx
    · exact integral_zero _ _
  · rw [if_neg fixed]

theorem FacetPairing.boundarySum_zero {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (q : Fin count → Coordinates (n+1) → Coordinates (n+1))
    (f : Coordinates (n+1) → ℝ)
    (zeroTrace : ∀ slot,pairing.mate slot=slot → ∀ x ∈ reference n,f ((mesh.cell slot.1).facetMap slot.2 x)=0) :
    pairing.boundarySum q f=0 :=
  pairing.boundarySum_zero_of_product q f fun slot fixed x member => by
    rw [zeroTrace slot fixed x member,zero_mul]

/-- A weak integration-by-parts identity on every C1 scalar with the stated
actual boundary trace. Relating these traces to compact tests on the interior
of the physical domain is a separate topological boundary obligation. -/
theorem FacetPairing.green_zero_trace {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) {q : Fin count → Coordinates (n+1) → Coordinates (n+1)}
    {f : Coordinates (n+1) → ℝ} (smooth : ∀ i,ContDiff ℝ 1 (q i)) (scalar : ContDiff ℝ 1 f)
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) (x : Coordinates n),
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x+
        (mesh.cell (pairing.mate slot).1).facetFlux (q (pairing.mate slot).1) (pairing.mate slot).2
          (permuteSimplex (pairing.matching slot internal).permutation x)=0)
    (zeroTrace : ∀ slot,pairing.mate slot=slot → ∀ x ∈ reference n,f ((mesh.cell slot.1).facetMap slot.2 x)=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y)=0 := by
  rw [pairing.green smooth scalar traces]
  exact pairing.boundarySum_zero q f zeroTrace

#print axioms Cell.pushFlux_continuous
#print axioms divergence_continuous
#print axioms Cell.pushDivergence_continuous
#print axioms SeparatedMesh.assembled_green
#print axioms FacetPairing.single
#print axioms FacetPairing.cancel_internal
#print axioms FacetPairing.green
#print axioms FacetPairing.boundarySum_zero_of_product
#print axioms FacetPairing.boundarySum_zero
#print axioms FacetPairing.green_zero_trace
end
end SciCert.FEM.SimplexIntegration
