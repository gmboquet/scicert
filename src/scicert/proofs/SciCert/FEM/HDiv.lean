import SciCert.FEM.BoundaryGeometry
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Actual L2 fields and distributional divergence on the open mesh interior.
The finite boundary geometry supplies every compact smooth test trace; no
producer-provided weak-divergence or membership equation is required. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

theorem Cell.continuous_memLp {n : Nat} (cell : Cell n)
    {E : Type*} [NormedAddCommGroup E] {f : Coordinates n → E}
    (continuous : Continuous f) (p : ℝ≥0∞) : MemLp f p (MeasureTheory.volume.restrict cell.domain) := by
  letI : IsFiniteMeasure (MeasureTheory.volume.restrict cell.domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact cell.domain_compact.measure_lt_top⟩
  obtain ⟨bound,hbound⟩ := (cell.domain_compact.image continuous).isBounded.exists_norm_le
  have bounded : ∀ᵐ x ∂MeasureTheory.volume.restrict cell.domain,‖f x‖ ≤ bound := by
    filter_upwards [ae_restrict_mem cell.domain_compact.measurableSet] with x hx
    exact hbound (f x) ⟨x,hx,rfl⟩
  exact (memLp_top_of_bound continuous.aestronglyMeasurable.restrict bound bounded).mono_exponent le_top

theorem SeparatedMesh.field_memLp {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [NormedAddCommGroup E] (fields : Fin count → Coordinates n → E)
    (continuous : ∀ i,Continuous (fields i)) (p : ℝ≥0∞) : MemLp (mesh.field fields) p volume := by
  have localMember (i : Fin count) : MemLp ((mesh.cell i).domain.indicator (fields i)) p volume :=
    (memLp_indicator_iff_restrict (mesh.cell i).domain_compact.measurableSet).mpr
      ((mesh.cell i).continuous_memLp (continuous i) p)
  simpa [SeparatedMesh.field] using
    memLp_finset_sum Finset.univ (fun i _ => localMember i)

theorem SeparatedMesh.flux_memLp {n count : Nat} (mesh : SeparatedMesh n count)
    {q : Fin count → Coordinates n → Coordinates n} (continuous : ∀ i,Continuous (q i))
    (p : ℝ≥0∞) : MemLp (mesh.flux q) p volume :=
  mesh.field_memLp _ (fun i => (mesh.cell i).pushFlux_continuous (continuous i)) p

theorem SeparatedMesh.fluxDivergence_memLp {n count : Nat} (mesh : SeparatedMesh n count)
    {q : Fin count → Coordinates n → Coordinates n} (smooth : ∀ i,ContDiff ℝ 1 (q i))
    (p : ℝ≥0∞) : MemLp (mesh.fluxDivergence q) p volume :=
  mesh.field_memLp _ (fun i => (mesh.cell i).pushDivergence_continuous (smooth i)) p

/-- Actual distributional divergence against all compact smooth scalar tests
supported inside the given open domain, using its restricted Lebesgue measure. -/
def WeakDivergenceOn {n : Nat} (domain : Set (Coordinates n))
    (flux : Coordinates n → Coordinates n) (divergenceField : Coordinates n → ℝ) : Prop :=
  ∀ f : Coordinates n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ domain →
    (∫ y in domain,fderiv ℝ f y (flux y)+divergenceField y*f y)=0

/-- H(div) membership concerns actual L2 functions and actual test integrals,
not a declared function-space label or a finite set of sampled tests. -/
def InHdivOn {n : Nat} (domain : Set (Coordinates n))
    (flux : Coordinates n → Coordinates n) (divergenceField : Coordinates n → ℝ) : Prop :=
  MemLp flux 2 (MeasureTheory.volume.restrict domain) ∧ MemLp divergenceField 2 (MeasureTheory.volume.restrict domain) ∧
    WeakDivergenceOn domain flux divergenceField

theorem MeshBoundary.weak_divergence {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    {q : Fin count → Coordinates (n+1) → Coordinates (n+1)} (smooth : ∀ i,ContDiff ℝ 1 (q i))
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) (x : Coordinates n),
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x+
        (mesh.cell (pairing.mate slot).1).facetFlux (q (pairing.mate slot).1) (pairing.mate slot).2
          (permuteSimplex (pairing.matching slot internal).permutation x)=0) :
    WeakDivergenceOn (interior mesh.domain) (mesh.flux q) (mesh.fluxDivergence q) := by
  intro f scalar _compact supported
  have scalarC1 : ContDiff ℝ 1 f := scalar.of_le (by simp)
  have zeroTrace := boundary.zero_trace f ((subset_tsupport f).trans supported)
  have identity := pairing.green_zero_trace smooth scalarC1 traces
    (fun slot fixed x inside => zeroTrace slot fixed inside)
  have outsideInterior (y : Coordinates (n+1)) (outside : y ∉ interior mesh.domain) :
      fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y=0 := by
    have outsideSupport : y ∉ tsupport f := fun member => outside (supported member)
    rw [fderiv_of_notMem_tsupport ℝ outsideSupport,image_eq_zero_of_notMem_tsupport outsideSupport]
    simp
  have outsideDomain (y : Coordinates (n+1)) (outside : y ∉ mesh.domain) :
      fderiv ℝ f y (mesh.flux q y)+mesh.fluxDivergence q y*f y=0 :=
    outsideInterior y (fun member => outside (interior_subset member))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outsideDomain] at identity
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outsideInterior]
  exact identity

theorem MeshBoundary.hdiv {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    {q : Fin count → Coordinates (n+1) → Coordinates (n+1)} (smooth : ∀ i,ContDiff ℝ 1 (q i))
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) (x : Coordinates n),
      (mesh.cell slot.1).facetFlux (q slot.1) slot.2 x+
        (mesh.cell (pairing.mate slot).1).facetFlux (q (pairing.mate slot).1) (pairing.mate slot).2
          (permuteSimplex (pairing.matching slot internal).permutation x)=0) :
    InHdivOn (interior mesh.domain) (mesh.flux q) (mesh.fluxDivergence q) :=
  ⟨(mesh.flux_memLp (fun i => (smooth i).continuous) 2).mono_measure Measure.restrict_le_self,
    (mesh.fluxDivergence_memLp smooth 2).mono_measure Measure.restrict_le_self,
    boundary.weak_divergence smooth traces⟩

theorem MeshBoundary.rational_rt0_hdiv {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (constant : Fin count → Fin (n+1) → ℚ) (drift : Fin count → ℚ)
    (checks : ∀ slot,pairing.mate slot ≠ slot →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0) :
    InHdivOn (interior mesh.domain) (mesh.flux (rationalRT0Family constant drift))
      (mesh.fluxDivergence (rationalRT0Family constant drift)) := by
  apply boundary.hdiv (fun i => rt0Flux_c1 _ _)
  intro slot internal x
  change (mesh.cell slot.1).facetFlux (rt0Flux _ _) slot.2 x+
    (mesh.cell (pairing.mate slot).1).facetFlux (rt0Flux _ _) (pairing.mate slot).2 _=0
  rw [Cell.rt0_facetFlux,Cell.rt0_facetFlux,rationalRT0Trace_cast,rationalRT0Trace_cast]
  exact_mod_cast checks slot internal

theorem MeshBoundary.rational_rt0_source_hdiv {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (constant : Fin count → Fin (n+1) → ℚ) (drift source : Fin count → ℚ)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(source i : ℝ)+((n+1 : Nat) : ℝ)*(drift i : ℝ)=0) :
    InHdivOn (interior mesh.domain) (mesh.flux (rationalRT0Family constant drift))
      (fun y => -mesh.field (fun i _ => (source i : ℝ)) y) := by
  rw [← mesh.rational_rt0_divergence_source constant drift source sourceChecks]
  exact boundary.rational_rt0_hdiv constant drift traceChecks

#print axioms Cell.continuous_memLp
#print axioms SeparatedMesh.field_memLp
#print axioms SeparatedMesh.flux_memLp
#print axioms SeparatedMesh.fluxDivergence_memLp
#print axioms MeshBoundary.weak_divergence
#print axioms MeshBoundary.hdiv
#print axioms MeshBoundary.rational_rt0_hdiv
#print axioms MeshBoundary.rational_rt0_source_hdiv
end
end SciCert.FEM.SimplexIntegration
