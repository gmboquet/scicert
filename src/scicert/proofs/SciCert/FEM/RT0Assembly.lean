import SciCert.FEM.FluxAssembly

/-! Finite RT0 normal-trace and source-equilibrium certificates on actual
affine meshes. The prescribed load is an independent parameter; the flux must
pass its geometry-weighted divergence check against that load. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

def rt0Flux {n : Nat} (constant : Coordinates n) (drift : ℝ) (x : Coordinates n) : Coordinates n :=
  constant+drift • x

theorem rt0Flux_c1 {n : Nat} (constant : Coordinates n) (drift : ℝ) : ContDiff ℝ 1 (rt0Flux constant drift) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem rt0Flux_divergence {n : Nat} (constant : Coordinates n) (drift : ℝ) (x : Coordinates n) :
    divergence (rt0Flux constant drift) x=(n : ℝ)*drift := by
  have component (i : Fin n) : HasFDerivAt (fun z : Coordinates n => rt0Flux constant drift z i)
      (drift • (ContinuousLinearMap.proj i : Coordinates n →L[ℝ] ℝ)) x := by
    change HasFDerivAt (fun z : Coordinates n => constant i+drift*z i) _ x
    exact (((ContinuousLinearMap.proj i : Coordinates n →L[ℝ] ℝ)).hasFDerivAt.const_smul drift).const_add (constant i)
  unfold divergence coordinateDerivative
  simp_rw [(component _).fderiv]
  simp

def rt0Trace {n : Nat} (constant : Coordinates (n+1)) (drift : ℝ) : Fin (n+2) → ℝ :=
  Fin.cases ((∑ i,constant i)+drift) (fun i => -constant i)

theorem Cell.rt0_facetFlux {n : Nat} (cell : Cell (n+1)) (constant : Coordinates (n+1))
    (drift : ℝ) (face : Fin (n+2)) (x : Coordinates n) :
    cell.facetFlux (rt0Flux constant drift) face x=rt0Trace constant drift face := by
  refine Fin.cases ?_ (fun i => ?_) face
  · change referenceTopNormal (n+1) (rt0Flux constant drift (topFace 0 x))=(∑ j,constant j)+drift
    rw [referenceTopNormal_apply]
    simp only [rt0Flux,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have total := referenceTopNormal_face (0 : Fin (n+1)) x
    rw [referenceTopNormal_apply] at total
    rw [total,mul_one]
  · change -(rt0Flux constant drift (bottomFace i x) i)= -constant i
    simp [rt0Flux,bottomFace]

theorem Cell.rt0_facetIntegral_constant {n : Nat} (cell : Cell (n+1)) (constant : Coordinates (n+1))
    (drift : ℝ) (face : Fin (n+2)) (value : ℝ) :
    cell.facetIntegral (rt0Flux constant drift) face (fun _ => value)=
      value*rt0Trace constant drift face/(n.factorial : ℝ) := by
  unfold Cell.facetIntegral
  simp_rw [cell.rt0_facetFlux]
  rw [integral_const,measureReal_restrict_apply_univ,reference_volume,smul_eq_mul]
  ring

def rationalRT0Trace {n : Nat} (constant : Fin (n+1) → ℚ) (drift : ℚ) : Fin (n+2) → ℚ :=
  Fin.cases ((∑ i,constant i)+drift) (fun i => -constant i)

theorem rationalRT0Trace_cast {n : Nat} (constant : Fin (n+1) → ℚ) (drift : ℚ) (face : Fin (n+2)) :
    rt0Trace (fun i => (constant i : ℝ)) (drift : ℝ) face=(rationalRT0Trace constant drift face : ℝ) := by
  refine Fin.cases ?_ (fun _ => ?_) face <;> simp [rt0Trace,rationalRT0Trace]

def rationalRT0Family {n count : Nat} (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ)
    (i : Fin count) : Coordinates n → Coordinates n :=
  rt0Flux (fun j => (constant i j : ℝ)) (drift i : ℝ)

/-- A finite exact rational trace check discharges the actual pointwise trace
identity for every point and every scalar test, including permuted facet charts. -/
theorem FacetPairing.rational_rt0_green {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (constant : Fin count → Fin (n+1) → ℚ) (drift : Fin count → ℚ)
    {f : Coordinates (n+1) → ℝ} (scalar : ContDiff ℝ 1 f)
    (checks : ∀ slot,pairing.mate slot ≠ slot →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)+
      mesh.fluxDivergence (rationalRT0Family constant drift) y*f y)=
        pairing.boundarySum (rationalRT0Family constant drift) f := by
  apply pairing.green (fun i => rt0Flux_c1 _ _) scalar
  intro slot internal x
  change (mesh.cell slot.1).facetFlux (rt0Flux _ _) slot.2 x+
    (mesh.cell (pairing.mate slot).1).facetFlux (rt0Flux _ _) (pairing.mate slot).2 _=0
  rw [Cell.rt0_facetFlux,Cell.rt0_facetFlux,rationalRT0Trace_cast,rationalRT0Trace_cast]
  exact_mod_cast checks slot internal

theorem SeparatedMesh.rational_rt0_divergence_source {n count : Nat} (mesh : SeparatedMesh n count)
    (constant : Fin count → Fin n → ℚ) (drift source : Fin count → ℚ)
    (checks : ∀ i,(mesh.cell i).jacobian*(source i : ℝ)+(n : ℝ)*(drift i : ℝ)=0) :
    mesh.fluxDivergence (rationalRT0Family constant drift)=
      (fun y => -mesh.field (fun i _ => (source i : ℝ)) y) := by
  have localEquation (i : Fin count) :
      (mesh.cell i).pushDivergence (rationalRT0Family constant drift i)=(fun _ => -(source i : ℝ)) := by
    funext y
    unfold Cell.pushDivergence rationalRT0Family
    rw [rt0Flux_divergence]
    have positive := (mesh.cell i).jacobian_positive
    have equation := checks i
    apply (mul_left_cancel₀ (ne_of_gt positive) :
      (mesh.cell i).jacobian*_= (mesh.cell i).jacobian*_ → _)
    rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt positive),one_mul]
    linarith
  unfold SeparatedMesh.fluxDivergence SeparatedMesh.field
  simp_rw [localEquation]
  funext y
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases member : y ∈ (mesh.cell i).domain <;> simp [member]

/-- On each exterior face, either the registered Dirichlet trace of the test
vanishes or the checked RT0 Neumann flux vanishes. No test trace is imposed on
a Neumann face. The independently prescribed volume load stays fixed. -/
theorem FacetPairing.rational_rt0_mixed_equilibrium {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (constant : Fin count → Fin (n+1) → ℚ) (drift source : Fin count → ℚ)
    (dirichlet : FacetSlot n count → Bool)
    {f : Coordinates (n+1) → ℝ} (scalar : ContDiff ℝ 1 f)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(source i : ℝ)+((n+1 : Nat) : ℝ)*(drift i : ℝ)=0)
    (zeroTrace : ∀ slot,pairing.mate slot=slot → dirichlet slot=true →
      ∀ x ∈ reference n,f ((mesh.cell slot.1).facetMap slot.2 x)=0)
    (neumannChecks : ∀ slot,pairing.mate slot=slot → dirichlet slot=false →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*f y)=0 := by
  have green := pairing.rational_rt0_green constant drift scalar traceChecks
  have noBoundary : pairing.boundarySum (rationalRT0Family constant drift) f=0 := by
    apply pairing.boundarySum_zero_of_product
    intro slot fixed x member
    cases boundary : dirichlet slot with
    | true => rw [zeroTrace slot fixed boundary x member,zero_mul]
    | false =>
      unfold rationalRT0Family
      rw [Cell.rt0_facetFlux,rationalRT0Trace_cast,neumannChecks slot fixed boundary,
        Rat.cast_zero,mul_zero]
  rw [mesh.rational_rt0_divergence_source constant drift source sourceChecks,noBoundary] at green
  simpa only [neg_mul,sub_eq_add_neg] using green

/-- A homogeneous Dirichlet boundary is the all-Dirichlet instance. -/
theorem FacetPairing.rational_rt0_equilibrium {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    (pairing : FacetPairing mesh) (constant : Fin count → Fin (n+1) → ℚ) (drift source : Fin count → ℚ)
    {f : Coordinates (n+1) → ℝ} (scalar : ContDiff ℝ 1 f)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(source i : ℝ)+((n+1 : Nat) : ℝ)*(drift i : ℝ)=0)
    (zeroTrace : ∀ slot,pairing.mate slot=slot → ∀ x ∈ reference n,f ((mesh.cell slot.1).facetMap slot.2 x)=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*f y)=0 :=
  pairing.rational_rt0_mixed_equilibrium constant drift source (fun _ => true) scalar traceChecks sourceChecks
    (fun slot fixed _ => zeroTrace slot fixed) (fun _ _ impossible => by simp at impossible)

#print axioms rt0Flux_c1
#print axioms rt0Flux_divergence
#print axioms Cell.rt0_facetFlux
#print axioms Cell.rt0_facetIntegral_constant
#print axioms rationalRT0Trace_cast
#print axioms FacetPairing.rational_rt0_green
#print axioms SeparatedMesh.rational_rt0_divergence_source
#print axioms FacetPairing.rational_rt0_mixed_equilibrium
#print axioms FacetPairing.rational_rt0_equilibrium
end
end SciCert.FEM.SimplexIntegration
