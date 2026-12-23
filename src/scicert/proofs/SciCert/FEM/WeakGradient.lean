import SciCert.FEM.DirichletGraph
import SciCert.Foundation.Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SciCert.Foundation.Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Distributional gradients of actual L² fields. Smooth-test integration by
parts survives graph completion, and smooth-test separation proves uniqueness.
No gradient-uniqueness or density premise is supplied by a producer. -/
namespace SciCert.FEM.DirichletGraph
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
noncomputable section

instance (d : Nat) : Measure.IsAddHaarMeasure (measure d) := by
  unfold measure
  infer_instance

structure Test (d : Nat) where
  function : Point d → ℝ
  smooth : ContDiff ℝ ∞ function
  compact : HasCompactSupport function

def Test.partial {d : Nat} (t : Test d) (i : Fin (d+1)) : Point d → ℝ :=
  fun x => coordinate d i (smoothGradient t.function x)

theorem Test.partial_apply {d : Nat} (t : Test d) (i : Fin (d+1)) (x : Point d) :
    t.partial i x=fderiv ℝ t.function x (direction d i) := by
  rw [Test.partial,coordinate_apply]
  rfl

theorem Test.memLp {d : Nat} (t : Test d) : MemLp t.function 2 (measure d) :=
  t.smooth.continuous.memLp_of_hasCompactSupport t.compact

theorem Test.partial_memLp {d : Nat} (t : Test d) (i : Fin (d+1)) :
    MemLp (t.partial i) 2 (measure d) :=
  ((coordinate d i).continuous.comp (smoothGradient_continuous t.smooth)).memLp_of_hasCompactSupport
    ((smoothGradient_compact t.compact).comp_left (coordinate d i).map_zero)

def Test.value {d : Nat} (t : Test d) : Values d := t.memLp.toLp t.function

def Test.partialValue {d : Nat} (t : Test d) (i : Fin (d+1)) : Values d :=
  (t.partial_memLp i).toLp (t.partial i)

theorem Test.value_ae {d : Nat} (t : Test d) :
    (t.value : Point d → ℝ) =ᵐ[measure d] t.function := t.memLp.coeFn_toLp

theorem Test.partialValue_ae {d : Nat} (t : Test d) (i : Fin (d+1)) :
    (t.partialValue i : Point d → ℝ) =ᵐ[measure d] t.partial i := (t.partial_memLp i).coeFn_toLp

theorem Test.integration_by_parts {d : Nat} (f g : Test d) (i : Fin (d+1)) :
    ⟪f.value,g.partialValue i⟫_ℝ = -⟪f.partialValue i,g.value⟫_ℝ := by
  change ⟪f.memLp.toLp f.function,(g.partial_memLp i).toLp (g.partial i)⟫_ℝ =
    -⟪(f.partial_memLp i).toLp (f.partial i),g.memLp.toLp g.function⟫_ℝ
  rw [SlabPoincare.inner_toLp,SlabPoincare.inner_toLp]
  simp only [Test.partial_apply]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (by simpa only [← f.partial_apply i] using (f.partial_memLp i).integrable_mul g.memLp)
    (by simpa only [← g.partial_apply i] using f.memLp.integrable_mul (g.partial_memLp i))
    (f.memLp.integrable_mul g.memLp)
    (f.smooth.differentiable (by simp)) (g.smooth.differentiable (by simp))

theorem Test.pairing {d : Nat} (t : Test d) (u : Values d) :
    ⟪u,t.value⟫_ℝ = ∫ x,t.function x*u x ∂measure d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [t.value_ae] with x same
  simp [same,RCLike.inner_apply]

/-- Equality against every actual compactly supported smooth test separates
L² fields. This is a theorem of Lebesgue integration, not a packet premise. -/
theorem values_zero_of_tests {d : Nat} (u : Values d)
    (annihilate : ∀ t : Test d,⟪u,t.value⟫_ℝ=0) : u=0 := by
  have zero : ∀ᵐ x ∂measure d,u x=0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp u).locallyIntegrable (by norm_num)) (by
        intro f smooth compact
        have result := annihilate ⟨f,smooth,compact⟩
        rw [Test.pairing] at result
        exact result)
  exact Lp.eq_zero_iff_ae_eq_zero.mpr zero

/-- Global distributional identity, using zero extensions for Dirichlet states.
All compactly supported smooth tests and every coordinate are quantified. -/
def IsWeakGradient {d : Nat} (u : Values d) (g : Gradients d) : Prop :=
  ∀ t : Test d,∀ i : Fin (d+1),
    ⟪u,t.partialValue i⟫_ℝ = -⟪(coordinate d i).compLp g,t.value⟫_ℝ


theorem raw_isWeakGradient {d : Nat} {domain : Set (Point d)} (z : raw d domain) :
    IsWeakGradient (valueProjection d z) (gradientProjection d z) := by
  obtain ⟨f,smooth,compact,supported,value_agrees,gradient_agrees⟩ := z.property
  let original : Test d := ⟨f,smooth,compact⟩
  have valueIdentity : valueProjection d z=original.value :=
    Lp.ext (value_agrees.trans original.value_ae.symm)
  intro t i
  have derivativeIdentity : (coordinate d i).compLp (gradientProjection d z)=original.partialValue i := by
    apply Lp.ext
    filter_upwards [(coordinate d i).coeFn_compLp (gradientProjection d z),
      gradient_agrees,original.partialValue_ae i] with x component same test
    rw [component,same,test]
    rfl
  rw [valueIdentity,derivativeIdentity]
  exact original.integration_by_parts t i

/-- The smooth-test distributional identities are closed in the actual L²
value/gradient norm; no limiting gradient premise is introduced. -/
theorem isWeakGradient {d : Nat} (domain : Set (Point d)) (u : Space d domain) :
    IsWeakGradient (values domain u) (gradients domain u) := by
  intro t i
  have closed : IsClosed {z : Pair d |
      ⟪valueProjection d z,t.partialValue i⟫_ℝ =
        -⟪(coordinate d i).compLp (gradientProjection d z),t.value⟫_ℝ} := by
    apply isClosed_eq
    · exact (valueProjection d).continuous.inner continuous_const
    · exact ((((coordinate d i).compLpL 2 (measure d)).continuous.comp
        (gradientProjection d).continuous).inner continuous_const).neg
  have included : (raw d domain : Set (Pair d)) ⊆
      {z : Pair d | ⟪valueProjection d z,t.partialValue i⟫_ℝ =
        -⟪(coordinate d i).compLp (gradientProjection d z),t.value⟫_ℝ} := by
    intro z inside
    exact raw_isWeakGradient ⟨z,inside⟩ t i
  exact closure_minimal included closed u.property

/-- Weak gradients are determined uniquely by their actual L² value field. -/
theorem IsWeakGradient.unique {d : Nat} {u : Values d} {g h : Gradients d}
    (first : IsWeakGradient u g) (second : IsWeakGradient u h) : g=h := by
  have components : ∀ i : Fin (d+1),(coordinate d i).compLp g=(coordinate d i).compLp h := by
    intro i
    apply sub_eq_zero.mp
    apply values_zero_of_tests
    intro t
    have same : ⟪(coordinate d i).compLp g,t.value⟫_ℝ =
        ⟪(coordinate d i).compLp h,t.value⟫_ℝ :=
      neg_injective ((first t i).symm.trans (second t i))
    rw [inner_sub_left,same,sub_self]
  have pointwise : ∀ i : Fin (d+1),∀ᵐ x ∂measure d,
      coordinate d i (g x)=coordinate d i (h x) := by
    intro i
    filter_upwards [(coordinate d i).coeFn_compLp g,(coordinate d i).coeFn_compLp h] with x first second
    have same := congrArg (fun f : Values d => f x) (components i)
    exact first.symm.trans (same.trans second)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr pointwise] with x same
  ext i
  simpa only [coordinate_apply] using same i

/-- In particular the completed graph is a space of fields, without hidden
independent gradient states. -/
theorem values_injective {d : Nat} (domain : Set (Point d)) : Function.Injective (values domain) := by
  intro u v same
  have first := isWeakGradient domain u
  have second := isWeakGradient domain v
  rw [same] at first
  have gradientSame := first.unique second
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).injective
  exact Prod.ext same gradientSame

theorem values_eq_zero_iff {d : Nat} (domain : Set (Point d)) (u : Space d domain) :
    values domain u=0 ↔ u=0 := by
  constructor
  · intro zero
    apply values_injective domain
    simpa only [map_zero] using zero
  · rintro rfl
    exact (values domain).map_zero


/-- Each test gives an actual continuous distributional-defect functional. -/
def weakDefect {d : Nat} (t : Test d) (i : Fin (d+1)) : Pair d →L[ℝ] ℝ :=
  (innerSL ℝ (t.partialValue i)).comp (valueProjection d)+
    (innerSL ℝ t.value).comp
      (((coordinate d i).compLpL 2 (measure d)).comp (gradientProjection d))

/-- The ambient H¹ graph is an intersection of kernels of bounded test
functionals. Its completeness follows from closedness, not a supplied axiom. -/
def weakGraph (d : Nat) : Submodule ℝ (Pair d) :=
  ⨅ t : Test d,⨅ i : Fin (d+1),LinearMap.ker (weakDefect t i).toLinearMap

theorem mem_weakGraph {d : Nat} (z : Pair d) :
    z ∈ weakGraph d ↔ IsWeakGradient (valueProjection d z) (gradientProjection d z) := by
  simp only [weakGraph,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ t : Test d,∀ i : Fin (d+1),weakDefect t i z=0) ↔ _
  constructor
  · intro zero t i
    have identity := zero t i
    change ⟪t.partialValue i,valueProjection d z⟫_ℝ+
      ⟪t.value,(coordinate d i).compLp (gradientProjection d z)⟫_ℝ=0 at identity
    rw [real_inner_comm (valueProjection d z) (t.partialValue i),
      real_inner_comm ((coordinate d i).compLp (gradientProjection d z)) t.value] at identity
    exact eq_neg_iff_add_eq_zero.mpr identity
  · intro weak t i
    change ⟪t.partialValue i,valueProjection d z⟫_ℝ+
      ⟪t.value,(coordinate d i).compLp (gradientProjection d z)⟫_ℝ=0
    rw [real_inner_comm (valueProjection d z) (t.partialValue i),
      real_inner_comm ((coordinate d i).compLp (gradientProjection d z)) t.value,weak t i]
    ring

theorem weakGraph_closed (d : Nat) : IsClosed (weakGraph d : Set (Pair d)) := by
  simp only [weakGraph,Submodule.coe_iInf]
  exact isClosed_iInter (fun t => isClosed_iInter (fun i => isClosed_eq (weakDefect t i).continuous continuous_const))

abbrev H1 (d : Nat) := ↥(weakGraph d)

instance (d : Nat) : CompleteSpace (H1 d) := (weakGraph_closed d).completeSpace_coe

def H1.values (d : Nat) : H1 d →L[ℝ] Values d :=
  (valueProjection d).comp (weakGraph d).subtypeL

def H1.gradients (d : Nat) : H1 d →L[ℝ] Gradients d :=
  (gradientProjection d).comp (weakGraph d).subtypeL

theorem H1.weakGradient {d : Nat} (u : H1 d) :
    IsWeakGradient (H1.values d u) (H1.gradients d u) :=
  (mem_weakGraph u.val).mp u.property

theorem H1.values_injective (d : Nat) : Function.Injective (H1.values d) := by
  intro u v same
  have first := H1.weakGradient u
  have second := H1.weakGradient v
  rw [same] at first
  have gradientSame := first.unique second
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).injective
  exact Prod.ext same gradientSame

theorem dirichlet_le_weakGraph {d : Nat} (domain : Set (Point d)) :
    (raw d domain).topologicalClosure ≤ weakGraph d := by
  intro z inside
  exact (mem_weakGraph z).mpr (isWeakGradient domain ⟨z,inside⟩)

/-- Canonical isometry of zero-boundary graph states into the actual ambient
H¹ graph, preserving both the value and its unique weak gradient. -/
def intoH1 {d : Nat} (domain : Set (Point d)) : Space d domain →ₗᵢ[ℝ] H1 d where
  toLinearMap := Submodule.inclusion (dirichlet_le_weakGraph domain)
  norm_map' := by intro u; rfl

theorem intoH1_values {d : Nat} (domain : Set (Point d)) (u : Space d domain) :
    H1.values d (intoH1 domain u)=values domain u := rfl

theorem intoH1_gradients {d : Nat} (domain : Set (Point d)) (u : Space d domain) :
    H1.gradients d (intoH1 domain u)=gradients domain u := rfl


theorem dirichlet_h1_range_closed {d : Nat} (domain : Set (Point d)) :
    IsClosed (Set.range (intoH1 domain)) :=
  (intoH1 domain).isometry.isClosedEmbedding.isClosed_range

/-- Exact closure interpretation inside the ambient distributional H¹ space.
This is the homogeneous Dirichlet completion, not an inferred boundary trace. -/
theorem dirichlet_h1_closure {d : Nat} (domain : Set (Point d)) :
    closure (Set.range (fun z : raw d domain => intoH1 domain (embedRaw domain z))) =
      Set.range (intoH1 domain) := by
  change closure (Set.range ((intoH1 domain) ∘ (embedRaw domain))) = _
  rw [Set.range_comp,(intoH1 domain).isometry.isClosedEmbedding.closure_image_eq,
    (embedRaw_dense domain).closure_range,Set.image_univ]

#print axioms Test.partial_apply
#print axioms Test.memLp
#print axioms Test.partial_memLp
#print axioms Test.integration_by_parts
#print axioms Test.pairing
#print axioms values_zero_of_tests
#print axioms raw_isWeakGradient
#print axioms isWeakGradient
#print axioms IsWeakGradient.unique
#print axioms values_injective
#print axioms values_eq_zero_iff
#print axioms mem_weakGraph
#print axioms weakGraph_closed
#print axioms H1.weakGradient
#print axioms H1.values_injective
#print axioms dirichlet_le_weakGraph
#print axioms intoH1
#print axioms intoH1_values
#print axioms intoH1_gradients
#print axioms dirichlet_h1_range_closed
#print axioms dirichlet_h1_closure
#print axioms integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
#print axioms ae_eq_zero_of_integral_contDiff_smul_eq_zero
end
end SciCert.FEM.DirichletGraph
