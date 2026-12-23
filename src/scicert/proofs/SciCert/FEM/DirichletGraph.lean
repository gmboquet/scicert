import SciCert.FEM.SlabPoincare
import SciCert.FEM.FluxReliability
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual smooth value/gradient pairs in Lebesgue L² and their closed graph
space. The domain is a subset of R × R^d, so d=1 and d=2 give the required
2D/3D settings. Slab bounds are witnesses, not model/space parameters. -/
namespace SciCert.FEM.DirichletGraph
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
noncomputable section

abbrev Point (d : Nat) := ℝ × (Fin d → ℝ)
abbrev Vector (d : Nat) := EuclideanSpace ℝ (Fin (d+1))
def measure (d : Nat) : Measure (Point d) := volume.prod volume
abbrev Values (d : Nat) := Lp ℝ 2 (measure d)
abbrev Gradients (d : Nat) := Lp (Vector d) 2 (measure d)
abbrev Pair (d : Nat) := WithLp 2 (Values d × Gradients d)

instance (d : Nat) : IsFiniteMeasureOnCompacts (measure d) := by
  unfold measure
  infer_instance

instance (d : Nat) : Measure.IsOpenPosMeasure (measure d) := by
  unfold measure
  infer_instance

def direction (d : Nat) : Fin (d+1) → Point d :=
  Fin.cases (1,0) (fun i => (0,Pi.single i 1))

def smoothGradient {d : Nat} (f : Point d → ℝ) (x : Point d) : Vector d :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (direction d i))

theorem smoothGradient_zero (d : Nat) (x : Point d) : smoothGradient (0 : Point d → ℝ) x=0 := by
  ext i
  simp [smoothGradient]

theorem smoothGradient_add {d : Nat} {f g : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Point d) :
    smoothGradient (f+g) x=smoothGradient f x+smoothGradient g x := by
  ext i
  simp [smoothGradient,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

theorem smoothGradient_smul {d : Nat} {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : Point d) :
    smoothGradient (r • f) x=r • smoothGradient f x := by
  ext i
  simp [smoothGradient,fderiv_const_smul (hf.differentiable (by simp) x) r]

def valueProjection (d : Nat) : Pair d →L[ℝ] Values d :=
  (ContinuousLinearMap.fst ℝ (Values d) (Gradients d)).comp
    (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := Values d) (β := Gradients d)).toContinuousLinearMap

def gradientProjection (d : Nat) : Pair d →L[ℝ] Gradients d :=
  (ContinuousLinearMap.snd ℝ (Values d) (Gradients d)).comp
    (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := Values d) (β := Gradients d)).toContinuousLinearMap

/-- Members retain an actual smooth compactly supported function and both
Lebesgue a.e. identifications. A record with unrelated value/gradient fields is
not a raw source test. -/
def raw (d : Nat) (domain : Set (Point d)) : Submodule ℝ (Pair d) where
  carrier := {z | ∃ f : Point d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ domain ∧
    ((valueProjection d z : Values d) : Point d → ℝ) =ᵐ[measure d] f ∧
    ((gradientProjection d z : Gradients d) : Point d → Vector d) =ᵐ[measure d] smoothGradient f}
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_⟩
    · change closure {x : Point d | (0 : ℝ) ≠ 0} ⊆ domain
      simp
    · simpa only [map_zero] using (Lp.coeFn_zero ℝ 2 (measure d))
    · filter_upwards [Lp.coeFn_zero (Vector d) 2 (measure d)] with x zero
      simpa only [map_zero,zero,smoothGradient_zero,Pi.zero_apply]
  add_mem' := by
    rintro u v ⟨f,hf,fc,fs,fv,fg⟩ ⟨g,hg,gc,gs,gv,gg⟩
    refine ⟨f+g,hf.add hg,fc.add gc,(tsupport_add (f := f) (g := g)).trans (union_subset fs gs),?_,?_⟩
    · filter_upwards [fv,gv,Lp.coeFn_add (valueProjection d u) (valueProjection d v)] with x fu gu sum
      simpa only [map_add,sum,fu,gu,Pi.add_apply]
    · filter_upwards [fg,gg,Lp.coeFn_add (gradientProjection d u) (gradientProjection d v)] with x fu gu sum
      simpa only [map_add,sum,fu,gu,smoothGradient_add hf hg,Pi.add_apply]
  smul_mem' := by
    rintro r u ⟨f,hf,fc,fs,fv,fg⟩
    refine ⟨r • f,hf.const_smul r,?_,?_,?_,?_⟩
    · simpa only [Pi.smul_def] using (fc.smul_left (f := fun _ => r))
    · exact (tsupport_smul_subset_right (fun _ => r) f).trans fs
    · filter_upwards [fv,Lp.coeFn_smul r (valueProjection d u)] with x fu smul
      simpa only [map_smul,smul,fu,Pi.smul_apply]
    · filter_upwards [fg,Lp.coeFn_smul r (gradientProjection d u)] with x fu smul
      simpa only [map_smul,smul,fu,smoothGradient_smul hf,Pi.smul_apply]

abbrev Space (d : Nat) (domain : Set (Point d)) := ↥((raw d domain).topologicalClosure)

def values {d : Nat} (domain : Set (Point d)) : Space d domain →L[ℝ] Values d :=
  (valueProjection d).comp (raw d domain).topologicalClosure.subtypeL

def gradients {d : Nat} (domain : Set (Point d)) : Space d domain →L[ℝ] Gradients d :=
  (gradientProjection d).comp (raw d domain).topologicalClosure.subtypeL

def embedRaw {d : Nat} (domain : Set (Point d)) : raw d domain → Space d domain :=
  Set.inclusion (raw d domain).le_topologicalClosure

theorem embedRaw_dense {d : Nat} (domain : Set (Point d)) : DenseRange (embedRaw domain) :=
  (denseRange_inclusion_iff (raw d domain).le_topologicalClosure).mpr subset_rfl

theorem graph_norm {d : Nat} (domain : Set (Point d)) (v : Space d domain) :
    ‖v‖^2=‖values domain v‖^2+‖gradients domain v‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (v : Pair d)

#print axioms smoothGradient_zero
#print axioms smoothGradient_add
#print axioms smoothGradient_smul
#print axioms embedRaw_dense
#print axioms graph_norm
def coordinate (d : Nat) (i : Fin (d+1)) : Vector d →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

theorem coordinate_apply (d : Nat) (i : Fin (d+1)) (v : Vector d) : coordinate d i v=v i := by
  simp [coordinate,EuclideanSpace.inner_single_left]

theorem coordinate_norm (d : Nat) (i : Fin (d+1)) : ‖coordinate d i‖ ≤ 1 := by
  simp [coordinate,innerSL_apply_norm,EuclideanSpace.norm_single]

theorem coordinate_L2_norm (d : Nat) (i : Fin (d+1)) (v : Gradients d) :
    ‖(coordinate d i).compLp v‖ ≤ ‖v‖ := by
  exact ((coordinate d i).norm_compLp_le v).trans
    (by simpa using mul_le_mul_of_nonneg_right (coordinate_norm d i) (norm_nonneg v))

theorem norm_sq_of_ae {d : Nat} (v : Values d) {f : Point d → ℝ}
    (agreement : (v : Point d → ℝ) =ᵐ[measure d] f) :
    ‖v‖^2=∫ x,(f x)^2 ∂measure d := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [agreement] with x same
  simp [same,RCLike.inner_apply,pow_two]

/-- Every smooth source pair satisfies the explicit global slab estimate. -/
theorem raw_poincare {d : Nat} {domain : Set (Point d)} {a b : ℝ} (hab : a ≤ b)
    (contained : ∀ x ∈ domain,a < x.1 ∧ x.1 < b) (z : raw d domain) :
    ‖valueProjection d z‖ ≤ (b-a)*‖gradientProjection d z‖ := by
  obtain ⟨f,smooth,compact,supported,value_agrees,gradient_agrees⟩ := z.property
  let u := valueProjection d z
  let g := gradientProjection d z
  let component := (coordinate d 0).compLp g
  let first := fun x : Point d => fderiv ℝ f x (1,0)
  have component_agrees : (component : Point d → ℝ) =ᵐ[measure d] first := by
    filter_upwards [(coordinate d 0).coeFn_compLp g,gradient_agrees] with x coord same
    rw [coord,same,coordinate_apply]
    rfl
  have source : MemLp f 2 (measure d) := (Lp.memLp u).ae_eq value_agrees
  have derivativeSource : MemLp first 2 (measure d) := (Lp.memLp component).ae_eq component_agrees
  have derivative (e : Fin d → ℝ) (t : ℝ) :
      HasDerivAt (fun s => f (s,e)) (first (t,e)) t := by
    have line : HasDerivAt (fun s : ℝ => (s,e)) ((1 : ℝ),(0 : Fin d → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t e)
    exact (smooth.differentiable (by simp) (t,e)).hasFDerivAt.comp_hasDerivAt t line
  have derivativeContinuous (e : Fin d → ℝ) : Continuous (fun t => first (t,e)) :=
    (smooth.continuous_fderiv_apply (by simp)).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have leftBoundary (e : Fin d → ℝ) : f (a,e)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro inside
    have invalid := (contained (a,e) (supported inside)).1
    exact (lt_irrefl a) invalid
  have exterior (t : ℝ) (e : Fin d → ℝ) (outside : t ∉ Ioc a b) : f (t,e)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro inside
    have side := contained (t,e) (supported inside)
    exact outside ⟨side.1,side.2.le⟩
  have bound := SlabPoincare.product (volume : Measure (Fin d → ℝ)) hab derivative derivativeContinuous
    leftBoundary exterior source.integrable_sq derivativeSource.integrable_sq
  have square : ‖u‖^2 ≤ (b-a)^2*‖g‖^2 := by
    calc
      ‖u‖^2 = ∫ x,(f x)^2 ∂measure d := norm_sq_of_ae u value_agrees
      _ ≤ (b-a)^2*(∫ x,(first x)^2 ∂measure d) := bound
      _ = (b-a)^2*‖component‖^2 := by rw [norm_sq_of_ae component component_agrees]
      _ ≤ (b-a)^2*‖g‖^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (coordinate_L2_norm d 0 g)) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).mp
  simpa only [mul_pow] using square

/-- The estimate survives completion in the actual value/gradient graph norm. -/
theorem poincare {d : Nat} {domain : Set (Point d)} {a b : ℝ} (hab : a ≤ b)
    (contained : ∀ x ∈ domain,a < x.1 ∧ x.1 < b) (v : Space d domain) :
    ‖values domain v‖ ≤ (b-a)*‖gradients domain v‖ := by
  have closed : IsClosed {z : Pair d | ‖valueProjection d z‖ ≤ (b-a)*‖gradientProjection d z‖} :=
    isClosed_le (valueProjection d).continuous.norm
      (continuous_const.mul (gradientProjection d).continuous.norm)
  have included : (raw d domain : Set (Pair d)) ⊆
      {z : Pair d | ‖valueProjection d z‖ ≤ (b-a)*‖gradientProjection d z‖} := by
    intro z hz
    exact raw_poincare hab contained ⟨z,hz⟩
  exact closure_minimal included closed v.property

#print axioms coordinate_apply
#print axioms coordinate_norm
#print axioms coordinate_L2_norm
#print axioms norm_sq_of_ae
#print axioms raw_poincare
#print axioms poincare


theorem smoothGradient_continuous {d : Nat} {f : Point d → ℝ} (smooth : ContDiff ℝ ∞ f) :
    Continuous (smoothGradient f) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem smoothGradient_compact {d : Nat} {f : Point d → ℝ} (compact : HasCompactSupport f) :
    HasCompactSupport (smoothGradient f) := by
  apply compact.mono'
  intro x inside
  by_contra outside
  have zero := fderiv_of_notMem_tsupport ℝ outside
  apply inside
  ext i
  simp [smoothGradient,zero]

theorem smoothGradient_memLp {d : Nat} {f : Point d → ℝ} (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) : MemLp (smoothGradient f) 2 (measure d) :=
  (smoothGradient_continuous smooth).memLp_of_hasCompactSupport (smoothGradient_compact compact)

/-- Every actual smooth compactly supported test has a canonical graph member;
no numerical or exact-solution witness is needed to construct the space. -/
def ofSmooth {d : Nat} {domain : Set (Point d)} (f : Point d → ℝ) (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (supported : tsupport f ⊆ domain) : raw d domain :=
  ⟨WithLp.toLp 2 (((smooth.continuous.memLp_of_hasCompactSupport compact : MemLp f 2 (measure d))).toLp f,
      (smoothGradient_memLp smooth compact).toLp (smoothGradient f)),
    f,smooth,compact,supported,
    (smooth.continuous.memLp_of_hasCompactSupport compact : MemLp f 2 (measure d)).coeFn_toLp,
    (smoothGradient_memLp smooth compact).coeFn_toLp⟩

theorem ofSmooth_value {d : Nat} {domain : Set (Point d)} (f : Point d → ℝ) (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (supported : tsupport f ⊆ domain) :
    (valueProjection d (ofSmooth f smooth compact supported) : Point d → ℝ) =ᵐ[measure d] f :=
  (smooth.continuous.memLp_of_hasCompactSupport compact : MemLp f 2 (measure d)).coeFn_toLp

theorem ofSmooth_gradient {d : Nat} {domain : Set (Point d)} (f : Point d → ℝ) (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (supported : tsupport f ⊆ domain) :
    (gradientProjection d (ofSmooth f smooth compact supported) : Point d → Vector d) =ᵐ[measure d] smoothGradient f :=
  (smoothGradient_memLp smooth compact).coeFn_toLp

theorem ofSmooth_nonzero {d : Nat} {domain : Set (Point d)} (f : Point d → ℝ) (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (supported : tsupport f ⊆ domain) (x : Point d) (nonzero : f x ≠ 0) :
    values domain (embedRaw domain (ofSmooth f smooth compact supported)) ≠ 0 := by
  intro zero
  have agrees := ofSmooth_value f smooth compact supported
  change (values domain (embedRaw domain (ofSmooth f smooth compact supported)) : Point d → ℝ) =ᵐ[measure d] f at agrees
  rw [zero] at agrees
  have aeZero : f =ᵐ[measure d] (0 : Point d → ℝ) := agrees.symm.trans (Lp.coeFn_zero ℝ 2 (measure d))
  have identical := (smooth.continuous.ae_eq_iff_eq continuous_const (μ := measure d)).mp aeZero
  exact nonzero (congrFun identical x)

#print axioms smoothGradient_continuous
#print axioms smoothGradient_compact
#print axioms smoothGradient_memLp
#print axioms ofSmooth
#print axioms ofSmooth_value
#print axioms ofSmooth_gradient
#print axioms ofSmooth_nonzero
end
end SciCert.FEM.DirichletGraph
