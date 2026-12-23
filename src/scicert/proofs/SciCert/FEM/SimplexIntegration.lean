import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic
import SciCert.Foundation.Mathlib.Analysis.Calculus.Deriv.Pi

/-! Actual Lebesgue integration and boundary identities on a full-dimensional
reference simplex. The dimension and differentiated coordinate are arbitrary;
there is no distinguished planar fan or exact solution. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

abbrev Coordinates (n : Nat) := Fin n → ℝ

def reference (n : Nat) : Set (Coordinates n) :=
  {x | (∀ i,0 ≤ x i) ∧ ∑ i,x i ≤ 1}

def height {n : Nat} (x : Coordinates n) : ℝ := 1-∑ i,x i

theorem reference_closed (n : Nat) : IsClosed (reference n) := by
  change IsClosed ({x : Coordinates n | ∀ i,0 ≤ x i} ∩ {x | ∑ i,x i ≤ 1})
  have sumContinuous : Continuous (fun x : Coordinates n => ∑ i,x i) := by fun_prop
  have nonnegativeClosed : IsClosed (⋂ i : Fin n,{x : Coordinates n | (0 : ℝ) ≤ x i}) :=
    isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have sumClosed : IsClosed {x : Coordinates n | ∑ i,x i ≤ (1 : ℝ)} :=
    isClosed_le sumContinuous continuous_const
  convert nonnegativeClosed.inter sumClosed using 1
  ext x
  simp

theorem reference_subset_cube (n : Nat) : reference n ⊆ Icc (0 : Coordinates n) 1 := by
  intro x inside
  refine ⟨inside.1,?_⟩
  intro i
  exact (Finset.single_le_sum (fun j _ => inside.1 j) (Finset.mem_univ i)).trans inside.2

theorem reference_compact (n : Nat) : IsCompact (reference n) :=
  (isCompact_Icc : IsCompact (Icc (0 : Coordinates n) 1)).of_isClosed_subset
    (reference_closed n) (reference_subset_cube n)

theorem continuous_integrable {n : Nat} {f : Coordinates n → ℝ} (continuous : Continuous f) :
    IntegrableOn f (reference n) := continuous.continuousOn.integrableOn_compact (reference_compact n)

theorem height_nonnegative {n : Nat} {x : Coordinates n} (inside : x ∈ reference n) :
    0 ≤ height x := sub_nonneg.mpr inside.2

theorem sum_insert {n : Nat} (i : Fin (n+1)) (t : ℝ) (x : Coordinates n) :
    (∑ j : Fin (n+1),i.insertNth t x j)=t+∑ j : Fin n,x j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem insert_mem_reference {n : Nat} (i : Fin (n+1)) (t : ℝ) (x : Coordinates n) :
    i.insertNth t x ∈ reference (n+1) ↔ x ∈ reference n ∧ t ∈ Icc 0 (height x) := by
  constructor
  · intro inside
    have tnonnegative : 0 ≤ t := by simpa using inside.1 i
    have xnonnegative : ∀ j,0 ≤ x j := by intro j; simpa using inside.1 (i.succAbove j)
    have total : t+∑ j,x j ≤ 1 := by simpa only [sum_insert] using inside.2
    exact ⟨⟨xnonnegative,by linarith⟩,tnonnegative,by dsimp [height];linarith⟩
  · rintro ⟨inside,tnonnegative,below⟩
    constructor
    · rw [i.forall_iff_succAbove]
      simpa using And.intro tnonnegative inside.1
    · rw [sum_insert]
      dsimp [height] at below
      linarith

/-- Actual set integration equals slicing in any coordinate. The interval
bounds come from simplex geometry, rather than an asserted quadrature rule. -/
theorem integral_slice {n : Nat} (i : Fin (n+1)) (f : Coordinates (n+1) → ℝ)
    (integrable : IntegrableOn f (reference (n+1))) :
    (∫ z in reference (n+1),f z) =
      ∫ x in reference n,∫ t in (0 : ℝ)..height x,f (i.insertNth t x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have e_apply (t : ℝ) (x : Coordinates n) : e (t,x)=i.insertNth t x := rfl
  have preserves : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have measurable := (reference_closed (n+1)).measurableSet
  have source : Integrable ((reference (n+1)).indicator f) :=
    (integrable_indicator_iff measurable).mpr integrable
  have pulled : Integrable (fun p : ℝ × Coordinates n => (reference (n+1)).indicator f (e p)) :=
    preserves.integrable_comp_of_integrable source
  calc
    (∫ z in reference (n+1),f z) =
        ∫ p : ℝ × Coordinates n,(reference (n+1)).indicator f (e p) := by
      rw [preserves.integral_comp',integral_indicator measurable]
    _ = ∫ x : Coordinates n,∫ t : ℝ,(reference (n+1)).indicator f (e (t,x)) :=
      integral_prod_symm _ pulled
    _ = ∫ x in reference n,∫ t in Icc 0 (height x),f (i.insertNth t x) := by
      rw [← integral_indicator (reference_closed n).measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases inside : x ∈ reference n
      · rw [indicator_of_mem inside]
        have same : (fun t : ℝ => (reference (n+1)).indicator f (e (t,x))) =
            (Icc 0 (height x)).indicator (fun t => f (i.insertNth t x)) := by
          funext t
          by_cases interval : t ∈ Icc 0 (height x)
          · have member := (insert_mem_reference i t x).mpr ⟨inside,interval⟩
            rw [e_apply,indicator_of_mem member,indicator_of_mem interval]
          · have outside : i.insertNth t x ∉ reference (n+1) := by
              simpa only [insert_mem_reference,inside,true_and] using interval
            rw [e_apply,indicator_of_notMem outside,indicator_of_notMem interval]
        rw [same,integral_indicator measurableSet_Icc]
      · rw [indicator_of_notMem inside]
        have zero : ∀ t : ℝ,(reference (n+1)).indicator f (e (t,x))=0 := by
          intro t
          have outside : i.insertNth t x ∉ reference (n+1) := by
            simp only [insert_mem_reference,inside,false_and,not_false_eq_true]
          rw [e_apply,indicator_of_notMem outside]
        simp only [zero,integral_zero]
    _ = ∫ x in reference n,∫ t in (0 : ℝ)..height x,f (i.insertNth t x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (reference_closed n).measurableSet] with x inside
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonnegative inside)]


def topFace {n : Nat} (i : Fin (n+1)) (x : Coordinates n) : Coordinates (n+1) :=
  i.insertNth (height x) x

def bottomFace {n : Nat} (i : Fin (n+1)) (x : Coordinates n) : Coordinates (n+1) :=
  i.insertNth 0 x

theorem height_continuous (n : Nat) : Continuous (height : Coordinates n → ℝ) := by
  unfold height
  fun_prop

theorem topFace_continuous {n : Nat} (i : Fin (n+1)) : Continuous (topFace i) :=
  (height_continuous n).finInsertNth i continuous_id

theorem bottomFace_continuous {n : Nat} (i : Fin (n+1)) : Continuous (bottomFace i) :=
  continuous_const.finInsertNth i continuous_id

def coordinateDerivative {n : Nat} (f : Coordinates n → ℝ) (i : Fin n) (z : Coordinates n) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

theorem coordinateDerivative_continuous {n : Nat} {f : Coordinates n → ℝ}
    (smooth : ContDiff ℝ 1 f) (i : Fin n) : Continuous (coordinateDerivative f i) :=
  (smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem insert_hasDerivAt {n : Nat} (i : Fin (n+1)) (x : Coordinates n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (i.insertNth s x : Coordinates (n+1)))
      (Pi.single i (1 : ℝ) : Coordinates (n+1)) t := by
  have same : (fun s : ℝ => (i.insertNth s x : Coordinates (n+1)))=Function.update (i.insertNth (0 : ℝ) x : Coordinates (n+1)) i := by
    funext s
    exact (Fin.update_insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 s x).symm
  rw [same]
  exact hasDerivAt_update _ _ _

/-- Coordinate divergence theorem on the actual reference simplex, with both
parameterized facet terms and their signs retained. -/
theorem integral_coordinateDerivative {n : Nat} (i : Fin (n+1)) {f : Coordinates (n+1) → ℝ}
    (smooth : ContDiff ℝ 1 f) :
    (∫ z in reference (n+1),coordinateDerivative f i z) =
      (∫ x in reference n,f (topFace i x))-(∫ x in reference n,f (bottomFace i x)) := by
  rw [integral_slice i _ (continuous_integrable (coordinateDerivative_continuous smooth i))]
  have topIntegrable : IntegrableOn (fun x => f (topFace i x)) (reference n) :=
    continuous_integrable (smooth.continuous.comp (topFace_continuous i))
  have bottomIntegrable : IntegrableOn (fun x => f (bottomFace i x)) (reference n) :=
    continuous_integrable (smooth.continuous.comp (bottomFace_continuous i))
  rw [← integral_sub topIntegrable bottomIntegrable]
  apply integral_congr_ae
  filter_upwards with x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (smooth.differentiable (by simp) (i.insertNth t x)).hasFDerivAt.comp_hasDerivAt t
      (insert_hasDerivAt i x t))
    (((coordinateDerivative_continuous smooth i).comp
      (continuous_id.finInsertNth i continuous_const)).intervalIntegrable _ _)

theorem coordinateDerivative_mul {n : Nat} {f g : Coordinates n → ℝ}
    (first : ContDiff ℝ 1 f) (second : ContDiff ℝ 1 g) (i : Fin n) (z : Coordinates n) :
    coordinateDerivative (f*g) i z =
      coordinateDerivative f i z*g z+f z*coordinateDerivative g i z := by
  unfold coordinateDerivative
  rw [fderiv_mul (first.differentiable (by simp) z) (second.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Green's identity derives cell volume terms from actual differentiable
functions; matching numerical trace labels are not a premise of this theorem. -/
theorem green {n : Nat} (i : Fin (n+1)) {f g : Coordinates (n+1) → ℝ}
    (first : ContDiff ℝ 1 f) (second : ContDiff ℝ 1 g) :
    (∫ z in reference (n+1),f z*coordinateDerivative g i z) =
      (∫ x in reference n,f (topFace i x)*g (topFace i x))-
      (∫ x in reference n,f (bottomFace i x)*g (bottomFace i x))-
      (∫ z in reference (n+1),coordinateDerivative f i z*g z) := by
  have identity := integral_coordinateDerivative i (first.mul second)
  have same : coordinateDerivative (f*g) i =
      fun z => coordinateDerivative f i z*g z+f z*coordinateDerivative g i z :=
    funext (coordinateDerivative_mul first second i)
  change (∫ z in reference (n+1),coordinateDerivative (f*g) i z) =
    (∫ x in reference n,f (topFace i x)*g (topFace i x))-
    (∫ x in reference n,f (bottomFace i x)*g (bottomFace i x)) at identity
  have firstIntegrable : IntegrableOn (fun z => coordinateDerivative f i z*g z) (reference (n+1)) :=
    continuous_integrable ((coordinateDerivative_continuous first i).mul second.continuous)
  have secondIntegrable : IntegrableOn (fun z => f z*coordinateDerivative g i z) (reference (n+1)) :=
    continuous_integrable (first.continuous.mul (coordinateDerivative_continuous second i))
  rw [same,integral_add firstIntegrable secondIntegrable] at identity
  change (∫ z in reference (n+1),coordinateDerivative f i z*g z)+
      (∫ z in reference (n+1),f z*coordinateDerivative g i z) =
      (∫ x in reference n,f (topFace i x)*g (topFace i x))-
      (∫ x in reference n,f (bottomFace i x)*g (bottomFace i x)) at identity
  linarith

def divergence {n : Nat} (q : Coordinates n → Coordinates n) (z : Coordinates n) : ℝ :=
  ∑ i,coordinateDerivative (fun x => q x i) i z

theorem gauss {n : Nat} {q : Coordinates (n+1) → Coordinates (n+1)}
    (smooth : ContDiff ℝ 1 q) :
    (∫ z in reference (n+1),divergence q z) =
      ∑ i : Fin (n+1),((∫ x in reference n,q (topFace i x) i)-
        (∫ x in reference n,q (bottomFace i x) i)) := by
  have component (i : Fin (n+1)) : ContDiff ℝ 1 (fun z => q z i) := by fun_prop
  change (∫ z in reference (n+1),∑ i,coordinateDerivative (fun x => q x i) i z) = _
  rw [integral_finset_sum _ (fun i _ => continuous_integrable
    (coordinateDerivative_continuous (component i) i))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_coordinateDerivative i (component i)

#print axioms reference_closed
#print axioms reference_subset_cube
#print axioms reference_compact
#print axioms continuous_integrable
#print axioms height_nonnegative
#print axioms sum_insert
#print axioms insert_mem_reference
#print axioms integral_slice
#print axioms height_continuous
#print axioms topFace_continuous
#print axioms bottomFace_continuous
#print axioms coordinateDerivative_continuous
#print axioms insert_hasDerivAt
#print axioms integral_coordinateDerivative
#print axioms coordinateDerivative_mul
#print axioms green
#print axioms gauss
#print axioms hasDerivAt_update
end
end SciCert.FEM.SimplexIntegration
