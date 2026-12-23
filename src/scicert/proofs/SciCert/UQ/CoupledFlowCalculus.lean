import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Componentwise, unit-scaled error on one step of a continuous linear system. -/
namespace SciCert.UQ.CoupledFlowCalculus

open scoped BigOperators

private theorem row_bound {m : Nat} (a v scale : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ j, |v j| ≤ scale j*M) :
    |∑ j, a j*v j| ≤ (∑ j, |a j| * scale j)*M := by
  calc
    _ ≤ ∑ j, |a j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|a j| * scale j)*M := Finset.sum_le_sum fun j _ => by
      rw [abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem integral_majorant (s L M K t : ℝ) :
    (∫ u in (0:ℝ)..t, (s*(L*M)) + u*(s*K)) = s*(t*L*M+t^2*K/2) := by
  have linear : (∫ u in (0:ℝ)..t, u*(s*K)) = (t^2/2)*(s*K) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    simp
  rw [intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
    linear, intervalIntegral.integral_const]
  simp only [smul_eq_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)]
  ring

/-- The equation is the original coupled ODE in integral form. The maximum is
taken over the full closed elapsed interval and all components before applying
the strict local contraction. Thus the estimate also holds at intermediate times. -/
theorem step_bound {m : Nat} (A : Fin m → Fin m → ℝ) (b U D scale : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (r e L K : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (scale_pos : ∀ i, 0 < scale i) (short : r*L < 1)
    (row : ∀ i, ∑ j, |A i j| * scale j ≤ scale i*L)
    (slope : ∀ i, D i = (∑ j, A i j*U j) + b i)
    (defect : ∀ i, |∑ j, A i j*D j| ≤ scale i*K)
    (start : ∀ i, |X 0 i-U i| ≤ scale i*e)
    (cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Icc 0 r))
    (ode : ∀ i t, t ∈ Set.Icc 0 r →
      X t i = X 0 i + ∫ u in (0:ℝ)..t, (∑ j, A i j*X u j) + b i)
    (i : Fin m) (u : ℝ) (hu : u ∈ Set.Icc 0 r) :
    |X u i-(U i+u*D i)| ≤ scale i*((e+r^2*K/2)/(1-r*L)) := by
  classical
  let E := fun (j : Fin m) (t : ℝ) => |X t j-(U j+t*D j)|/scale j
  have continuousE (j : Fin m) : ContinuousOn (E j) (Set.Icc 0 r) :=
    (((cont j).sub (continuous_const.add (continuous_id.mul continuous_const)).continuousOn).abs).div_const _
  choose time member localMax using fun j => isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hr) (continuousE j)
  obtain ⟨imax,_,globalMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => E j (time j)) ⟨i,Finset.mem_univ _⟩
  let M := E imax (time imax)
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (scale_pos _).le
  have leM (j : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 r) : E j t ≤ M :=
    (isMaxOn_iff.mp (localMax j) t ht).trans (globalMax j (Finset.mem_univ _))
  have error (j : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      |X t j-(U j+t*D j)| ≤ scale j*M := by
    simpa only [mul_comm M] using (div_le_iff₀ (scale_pos j)).mp (leM j t ht)
  have pointwise (j : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      |((∑ k, A j k*X t k) + b j)-D j| ≤ scale j*(L*M)+t*(scale j*K) := by
    have rearrange : ((∑ k, A j k*X t k)+b j)-D j =
        (∑ k, A j k*(X t k-(U k+t*D k))) + t*(∑ k, A j k*D k) := by
      rw [slope,Finset.mul_sum]
      simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      have identical : (∑ k, A j k*(t*D k)) = ∑ k, t*(A j k*D k) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [identical]; ring
    rw [rearrange]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have v := row_bound (A j) (fun k => X t k-(U k+t*D k)) scale M hM (fun k => error k t ht)
      simpa only [mul_assoc] using v.trans (mul_le_mul_of_nonneg_right (row j) hM)
    · rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (defect j) ht.1
  have estimate (j : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      E j t ≤ e + t*L*M+t^2*K/2 := by
    let f := fun v : ℝ => (∑ k, A j k*X v k) + b j
    have cf : ContinuousOn f (Set.Icc 0 t) := by
      apply ContinuousOn.add _ continuousOn_const
      apply continuousOn_finset_sum
      exact fun k _ => continuousOn_const.mul ((cont k).mono (Set.Icc_subset_Icc_right ht.2))
    have residual := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.1
      (((cf.sub continuousOn_const).abs).intervalIntegrable_of_Icc ht.1)
      (g := fun v => scale j*(L*M)+v*(scale j*K)) (by apply Continuous.intervalIntegrable; fun_prop)
      (fun v hv => pointwise j v ⟨hv.1,hv.2.trans ht.2⟩)
    rw [integral_majorant] at residual
    have absInt := (intervalIntegral.abs_integral_le_integral_abs (f := fun v => f v-D j) ht.1).trans residual
    have identity : X t j-(U j+t*D j) = (X 0 j-U j) + ∫ v in (0:ℝ)..t, f v-D j := by
      rw [ode j t ht, intervalIntegral.integral_sub (cf.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul,sub_zero]; dsimp [f]; ring
    apply (div_le_iff₀ (scale_pos j)).mpr
    rw [identity]
    apply (abs_add_le _ _).trans
    have total := add_le_add (start j) absInt
    linarith only [total,show scale j*e+scale j*(t*L*M+t^2*K/2) =
      (e+t*L*M+t^2*K/2)*scale j by ring]
  have mt := member imax
  have tLM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mt.2 hL) hM
  have square : (time imax)^2 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr mt.2) (add_nonneg mt.1 hr)]
  have boundM : M ≤ (e+r^2*K/2)/(1-r*L) := by
    apply (le_div_iff₀ (sub_pos.mpr short)).mpr
    have atMax : M ≤ e+(time imax)*L*M+(time imax)^2*K/2 := estimate imax _ mt
    nlinarith only [atMax,tLM,mul_le_mul_of_nonneg_right square hK]
  exact (error i u hu).trans (mul_le_mul_of_nonneg_left boundM (scale_pos i).le)

theorem affine_abs_endpoints (v slope a b t R : ℝ) (ht : t ∈ Set.Icc a b)
    (lo : |v+a*slope| ≤ R) (hi : |v+b*slope| ≤ R) : |v+t*slope| ≤ R := by
  rcases le_total 0 slope with hs | hs
  · exact abs_le.mpr ⟨(abs_le.mp lo).1.trans (by linarith [mul_le_mul_of_nonneg_right ht.1 hs]),
      (by linarith [mul_le_mul_of_nonneg_right ht.2 hs] : v+t*slope ≤ v+b*slope).trans (abs_le.mp hi).2⟩
  · exact abs_le.mpr ⟨(abs_le.mp hi).1.trans (by linarith [mul_le_mul_of_nonpos_right ht.2 hs]),
      (by linarith [mul_le_mul_of_nonpos_right ht.1 hs] : v+t*slope ≤ v+a*slope).trans (abs_le.mp lo).2⟩

#print axioms step_bound
#print axioms affine_abs_endpoints
end SciCert.UQ.CoupledFlowCalculus
