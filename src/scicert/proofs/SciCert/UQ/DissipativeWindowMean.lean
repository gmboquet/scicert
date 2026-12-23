import SciCert.UQ.CoupledHistoryEquation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite-time approach to the equilibrium of a registered coupled law and a
time-average error bound over any positive-length observation window. -/
namespace SciCert.UQ.DissipativeWindowMean

open MeasureTheory Filter
open scoped BigOperators Topology
open CoupledHistoryFlow (Law)

private theorem rhs_continuous {n d} (l : Law n d) (z : Fin n → ℝ) (X : ℝ → Fin d → ℝ)
    (T : ℝ) (sol : l.Equation T z X) (i : Fin d) : ContinuousOn (l.physicalRhs z X i) (Set.Icc 0 T) := by
  apply ContinuousOn.add _ continuousOn_const
  exact continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (sol.continuous j)

theorem interior_derivative {n d} (l : Law n d) (z : Fin n → ℝ) (X : ℝ → Fin d → ℝ)
    (T : ℝ) (sol : l.Equation T z X) (i : Fin d) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun u => X u i) (l.physicalRhs z X i t) t := by
  have cont := rhs_continuous l z X T sol i
  have interior := cont.mono (Set.Ioo_subset_Icc_self : Set.Ioo (0:ℝ) T ⊆ Set.Icc 0 T)
  have deriv := intervalIntegral.integral_hasDerivAt_right
    ((cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (interior.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (isOpen_Ioo.continuousOn_iff.mp interior ht)
  apply (deriv.const_add ((l.initial i).value z)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact sol.equation i u hu

/-- Multiplying the deviation by exp(m*t) shifts only the diagonal by m. Every
m strictly below the registered margin leaves a positive residual damping. -/
private theorem decay_below {n d} (l : Law n d) (z : Fin n → ℝ) (X : ℝ → Fin d → ℝ)
    (E : Fin d → ℝ) (T R : ℝ) (sol : l.Equation T z X) (radius : 0 ≤ R)
    (steady : ∀ i, (∑ j, (l.matrix i j : ℝ)*E j) + (l.forcing i).value z = 0)
    (initial : ∀ i, |(l.initial i).value z - E i| ≤ (l.scale i : ℝ)*R)
    (i : Fin d) (t : ℝ) (time : t ∈ Set.Icc 0 T) (m : ℝ) (smaller : m < (l.margin : ℝ)) :
    |X t i-E i| ≤ (l.scale i : ℝ)*R*Real.exp (-(m*t)) := by
  classical
  let A := fun i j => (l.matrix i j : ℝ)
  let B := fun i j => A i j + if j = i then m else 0
  let s := fun i => (l.scale i : ℝ)
  let Z := fun u j => Real.exp (m*u)*(X u j-E j)
  let zero := fun _ : Fin d => (0 : ℝ)
  have sp (j : Fin d) : 0 < s j := by dsimp only [s]; exact_mod_cast l.scale_pos j
  have row (j : Fin d) : B j j*s j + (∑ k ∈ Finset.univ.erase j, |B j k| * s k) ≤
      -((l.margin : ℝ)-m)*s j := by
    have off : (∑ k ∈ Finset.univ.erase j, |B j k| * s k) =
        ∑ k ∈ Finset.univ.erase j, |A j k| * s k :=
      Finset.sum_congr rfl fun k hk => by simp [B,(Finset.mem_erase.mp hk).1]
    rw [off,show B j j = A j j+m by simp [B]]
    have h : A j j*s j + (∑ k ∈ Finset.univ.erase j, |A j k| * s k) ≤ -(l.margin : ℝ)*s j :=
      l.dissipative_row_bound j
    linarith only [h]
  have cont (j : Fin d) : ContinuousOn (fun u => Z u j) (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((sol.continuous j).sub continuousOn_const)
  have shifted (j : Fin d) (u : ℝ) : (∑ k, B j k*Z u k) =
      Real.exp (m*u)*(l.physicalRhs z X j u + m*(X u j-E j)) := by
    have forcing : l.physicalRhs z X j u = ∑ k, A j k*(X u k-E k) := by
      simp only [Law.physicalRhs,A,mul_sub,Finset.sum_sub_distrib]
      linarith only [steady j]
    have factor : (∑ k, A j k*Z u k) = Real.exp (m*u)*(∑ k, A j k*(X u k-E k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [Z]; ring
    calc
      _ = (∑ k, A j k*Z u k) + m*Z u j := by
        simp [B,add_mul,ite_mul,Finset.sum_add_distrib]
      _ = _ := by rw [factor,forcing]; dsimp only [Z]; ring
  have ode (j : Fin d) (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      Z u j = Z 0 j + ∫ v in (0:ℝ)..u, (∑ k, B j k*Z v k) + zero j := by
    let f := fun v => (∑ k, B j k*Z v k) + zero j
    have domain : Set.Icc 0 u ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hu.2
    have cf : ContinuousOn f (Set.Icc 0 u) :=
      (continuousOn_finset_sum _ fun k _ => continuousOn_const.mul ((cont k).mono domain)).add continuousOn_const
    have deriv (v : ℝ) (hv : v ∈ Set.Ioo 0 u) : HasDerivAt (fun x => Z x j) (f v) v := by
      have xderiv := interior_derivative l z X T sol j v ⟨hv.1,hv.2.trans_le hu.2⟩
      have ederiv : HasDerivAt (fun x : ℝ => Real.exp (m*x)) (Real.exp (m*v)*m) v := by
        simpa using ((hasDerivAt_id v).const_mul m).exp
      have product := ederiv.mul (xderiv.sub_const (E j))
      convert product using 1
      dsimp only [f,zero]
      rw [add_zero,shifted]
      ring
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 ((cont j).mono domain)
      deriv (cf.intervalIntegrable_of_Icc hu.1)
    change Z u j = Z 0 j + ∫ v in (0:ℝ)..u, f v
    rw [ftc]
    ring
  have start (j : Fin d) : |Z 0 j-zero j| ≤ s j*R := by simpa [Z,zero,s,sol.initial] using initial j
  have scaled := CoupledFlowCalculus.dissipative_step_bound B zero zero zero s Z T R
    ((l.margin : ℝ)-m) 0 (time.1.trans time.2) radius (sub_pos.mpr smaller) le_rfl sp row
    (fun j => by simp [zero]) (fun j => by simp [zero]) start cont ode i t time
  have bound : Real.exp (m*t)*|X t i-E i| ≤ s i*R := by
    simpa [Z,zero,abs_mul,abs_of_pos (Real.exp_pos (m*t)),max_eq_left radius] using scaled
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (Real.exp (m*t))] using bound)

/-- The full signed row margin is available by continuity in the exponential rate. -/
theorem decay {n d} (l : Law n d) (z : Fin n → ℝ) (X : ℝ → Fin d → ℝ)
    (E : Fin d → ℝ) (T R : ℝ) (sol : l.Equation T z X) (margin : 0 < l.margin) (radius : 0 ≤ R)
    (steady : ∀ i, (∑ j, (l.matrix i j : ℝ)*E j) + (l.forcing i).value z = 0)
    (initial : ∀ i, |(l.initial i).value z-E i| ≤ (l.scale i : ℝ)*R)
    (i : Fin d) (t : ℝ) (time : t ∈ Set.Icc 0 T) :
    |X t i-E i| ≤ (l.scale i : ℝ)*R*Real.exp (-((l.margin : ℝ)*t)) := by
  let rates := {m : ℝ | |X t i-E i| ≤ (l.scale i : ℝ)*R*Real.exp (-(m*t))}
  have closed : IsClosed rates := isClosed_le continuous_const (by fun_prop)
  have admitted : Set.Iio (l.margin : ℝ) ⊆ rates :=
    fun m hm => decay_below l z X E T R sol radius steady initial i t time m hm
  change (l.margin : ℝ) ∈ rates
  apply closure_minimal admitted closed
  rw [closure_Iio]
  exact Set.mem_Iic.mpr le_rfl

private theorem exponential_average (δ u v : ℝ) (positive : 0 < δ) (hu : 0 ≤ u) (uv : u < v) :
    (∫ t in u..v, Real.exp (-(δ*t)))/(v-u) ≤
      (1/(1+δ*u))*min 1 (1/(δ*(v-u))) := by
  let K := fun t : ℝ => Real.exp (-(δ*t))
  have width : 0 < v-u := sub_pos.mpr uv
  have cd : Continuous K := by dsimp only [K]; fun_prop
  have a : (∫ t in u..v, K t)/(v-u) ≤ K u := by
    apply (div_le_iff₀ width).mpr
    have bound := intervalIntegral.integral_mono_on (μ := volume) uv.le (cd.intervalIntegrable u v)
      (g := fun _ => K u) intervalIntegrable_const (fun t ht =>
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.1 positive.le)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (v-u)] using bound
  have integral : (∫ t in u..v, K t) = (K u-K v)/δ := by
    have scale := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (a := u) (b := v) (-δ)
    rw [integral_exp] at scale
    apply (eq_div_iff positive.ne').mpr
    simp only [neg_mul] at scale
    change (∫ t in u..v, Real.exp (-(δ*t)))*δ = Real.exp (-(δ*u))-Real.exp (-(δ*v))
    linarith only [scale]
  have b : (∫ t in u..v, K t)/(v-u) ≤ K u*(1/(δ*(v-u))) := by
    rw [integral]
    calc
      _ ≤ (K u/δ)/(v-u) := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) positive.le) width.le
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have spin : K u ≤ 1/(1+δ*u) := by
    have denom : 0 < 1+δ*u := by linarith [mul_nonneg positive.le hu]
    have tangent : 1+δ*u ≤ Real.exp (δ*u) := by linarith only [Real.add_one_le_exp (δ*u)]
    simpa only [K,Real.exp_neg,one_div] using one_div_le_one_div_of_le denom tangent
  have lengthNonnegative : 0 ≤ 1/(δ*(v-u)) := (one_div_pos.mpr (mul_pos positive width)).le
  change (∫ t in u..v, K t)/(v-u) ≤ _
  by_cases short : 1 ≤ 1/(δ*(v-u))
  · rw [min_eq_left short,mul_one]
    exact a.trans spin
  · rw [min_eq_right (le_of_not_ge short)]
    exact b.trans (mul_le_mul_of_nonneg_right spin lengthNonnegative)

/-- Mean error over an elapsed observation window, with a rational spin-up and
averaging factor for rational registrations. -/
theorem window_mean {n d} (l : Law n d) (z : Fin n → ℝ) (X : ℝ → Fin d → ℝ)
    (E : Fin d → ℝ) (T R : ℝ) (sol : l.Equation T z X) (margin : 0 < l.margin) (radius : 0 ≤ R)
    (steady : ∀ i, (∑ j, (l.matrix i j : ℝ)*E j) + (l.forcing i).value z = 0)
    (initial : ∀ i, |(l.initial i).value z-E i| ≤ (l.scale i : ℝ)*R)
    (i : Fin d) (u v : ℝ) (hu : 0 ≤ u) (uv : u < v) (hv : v ≤ T) :
    |(∫ t in u..v, X t i)/(v-u)-E i| ≤
      (l.scale i : ℝ)*R/(1+(l.margin : ℝ)*u)*min 1 (1/((l.margin : ℝ)*(v-u))) := by
  let δ := (l.margin : ℝ)
  let S := (l.scale i : ℝ)*R
  let K := fun t : ℝ => Real.exp (-(δ*t))
  have positive : 0 < δ := by dsimp only [δ]; exact_mod_cast margin
  have factor : 0 ≤ S := mul_nonneg (by exact_mod_cast (l.scale_pos i).le) radius
  have width : 0 < v-u := sub_pos.mpr uv
  have domain : Set.Icc u v ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hu hv
  have cont := (sol.continuous i).mono domain
  have expCont : Continuous (fun t => S*K t) := by dsimp only [K]; fun_prop
  have bounded := intervalIntegral.integral_mono_on (μ := volume) uv.le
    ((cont.sub continuousOn_const).abs.intervalIntegrable_of_Icc uv.le) (expCont.intervalIntegrable u v)
    (fun t ht => decay l z X E T R sol margin radius steady initial i t (domain ht))
  have integral : |∫ t in u..v, X t i - E i| ≤ S*(∫ t in u..v, K t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs uv.le).trans bounded
  have centered : (∫ t in u..v, X t i)/(v-u)-E i = (∫ t in u..v, X t i-E i)/(v-u) := by
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable_of_Icc uv.le) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    field_simp [width.ne'] <;> ring
  rw [centered,abs_div,abs_of_pos width]
  calc
    _ ≤ (S*(∫ t in u..v, K t))/(v-u) := div_le_div_of_nonneg_right integral width.le
    _ = S*((∫ t in u..v, K t)/(v-u)) := by ring
    _ ≤ S*((1/(1+δ*u))*min 1 (1/(δ*(v-u)))) :=
      mul_le_mul_of_nonneg_left (exponential_average δ u v positive hu uv) factor
    _ = _ := by dsimp only [S,δ]; ring

#print axioms decay
#print axioms window_mean
end SciCert.UQ.DissipativeWindowMean
