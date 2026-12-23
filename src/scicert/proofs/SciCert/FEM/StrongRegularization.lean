import SciCert.FEM.Mollifier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Quantitative envelope and strong-convergence lemmas for actual mollification.
The envelopes are hypotheses about source functions, not convergence or
Dirichlet-membership assertions supplied by a certificate producer. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology Pointwise
noncomputable section

/-- Positivity and unit mass make mollification preserve an essential bound. -/
theorem value_bound {d : Nat} (u : Values d) {M : ℝ}
    (bounded : ∀ᵐ y ∂measure d, ‖u y‖ ≤ M) (n : Nat) (x : Point d) :
    ‖smoothValue u (kernel d n) x‖ ≤ M := by
  have integrableKernel : Integrable (fun y => (kernel d n).function (x-y)) (measure d) :=
    (translated (kernel d n) x).smooth.continuous.integrable_of_hasCompactSupport
      (translated (kernel d n) x).compact
  have mass : (∫ y,(kernel d n).function (x-y) ∂measure d)=1 := by
    rw [integral_sub_left_eq_self, kernel_mass]
  change ‖∫ y,u y*(kernel d n).function (x-y) ∂measure d‖≤M
  calc
    _ ≤ ∫ y,M*(kernel d n).function (x-y) ∂measure d := by
      apply norm_integral_le_of_norm_le (integrableKernel.const_mul M)
      filter_upwards [bounded] with y bound
      rw [norm_mul,Real.norm_of_nonneg (kernel_nonnegative d n (x-y))]
      exact mul_le_mul_of_nonneg_right bound (kernel_nonnegative d n (x-y))
    _ = M := by rw [integral_const_mul,mass,mul_one]

/-- Support is derived from the convolution integral and an a.e. source
support statement. The arbitrary Lp representative need not vanish pointwise. -/
theorem value_support {d : Nat} (u : Values d) {K : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d, y∉K → u y=0)
    (t : Test d) : tsupport (smoothValue u t) ⊆ K+tsupport t.function := by
  apply closure_minimal _ (compact.add t.compact).isClosed
  intro x nonzero
  by_contra outside
  apply nonzero
  change (∫ y,u y*t.function (x-y) ∂measure d)=0
  apply integral_eq_zero_of_ae
  filter_upwards [supported] with y source
  change u y*t.function (x-y)=0
  by_cases inside : y∈K
  · have kernelZero : t.function (x-y)=0 := by
      by_contra nonzero
      have member : x-y∈tsupport t.function := subset_closure nonzero
      have sumMember := Set.add_mem_add inside member
      have same : y+(x-y)=x := by abel
      rw [same] at sumMember
      exact outside sumMember
    rw [kernelZero,mul_zero]
  · rw [source inside,zero_mul]

theorem value_compact {d : Nat} (u : Values d) {K : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d, y∉K → u y=0)
    (t : Test d) : HasCompactSupport (smoothValue u t) :=
  (compact.add t.compact).of_isClosed_subset isClosed_closure (value_support u compact supported t)

def smoothedTest {d : Nat} (u : Values d) {K : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d, y∉K → u y=0)
    (t : Test d) : Test d where
  function := smoothValue u t
  smooth := smooth u t
  compact := value_compact u compact supported t

theorem common_support {d : Nat} (u : Values d) {K : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d, y∉K → u y=0) (n : Nat) :
    tsupport (smoothValue u (kernel d n)) ⊆ K+Metric.closedBall 0 1 := by
  apply (value_support u compact supported _).trans
  rw [kernel_support]
  exact Set.add_subset_add Subset.rfl (Metric.closedBall_subset_closedBall (radius_le_one n))

/-- Scalar L2 convergence follows from actual a.e. convergence and an integrable
squared error envelope. It does not accept an L2 convergence assertion. -/
theorem l2_tendsto_of_envelope {d : Nat} (v : Nat → Values d) (u : Values d)
    (bound : Point d → ℝ) (integrable : Integrable bound (measure d))
    (bounded : ∀ n, ∀ᵐ x ∂measure d, (v n x-u x)^2 ≤ bound x)
    (converges : ∀ᵐ x ∂measure d, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Tendsto v atTop (𝓝 u) := by
  have integrals : Tendsto (fun n => ∫ x,(v n x-u x)^2 ∂measure d) atTop (𝓝 0) := by
    have result := tendsto_integral_of_dominated_convergence
      (F := fun n x => (v n x-u x)^2) (f := fun _ => (0 : ℝ)) bound
      (fun n => (((Lp.memLp (v n)).aestronglyMeasurable.sub
        (Lp.memLp u).aestronglyMeasurable).pow 2)) integrable
      (fun n => by
        filter_upwards [bounded n] with x bound
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (v n x-u x))] using bound)
      (by
        filter_upwards [converges] with x tends
        simpa using (tends.sub (tendsto_const_nhds :
          Tendsto (fun _ : Nat => u x) atTop (𝓝 (u x)))).pow 2)
    simpa using result
  have squared : Tendsto (fun n => ‖v n-u‖^2) atTop (𝓝 0) := by
    have same : (fun n => ‖v n-u‖^2)=
        (fun n => ∫ x,(v n x-u x)^2 ∂measure d) := by
      funext n
      exact norm_sq_of_ae (v n-u) (Lp.coeFn_sub _ _)
    rw [same]
    exact integrals
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squared
  change Tendsto (fun n => Real.sqrt (‖v n-u‖^2)) atTop (𝓝 (Real.sqrt 0)) at roots
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using roots

/-- A common compact support and essential bound provide the integrable
envelope required above. -/
theorem l2_tendsto_of_bounded_support {d : Nat} (v : Nat → Values d) (u : Values d)
    {K : Set (Point d)} (compact : IsCompact K) {M : ℝ} (nonnegative : 0≤M)
    (sourceBound : ∀ᵐ x ∂measure d, ‖u x‖≤M)
    (sourceSupport : ∀ᵐ x ∂measure d, x∉K → u x=0)
    (sequenceBound : ∀ n, ∀ᵐ x ∂measure d, ‖v n x‖≤M)
    (sequenceSupport : ∀ n, ∀ᵐ x ∂measure d, x∉K → v n x=0)
    (converges : ∀ᵐ x ∂measure d, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Tendsto v atTop (𝓝 u) := by
  apply l2_tendsto_of_envelope v u (K.indicator (fun _ => (2*M)^2))
    ((integrable_indicator_iff compact.measurableSet).mpr
      (integrableOn_const (C := (2*M)^2) compact.measure_lt_top.ne)) _ converges
  intro n
  filter_upwards [sourceBound,sourceSupport,sequenceBound n,sequenceSupport n]
    with x sourceB sourceS sequenceB sequenceS
  by_cases inside : x∈K
  · rw [Set.indicator_of_mem inside]
    have errorBound : |v n x-u x|≤2*M := by
      calc
        _ = ‖v n x-u x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v n x‖+‖u x‖ := norm_sub_le _ _
        _ ≤ 2*M := by linarith
    calc
      _ = |v n x-u x|^2 := (sq_abs _).symm
      _ ≤ (2*M)^2 := pow_le_pow_left₀ (abs_nonneg _) errorBound 2
  · simp only [Set.indicator_of_notMem inside,sequenceS inside,sourceS inside,sub_self,zero_pow (by decide : 2≠0),le_refl]

/-- Actual unit-mass smoothings converge strongly in L2 for essentially
bounded compactly supported source fields. -/
theorem value_l2_tendsto {d : Nat} (u : Values d) {K : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d, y∉K → u y=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ y ∂measure d, ‖u y‖≤M) :
    Tendsto (fun n => (smoothedTest u compact supported (kernel d n)).value) atTop (𝓝 u) := by
  let L := K+Metric.closedBall (0 : Point d) 1
  have contained : K⊆L := by
    intro x member
    have zeroMember : (0 : Point d)∈Metric.closedBall 0 1 := Metric.mem_closedBall_self (by norm_num)
    simpa [L] using (Set.add_mem_add member zeroMember)
  refine l2_tendsto_of_bounded_support _ u (K := L)
    (compact.add (isCompact_closedBall (0 : Point d) (1 : ℝ))) nonnegative bounded ?_ ?_ ?_ ?_
  · filter_upwards [supported] with x source outside
    exact source (fun member => outside (contained member))
  · intro n
    filter_upwards [(smoothedTest u compact supported (kernel d n)).value_ae] with x same
    rw [same]
    exact value_bound u bounded n x
  · intro n
    filter_upwards [(smoothedTest u compact supported (kernel d n)).value_ae] with x same outside
    rw [same]
    by_contra nonzero
    exact outside (common_support u compact supported n (subset_closure nonzero))
  · have agreements := ae_all_iff.mpr (fun n => (smoothedTest u compact supported (kernel d n)).value_ae)
    filter_upwards [value_ae_tendsto u,agreements] with x tends same
    simpa only [funext same] using tends

#print axioms SciCert.FEM.DirichletGraph.Regularization.value_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.value_support
#print axioms SciCert.FEM.DirichletGraph.Regularization.value_compact
#print axioms SciCert.FEM.DirichletGraph.Regularization.common_support
#print axioms SciCert.FEM.DirichletGraph.Regularization.l2_tendsto_of_envelope
#print axioms SciCert.FEM.DirichletGraph.Regularization.l2_tendsto_of_bounded_support
#print axioms SciCert.FEM.DirichletGraph.Regularization.value_l2_tendsto
end
end SciCert.FEM.DirichletGraph.Regularization
