import SciCert.FEM.ValueCutoff

/-! Strong cutoff convergence, including the zero-level gradient property.
The latter follows from closedness and uniqueness of actual weak gradients,
not a pointwise derivative claim about an arbitrary L2 representative. -/
namespace SciCert.FEM.DirichletGraph.Regularization.ValueCutoff
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
noncomputable section

def choppedFunction {d : Nat} (u : Values d) (g : Gradients d) : Point d → Vector d :=
  {x | u x≠0}.indicator (fun x => g x)

theorem chopped_memLp {d : Nat} (u : Values d) (g : Gradients d) :
    MemLp (choppedFunction u g) 2 (measure d) :=
  (Lp.memLp g).indicator (isClosed_singleton.measurableSet.preimage (Lp.stronglyMeasurable u).measurable).compl

def chopped {d : Nat} (u : Values d) (g : Gradients d) : Gradients d :=
  (chopped_memLp u g).toLp (choppedFunction u g)

theorem chopped_ae {d : Nat} (u : Values d) (g : Gradients d) :
    (chopped u g : Point d → Vector d)=ᵐ[measure d] choppedFunction u g :=
  (chopped_memLp u g).coeFn_toLp

theorem component_ae {d : Nat} (u : Values d) (g : Gradients d) (i : Fin (d+1)) :
    ((coordinate d i).compLp (chopped u g) : Point d → ℝ)=ᵐ[measure d]
      (fun x => if u x=0 then 0 else g x i) := by
  filter_upwards [chopped_ae u g,(coordinate d i).coeFn_compLp (chopped u g)] with x choppedSame component
  rw [component,choppedSame,coordinate_apply]
  by_cases zero : u x=0 <;> simp [choppedFunction,zero]

theorem cutoff_component_ae {d : Nat} (u : Values d) (g : Gradients d) (i : Fin (d+1)) (n : Nat) :
    ((coordinate d i).compLp ((transform n).gradient u g) : Point d → ℝ)=ᵐ[measure d]
      (fun x => weight n (u x)*g x i) := by
  simpa only [transform,derivative] using (transform n).component_ae u g i

theorem cutoff_value_tendsto {d : Nat} (u : Values d) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ x ∂measure d,x∉K → u x=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M) :
    Tendsto (fun n => (transform n).value u) atTop (𝓝 u) := by
  apply l2_tendsto_of_bounded_support _ u compact nonnegative bounded uSupport
  · intro n
    filter_upwards [(transform n).value_ae u,bounded] with x same bound
    rw [same]
    exact (value_bound n _).trans bound
  · intro n
    filter_upwards [(transform n).value_ae u,uSupport] with x same source outside
    rw [same,source outside]
    exact zero n
  · have agreements := ae_all_iff.mpr (fun n => (transform n).value_ae u)
    filter_upwards [agreements] with x same
    have equality : (fun n => ((transform n).value u : Values d) x)=(fun n => function n (u x)) := funext same
    rw [equality]
    exact value_tendsto (u x)

theorem chopped_gradient_tendsto {d : Nat} (u : Values d) (g : Gradients d)
    {K : Set (Point d)} (compact : IsCompact K)
    (gSupport : ∀ᵐ x ∂measure d,x∉K → g x=0)
    {G : Fin (d+1) → ℝ} (nonnegative : ∀ i,0≤G i)
    (bounded : ∀ i,∀ᵐ x ∂measure d,‖g x i‖≤G i) :
    Tendsto (fun n => (transform n).gradient u g) atTop (𝓝 (chopped u g)) := by
  apply gradient_tendsto_of_components
  intro i
  refine l2_tendsto_of_bounded_support _ _ compact (nonnegative i) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [component_ae u g i,bounded i] with x same bound
    rw [same]
    split_ifs
    · simpa only [norm_zero] using nonnegative i
    · exact bound
  · filter_upwards [component_ae u g i,gSupport] with x same source outside
    rw [same,source outside]
    split_ifs <;> rfl
  · intro n
    filter_upwards [cutoff_component_ae u g i n,bounded i] with x same bound
    rw [same,norm_mul,Real.norm_of_nonneg (weight_nonnegative n _)]
    exact (mul_le_mul_of_nonneg_right (weight_le_one n _) (norm_nonneg _)).trans (by simpa using bound)
  · intro n
    have support := component_support ((transform n).gradient u g)
      ((transform n).gradient_support u g gSupport) i
    exact support
  · have sequenceAgreement := ae_all_iff.mpr (fun n => cutoff_component_ae u g i n)
    filter_upwards [sequenceAgreement,component_ae u g i] with x sequenceSame sourceSame
    rw [sourceSame]
    have equality : (fun n => ((coordinate d i).compLp ((transform n).gradient u g) : Values d) x)=
        (fun n => weight n (u x)*g x i) := funext sequenceSame
    rw [equality]
    by_cases zero : u x=0
    · simp only [zero]
      have weights : ∀ n,weight n 0=0 := fun n => weight_zero n (by simpa using (radius_positive n).le)
      simpa only [weights,zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : ℝ)) atTop (𝓝 0))
    · rw [if_neg zero]
      have weights : Tendsto (fun n => weight n (u x)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (weight_eventually_one zero))
      simpa only [one_mul] using weights.mul_const (g x i)

/-- Cutoffs also derive locality on a zero level: erasing the gradient there
would be a second weak gradient of the same value, hence must change nothing. -/
theorem chopped_eq {d : Nat} {u : Values d} {g : Gradients d} (weak : IsWeakGradient u g)
    {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ x ∂measure d,x∉K → u x=0)
    (gSupport : ∀ᵐ x ∂measure d,x∉K → g x=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ x ∂measure d,‖g x i‖≤G i) : chopped u g=g := by
  have valueLimit := cutoff_value_tendsto u compact uSupport nonnegative bounded
  have gradientLimit := chopped_gradient_tendsto u g compact gSupport gNonnegative gBounded
  have pairs := (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).symm.continuous.continuousAt.tendsto.comp
      (valueLimit.prodMk_nhds gradientLimit)
  have newWeak : IsWeakGradient u (chopped u g) := by
    apply (mem_weakGraph (WithLp.toLp 2 (u,chopped u g))).mp
    apply (weakGraph_closed d).mem_of_tendsto pairs
    apply Eventually.of_forall
    intro n
    apply (mem_weakGraph _).mpr
    exact (transform n).weak_chain_rule weak compact uSupport gSupport nonnegative bounded gNonnegative gBounded
  exact newWeak.unique weak

theorem gradient_zero_on_zero_level {d : Nat} {u : Values d} {g : Gradients d} (weak : IsWeakGradient u g)
    {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ x ∂measure d,x∉K → u x=0)
    (gSupport : ∀ᵐ x ∂measure d,x∉K → g x=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ x ∂measure d,‖g x i‖≤G i) :
    ∀ᵐ x ∂measure d,u x=0 → g x=0 := by
  have agreement := chopped_ae u g
  rw [chopped_eq weak compact uSupport gSupport nonnegative bounded gNonnegative gBounded] at agreement
  filter_upwards [agreement] with x same zero
  simpa only [choppedFunction,Set.indicator_apply,Set.mem_setOf_eq,zero,ne_eq,not_true_eq_false,if_false] using same

theorem cutoff_gradient_tendsto {d : Nat} {u : Values d} {g : Gradients d} (weak : IsWeakGradient u g)
    {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ x ∂measure d,x∉K → u x=0)
    (gSupport : ∀ᵐ x ∂measure d,x∉K → g x=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ x ∂measure d,‖g x i‖≤G i) :
    Tendsto (fun n => (transform n).gradient u g) atTop (𝓝 g) := by
  have result := chopped_gradient_tendsto u g compact gSupport gNonnegative gBounded
  rwa [chopped_eq weak compact uSupport gSupport nonnegative bounded gNonnegative gBounded] at result

#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.chopped_memLp
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.chopped_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.component_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.cutoff_component_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.cutoff_value_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.chopped_gradient_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.chopped_eq
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.gradient_zero_on_zero_level
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.cutoff_gradient_tendsto
end
end SciCert.FEM.DirichletGraph.Regularization.ValueCutoff
