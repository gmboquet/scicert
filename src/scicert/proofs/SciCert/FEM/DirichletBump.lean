import SciCert.FEM.DirichletProblem
import SciCert.Foundation.SmoothTransition

/-! A genuinely nonzero C-infinity test, source and unknown-solution diffusion
problem. This rules out accidental collapse of the smooth graph class to zero.
No exact solution to this source problem is provided. -/
namespace SciCert.FEM.DirichletGraph
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
noncomputable section

def bump (d : Nat) (x : Point d) : ℝ :=
  SciCert.Foundation.expNegInvGlue (1-(x.1^2+∑ i : Fin d,(x.2 i)^2))

theorem bump_smooth (d : Nat) : ContDiff ℝ ∞ (bump d) := by
  unfold bump
  apply SciCert.Foundation.expNegInvGlue.contDiff.comp
  fun_prop

theorem bump_support (d : Nat) : Function.support (bump d) ⊆ Metric.closedBall (0 : Point d) 1 := by
  intro x inside
  have nonzero : bump d x ≠ 0 := inside
  have positive : 0 < 1-(x.1^2+∑ i : Fin d,(x.2 i)^2) := by
    exact lt_of_not_ge (fun invalid => nonzero (SciCert.Foundation.expNegInvGlue.zero_of_nonpos invalid))
  have sumNonnegative : 0 ≤ ∑ i : Fin d,(x.2 i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have first : ‖x.1‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs x.1,abs_nonneg x.1,sq_nonneg x.1]
  have rest : ∀ i : Fin d, ‖x.2 i‖ ≤ (1 : ℝ) := by
    intro i
    have term : (x.2 i)^2 ≤ ∑ j : Fin d,(x.2 j)^2 := Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x.2 i),abs_nonneg (x.2 i),sq_nonneg x.1]
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le first ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr rest)

theorem bump_compact (d : Nat) : HasCompactSupport (bump d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point d) 1) (bump_support d)

def boxDomain (d : Nat) : Set (Point d) := Metric.ball 0 3

theorem bump_inside (d : Nat) : tsupport (bump d) ⊆ boxDomain d := by
  have closureBound : tsupport (bump d) ⊆ Metric.closedBall (0 : Point d) 1 :=
    closure_minimal (bump_support d) Metric.isClosed_closedBall
  intro x inside
  exact lt_of_le_of_lt (closureBound inside) (by norm_num : (1 : ℝ)<3)

theorem box_slab (d : Nat) : ∀ x ∈ boxDomain d,(-3 : ℝ) < x.1 ∧ x.1 < 3 := by
  intro x inside
  have normBound : ‖x‖ < (3 : ℝ) := by simpa [boxDomain,dist_zero_right] using inside
  have normFirst : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have firstBound : |x.1| < (3 : ℝ) := by
    simpa [Real.norm_eq_abs] using normFirst.trans_lt normBound
  exact abs_lt.mp firstBound

theorem bump_center_positive (d : Nat) : 0 < bump d 0 := by
  apply SciCert.Foundation.expNegInvGlue.pos_of_pos
  norm_num

def bumpTrial (d : Nat) : Space d (boxDomain d) :=
  embedRaw _ (ofSmooth (bump d) (bump_smooth d) (bump_compact d) (bump_inside d))

def bumpSource (d : Nat) : Values d := values (boxDomain d) (bumpTrial d)

theorem bump_source_nonzero (d : Nat) : bumpSource d ≠ 0 :=
  ofSmooth_nonzero (bump d) (bump_smooth d) (bump_compact d) (bump_inside d) 0 (bump_center_positive d).ne'

def bumpStable (d : Nat) : Variational.Stable (problem (boxDomain d) 1 (bumpSource d)) :=
  stable _ _ _ (by norm_num) (by norm_num : (-3 : ℝ) ≤ 3) (box_slab d)

theorem bump_solution_nonzero (d : Nat) :
    values (boxDomain d) ((problem (boxDomain d) 1 (bumpSource d)).value (bumpStable d).defined) ≠ 0 := by
  let p := problem (boxDomain d) 1 (bumpSource d)
  let s := bumpStable d
  let u := p.value s.defined
  intro zero
  change values (boxDomain d) u=0 at zero
  have equation : p.form u u=0 := by
    rw [p.value_spec s.defined u]
    change ⟪bumpSource d,values (boxDomain d) u⟫_ℝ=0
    rw [zero,inner_zero_right]
  have bounded := s.coercive u
  rw [equation] at bounded
  have normZero : ‖u‖=0 := by
    by_contra nonzero
    have normPositive : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm nonzero)
    have productPositive := mul_pos s.positive (sq_pos_of_pos normPositive)
    exact (not_lt_of_ge bounded) productPositive
  have stateZero : u=0 := norm_eq_zero.mp normZero
  have test := p.value_spec s.defined (bumpTrial d)
  change p.form u (bumpTrial d)=p.load (bumpTrial d) at test
  have zeroForm : p.form (0 : Space d (boxDomain d)) (bumpTrial d) = 0 := by
    exact congrArg (fun f : Space d (boxDomain d) →L[ℝ] ℝ => f (bumpTrial d)) p.form.map_zero
  rw [stateZero,zeroForm] at test
  change 0=⟪bumpSource d,bumpSource d⟫_ℝ at test
  rw [real_inner_self_eq_norm_sq] at test
  have sourceNormZero : ‖bumpSource d‖=0 := by nlinarith [norm_nonneg (bumpSource d)]
  exact bump_source_nonzero d (norm_eq_zero.mp sourceNormZero)

#print axioms bump_smooth
#print axioms bump_support
#print axioms bump_compact
#print axioms bump_inside
#print axioms box_slab
#print axioms bump_center_positive
#print axioms bump_source_nonzero
#print axioms bump_solution_nonzero
end
end SciCert.FEM.DirichletGraph
