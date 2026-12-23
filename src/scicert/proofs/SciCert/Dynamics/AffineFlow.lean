import SciCert.Dynamics.ForcedMultirateContinuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace SciCert.Dynamics.AffineFlow

open ForcedMultirateHistory ContinuousLinearMap

private abbrev AugmentedPoint := RealPoint × ℝ

/-- Append a constant coordinate to turn the affine derivative into a
continuous linear endomorphism. -/
private noncomputable def generator (m : Model) (slow : Bool) (forcing : ℝ) :
    AugmentedPoint →L[ℝ] AugmentedPoint :=
  let physical := ContinuousLinearMap.fst ℝ RealPoint ℝ
  let first := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp physical
  let second := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp physical
  let unit := ContinuousLinearMap.snd ℝ RealPoint ℝ
  let slowOffset : ℝ := if slow then forcing else m.slow.offset
  let fastOffset : ℝ := if slow then m.fast.offset else forcing
  let dSlow := (m.slow.selfRate : ℝ) • first + (m.slow.otherRate : ℝ) • second + slowOffset • unit
  let dFast := (m.fast.selfRate : ℝ) • second + (m.fast.otherRate : ℝ) • first + fastOffset • unit
  (dSlow.prod dFast).prod 0

private theorem generator_field (m : Model) (slow : Bool) (forcing : ℝ)
    (x : AugmentedPoint) (unit : x.2 = 1) :
    (generator m slow forcing x).1 = m.forcedField slow forcing x.1 := by
  cases slow <;> apply Prod.ext <;>
    simp [generator, unit, Model.forcedField, Model.field, Model.nominalOffset, Rate.evalReal] <;> ring

private noncomputable def flow (A : AugmentedPoint →L[ℝ] AugmentedPoint)
    (start : ℝ) (initial : AugmentedPoint) (t : ℝ) : AugmentedPoint :=
  NormedSpace.exp ℝ ((t - start) • A) initial

private theorem flow_initial (A : AugmentedPoint →L[ℝ] AugmentedPoint)
    (start : ℝ) (initial : AugmentedPoint) : flow A start initial start = initial := by
  simp [flow]

private theorem flow_derivative (A : AugmentedPoint →L[ℝ] AugmentedPoint)
    (start : ℝ) (initial : AugmentedPoint) (t : ℝ) :
    HasDerivAt (flow A start initial) (A (flow A start initial t)) t := by
  have shift : HasDerivAt (fun u : ℝ => u - start) 1 t := (hasDerivAt_id' t).sub_const start
  have derivative := (hasDerivAt_exp_smul_const' A (t - start)).scomp t shift
  have applied := derivative.clm_apply (hasDerivAt_const t initial)
  simpa [flow, Function.comp_def, ContinuousLinearMap.mul_apply] using applied

/-- The autonomous affine system has a real trajectory through every initial point. -/
theorem exists_affine_solution (model : Model) (slow : Bool) (forcing start : ℝ) (initial : RealPoint) :
    ∃ solution : ℝ → RealPoint, solution start = initial ∧
      ∀ t, HasDerivAt solution (model.forcedField slow forcing (solution t)) t := by
  let A := generator model slow forcing
  let augmented := flow A start (initial,1)
  have fullDerivative t := flow_derivative A start (initial,1) t
  have initialized : augmented start = (initial,1) := flow_initial _ _ _
  have unitDerivative (t : ℝ) : HasDerivAt (fun u => (augmented u).2) 0 t := by
    have projected : HasDerivAt (fun u => (augmented u).2) (A (augmented t)).2 t :=
      by simpa using (fullDerivative t).hasFDerivAt.snd.hasDerivAt
    have zeroCoordinate : (A (augmented t)).2 = 0 := by simp [A, generator]
    rwa [zeroCoordinate] at projected
  have unit (t : ℝ) : (augmented t).2 = 1 := by
    have invariant := is_const_of_deriv_eq_zero
      (fun u => (unitDerivative u).differentiableAt) (fun u => (unitDerivative u).deriv) t start
    exact invariant.trans (congrArg Prod.snd initialized)
  have derivative (t : ℝ) :
      HasDerivAt (fun u => (augmented u).1) (model.forcedField slow forcing (augmented t).1) t := by
    have projected : HasDerivAt (fun u => (augmented u).1) (A (augmented t)).1 t := by
      simpa using (fullDerivative t).hasFDerivAt.fst.hasDerivAt
    change HasDerivAt (fun u => (augmented u).1) (generator model slow forcing (augmented t)).1 t at projected
    rwa [generator_field model slow forcing (augmented t) (unit t)] at projected
  exact ⟨fun t => (augmented t).1, congrArg Prod.fst initialized, derivative⟩

#print axioms exists_affine_solution

end SciCert.Dynamics.AffineFlow
