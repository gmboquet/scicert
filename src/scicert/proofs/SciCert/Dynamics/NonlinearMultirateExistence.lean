import SciCert.Dynamics.NonlinearMultirateContinuation
import SciCert.Dynamics.NonlinearMultirateStateBands
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Solve a bounded Lipschitz extension of the original polynomial field over
the requested horizon. The checked interior tubes keep the resulting solution
inside the region where it solves the original equation. -/
namespace SciCert.Dynamics.NonlinearMultirateExistence

open SciCert.Dynamics.NonlinearMultirateEndpointSource (Model Request Trajectory Term)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability Inside exponent fieldValue)
open SciCert.Dynamics.NonlinearMultirateDefect (RunDefectsSound SegmentDefects)
open SciCert.Dynamics.NonlinearMultirateComparison (segmentSpan)
open SciCert.Dynamics.NonlinearMultirateContinuation
  (EnclosedRun EquationInBox RegisteredInitial StrictInside onSegment runContinuation_of_checks runDefects_covers_time)
open SciCert.Dynamics.NonlinearMultirateTransport (Stop Transport TransportSound initialRadius)
open SciCert.Dynamics.NonlinearMultirateStateBands (DatedStateBands runStateBands_sound)
open Set
open scoped BigOperators NNReal

noncomputable section

private def clamp {model : Model} (stability : CheckedStability model)
    (point : Fin model.states.length → ℝ) (i : Fin model.states.length) : ℝ :=
  max ((stability.source.state i).domain.1 : ℝ) (min ((stability.source.state i).domain.2 : ℝ) (point i))

def clampedField {model : Model} (stability : CheckedStability model)
    (point : Fin model.states.length → ℝ) (i : Fin model.states.length) : ℝ :=
  fieldValue (stability.source.equation i) (clamp stability point)

theorem clampedField_eq {model : Model} (stability : CheckedStability model)
    {point : Fin model.states.length → ℝ} (inside : Inside stability.source.state point) (i : Fin model.states.length) :
    clampedField stability point i = fieldValue (stability.source.equation i) point := by
  have agrees : clamp stability point = point := by
    funext j
    simp only [clamp, min_eq_right (inside j).2, max_eq_right (inside j).1]
  simp only [clampedField, agrees]

private theorem clamp_lipschitz {model : Model} (stability : CheckedStability model) :
    LipschitzWith 1 (clamp stability) := by
  apply LipschitzWith.of_edist_le
  intro x y
  apply edist_pi_le_iff.mpr
  intro i
  have coordinate : LipschitzWith 1 (fun point : Fin model.states.length → ℝ => clamp stability point i) :=
    ((LipschitzWith.eval i).const_min _).const_max _
  simpa only [ENNReal.coe_one, one_mul] using coordinate x y

private theorem fieldValue_contDiff {n : Nat} (equation : List Term) : ContDiff ℝ 1 (fieldValue (n := n) equation) := by
  induction equation with
  | nil => exact contDiff_const
  | cons term rest ih =>
    have product : ContDiff ℝ 1 (fun x : Fin n → ℝ => ∏ j, x j ^ exponent term j) :=
      contDiff_prod fun j _ => (contDiff_apply ℝ ℝ j).pow (exponent term j)
    exact ((contDiff_const (c := (term.coefficient : ℝ))).mul product).add ih

theorem clampedField_bounded_lipschitz {model : Model} (stability : CheckedStability model) :
    ∃ L K : ℝ≥0, (∀ point, ‖clampedField stability point‖ ≤ (L : ℝ)) ∧ LipschitzWith K (clampedField stability) := by
  let field := fun (point : Fin model.states.length → ℝ) i => fieldValue (stability.source.equation i) point
  let lo := fun i => ((stability.source.state i).domain.1 : ℝ)
  let hi := fun i => ((stability.source.state i).domain.2 : ℝ)
  let box : Set (Fin model.states.length → ℝ) := univ.pi fun i => Icc (lo i) (max (lo i) (hi i))
  have compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have convex : Convex ℝ box := convex_pi fun _ _ => convex_Icc _ _
  have clampMem (point : Fin model.states.length → ℝ) : clamp stability point ∈ box :=
    mem_univ_pi.mpr fun _ => ⟨le_max_left _ _, max_le_max le_rfl (min_le_left _ _)⟩
  have smooth : ContDiff ℝ 1 field := contDiff_pi.mpr fun i => fieldValue_contDiff (stability.source.equation i)
  obtain ⟨L, fieldBound⟩ := compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨K, derivativeBound⟩ := compact.exists_bound_of_continuousOn (smooth.continuous_fderiv le_rfl).continuousOn
  have onBox : LipschitzOnWith K.toNNReal field box :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => smooth.differentiable le_rfl x)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
        exact (derivativeBound x hx).trans (le_max_left _ _)) convex
  refine ⟨L.toNNReal, K.toNNReal, ?_, ?_⟩
  · intro point
    rw [Real.coe_toNNReal']
    exact (fieldBound (clamp stability point) (clampMem point)).trans (le_max_left _ _)
  · intro x y
    exact (onBox (clampMem x) (clampMem y)).trans
      (mul_right_mono (by simpa only [ENNReal.coe_one, one_mul] using clamp_lipschitz stability x y))

private theorem bounded_ivp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (field : E → E) {L K : ℝ≥0} (bounded : ∀ point, ‖field point‖ ≤ (L : ℝ)) (lipschitz : LipschitzWith K field)
    (start finish : ℝ) (ordered : start ≤ finish) (initial : E) :
    ∃ solution : ℝ → E, solution start = initial ∧
      ∀ time ∈ Icc start finish, HasDerivAt solution (field (solution time)) time := by
  let left := start - 1
  let right := finish + 1
  have leftOfStart : left < start := by dsimp [left]; linarith
  have finishBeforeRight : finish < right := by dsimp [right]; linarith
  let origin : Icc left right := ⟨start, leftOfStart.le, ordered.trans finishBeforeRight.le⟩
  let reach : ℝ≥0 := ⟨max (right - start) (start - left),
    (sub_nonneg.mpr leftOfStart.le).trans (le_max_right _ _)⟩
  have admissible : IsPicardLindelof (fun _ => field) origin initial (L * reach) 0 L K :=
    IsPicardLindelof.of_time_independent (fun x _ => bounded x) lipschitz.lipschitzOnWith (by
      change (L : ℝ) * (reach : ℝ) ≤ ((L * reach : ℝ≥0) : ℝ) - (0 : ℝ)
      simp)
  obtain ⟨solution, exactInitial, solves⟩ := admissible.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨solution, exactInitial, ?_⟩
  intro time within
  have after : left < time := leftOfStart.trans_le within.1
  have before : time < right := within.2.trans_lt finishBeforeRight
  exact (solves time ⟨after.le, before.le⟩).hasDerivAt (Icc_mem_nhds after before)

def RunExistenceSound {model : Model} (stability : CheckedStability model) (request : Request)
    (rows : List SegmentDefects) (result : Transport) : Prop :=
  result.stop = Stop.complete →
  ∀ initial : Fin model.states.length → ℝ, RegisteredInitial (model := model) request initial →
    ∃ solution : ℝ → Fin model.states.length → ℝ, solution request.horizon.1 = initial ∧
      (∀ time ∈ Icc (request.horizon.1 : ℝ) (request.horizon.2 : ℝ), StrictInside stability.source.state (solution time)) ∧
      (∀ time ∈ Icc (request.horizon.1 : ℝ) (request.horizon.2 : ℝ), ∀ i,
        HasDerivAt (fun t => solution t i) (fieldValue (stability.source.equation i) (solution time)) time) ∧
      EnclosedRun stability solution rows result.stages ∧ DatedStateBands rows result solution

/-- Every admissible initial point has an enclosed solution to the original
ODE over the full report horizon when every checked tube is interior. -/
theorem runExistence_of_checks {model : Model} (stability : CheckedStability model) {request : Request}
    {trajectory : Trajectory} {rows : List SegmentDefects} {result : Transport}
    (defects : RunDefectsSound model request trajectory rows)
    (transport : TransportSound model stability.upper rows (initialRadius model request trajectory) result) :
    RunExistenceSound stability request rows result := by
  intro complete initial registered
  obtain ⟨_, _, bound, lipschitz⟩ := clampedField_bounded_lipschitz stability
  let start : ℝ := request.horizon.1
  let finish : ℝ := request.horizon.2
  obtain ⟨solution, exactInitial, solves⟩ := bounded_ivp (clampedField stability) bound lipschitz
    start (max start finish) (le_max_left _ _) initial
  have coordinate (time : ℝ) (within : time ∈ Icc start finish) (i : Fin model.states.length) :
      HasDerivAt (fun t => solution t i) (clampedField stability (solution time) i) time := by
    let project : (Fin model.states.length → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact project.hasFDerivAt.comp_hasDerivAt time (solves time ⟨within.1, within.2.trans (le_max_right _ _)⟩)
  have equation (row : SegmentDefects) (member : row ∈ rows) :
      EquationInBox stability (onSegment solution row.segment) (segmentSpan row.segment) := by
    let opening : ℝ := row.segment.interval.1
    have shifted (elapsed : ℝ) (within : elapsed ∈ Icc 0 (segmentSpan row.segment)) : opening + elapsed ∈ Icc start finish := by
      apply (runDefects_covers_time defects _).mpr
      refine ⟨row, member, le_add_of_nonneg_right within.1, ?_⟩
      have bound := within.2
      rw [segmentSpan, Rat.cast_sub] at bound
      dsimp only [opening]
      linarith only [bound]
    have translated (elapsed : ℝ) (within : elapsed ∈ Icc 0 (segmentSpan row.segment)) (i : Fin model.states.length) :
        HasDerivAt (fun t => onSegment solution row.segment t i) (clampedField stability (solution (opening + elapsed)) i) elapsed :=
      HasDerivAt.comp_const_add opening elapsed (coordinate _ (shifted elapsed within) i)
    refine ⟨fun i elapsed within => (translated elapsed within i).continuousAt.continuousWithinAt, ?_⟩
    intro i elapsed within inside
    have agrees : clampedField stability (solution (opening + elapsed)) i =
        fieldValue (stability.source.equation i) (onSegment solution row.segment elapsed) := clampedField_eq stability inside i
    have solved := translated elapsed ⟨within.1.le, within.2.le⟩ i
    rwa [agrees] at solved
  have exactRegistered : RegisteredInitial (model := model) request (solution request.horizon.1) := by
    change RegisteredInitial (model := model) request (solution start)
    rwa [exactInitial]
  obtain ⟨_, _, enclosed⟩ := (runContinuation_of_checks stability defects transport).2 solution equation exactRegistered complete
  have inside (time : ℝ) (within : time ∈ Icc start finish) : StrictInside stability.source.state (solution time) := by
    obtain ⟨row, member, atRow⟩ := (runDefects_covers_time defects time).mp within
    exact enclosed.segment_inside member atRow
  refine ⟨solution, exactInitial, inside, ?_, enclosed, fun _ _ issued => runStateBands_sound stability enclosed issued⟩
  intro time within i
  simpa only [clampedField_eq stability (inside time within).inside i] using coordinate time within i

end

#print axioms clampedField_eq
#print axioms clampedField_bounded_lipschitz
#print axioms runExistence_of_checks

end SciCert.Dynamics.NonlinearMultirateExistence
