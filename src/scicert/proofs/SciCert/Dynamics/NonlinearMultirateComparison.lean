import SciCert.Dynamics.NonlinearMultirateDefect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! The signed logarithmic norm transports the original local defect in the
weighted maximum norm, retaining contraction when the bound is negative. -/
namespace SciCert.Dynamics.NonlinearMultirateComparison

open SciCert.Dynamics.NonlinearMultirateEndpointSource (Model Request Segment Term Trajectory)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability Inside StabilityData exponent fieldValue)
open SciCert.Dynamics.NonlinearMultirateDefect
  (RunDefectsSound SegmentDefects SegmentDefectsSound normalizedPoint residual_eq_field segmentDefects?
    segmentDefects_source segmentDefects_sound slope)
open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

def comparison (rate defect incoming time : ℝ) : ℝ :=
  if rate = 0 then incoming + defect * time else
    (incoming + defect / rate) * Real.exp (rate * time) - defect / rate

@[simp] theorem comparison_zero (rate defect incoming : ℝ) : comparison rate defect incoming 0 = incoming := by
  by_cases zero : rate = 0 <;> simp [comparison, zero]

theorem comparison_hasDerivAt (rate defect incoming time : ℝ) :
    HasDerivAt (comparison rate defect incoming) (rate * comparison rate defect incoming time + defect) time := by
  by_cases zero : rate = 0
  · subst rate
    have formula : comparison 0 defect incoming = fun t => incoming + defect * t := by
      funext t
      simp [comparison]
    simpa only [formula, zero_mul, zero_add, mul_one, id_eq] using
      (((hasDerivAt_id time).const_mul defect).const_add incoming)
  · have exponential : HasDerivAt (fun t => Real.exp (rate * t)) (Real.exp (rate * time) * rate) time := by
      simpa only [mul_one] using ((hasDerivAt_id time).const_mul rate).exp
    unfold comparison
    simp only [if_neg zero]
    convert (exponential.const_mul (incoming + defect / rate)).sub_const (defect / rate) using 1
    field_simp [zero] <;> ring

theorem fieldValue_continuousOn {n : Nat} {domain : Set ℝ} (equation : List Term) (path : ℝ → Fin n → ℝ)
    (cont : ∀ i, ContinuousOn (fun t => path t i) domain) :
    ContinuousOn (fun t => fieldValue equation (path t)) domain := by
  induction equation with
  | nil => simpa [fieldValue] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) domain)
  | cons term rest ih =>
    have head : ContinuousOn (fun t => (term.coefficient : ℝ) * ∏ i, path t i ^ exponent term i) domain :=
      continuousOn_const.mul (continuousOn_finset_prod _ fun i _ => (cont i).pow (exponent term i))
    simpa only [fieldValue, List.map_cons, List.sum_cons] using head.add ih

private theorem signed_eq_abs (x : ℝ) :
    let sign : ℝ := if 0 ≤ x then 1 else -1
    |sign| = 1 ∧ sign * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

/-- Comparison on any part of a segment on which the true solution and its
candidate stay in the original box. The rate may be positive, zero or negative. -/
theorem weighted_error_comparison {model : Model} (checked : CheckedStability model)
    (solution candidate : ℝ → Fin model.states.length → ℝ) (velocity : Fin model.states.length → ℝ)
    (duration incoming defect : ℝ)
    (solutionContinuous : ∀ i, ContinuousOn (fun t => solution t i) (Set.Icc 0 duration))
    (candidateContinuous : ∀ i, ContinuousOn (fun t => candidate t i) (Set.Icc 0 duration))
    (solutionDerivative : ∀ i t, t ∈ Set.Ioo 0 duration → HasDerivAt (fun u => solution u i)
      (fieldValue (checked.source.equation i) (solution t)) t)
    (candidateDerivative : ∀ i t, t ∈ Set.Ioo 0 duration → HasDerivAt (fun u => candidate u i) (velocity i) t)
    (solutionInside : ∀ t ∈ Set.Icc 0 duration, Inside checked.source.state (solution t))
    (candidateInside : ∀ t ∈ Set.Icc 0 duration, Inside checked.source.state (candidate t))
    (start : ∀ i, |solution 0 i - candidate 0 i| ≤ (checked.source.state i).scale * incoming)
    (residual : ∀ i t, t ∈ Set.Icc 0 duration →
      |velocity i - fieldValue (checked.source.equation i) (candidate t)| ≤ (checked.source.state i).scale * defect)
    (i : Fin model.states.length) (u : ℝ) (inSegment : u ∈ Set.Icc 0 duration) :
    |solution u i - candidate u i| ≤ (checked.source.state i).scale * comparison checked.upper defect incoming u := by
  let rate : ℝ := checked.upper
  let scale := fun j => ((checked.source.state j).scale : ℝ)
  let error := fun (j : Fin model.states.length) (t : ℝ) => solution t j - candidate t j
  let scaled := fun j t => |error j t| / scale j
  let weight := fun t => Real.exp (-rate * t)
  let envelope := comparison rate defect incoming
  let accepted := {ε : ℝ | weight u * (scaled i u - envelope u) ≤ ε * u}
  have scalePos (j : Fin model.states.length) : 0 < scale j :=
    Rat.cast_pos.mpr (checked.source.scale_positive j)
  have positiveWeight (t : ℝ) : 0 < weight t := Real.exp_pos _
  have envelopeDeriv (t : ℝ) : HasDerivAt envelope (rate * envelope t + defect) t := comparison_hasDerivAt _ _ _ _
  have cEnvelope : Continuous envelope := continuous_iff_continuousAt.mpr fun t => (envelopeDeriv t).continuousAt
  have cWeight : Continuous weight := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have closed : IsClosed accepted := isClosed_le continuous_const (continuous_id.mul continuous_const)
  have everyPositive : Set.Ioi (0 : ℝ) ⊆ accepted := by
    intro epsilon eps
    change 0 < epsilon at eps
    let excess := fun j t => weight t * (scaled j t - envelope t) - epsilon * t
    have cError (j : Fin model.states.length) : ContinuousOn (error j) (Set.Icc 0 duration) :=
      (solutionContinuous j).sub (candidateContinuous j)
    have cExcess (j : Fin model.states.length) : ContinuousOn (excess j) (Set.Icc 0 u) := by
      have cScaled := ((cError j).mono (Set.Icc_subset_Icc_right inSegment.2)).abs.div_const (scale j)
      exact (cWeight.continuousOn.mul (cScaled.sub cEnvelope.continuousOn)).sub
        (continuous_const.mul continuous_id).continuousOn
    choose time member localMax using fun j => isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr inSegment.1) (cExcess j)
    obtain ⟨j, _, largest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin model.states.length))
      (fun k => excess k (time k)) ⟨i, Finset.mem_univ _⟩
    let t := time j
    have ht : t ∈ Set.Icc 0 u := member j
    have inFull : Set.Icc 0 t ⊆ Set.Icc 0 duration := Set.Icc_subset_Icc_right (ht.2.trans inSegment.2)
    have tFull : t ∈ Set.Icc 0 duration := inFull ⟨ht.1, le_rfl⟩
    have dominates (k : Fin model.states.length) (v : ℝ) (hv : v ∈ Set.Icc 0 u) : excess k v ≤ excess j t :=
      (isMaxOn_iff.mp (localMax k) v hv).trans (largest k (Finset.mem_univ k))
    suffices below : excess j t ≤ 0 by
      change weight u * (scaled i u - envelope u) ≤ epsilon * u
      exact sub_nonpos.mp ((dominates i u ⟨inSegment.1, le_rfl⟩).trans below)
    apply le_of_not_gt
    intro exceeds
    have tpos : 0 < t := lt_of_le_of_ne ht.1 (by
      intro zero
      have opening : scaled j 0 ≤ incoming := (div_le_iff₀ (scalePos j)).mpr (by simpa [error, scale, mul_comm] using start j)
      rw [← zero] at exceeds
      have atZero : excess j 0 ≤ 0 := by
        simpa [excess, weight, envelope] using sub_nonpos.mpr opening
      exact exceeds.not_ge atZero)
    let sign : ℝ := if 0 ≤ error j t then 1 else -1
    have unitSign : |sign| = 1 := (signed_eq_abs (error j t)).1
    have signedAt : sign * error j t = |error j t| := (signed_eq_abs (error j t)).2
    have active : sign * error j t = scale j * scaled j t := by
      rw [signedAt]
      change |error j t| = scale j * (|error j t| / scale j)
      rw [mul_comm (scale j), div_mul_cancel₀ _ (scalePos j).ne']
    have allAt (k : Fin model.states.length) : |error k t| ≤ scale k * scaled j t := by
      have ordered : scaled k t ≤ scaled j t := by
        apply le_of_not_gt
        intro greater
        have strict := mul_lt_mul_of_pos_left (sub_lt_sub_right greater (envelope t)) (positiveWeight t)
        exact (not_lt_of_ge (dominates k t ht)) (sub_lt_sub_right strict (epsilon * t))
      simpa only [mul_comm (scale k) (scaled j t)] using (div_le_iff₀ (scalePos k)).mp ordered
    let signedExcess := fun v => weight v * (sign * error j v / scale j - envelope v) - epsilon * v
    have maximum (a : ℝ) (ha : a ∈ Set.Icc 0 t) : signedExcess a ≤ signedExcess t := by
      have signle : sign * error j a ≤ |error j a| := by
        calc
          _ ≤ |sign * error j a| := le_abs_self _
          _ = _ := by rw [abs_mul, unitSign, one_mul]
      have left : signedExcess a ≤ excess j a := sub_le_sub_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right signle (scalePos j).le) _)
          (positiveWeight a).le) _
      have atActive : excess j t = signedExcess t := by simp only [excess, scaled, signedExcess, signedAt]
      exact left.trans ((dominates j a ⟨ha.1, ha.2.trans ht.2⟩).trans_eq atActive)
    let flux := fun v => fieldValue (checked.source.equation j) (solution v) - velocity j
    let derivative := fun v =>
      weight v * (-rate) * (sign * error j v / scale j - envelope v) +
        weight v * (sign * flux v / scale j - (rate * envelope v + defect)) - epsilon
    have cSignedError : ContinuousOn (fun v => sign * error j v / scale j) (Set.Icc 0 t) :=
      (continuousOn_const.mul ((cError j).mono inFull)).div_const _
    have cSigned : ContinuousOn signedExcess (Set.Icc 0 t) :=
      (cWeight.continuousOn.mul (cSignedError.sub cEnvelope.continuousOn)).sub
        (continuous_const.mul continuous_id).continuousOn
    have cFlux : ContinuousOn flux (Set.Icc 0 t) :=
      (fieldValue_continuousOn _ solution (fun k => (solutionContinuous k).mono inFull)).sub continuousOn_const
    have cDeriv : ContinuousOn derivative (Set.Icc 0 t) := by
      have signedFlux : ContinuousOn (fun v => sign * flux v / scale j) (Set.Icc 0 t) :=
        (continuousOn_const.mul cFlux).div_const _
      have envelopeRate : ContinuousOn (fun v => rate * envelope v + defect) (Set.Icc 0 t) :=
        (continuousOn_const.mul cEnvelope.continuousOn).add continuousOn_const
      exact (((cWeight.continuousOn.mul continuousOn_const).mul (cSignedError.sub cEnvelope.continuousOn)).add
        (cWeight.continuousOn.mul (signedFlux.sub envelopeRate))).sub continuousOn_const
    have derives (v : ℝ) (hv : v ∈ Set.Ioo 0 t) : HasDerivAt signedExcess (derivative v) v := by
      have full : v ∈ Set.Ioo 0 duration := ⟨hv.1, hv.2.trans_le tFull.2⟩
      have wderiv : HasDerivAt weight (weight v * (-rate)) v := by
        simpa only [weight, mul_one] using ((hasDerivAt_id v).const_mul (-rate)).exp
      have ederiv : HasDerivAt (error j) (flux v) v :=
        (solutionDerivative j v full).sub (candidateDerivative j v full)
      have weighted := wderiv.mul (((ederiv.const_mul sign).div_const (scale j)).sub (envelopeDeriv v))
      simpa only [signedExcess, derivative, mul_one] using
        weighted.sub ((hasDerivAt_id v).const_mul epsilon)
    have increment (a : ℝ) (ha : a ∈ Set.Icc 0 t) : signedExcess t - signedExcess a = ∫ v in a..t, derivative v := by
      have domain := Set.Icc_subset_Icc_left (b := t) ha.1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 (cSigned.mono domain)
        (fun v hv => derives v ⟨ha.1.trans_lt hv.1, hv.2⟩)
        ((cDeriv.mono domain).intervalIntegrable_of_Icc ha.2)).symm
    have atMaximum := SciCert.UQ.CoupledFlowCalculus.velocity_at_max tpos cDeriv increment maximum
    have field := checked.fieldDifference_le (candidate t) (solution t) (candidateInside t tFull) (solutionInside t tFull)
      j sign (scaled j t) unitSign (div_nonneg (abs_nonneg _) (scalePos j).le) active allAt
    have defectSign : sign * (fieldValue (checked.source.equation j) (candidate t) - velocity j) ≤ scale j * defect := by
      calc
        _ ≤ |sign * (fieldValue (checked.source.equation j) (candidate t) - velocity j)| := le_abs_self _
        _ = |velocity j - fieldValue (checked.source.equation j) (candidate t)| := by
          rw [abs_mul, unitSign, one_mul, abs_sub_comm]
        _ ≤ _ := residual j t tFull
    have relative : sign * flux t / scale j ≤ rate * scaled j t + defect := by
      apply (div_le_iff₀ (scalePos j)).mpr
      dsimp only [flux]
      change sign * (fieldValue (checked.source.equation j) (solution t) -
        fieldValue (checked.source.equation j) (candidate t)) ≤ rate * scale j * scaled j t at field
      nlinarith only [field, defectSign]
    change 0 ≤ weight t * (-rate) * (sign * error j t / scale j - envelope t) +
      weight t * (sign * flux t / scale j - (rate * envelope t + defect)) - epsilon at atMaximum
    rw [signedAt] at atMaximum
    change 0 ≤ weight t * (-rate) * (scaled j t - envelope t) +
      weight t * (sign * flux t / scale j - (rate * envelope t + defect)) - epsilon at atMaximum
    have weighted := mul_le_mul_of_nonneg_left relative (positiveWeight t).le
    nlinarith only [atMaximum, weighted, eps]
  have zero : (0 : ℝ) ∈ accepted := (closure_minimal everyPositive closed) (by simp [closure_Ioi])
  change weight u * (scaled i u - envelope u) ≤ 0 * u at zero
  have relative : scaled i u ≤ envelope u := by
    apply le_of_not_gt
    intro greater
    exact (mul_pos (positiveWeight u) (sub_pos.mpr greater)).not_ge (by simpa only [zero_mul] using zero)
  simpa only [error, scale, envelope, rate, mul_comm (envelope u)] using (div_le_iff₀ (scalePos i)).mp relative

def segmentSpan (segment : Segment) : ℝ :=
  (↑(segment.interval.2 - segment.interval.1) : ℝ)

def segmentCandidate {n : Nat} (segment : Segment) (elapsed : ℝ) : Fin n → ℝ :=
  normalizedPoint segment (elapsed / segmentSpan segment)

theorem segmentCandidate_hasDerivAt {n : Nat} (segment : Segment) (i : Fin n) (time : ℝ) :
    HasDerivAt (fun elapsed => segmentCandidate segment elapsed i) (slope segment i.val : ℝ) time := by
  let left : ℝ := (segment.left[i.val]?).getD 0
  let right : ℝ := (segment.right[i.val]?).getD 0
  have affine := (((hasDerivAt_id time).div_const (segmentSpan segment)).const_mul (right-left)).const_add left
  have rate : (right - left) * (1 / segmentSpan segment) = (slope segment i.val : ℝ) := by
    unfold SciCert.Dynamics.NonlinearMultirateDefect.slope
    simp only [left, right, segmentSpan, Rat.cast_mul, Rat.cast_inv, Rat.cast_sub, div_eq_mul_inv, one_mul]
  rw [← rate]
  exact affine

/-- The time-normalized Bernstein defect and the signed stability law now
refer to the same original field and the actual affine reconstruction. -/
theorem segment_error_comparison {model : Model} (stability : CheckedStability model) (checked : SegmentDefects)
    (sound : SegmentDefectsSound model checked)
    (left : checked.segment.left.length = model.states.length) (right : checked.segment.right.length = model.states.length)
    (powerCounts : ∀ i (term : Term), term ∈ stability.source.equation i → term.powers.length = model.states.length)
    (positive : 0 < segmentSpan checked.segment)
    (solution : ℝ → Fin model.states.length → ℝ) (incoming weightedDefect : ℝ)
    (duration : ℝ) (prefixLength : duration ≤ segmentSpan checked.segment)
    (continuous : ∀ i, ContinuousOn (fun t => solution t i) (Set.Icc 0 duration))
    (derivative : ∀ i t, t ∈ Set.Ioo 0 duration → HasDerivAt (fun u => solution u i)
      (fieldValue (stability.source.equation i) (solution t)) t)
    (solutionInside : ∀ t ∈ Set.Icc 0 duration, Inside stability.source.state (solution t))
    (candidateInside : ∀ t ∈ Set.Icc 0 duration,
      Inside stability.source.state (segmentCandidate checked.segment t))
    (start : ∀ i, |solution 0 i - segmentCandidate checked.segment 0 i| ≤ (stability.source.state i).scale * incoming)
    (scales : ∀ (i : Fin model.states.length) radius, checked.radii[i.val]? = some radius →
      (radius : ℝ) ≤ (stability.source.state i).scale * weightedDefect)
    (i : Fin model.states.length) (u : ℝ) (inSegment : u ∈ Set.Icc 0 duration) :
    |solution u i - segmentCandidate checked.segment u i| ≤
      (stability.source.state i).scale * comparison stability.upper weightedDefect incoming u := by
  have candidateContinuous (i : Fin model.states.length) :
      ContinuousOn (fun t => segmentCandidate checked.segment t i) (Set.Icc 0 duration) :=
    (continuous_iff_continuousAt.mpr fun t => (segmentCandidate_hasDerivAt checked.segment i t).continuousAt).continuousOn
  have defect (j : Fin model.states.length) (t : ℝ) (ht : t ∈ Set.Icc 0 duration) :
      |(slope checked.segment j.val : ℝ) - fieldValue (stability.source.equation j)
        (segmentCandidate (n := model.states.length) checked.segment t)| ≤
        (stability.source.state j).scale * weightedDefect := by
    let index : Fin model.equations.length := ⟨j.val, by simpa only [stability.source.equationCount] using j.isLt⟩
    obtain ⟨radius, original, encloses⟩ := sound index
    have normalized : 0 ≤ t / segmentSpan checked.segment ∧ t / segmentSpan checked.segment ≤ 1 :=
      ⟨div_nonneg ht.1 positive.le, (div_le_iff₀ positive).mpr (by simpa only [one_mul] using ht.2.trans prefixLength)⟩
    have enclosed := encloses (t / segmentSpan checked.segment) normalized
    change |SciCert.Dynamics.NonlinearMultirateDefect.residual checked.segment (stability.source.equation j) j.val
      (t / segmentSpan checked.segment)| ≤ (radius : ℝ) at enclosed
    rw [residual_eq_field checked.segment (stability.source.equation j) j _ left right (powerCounts j)] at enclosed
    exact enclosed.trans (scales j radius original)
  exact weighted_error_comparison stability solution (segmentCandidate checked.segment)
    (fun j => (slope checked.segment j.val : ℝ)) duration incoming weightedDefect
    continuous candidateContinuous derivative (fun j t _ => segmentCandidate_hasDerivAt checked.segment j t)
    solutionInside candidateInside start defect i u inSegment

def SegmentComparisonSound {model : Model} (stability : CheckedStability model) (checked : SegmentDefects) : Prop :=
  let candidate := segmentCandidate (n := model.states.length) checked.segment
  ∀ (solution : ℝ → Fin model.states.length → ℝ) (incoming duration : ℝ), duration ≤ segmentSpan checked.segment →
    (∀ i, ContinuousOn (fun t => solution t i) (Set.Icc 0 duration)) →
    (∀ i t, t ∈ Set.Ioo 0 duration → HasDerivAt (fun u => solution u i) (fieldValue (stability.source.equation i) (solution t)) t) →
    (∀ t ∈ Set.Icc 0 duration, Inside stability.source.state (solution t)) →
    (∀ t ∈ Set.Icc 0 duration, Inside stability.source.state (candidate t)) →
    (∀ i, |solution 0 i - candidate 0 i| ≤ (stability.source.state i).scale * incoming) →
    ∀ i u, u ∈ Set.Icc 0 duration → |solution u i - candidate u i| ≤
      (stability.source.state i).scale * comparison stability.upper (checked.weightedDefect model) incoming u

theorem acceptedSegment_comparison {model : Model} (stability : CheckedStability model)
    {segment : Segment} {checked : SegmentDefects} (accepted : segmentDefects? model segment = some checked) :
    SegmentComparisonSound stability checked := by
  obtain ⟨source, ordered, left, right, powerCounts⟩ := segmentDefects_source accepted
  subst segment
  intro solution incoming duration prefixLength continuous derivative inside candidateInside start i u time
  have positive : 0 < segmentSpan checked.segment := by
    unfold segmentSpan
    exact_mod_cast sub_pos.mpr ordered
  have aligned (i : Fin model.states.length) (term : Term) (member : term ∈ stability.source.equation i) :
      term.powers.length = model.states.length :=
    powerCounts _ (List.getElem_mem (by rw [stability.source.equationCount]; exact i.isLt)) term member
  exact segment_error_comparison stability checked (segmentDefects_sound accepted) left right aligned positive
    solution incoming _ duration prefixLength continuous derivative inside candidateInside start
    (fun j _ acceptedRadius => checked.weightedDefect_bounds stability j acceptedRadius) i u time

def RunComparisonSound {model : Model} (stability : CheckedStability model) (rows : List SegmentDefects) : Prop :=
  ∀ checked ∈ rows, SegmentComparisonSound stability checked

theorem runComparison_of_defects {model : Model} {request : Request}
    {trajectory : Trajectory} {rows : List SegmentDefects}
    (stability : CheckedStability model) (sound : RunDefectsSound model request trajectory rows) :
    RunComparisonSound stability rows := by
  obtain ⟨_, _, computed, _⟩ := sound
  intro checked member
  obtain ⟨_, _, accepted⟩ := SciCert.Wire.Fields.mapM_member_input computed member
  exact acceptedSegment_comparison stability accepted

end

#print axioms comparison_hasDerivAt
#print axioms weighted_error_comparison
#print axioms segment_error_comparison
#print axioms acceptedSegment_comparison
#print axioms runComparison_of_defects

end SciCert.Dynamics.NonlinearMultirateComparison
