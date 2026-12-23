import SciCert.Dynamics.AffineTaylorStage

/-! A single Taylor polynomial from the recorded initial clock, compared to
one solution across an admitted contiguous original stage prefix. -/
namespace SciCert.Dynamics.AffineTaylorPrefix

open Set
open SciCert.Dynamics.AffineTaylorDefect SciCert.Dynamics.AffineTaylorStage
open SciCert.Dynamics.ForcedMultirateHistory SciCert.Dynamics.FEMForcingTransfer SciCert.Nonlinear

/-- The terminal clock is read from the last admitted stage. -/
def prefixFinish (start : ℚ) (stages : List (Stage × Forcing)) : ℚ :=
  stages.foldl (fun _ entry => entry.1.finish) start

-- Only the two clock fields enter FollowsConstant and the Taylor comparison.
private def clock (start finish : ℚ) : Stage := ⟨start,finish,0,0,[],0,0⟩

private theorem glue_clock {m : Model} {slow : Bool} {solution : ℝ → RealPoint} {additive : ℝ}
    {a b c : ℚ} (left : a ≤ b) (right : b ≤ c)
    (first : FollowsConstant m slow (clock a b) solution additive)
    (second : FollowsConstant m slow (clock b c) solution additive) :
    FollowsConstant m slow (clock a c) solution additive := by
  have ab : (a : ℝ) ≤ b := by exact_mod_cast left
  have bc : (b : ℝ) ≤ c := by exact_mod_cast right
  constructor
  · change ContinuousOn solution (Icc (a : ℝ) (c : ℝ))
    rw [← Icc_union_Icc_eq_Icc ab bc]
    exact first.1.union_of_isClosed second.1 isClosed_Icc isClosed_Icc
  · intro time inside
    change time ∈ Ico (a : ℝ) (c : ℝ) at inside
    rw [← Ico_union_Ico_eq_Ico ab bc] at inside
    exact inside.elim (first.2 time) (second.2 time)

/-- The existing exact stage-chain checker supplies a gap-free clock. The
right-derivative law at a shared knot comes from the stage starting there. -/
theorem checked_prefix_clock {m : Model} {growthDegree : Nat} {slow : Bool}
    {initial : State} {stages : List (Stage × Forcing)} {trace : List TraceStep}
    {solution : ℝ → RealPoint} {additive : ℝ}
    (run : checkChain m growthDegree slow initial stages = some trace)
    (laws : ∀ entry ∈ stages, FollowsConstant m slow entry.1 solution additive) :
    initial.time ≤ prefixFinish initial.time stages ∧
      FollowsConstant m slow (clock initial.time (prefixFinish initial.time stages)) solution additive := by
  induction stages generalizing initial trace with
  | nil =>
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [prefixFinish, clock]
    · intro time inside
      simp [prefixFinish, clock] at inside
  | cons entry rest ih =>
    rcases entry with ⟨stage, forcing⟩
    cases admitted : checkStage m growthDegree slow initial (stage,forcing) with
    | none => simp [checkChain, admitted] at run
    | some next =>
      cases continued : checkChain m growthDegree slow next rest with
      | none => simp [checkChain, admitted, continued] at run
      | some restTrace =>
        obtain ⟨_, _, valid, advanced⟩ := checkStage_conditions admitted
        have starts : initial.time = stage.start := valid.1.1
        have positive : stage.start ≤ stage.finish := le_of_lt (sub_pos.mp valid.1.2.1)
        have finishes : next.time = stage.finish := by rw [← advanced]; rfl
        have first : FollowsConstant m slow (clock initial.time stage.finish) solution additive := by
          have law := laws (stage,forcing) (by simp)
          simpa only [FollowsConstant, clock, starts] using law
        have restLaws : ∀ pair ∈ rest, FollowsConstant m slow pair.1 solution additive :=
          fun pair present => laws pair (List.mem_cons_of_mem _ present)
        obtain ⟨ordered, second⟩ := ih continued restLaws
        rw [finishes] at ordered second
        have newFirst : initial.time ≤ stage.finish := starts ▸ positive
        exact ⟨newFirst.trans ordered, glue_clock newFirst ordered first second⟩

noncomputable def valueAt (start : ℚ) (c : ℕ → Point) (degree : Nat) (time : ℝ) : RealPoint :=
  polynomial (fun k => (c k).real) degree (time - (start : ℝ))

/-- The same polynomial and initial state are used at every original readout,
regardless of how many intermediate Euler stages the checked prefix contains. -/
theorem checked_prefix_error {m : Model} {reg : Registration} {enclosure : Forcing}
    {initial : State} {stages : List (Stage × Forcing)} {trace : List TraceStep}
    (c : ℕ → Point) (degree growthDegree : Nat) (degree_pos : 0 < degree)
    (run : checkChain m growthDegree reg.slowForcing initial stages = some trace)
    (checked : Recurrence m reg.slowForcing (m.nominalOffset reg.slowForcing) c degree)
    (same_initial : c 0 = initial.value)
    (centered : enclosure.lower + enclosure.upper = 2*m.nominalOffset reg.slowForcing)
    (ordered : enclosure.lower ≤ enclosure.upper)
    (tail : m.lipschitz * (prefixFinish initial.time stages-initial.time) / ((growthDegree : ℚ) + 2) < 1)
    (solution : ℝ → RealPoint) {lower upper : ℚ} {q : ℝ}
    (q_in : q ∈ Icc (lower : ℝ) (upper : ℝ)) (endpoints : CoversEndpoints reg lower upper enclosure)
    (laws : ∀ entry ∈ stages, FollowsConstant m reg.slowForcing entry.1 solution (reg.transferReal q))
    {incoming time : ℝ} (start : dist initial.value.real (solution (initial.time : ℝ)) ≤ incoming)
    (inside : time ∈ Icc (initial.time : ℝ) ((prefixFinish initial.time stages : ℚ) : ℝ)) :
    let span := prefixFinish initial.time stages-initial.time
    let growth := rationalExpUpper growthDegree (m.lipschitz*span)
    dist (valueAt initial.time c degree time) (solution time) ≤ incoming*(growth : ℝ) +
      ((defectBound m degree (c degree) span + enclosure.radius : ℚ) : ℝ)*
        (integratedGrowth m.lipschitz span growth : ℝ) := by
  obtain ⟨monotone, law⟩ := checked_prefix_clock run laws
  exact stage_error m (clock initial.time (prefixFinish initial.time stages)) enclosure reg c degree growthDegree
    degree_pos checked (sub_nonneg.mpr monotone) centered ordered tail solution q_in endpoints law
    (by simpa only [same_initial] using start) inside

/-- Exact rational evaluation at one elapsed readout time. -/
def rationalValue (c : ℕ → Point) (degree : Nat) (elapsed : ℚ) : Point :=
  ⟨∑ k ∈ Finset.range (degree+1), elapsed^k*(c k).slow,
    ∑ k ∈ Finset.range (degree+1), elapsed^k*(c k).fast⟩

theorem rationalValue_real (c : ℕ → Point) (degree : Nat) (start time : ℚ) :
    (rationalValue c degree (time-start)).real = valueAt start c degree (time : ℝ) := by
  ext <;> simp [rationalValue, valueAt, polynomial, Point.real, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]

/-- Convert the polynomial state radius using the original affine readout.
The rational interval must sit inside the actual measured tolerance band. -/
theorem rational_readout_fits (map : OutputMap) (c : ℕ → Point) (degree : Nat)
    (start time radius measured tolerance : ℚ) (solution : ℝ → RealPoint)
    (stateError : dist (valueAt start c degree (time : ℝ)) (solution (time : ℝ)) ≤ (radius : ℝ))
    (left : measured-tolerance ≤ (outputValue map (rationalValue c degree (time-start)) radius).lower)
    (right : (outputValue map (rationalValue c degree (time-start)) radius).upper ≤ measured+tolerance) :
    |map.atReal (solution (time : ℝ)) - (measured : ℝ)| ≤ (tolerance : ℝ) := by
  rw [← rationalValue_real] at stateError
  have enclosure := outputValue_encloses_real map _ _ radius stateError
  have lower := (Rat.cast_le (K := ℝ)).mpr left
  have upper := (Rat.cast_le (K := ℝ)).mpr right
  push_cast at lower upper
  exact abs_le.mpr ⟨by linarith [enclosure.1], by linarith [enclosure.2]⟩

#print axioms checked_prefix_clock
#print axioms checked_prefix_error
#print axioms rationalValue_real
#print axioms rational_readout_fits

end SciCert.Dynamics.AffineTaylorPrefix
