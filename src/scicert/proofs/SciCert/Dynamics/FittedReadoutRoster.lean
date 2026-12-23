import SciCert.Dynamics.AffineTaylorPrefix
import SciCert.Statistics.E2EAffineLikelihood

/-! Original chronology groups, affine fitted readout events and checked
reference-age witnesses shared by the native posterior paths. -/
namespace SciCert.Dynamics.ForcedSharedAgeSupport

open Set ForcedMultirateHistory
open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.E2EChronologyObservations (Roster DateGroup)
open SciCert.Statistics.E2EAffineLikelihood (AffineReading)

structure Reading where
  nominalTime : ℚ
  secondChannel : Bool
  value : ℚ
  error : ℚ
  deriving DecidableEq

structure Group where
  lowerAge : ℕ
  upperAge : ℕ
  referenceAge : ℕ
  modelTimePerYear : ℚ
  readings : List Reading
  partition : String
  deriving DecidableEq

structure OriginalIdentities where
  affineSource : String
  chronology : String
  readouts : String
  forcing : String

namespace OriginalGroupInput

def string? : Value → Option String
  | .string text => some text
  | _ => none

def dyadicDepth? (fields : List (String × Value)) : Option Nat := do
  let depth ← natural? 3 (← field? fields "continuum_dyadic_depth")
  guard (0 < depth)
  return depth

def checkCandidateLaw (fields : List (String × Value)) : Option Unit := do
  let version ← field? fields "format"
  if (field? fields "fit_witness").isSome then
    if (field? fields "continuum_dyadic_depth").isSome then
      literal? "scicert-e2e-shared-bp-acquisition-alignment/8" version
      literal? "fitted-posterior-sampler/v1" (← field? fields "target_projection")
      literal? "closed-dyadic-cells-of-verified-continuum-enclosure/v1" (← field? fields "continuum_support_partition")
      let _ ← dyadicDepth? fields
      pure ()
    else if let some strategy := field? fields "target_projection" then
      if (literal? "scicert-e2e-shared-bp-acquisition-alignment/7" version).isSome then
        literal? "fitted-posterior-sampler/v1" strategy
      else
        literal? "scicert-e2e-shared-bp-acquisition-alignment/6" version
        literal? "frozen-sampler-transport/v1" strategy
    else if (field? fields "posterior_model").isSome then
      literal? "scicert-e2e-shared-bp-acquisition-alignment/5" version
    else
      literal? "scicert-e2e-shared-bp-acquisition-alignment/4" version
    if (field? fields "continuum_dyadic_depth").isNone then
      literal? "closed-bisection-of-verified-continuum-enclosure/v1" (← field? fields "continuum_support_partition")
    literal? "inner-shared-age-witness/v1" (← field? fields "fit_witness")
  else if (field? fields "continuum_support_partition").isSome then
    literal? "scicert-e2e-shared-bp-acquisition-alignment/3" version
    literal? "closed-bisection-of-verified-continuum-enclosure/v1" (← field? fields "continuum_support_partition")
  else
    literal? "scicert-e2e-shared-bp-acquisition-alignment/2" version
  literal? "shift-registered-forcing-by-candidate-offset/v1" (← field? fields "candidate_forcing_law")

end OriginalGroupInput

open OriginalGroupInput

def checkAlignmentRoster (sha : String) (protocol : Value) : Option Unit := do
  let .object fields := protocol | none
  let .array inputs ← field? fields "inputs" | none
  let matching := inputs.filter fun entry =>
    match entry with
    | .object row => ((field? row "id").bind (literal? "shared-bp-age-alignment")).isSome
    | _ => false
  let [.object row] := matching | none
  literal? "registered-shared-bp-acquisition-alignment" (← field? row "role")
  literal? sha (← field? row "sha256")

namespace OriginalGroupInput

def binding? (value : Value) : Option (String × String × ℕ) := do
  let fields ← object? ["date_group","readout_group","reference_age_bp"] value
  return (← string? (← field? fields "date_group"), ← string? (← field? fields "readout_group"),
    ← natural? 10000000 (← field? fields "reference_age_bp"))

private def readoutOrder (a b : AffineReading) : Bool :=
  decide (a.time < b.time ∨ (a.time = b.time ∧ a.channel ≤ b.channel))

/-- Do not run the opaque sort when the original readings are already ordered. -/
def orderReadouts (rows : List AffineReading) : List AffineReading :=
  if rows.Pairwise (fun a b => readoutOrder a b = true) then rows else rows.mergeSort readoutOrder

theorem orderReadouts_eq_mergeSort (rows : List AffineReading) :
    orderReadouts rows = rows.mergeSort readoutOrder := by
  unfold orderReadouts
  split
  next ordered => exact (List.mergeSort_of_sorted ordered).symm
  next _ => rfl

#print axioms orderReadouts_eq_mergeSort

def decodeGroupRows {α : Type} (finish : DateGroup → String → Group → List AffineReading → α)
    (bits : Nat) (identities : OriginalIdentities) (dates : Roster)
    (readouts : List AffineReading) (original : Value) : Option (List α) := do
  let keys := ["format","sources","geological_age_unit","model_time_unit","model_time_per_bp_year",
    "absolute_error_by_channel","groups"]
  let candidateKeys := "candidate_forcing_law" :: keys
  let continuumKeys := "continuum_support_partition" :: candidateKeys
  let witnessKeys := "fit_witness" :: continuumKeys
  let posteriorKeys := "posterior_model" :: witnessKeys
  let targetKeys := "target_projection" :: posteriorKeys
  let fields ← (object? keys original).or ((object? candidateKeys original).or
    ((object? continuumKeys original).or ((object? witnessKeys original).or
      ((object? posteriorKeys original).or ((object? targetKeys original).or
        (object? ("continuum_dyadic_depth" :: targetKeys) original))))))
  if (field? fields "candidate_forcing_law").isSome then
    checkCandidateLaw fields
  else
    literal? "scicert-e2e-shared-bp-acquisition-alignment/1" (← field? fields "format")
  literal? "years_BP" (← field? fields "geological_age_unit")
  literal? "dimensionless_model_time" (← field? fields "model_time_unit")
  let sources ← object? ["affine_source","chronology","affine_observations","forcing_registration"]
    (← field? fields "sources")
  literal? identities.affineSource (← field? sources "affine_source")
  literal? identities.chronology (← field? sources "chronology")
  literal? identities.readouts (← field? sources "affine_observations")
  literal? identities.forcing (← field? sources "forcing_registration")
  let scale ← rational? bits (← field? fields "model_time_per_bp_year")
  let [firstError,secondError] ← array? (rational? bits) (← field? fields "absolute_error_by_channel") | none
  guard (0 < scale ∧ 0 ≤ firstError ∧ 0 ≤ secondError)
  let bindings ← array? binding? (← field? fields "groups")
  guard (List.Perm (bindings.map Prod.fst) (dates.groups.map DateGroup.name) ∧
    List.Perm (bindings.map fun row => row.2.1) (readouts.map AffineReading.group).eraseDups)
  bindings.mapM fun (dateName,readoutName,reference) => do
    let date ← dates.groups.find? (fun row => row.name == dateName)
    let selected := readouts.filter fun row => row.group == readoutName
    let measurements := orderReadouts selected
    guard (date.lower ≤ reference ∧ reference ≤ date.upper ∧
      measurements.all (fun row => row.partition == date.partition))
    let readings := measurements.map fun row =>
      let second := row.channel == 1
      Reading.mk row.time second row.readout (if second then secondError else firstError)
    return finish date readoutName ⟨date.lower,date.upper,reference,scale,readings,date.partition⟩ measurements

end OriginalGroupInput

def decodeGroups (bits : Nat) (identities : OriginalIdentities) (dates : Roster)
    (readouts : List AffineReading) (original : Value) : Option (List Group) :=
  decodeGroupRows (fun _ _ group _ => group) bits identities dates readouts original

/-- The original chronology and readout group names from the alignment, with
the same decoded group and partition as the production age replay. -/
def decodeNamedGroups (bits : Nat) (identities : OriginalIdentities) (dates : Roster)
    (readouts : List AffineReading) (original : Value) : Option (List (String × String × Group)) :=
  decodeGroupRows (fun date readout group _ => (date.name, readout, group)) bits identities dates readouts original

def Group.ages (g : Group) : List ℕ :=
  (List.range (g.upperAge - g.lowerAge + 1)).map (g.lowerAge + ·)

/-- The same integer BP age shifts each reading from its registered
    acquisition time on the dimensionless model clock. -/
def Group.timeAt (g : Group) (reading : Reading) (age : ℕ) : ℚ :=
  reading.nominalTime + g.modelTimePerYear * ((g.referenceAge : ℚ) - (age : ℚ))

theorem Group.timeAt_calendar (g : Group) (reading : Reading) (age : ℕ) :
    g.timeAt reading age = reading.nominalTime + g.modelTimePerYear *
      (SciCert.Statistics.E2EChronologyObservations.EpochFrame.calendarYear age -
        SciCert.Statistics.E2EChronologyObservations.EpochFrame.calendarYear g.referenceAge) := by
  simp only [timeAt, SciCert.Statistics.E2EChronologyObservations.EpochFrame.calendarYear_eq]
  ring

#print axioms Group.timeAt_calendar

noncomputable def Reading.actual (reading : Reading) (h : History) (state : RealPoint) : ℝ :=
  (if reading.secondChannel then h.maps.2 else h.maps.1).atReal state

def FitsReading (g : Group) (reading : Reading) (h : History)
    (solution : ℝ → RealPoint) (age : ℕ) : Prop :=
  let value := reading.actual h (solution (g.timeAt reading age : ℝ))
  ((reading.value - reading.error : ℚ) : ℝ) ≤ value ∧ value ≤ ((reading.value + reading.error : ℚ) : ℝ)

def dyadicCells : Nat → ℚ → ℚ → List (ℚ × ℚ)
  | 0, lo, hi => [(lo, hi)]
  | depth + 1, lo, hi =>
    if lo = hi then [(lo, hi)] else
      let mid := (lo + hi) / 2
      dyadicCells depth lo mid ++ dyadicCells depth mid hi

def registeredDyadicCells (alignment : Value) (lo hi : ℚ) : Option (List (ℚ × ℚ)) := do
  let .object fields := alignment | none
  checkCandidateLaw fields
  let depth ← dyadicDepth? fields
  guard (lo ≤ hi)
  return dyadicCells depth lo hi

def fitGroups (groups : List Group) : List Group :=
  groups.filter fun g => g.partition == "fit" || g.partition == "calibration"

def GroupWitness (h : History) (solution : ℝ → RealPoint) (g : Group) : Option ℕ → Prop
  | none => True
  | some age => age ∈ g.ages ∧ ∀ reading ∈ g.readings, FitsReading g reading h solution age

/-- Supplement the fitted inner witness at the original group's reference
age. The caller must supply the pointwise Taylor state enclosure from the
same decoded history and clock. Confirmation never selects this guard. -/
def checkTaylorReference (h : History) (g : Group) (age : ℕ)
    (c : ℕ → Point) (degree : ℕ) (radius : ℚ) : Bool :=
  decide ((g.partition = "fit" ∨ g.partition = "calibration") ∧ age = g.referenceAge ∧ age ∈ g.ages) &&
    g.readings.all fun reading =>
      let time := g.timeAt reading age
      let map := if reading.secondChannel then h.maps.2 else h.maps.1
      let point := AffineTaylorPrefix.rationalValue c degree (time-h.initial.time)
      let band := outputValue map point radius
      decide (reading.value-reading.error ≤ band.lower ∧ band.upper ≤ reading.value+reading.error)

/-- A checked Taylor reference provides the existing `GroupWitness` premise
for the original event, without changing its age domain or the outer check. -/
theorem checkTaylorReference_sound {h : History} {g : Group} {age : ℕ} {c : ℕ → Point} {degree : ℕ}
    {radius : ℚ} {solution : ℝ → RealPoint}
    (enclosed : ∀ reading ∈ g.readings,
      let time := (g.timeAt reading age : ℝ)
      dist (AffineTaylorPrefix.valueAt h.initial.time c degree time) (solution time) ≤ (radius : ℝ))
    (checked : checkTaylorReference h g age c degree radius = true) :
    GroupWitness h solution g (some age) := by
  unfold checkTaylorReference at checked
  obtain ⟨acquisition, bands⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨(of_decide_eq_true acquisition).2.2, ?_⟩
  intro reading included
  have fit := of_decide_eq_true (List.all_eq_true.mp bands reading included)
  have comparison := AffineTaylorPrefix.rational_readout_fits
    (if reading.secondChannel then h.maps.2 else h.maps.1) c degree h.initial.time
    (g.timeAt reading age) radius reading.value reading.error solution
    (enclosed reading included) fit.1 fit.2
  have sides := abs_le.mp comparison
  simp only [FitsReading, Reading.actual, Rat.cast_add, Rat.cast_sub]
  exact ⟨by linarith [sides.1], by linarith [sides.2]⟩

#print axioms checkTaylorReference_sound

section FittedTaylorPrefix

open AffineTaylorDefect AffineTaylorPrefix FEMForcingTransfer SciCert.Nonlinear

private def fittedCoefficients (h : History) : ℕ → Point
  | 0 => h.initial.value
  | k + 1 =>
    let a := rationalLinearPart h.model (fittedCoefficients h k)
    let b := if k = 0 then constantTerm h.model h.slowForcing (h.model.nominalOffset h.slowForcing) else ⟨0, 0⟩
    ⟨(a.slow + b.slow) / (k + 1 : ℚ), (a.fast + b.fast) / (k + 1 : ℚ)⟩

private def fittedPrefix (h : History) : List (Stage × Forcing) :=
  h.stages.takeWhile fun entry => decide (entry.1.finish ≤ (3 / 8 : ℚ))

private abbrev FittedTaylorConditions (h : History) (reg : Registration) (lo hi : ℚ)
    (g : Group) (age : ℕ) (f : Forcing) : Prop :=
  let finish := prefixFinish h.initial.time (fittedPrefix h)
  let span := finish - h.initial.time
  let growth := rationalExpUpper h.degree (h.model.lipschitz * span)
  h.slowForcing = reg.slowForcing ∧ h.initial.numerical = 0 ∧
    Recurrence h.model h.slowForcing (h.model.nominalOffset h.slowForcing) (fittedCoefficients h) 32 ∧
    f.lower + f.upper = 2 * h.model.nominalOffset h.slowForcing ∧ f.lower ≤ f.upper ∧
    h.model.lipschitz * span / ((h.degree : ℚ) + 2) < 1 ∧ CoversEndpoints reg lo hi f ∧
    (defectBound h.model 32 (fittedCoefficients h 32) span + f.radius) *
      integratedGrowth h.model.lipschitz span growth ≤ 1 / 8000 ∧
    checkTaylorReference h g age (fittedCoefficients h) 32 (1 / 8000) = true ∧
    ∀ r ∈ g.readings, h.initial.time ≤ g.timeAt r age ∧ g.timeAt r age ≤ finish

private instance (h : History) (reg : Registration) (lo hi : ℚ) (g : Group) (age : ℕ) (f : Forcing) :
    Decidable (FittedTaylorConditions h reg lo hi g age f) := by
  unfold FittedTaylorConditions
  infer_instance

/-- Certify a fitted reference age using a fresh Taylor bound on the decoded
prefix, the original initial state and the same closed cell and forcing law. -/
def checkFittedTaylor (h : History) (reg : Registration) (lo hi : ℚ) (g : Group) (age : ℕ) : Bool :=
  if g.partition = "fit" ∨ g.partition = "calibration" then
    if age = g.referenceAge then
      let stages := fittedPrefix h
      match stages.head? with
      | none => false
      | some first =>
        (checkChain h.model h.degree h.slowForcing h.initial stages).isSome &&
          decide (FittedTaylorConditions h reg lo hi g age first.2)
    else false
  else false

theorem checkFittedTaylor_sound {h : History} {reg : Registration} {lo hi : ℚ} {g : Group}
    {age : ℕ} {solution : ℝ → RealPoint} {q : ℝ}
    (enclosed : q ∈ Icc (lo : ℝ) (hi : ℝ))
    (laws : ∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q))
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (checked : checkFittedTaylor h reg lo hi g age = true) : GroupWitness h solution g (some age) := by
  unfold checkFittedTaylor at checked
  split at checked
  next =>
    split at checked
    next =>
      dsimp only at checked
      split at checked
      next => contradiction
      next first _ =>
        obtain ⟨admitted, computed⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨slow, zero, recurrence, centered, ordered, tail, endpoints, radius, fits, times⟩ :=
          of_decide_eq_true computed
        apply checkTaylorReference_sound _ fits
        intro reading present
        obtain ⟨left, right⟩ := times reading present
        have inside : (g.timeAt reading age : ℝ) ∈ Icc (h.initial.time : ℝ)
            ((prefixFinish h.initial.time (fittedPrefix h) : ℚ) : ℝ) :=
          ⟨by exact_mod_cast left, by exact_mod_cast right⟩
        have start : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ 0 := by
          simpa only [zero, Rat.cast_zero] using initial
        cases run : checkChain h.model h.degree h.slowForcing h.initial (fittedPrefix h) with
        | none => simp [run] at admitted
        | some trace =>
          have prefixLaws : ∀ entry ∈ fittedPrefix h,
              FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q) :=
            fun entry member => laws entry ((List.takeWhile_sublist _).subset member)
          have bound := checked_prefix_error (m := h.model) (reg := reg) (enclosure := first.2)
            (fittedCoefficients h) 32 h.degree (by decide) (by simpa only [slow] using run)
            (by simpa only [slow] using recurrence) rfl (by simpa only [slow] using centered)
            ordered tail solution enclosed endpoints prefixLaws start inside
          simp only [zero_mul, zero_add, ← Rat.cast_mul] at bound
          exact bound.trans ((Rat.cast_le (K := ℝ)).mpr radius)
    next => contradiction
  next => contradiction

#print axioms checkFittedTaylor_sound

end FittedTaylorPrefix

end SciCert.Dynamics.ForcedSharedAgeSupport
