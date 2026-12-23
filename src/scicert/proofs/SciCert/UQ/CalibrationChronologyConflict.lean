import SciCert.UQ.CalibrationChronologyOriginals
import SciCert.UQ.CalibrationChronologyFamily

/-! A reading incompatibility is a statement about the full original joint
study. Single-reading omissions keep the same physical priors and clocks. -/
namespace SciCert.UQ.CalibrationChronologyConflict

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open CalibratedSensitivityOriginals (Materials)
open CalibrationChronologyOriginals (orderedValue registration)
open CalibrationChronologyMixture (Row Prior Roster Masses)
open CalibrationChronologyFamily (Mix mixedMass familyStatus hasPositive generators)

def requests (request : Value) (docs : Materials) (pin target : String) : Option (Value × List (String × Value)) := do
  let f ← object? ["format","readings","study"] request
  literal? "scicert-joint-calibration-chronology-conflict-request/1" (← field? f "format")
  let readings ← array? label? (← field? f "readings")
  guard (2 ≤ readings.length ∧ readings.length ≤ 64 ∧ readings.Pairwise (· < ·))
  let study ← field? f "study"
  let fields ← object? ["format","protocol_digest","target_id","steps","law","joint_priors","event",
    "withheld_channels","chronology","prior_family"] study
  let q ← registration study docs pin target
  guard (q.family && readings.all (fun name => !q.withheld.contains name))
  let .object model ← docs.lookup q.physical | none
  let .object channels ← field? model "channels" | none
  guard ((channels.map Prod.fst).mergeSort (· ≤ ·) = (readings ++ q.withheld).mergeSort (· ≤ ·))
  let excluding := fun name => Value.object (fields.map fun (k,v) =>
    (k,if k = "withheld_channels" then .array (((q.withheld ++ [name]).mergeSort (· ≤ ·)).map Value.string) else v))
  return (orderedValue 12 study,readings.map fun name => (name,orderedValue 12 (excluding name)))

inductive Support where
  | positive | zero | unresolved
  deriving DecidableEq

def support (roster : Roster) (rows : List Row) (priors : List (String × Prior)) : Support :=
  let views := generators roster rows priors
  if familyStatus views = "zero-evidence" then .zero
  else if hasPositive views then .positive else .unresolved

structure Trial where
  realized : Prop
  positive : Prop
  zero : Prop

noncomputable def trial (rows : List Row) (priors : List (String × Prior)) (represents : Masses → Prop) : Trial :=
  ⟨∃ m, represents m,
   ∀ m, represents m → ∃ p : Mix priors, 0 < mixedMass rows p m .evidence,
   ∀ m, represents m → ∀ p : Mix priors, mixedMass rows p m .evidence = 0⟩

def Valid (s : Support) (t : Trial) : Prop := t.realized ∧ match s with
  | .positive => t.positive
  | .zero => t.zero
  | .unresolved => True

theorem support_sound {roster rows priors represents}
    (existsOriginal : ∃ m, represents m)
    (family : ∀ m, represents m → CalibrationChronologyFamily.Sound roster rows priors m) :
    Valid (support roster rows priors) (trial rows priors represents) := by
  let views := generators roster rows priors
  change Valid (if familyStatus views = "zero-evidence" then .zero
    else if hasPositive views then .positive else .unresolved) (trial rows priors represents)
  by_cases zero : familyStatus views = "zero-evidence"
  · rw [if_pos zero]
    exact ⟨existsOriginal,fun m physical => (family m physical).allZero zero⟩
  · rw [if_neg zero]
    by_cases positive : hasPositive views = true
    · rw [if_pos positive]
      exact ⟨existsOriginal,fun m physical => (family m physical).existence positive⟩
    · rw [if_neg positive]
      exact ⟨existsOriginal,True.intro⟩

inductive Verdict where
  | compatible | minimalConflict | nonminimalConflict | unresolved
  deriving DecidableEq

abbrev Control := Support × Trial

def classify (full : Support) (controls : List Control) : Verdict :=
  match full with
  | .positive => .compatible
  | .unresolved => .unresolved
  | .zero =>
    if controls.any (fun c => decide (c.1 = .zero)) then .nonminimalConflict
    else if controls.all (fun c => decide (c.1 = .positive)) then .minimalConflict
    else .unresolved

def Meaning (full : Trial) (controls : List Control) : Verdict → Prop
  | .compatible => full.positive
  | .minimalConflict => full.zero ∧ ∀ c ∈ controls, c.2.positive
  | .nonminimalConflict => full.zero ∧ ∃ c ∈ controls, c.2.zero
  | .unresolved => True

theorem classify_sound {s : Support} {full : Trial} {controls : List Control}
    (whole : Valid s full) (omitted : ∀ c ∈ controls, Valid c.1 c.2) :
    Meaning full controls (classify s controls) := by
  cases s with
  | positive => exact whole.2
  | unresolved => trivial
  | zero =>
    change Meaning full controls
      (if controls.any (fun c => decide (c.1 = .zero)) then .nonminimalConflict
       else if controls.all (fun c => decide (c.1 = .positive)) then .minimalConflict else .unresolved)
    by_cases witness : controls.any (fun c => decide (c.1 = .zero)) = true
    · rw [if_pos witness]
      obtain ⟨c,present,zero⟩ := List.any_eq_true.mp witness
      have valid := (omitted c present).2
      exact ⟨whole.2,c,present,by simpa only [show c.1 = .zero from of_decide_eq_true zero] using valid⟩
    · rw [if_neg witness]
      by_cases witnesses : controls.all (fun c => decide (c.1 = .positive)) = true
      · rw [if_pos witnesses]
        refine ⟨whole.2,?_⟩
        intro c present
        have positive : c.1 = .positive := of_decide_eq_true (List.all_eq_true.mp witnesses c present)
        simpa only [positive] using (omitted c present).2
      · rw [if_neg witnesses]
        trivial

#print axioms support_sound
#print axioms classify_sound
end SciCert.UQ.CalibrationChronologyConflict
