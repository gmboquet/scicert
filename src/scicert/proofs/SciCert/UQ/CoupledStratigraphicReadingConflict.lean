import SciCert.UQ.CoupledStratigraphicOriginals
import SciCert.UQ.CoupledHistoryAttainment

/-! A cited set is minimally conflicting if no dated physical history fits the set
and a dated physical history fits each single-reading deletion. Every successful
deletion uses one common assignment and one physical trajectory. -/
namespace SciCert.UQ.CoupledStratigraphicReadingConflict

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open StratigraphicOriginals (Phase)
open CoupledStratigraphicOriginals (Reconstruction CellWorld orderedCases)
open CoupledHistoryOriginals (World)
open CoupledHistoryConflict (assignment coherent joint_excluded)
open CoupledHistoryAttainment (branchPointOK branch_point_sound branch_compatible)

structure Query where
  archive : String
  world : String
  phase : Phase
  readings : List String
  deriving DecidableEq

def Query.read (request : Value) : Option Query := do
  let .object fields := request | none
  let .string format ← field? fields "format" | none
  let roster := format == "scicert-stratigraphic-history-set-request/5"
  guard (roster || format == "scicert-stratigraphic-identification-request/5")
  let q ← object? ["archive","world","phase","readings"] (← field? fields "reading_conflict")
  let archive ← label? (← field? q "archive")
  let world ← label? (← field? q "world")
  let .string selection ← field? q "phase" | none
  if !roster then
    literal? archive (← field? fields "archive_history")
  let phase ← if selection == "fitted" then pure Phase.conditioned else do
    guard (roster && selection == "heldout")
    let heldout ← array? label? (← field? fields "heldout_controls")
    guard (!heldout.isEmpty)
    pure Phase.withheld
  let readings ← array? label? (← field? q "readings")
  guard (0 < readings.length ∧ readings.length ≤ 64 ∧ readings.Nodup)
  return ⟨archive,world,phase,readings.mergeSort (fun a b => a ≤ b)⟩

def Query.cases (q : Query) (study : Option Reconstruction) : List CellWorld :=
  (orderedCases study q.phase).filter fun c => c.key.archive == q.archive && c.key.world == q.world

def selected {n : Nat} (w : World n) (readings : List String) : World n :=
  {w with channels := w.channels.filter (fun c => readings.contains c.name)}

/-- The original dated constraints remain in force even for the empty subset. -/
def Fits (cases : List CellWorld) (readings : List String) : Prop :=
  ∃ c ∈ cases, coherent (selected c.world readings)

def namedReadings (readings : List String) (cases : List CellWorld) : Bool :=
  !cases.isEmpty && cases.all (fun c =>
    readings.all (fun name => c.world.channels.any (fun input => input.name == name)))

structure Witness where
  cell : Nat
  indices : List Nat
  point : List ℚ

inductive Outcome where
  | attained (witness : Witness)
  | excluded (certificates : List CalibratedProjection.Tree)
  | unresolved

def Witness.checked (p : Witness) (readings : List String) (c : CellWorld) : Bool :=
  c.key.cell == p.cell && branchPointOK (selected c.world readings) p.indices p.point

theorem Witness.sound {p : Witness} {readings : List String} {c : CellWorld}
    (h : p.checked readings c = true) : coherent (selected c.world readings) := by
  let w := selected c.world readings
  have good : branchPointOK w p.indices p.point = true := (Bool.and_eq_true_iff.mp h).2
  let z := assignment c.dimension p.point
  exact ⟨z,w.law.trajectory z,branch_compatible w p.indices z (branch_point_sound w _ _ good)⟩

def excludeAll (readings : List String) : List CellWorld → List CalibratedProjection.Tree → Bool
  | [], [] => true
  | c :: cs, t :: ts => decide ((selected c.world readings).project true t = some []) &&
      excludeAll readings cs ts
  | _, _ => false

theorem excludeAll_sound {readings : List String} {cases : List CellWorld}
    {trees : List CalibratedProjection.Tree} (ok : excludeAll readings cases trees = true) :
    ¬ Fits cases readings := by
  induction cases generalizing trees with
  | nil =>
    rintro ⟨c,member,_⟩
    simp at member
  | cons c cs ih =>
    cases trees with
    | nil => simp [excludeAll] at ok
    | cons t ts =>
      have good := Bool.and_eq_true_iff.mp (show
        (decide ((selected c.world readings).project true t = some []) &&
          excludeAll readings cs ts) = true from ok)
      rintro ⟨e,member,physical⟩
      rcases List.mem_cons.mp member with head | tail
      · subst e
        exact joint_excluded (selected c.world readings) t (of_decide_eq_true good.1) physical
      · exact ih good.2 ⟨e,tail,physical⟩

def Outcome.checked (cases : List CellWorld) (readings : List String) : Outcome → Bool
  | .attained p => cases.any (p.checked readings)
  | .excluded trees => excludeAll readings cases trees
  | .unresolved => true

def Outcome.Sound (cases : List CellWorld) (readings : List String) : Outcome → Prop
  | .attained _ => Fits cases readings
  | .excluded _ => ¬ Fits cases readings
  | .unresolved => True

theorem Outcome.sound {cases : List CellWorld} {readings : List String} {outcome : Outcome}
    (h : outcome.checked cases readings = true) : outcome.Sound cases readings := by
  cases outcome with
  | attained p =>
    obtain ⟨c,member,good⟩ := List.any_eq_true.mp (show cases.any (p.checked readings) = true from h)
    exact ⟨c,member,Witness.sound good⟩
  | excluded trees => exact excludeAll_sound (trees := trees) h
  | unresolved => trivial

def Outcome.isAttained : Outcome → Bool
  | .attained _ => true
  | _ => false

def Outcome.isExcluded : Outcome → Bool
  | .excluded _ => true
  | _ => false

theorem Outcome.attains {cases readings} {outcome : Outcome}
    (verified : outcome.Sound cases readings) (tag : outcome.isAttained = true) :
    Fits cases readings := by
  cases outcome <;> simp_all [Outcome.Sound, Outcome.isAttained]

theorem Outcome.excludes {cases readings} {outcome : Outcome}
    (verified : outcome.Sound cases readings) (tag : outcome.isExcluded = true) :
    ¬ Fits cases readings := by
  cases outcome <;> simp_all [Outcome.Sound, Outcome.isExcluded]

structure Review where
  query : Query
  cited : Outcome
  deletions : List (String × Outcome)

def without (readings : List String) (name : String) := readings.filter (· != name)

def Review.roster (r : Review) : List String :=
  if r.cited.isExcluded then r.query.readings else []

def Review.checked (r : Review) (study : Option Reconstruction) : Bool :=
  let cases := r.query.cases study
  namedReadings r.query.readings cases &&
    (decide (r.deletions.map Prod.fst = r.roster) &&
      (r.cited.checked cases r.query.readings &&
        r.deletions.all (fun d => d.2.checked cases (without r.query.readings d.1))))

structure Review.Sound (r : Review) (study : Option Reconstruction) : Prop where
  registered : namedReadings r.query.readings (r.query.cases study) = true
  roster : r.deletions.map Prod.fst = r.roster
  cited : r.cited.Sound (r.query.cases study) r.query.readings
  deletion : ∀ d ∈ r.deletions, d.2.Sound (r.query.cases study) (without r.query.readings d.1)

theorem Review.sound {r : Review} {study : Option Reconstruction} (ok : r.checked study = true) :
    r.Sound study := by
  have good : namedReadings r.query.readings (r.query.cases study) = true ∧
      (r.deletions.map Prod.fst = r.roster ∧
        (r.cited.checked (r.query.cases study) r.query.readings = true ∧ r.deletions.all
          (fun d => d.2.checked (r.query.cases study) (without r.query.readings d.1)) = true)) := by
    simpa only [Review.checked, Bool.and_eq_true, decide_eq_true_eq] using ok
  exact ⟨good.1,good.2.1,Outcome.sound good.2.2.1,
    fun d member => Outcome.sound (List.all_eq_true.mp good.2.2.2 d member)⟩

inductive Verdict where
  | compatible | minimalConflict | nonminimalConflict | unresolved
  deriving DecidableEq

def Review.verdict (r : Review) : Verdict :=
  if r.cited.isAttained then .compatible
  else if r.cited.isExcluded && r.deletions.all (fun d => d.2.isAttained) then .minimalConflict
  else if r.cited.isExcluded && r.deletions.any (fun d => d.2.isExcluded) then .nonminimalConflict
  else .unresolved

def Review.VerdictSound (r : Review) (study : Option Reconstruction) : Prop :=
  let cases := r.query.cases study
  match r.verdict with
  | .compatible => Fits cases r.query.readings
  | .minimalConflict => ¬ Fits cases r.query.readings ∧
      ∀ name ∈ r.query.readings, Fits cases (without r.query.readings name)
  | .nonminimalConflict => ¬ Fits cases r.query.readings ∧
      ∃ name ∈ r.query.readings, ¬ Fits cases (without r.query.readings name)
  | .unresolved => True

theorem Review.Sound.verdict {r : Review} {study : Option Reconstruction} (h : r.Sound study) :
    r.VerdictSound study := by
  by_cases attained : r.cited.isAttained = true
  · simpa only [Review.VerdictSound, Review.verdict, attained, if_true] using Outcome.attains h.cited attained
  · by_cases minimal : (r.cited.isExcluded && r.deletions.all (fun d => d.2.isAttained)) = true
    · obtain ⟨excluded, deletions⟩ := Bool.and_eq_true_iff.mp minimal
      simp only [Review.VerdictSound, Review.verdict, attained, if_false, minimal, if_true]
      refine ⟨Outcome.excludes h.cited excluded,?_⟩
      have names : r.deletions.map Prod.fst = r.query.readings := by simpa [Review.roster, excluded] using h.roster
      intro name member
      rw [← names] at member
      obtain ⟨d,found,rfl⟩ := List.mem_map.mp member
      exact Outcome.attains (h.deletion d found) (List.all_eq_true.mp deletions d found)
    · by_cases nonminimal : (r.cited.isExcluded && r.deletions.any (fun d => d.2.isExcluded)) = true
      · obtain ⟨excluded, deletions⟩ := Bool.and_eq_true_iff.mp nonminimal
        obtain ⟨d,member,excludedDeletion⟩ := List.any_eq_true.mp deletions
        simp only [Review.VerdictSound, Review.verdict, attained, if_false, minimal, nonminimal, if_true]
        have names : r.deletions.map Prod.fst = r.query.readings := by simpa [Review.roster, excluded] using h.roster
        refine ⟨Outcome.excludes h.cited excluded,d.1,?_,Outcome.excludes (h.deletion d member) excludedDeletion⟩
        rw [← names]
        exact List.mem_map.mpr ⟨d,member,rfl⟩
      · simp [Review.VerdictSound, Review.verdict, attained, minimal, nonminimal]

#print axioms Witness.sound
#print axioms excludeAll_sound
#print axioms Review.sound
#print axioms Review.Sound.verdict
end SciCert.UQ.CoupledStratigraphicReadingConflict
