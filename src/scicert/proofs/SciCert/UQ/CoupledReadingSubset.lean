import SciCert.UQ.CoupledHistoryAttainment

/-! A cited set of original readings belongs to one original physical world.
Every subset uses the same prior, dynamics, clocks and calibration laws. A fit
requires one trajectory and nuisance assignment for all readings in that subset. -/
namespace SciCert.UQ.CoupledReadingSubset

open SciCert.Wire SciCert.Wire.Fields
open CoupledHistoryOriginals (World readingSelection?)
open CoupledHistoryConflict (assignment coherent joint_excluded)
open CoupledHistoryAttainment (branchPointOK branch_point_sound branch_compatible)

structure Query where
  world : String
  readings : List String
  deriving DecidableEq

def Query.read (request : Value) : Option Query := do
  let fields ← object? ["format","model_digest","target_id","steps","reading_conflict"] request
  literal? "scicert-coupled-history-set-request/2" (← field? fields "format")
  let (world,readings) ← readingSelection? (← field? fields "reading_conflict")
  return ⟨world,readings⟩

def selected {n} (w : World n) (names : List String) : World n :=
  {w with channels := w.channels.filter (fun c => names.contains c.name)}

def Fits {n} (w : World n) (names : List String) : Prop := coherent (selected w names)

structure Witness where
  indices : List Nat
  point : List ℚ

inductive Outcome where
  | attained (witness : Witness)
  | excluded (tree : CalibratedProjection.Tree)
  | unresolved

def Outcome.checked {n} (w : World n) (names : List String) : Outcome → Bool
  | .attained p => branchPointOK (selected w names) p.indices p.point
  | .excluded t => decide ((selected w names).project true t = some [])
  | .unresolved => true

def Outcome.Sound {n} (w : World n) (names : List String) : Outcome → Prop
  | .attained _ => Fits w names
  | .excluded _ => ¬ Fits w names
  | .unresolved => True

theorem Outcome.sound {n} {w : World n} {names : List String} {outcome : Outcome}
    (passed : outcome.checked w names = true) : outcome.Sound w names := by
  let v := selected w names
  cases outcome with
  | attained p =>
    let z := assignment n p.point
    exact ⟨z,v.law.trajectory z,branch_compatible v _ z (branch_point_sound v _ _ passed)⟩
  | excluded t => exact joint_excluded v t (of_decide_eq_true passed)
  | unresolved => trivial

def Outcome.isAttained : Outcome → Bool
  | .attained _ => true
  | _ => false

def Outcome.isExcluded : Outcome → Bool
  | .excluded _ => true
  | _ => false

private theorem Outcome.attains {n} {w : World n} {names} {o : Outcome}
    (sound : o.Sound w names) (chosen : o.isAttained = true) : Fits w names := by
  cases o <;> simp_all [Outcome.Sound,Outcome.isAttained]

private theorem Outcome.excludes {n} {w : World n} {names} {o : Outcome}
    (sound : o.Sound w names) (chosen : o.isExcluded = true) : ¬ Fits w names := by
  cases o <;> simp_all [Outcome.Sound,Outcome.isExcluded]

def without (names : List String) (v : String) := names.filter (· != v)

/-- Reordering or duplicating a name has no mathematical effect on the fit.
The request decoder separately requires distinct names in issued queries. -/
theorem fits_subset {n} (w : World n) {small large : List String}
    (subset : ∀ k ∈ small, k ∈ large) (fit : Fits w large) : Fits w small := by
  obtain ⟨z,Y,hz,flow,compatible⟩ := fit
  refine ⟨z,Y,hz,flow,?_⟩
  intro c hc
  have member : c ∈ w.channels ∧ c.name ∈ small := by simpa [selected,List.mem_filter] using hc
  exact compatible c (by simp [selected,List.mem_filter,member.1,subset _ member.2])

def ProperSubset (small large : List String) : Prop :=
  (∀ k ∈ small, k ∈ large) ∧ ∃ k ∈ large, k ∉ small

/-- A positive witness for every single deletion supplies a positive witness
for *every* strict subset, by retaining that witness when dropping further rows. -/
theorem strict_subsets_fit {n} (w : World n) (names : List String)
    (deletions : ∀ k ∈ names, Fits w (without names k)) :
    ∀ small, ProperSubset small names → Fits w small := by
  rintro small ⟨subset,k,member,missing⟩
  apply fits_subset w (large := without names k) _ (deletions k member)
  intro i hi
  have ne : i ≠ k := fun h => missing (h ▸ hi)
  simp [without,List.mem_filter,subset i hi,ne]

structure Review where
  query : Query
  cited : Outcome
  deletions : List (String × Outcome)

def Review.roster (r : Review) : List String := if r.cited.isExcluded then r.query.readings else []

def Review.checked {n} (r : Review) (request : Value) (worldName : String) (world : Option (World n)) : Bool :=
  decide (Query.read request = some r.query ∧ worldName = r.query.world) &&
    match world with
    | none => false
    | some w =>
      (r.query.readings.all (fun k => w.channels.any (fun c => c.name == k))) &&
      (decide (r.deletions.map Prod.fst = r.roster) &&
        (r.cited.checked w r.query.readings && r.deletions.all (fun d => d.2.checked w (without r.query.readings d.1))))

structure Review.Sound {n} (r : Review) (request : Value) (worldName : String) (world : Option (World n)) : Prop where
  adopted : Query.read request = some r.query
  namedWorld : worldName = r.query.world
  recovered : ∃ w, world = some w ∧
    (∀ k ∈ r.query.readings, ∃ c ∈ w.channels, c.name = k) ∧
    r.deletions.map Prod.fst = r.roster ∧ r.cited.Sound w r.query.readings ∧
    ∀ d ∈ r.deletions, d.2.Sound w (without r.query.readings d.1)

theorem Review.sound {n} {r : Review} {request : Value} {worldName : String} {world : Option (World n)}
    (ok : r.checked request worldName world = true) : r.Sound request worldName world := by
  obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨adopted,named⟩ := of_decide_eq_true bound
  cases world with
  | none => cases rest
  | some w =>
    obtain ⟨original,checked⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨roster,checked⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨fit,deletions⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨adopted,named,w,rfl,?_,of_decide_eq_true roster,Outcome.sound fit,
      fun d hd => Outcome.sound (List.all_eq_true.mp deletions d hd)⟩
    intro k hk
    obtain ⟨c,member,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp original k hk)
    exact ⟨c,member,beq_iff_eq.mp eq⟩

inductive Verdict where
  | compatible | minimalConflict | nonminimalConflict | unresolved
  deriving DecidableEq

def Review.verdict (r : Review) : Verdict :=
  if r.cited.isAttained then .compatible
  else if r.cited.isExcluded && r.deletions.all (fun d => d.2.isAttained) then .minimalConflict
  else if r.cited.isExcluded && r.deletions.any (fun d => d.2.isExcluded) then .nonminimalConflict
  else .unresolved

def Review.VerdictSound {n} (r : Review) (world : Option (World n)) : Prop :=
  match world with
  | none => False
  | some w => match r.verdict with
    | .compatible => Fits w r.query.readings
    | .minimalConflict => ¬ Fits w r.query.readings ∧
        (∀ k ∈ r.query.readings, Fits w (without r.query.readings k)) ∧
        ∀ small, ProperSubset small r.query.readings → Fits w small
    | .nonminimalConflict => ¬ Fits w r.query.readings ∧
        ∃ k ∈ r.query.readings, ¬ Fits w (without r.query.readings k)
    | .unresolved => True

theorem Review.Sound.verdict {n} {r : Review} {request worldName} {world : Option (World n)}
    (sound : r.Sound request worldName world) : r.VerdictSound world := by
  obtain ⟨w,rfl,_,roster,cited,deletions⟩ := sound.recovered
  by_cases attained : r.cited.isAttained = true
  · simpa only [Review.VerdictSound,Review.verdict,attained,if_true] using Outcome.attains cited attained
  · by_cases minimal : (r.cited.isExcluded && r.deletions.all (fun d => d.2.isAttained)) = true
    · obtain ⟨excluded,positive⟩ := Bool.and_eq_true_iff.mp minimal
      have keys : r.deletions.map Prod.fst = r.query.readings := by simpa [Review.roster,excluded] using roster
      have every (k : String) (hk : k ∈ r.query.readings) : Fits w (without r.query.readings k) := by
        rw [← keys] at hk
        obtain ⟨d,member,rfl⟩ := List.mem_map.mp hk
        exact Outcome.attains (deletions d member) (List.all_eq_true.mp positive d member)
      simp only [Review.VerdictSound,Review.verdict,attained,if_false,minimal,if_true]
      exact ⟨Outcome.excludes cited excluded,every,strict_subsets_fit w _ every⟩
    · by_cases smaller : (r.cited.isExcluded && r.deletions.any (fun d => d.2.isExcluded)) = true
      · obtain ⟨excluded,negative⟩ := Bool.and_eq_true_iff.mp smaller
        have keys : r.deletions.map Prod.fst = r.query.readings := by simpa [Review.roster,excluded] using roster
        obtain ⟨d,member,neg⟩ := List.any_eq_true.mp negative
        simp only [Review.VerdictSound,Review.verdict,attained,if_false,minimal,smaller,if_true]
        exact ⟨Outcome.excludes cited excluded,d.1,keys ▸ List.mem_map.mpr ⟨d,member,rfl⟩,
          Outcome.excludes (deletions d member) neg⟩
      · simp [Review.VerdictSound,Review.verdict,attained,minimal,smaller]

#print axioms Outcome.sound
#print axioms strict_subsets_fit
#print axioms Review.sound
#print axioms Review.Sound.verdict
end SciCert.UQ.CoupledReadingSubset
