import SciCert.UQ.CoupledGuardedObservations

/-! Distinguish a terminal reading incompatible on its own from readings that
can each be attained on an original path but cannot all be attained on one. -/
namespace SciCert.UQ.CoupledGuardedObservationConflict

open SciCert.Statistics
open AffineProjection (Interval covers)
open CoupledGuardedObservations (Sensor accepts inverse AllReadings Post WorldSound View)

structure Base where
  index : Nat
  name : String
  fit : String
  before : List Interval
  deriving DecidableEq

structure Individual where
  status : String
  witness : Option String
  deriving DecidableEq

abbrev Reports := List (String × Individual)

def preStatus (rows : List Base) : String :=
  CoupledGuardedObservations.rosterFit (rows.map fun r => ⟨r.fit,r.before⟩)

private def admits (inv : List Interval) (r : Base) : Bool :=
  decide (r.fit = "inhabited" ∧ r.before ≠ [] ∧ CalibratedSensitivity.meet r.before inv = r.before)

private def misses (inv : List Interval) (r : Base) : Bool :=
  (CalibratedSensitivity.meet r.before inv).isEmpty

def individual (rows : List Base) (inv : List Interval) : Individual :=
  match rows.find? (admits inv) with
  | some row => ⟨"inhabited",some row.name⟩
  | none => if rows.all (misses inv) then ⟨"excluded",none⟩ else ⟨"unresolved",none⟩

def report (rows : List Base) (scale offset : ℚ) (ss : List Sensor) : Reports :=
  ss.map fun s => (s.name,individual rows (inverse scale offset s))

def Any (rows : List Base) (P : Nat → ℝ → Prop) (v : ℝ) : Prop := ∃ r ∈ rows, P r.index v

structure BaseSound (P : Nat → ℝ → Prop) (r : Base) : Prop where
  enclosed : ∀ v, P r.index v → covers v r.before
  inhabited : r.fit = "inhabited" → ∃ v, P r.index v

structure IndividualSound (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ)
    (s : Sensor) (result : Individual) : Prop where
  named : ∀ name, result.witness = some name →
    ∃ r ∈ rows, r.name = name ∧ ∃ v, P r.index v ∧ accepts scale offset s v
  occupied : result.status = "inhabited" → ∃ name, result.witness = some name
  empty : result.status = "excluded" → ∀ v, Any rows P v → ¬ accepts scale offset s v

theorem individual_sound (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ) (hs : 0 < scale)
    (each : ∀ r ∈ rows, BaseSound P r) (s : Sensor) :
    IndividualSound rows P scale offset s (individual rows (inverse scale offset s)) := by
  let inv := inverse scale offset s
  change IndividualSound _ _ _ _ _ (individual rows inv)
  cases h : rows.find? (admits inv) with
  | some r =>
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨occupied,_,full⟩ : r.fit = "inhabited" ∧ r.before ≠ [] ∧
        CalibratedSensitivity.meet r.before inv = r.before := of_decide_eq_true
          (show admits inv r = true from List.find?_some h)
    obtain ⟨v,path⟩ := (each r mem).inhabited occupied
    have hit := (each r mem).enclosed v path
    have both := (CalibratedSensitivity.covers_meet v r.before inv).mp (full.symm ▸ hit)
    simp only [individual,h]
    refine ⟨?_,fun _ => ⟨r.name,rfl⟩,?_⟩
    · intro name found
      exact ⟨r,mem,Option.some.inj found,v,path,
        (CoupledGuardedObservations.inverse_iff scale offset s hs v).mp both.2⟩
    · intro impossible
      exact False.elim ((by decide : "inhabited" ≠ "excluded") impossible)
  | none =>
    by_cases all : rows.all (misses inv) = true
    · simp only [individual,h,if_pos all]
      constructor
      · intro name impossible
        contradiction
      · intro impossible
        contradiction
      · rintro _ v ⟨r,mem,path⟩ accepted
        have none := List.all_eq_true.mp all r mem
        have absent : CalibratedSensitivity.meet r.before inv = [] := by
          cases eq : CalibratedSensitivity.meet r.before inv with
          | nil => rfl
          | cons a rest => simp [misses,eq] at none
        have both := (CalibratedSensitivity.covers_meet v r.before inv).mpr
          ⟨(each r mem).enclosed v path,(CoupledGuardedObservations.inverse_iff _ _ _ hs v).mpr accepted⟩
        simpa only [absent,covers] using both
    · simp only [individual,h,if_neg all]
      constructor <;> intros <;> contradiction

inductive Verdict where
  | compatible | prefitExcluded | singleIncompatibility | individualConflict | unresolved
  deriving DecidableEq

def Verdict.label : Verdict → String
  | .compatible => "compatible"
  | .prefitExcluded => "prefit-excluded"
  | .singleIncompatibility => "single-reading-incompatibility"
  | .individualConflict => "individually-attainable-jointly-incompatible"
  | .unresolved => "unresolved"

def classify (prefit fit : String) (reports : Reports) : Verdict :=
  if fit = "inhabited" then .compatible
  else if prefit = "excluded" then .prefitExcluded
  else if prefit = "inhabited" ∧ fit = "excluded" ∧ reports.any (fun p => p.2.status == "excluded") = true then .singleIncompatibility
  else if fit = "excluded" ∧ reports.all (fun p => p.2.status == "inhabited") = true then .individualConflict
  else .unresolved

def Meaning (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ)
    (ss : List Sensor) : Verdict → Prop
  | .compatible => ∃ v, Post (Any rows P) scale offset ss v
  | .prefitExcluded => ∀ v, ¬ Any rows P v
  | .singleIncompatibility =>
      (∃ v, Any rows P v) ∧ (∀ v, ¬ Post (Any rows P) scale offset ss v) ∧
      ∃ s ∈ ss, ∀ v, Any rows P v → ¬ accepts scale offset s v
  | .individualConflict =>
      (∀ s ∈ ss, ∃ r ∈ rows, ∃ v, P r.index v ∧ accepts scale offset s v) ∧
      ∀ v, ¬ Post (Any rows P) scale offset ss v
  | .unresolved => True

theorem classify_sound (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ) (hs : 0 < scale)
    (ss : List Sensor) (fit : String) (prefit : String) (each : ∀ r ∈ rows, BaseSound P r)
    (preOccupied : prefit = "inhabited" → ∃ v, Any rows P v)
    (preEmpty : prefit = "excluded" → ∀ v, ¬ Any rows P v)
    (occupied : fit = "inhabited" → ∃ v, Post (Any rows P) scale offset ss v)
    (empty : fit = "excluded" → ∀ v, ¬ Post (Any rows P) scale offset ss v) :
    Meaning rows P scale offset ss (classify prefit fit (report rows scale offset ss)) := by
  unfold classify
  split
  · exact occupied (by assumption)
  split
  · exact preEmpty (by assumption)
  split
  · rename_i bad
    obtain ⟨pf,joint,single⟩ := bad
    obtain ⟨entry,mem,excluded⟩ := List.any_eq_true.mp single
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp mem
    exact ⟨preOccupied pf,empty joint,s,hm,(individual_sound rows P scale offset hs each s).empty
      (beq_iff_eq.mp excluded)⟩
  split
  · rename_i incompatible
    refine ⟨?_,empty incompatible.1⟩
    intro s hm
    let row := individual rows (inverse scale offset s)
    have registered : (s.name,row) ∈ report rows scale offset ss := List.mem_map.mpr ⟨s,hm,rfl⟩
    have status := List.all_eq_true.mp incompatible.2 (s.name,row) registered
    have one := individual_sound rows P scale offset hs each s
    obtain ⟨name,found⟩ := one.occupied (beq_iff_eq.mp status)
    obtain ⟨r,mem,_,v,path,reading⟩ := one.named name found
    exact ⟨r,mem,v,path,reading⟩
  · trivial

private theorem same_roster (rows : List Base) (roster : List (Nat × View))
    (matched : rows.map Base.index = roster.map Prod.fst) (P : Nat → ℝ → Prop) (v : ℝ) :
    Any rows P v ↔ ∃ e ∈ roster, P e.1 v := by
  constructor
  · rintro ⟨r,mem,path⟩
    have key : r.index ∈ rows.map Base.index := List.mem_map.mpr ⟨r,mem,rfl⟩
    have represented : r.index ∈ roster.map Prod.fst := matched ▸ key
    obtain ⟨e,em,eq⟩ := List.mem_map.mp represented
    exact ⟨e,em,eq.symm ▸ path⟩
  · rintro ⟨e,mem,path⟩
    have key : e.1 ∈ roster.map Prod.fst := List.mem_map.mpr ⟨e,mem,rfl⟩
    have represented : e.1 ∈ rows.map Base.index := matched.symm ▸ key
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp represented
    exact ⟨r,rm,eq.symm ▸ path⟩

def checkedBase (rows : List Base) : Bool :=
  decide ((rows.map Base.name).Pairwise (· < ·)) &&
    rows.all fun r => decide (r.fit = "excluded" → r.before = [])

structure Sound (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ)
    (ss : List Sensor) (reports : Reports) (verdict : Verdict) : Prop where
  singles : ∀ s ∈ ss, ∃ info, (s.name,info) ∈ reports ∧ IndividualSound rows P scale offset s info
  classification : Meaning rows P scale offset ss verdict

theorem certify (rows : List Base) (P : Nat → ℝ → Prop) (scale offset : ℚ) (hs : 0 < scale)
    (ss : List Sensor) (roster : List (Nat × View)) (matched : rows.map Base.index = roster.map Prod.fst)
    (valid : checkedBase rows = true) (each : ∀ r ∈ rows, BaseSound P r)
    (fit : String) (rs : List Interval)
    (joint : WorldSound (fun v => ∃ e ∈ roster, P e.1 v) scale offset ss fit rs) :
    Sound rows P scale offset ss (report rows scale offset ss) (classify (preStatus rows) fit (report rows scale offset ss)) := by
  refine ⟨fun s hm => ⟨_,List.mem_map.mpr ⟨s,hm,rfl⟩,individual_sound rows P scale offset hs each s⟩,?_⟩
  apply classify_sound rows P scale offset hs ss fit (preStatus rows) each
  · intro occupied
    unfold preStatus CoupledGuardedObservations.rosterFit at occupied
    split at occupied
    · rename_i found
      obtain ⟨row,mem,eq⟩ := List.any_eq_true.mp found
      obtain ⟨r,rm,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,hv⟩ := (each r rm).inhabited (beq_iff_eq.mp eq)
      exact ⟨v,r,rm,hv⟩
    · split at occupied <;> contradiction
  · intro excluded v
    rintro ⟨r,rm,path⟩
    unfold preStatus CoupledGuardedObservations.rosterFit at excluded
    split at excluded
    · contradiction
    split at excluded
    · rename_i all
      have mem : (⟨r.fit,r.before⟩ : View) ∈ rows.map (fun w => (⟨w.fit,w.before⟩ : View)) :=
        List.mem_map.mpr ⟨r,rm,rfl⟩
      have empty := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 r rm) :
        r.fit = "excluded" → r.before = []) (beq_iff_eq.mp (List.all_eq_true.mp all _ mem))
      have h := (each r rm).enclosed v path
      simpa only [empty,covers] using h
    · contradiction
  · intro occupied
    obtain ⟨v,base,accepted⟩ := joint.inhabited occupied
    exact ⟨v,(same_roster rows roster matched P v).mpr base,accepted⟩
  · rintro excluded v ⟨base,accepted⟩
    exact joint.empty excluded v ⟨(same_roster rows roster matched P v).mp base,accepted⟩

#print axioms individual_sound
#print axioms classify_sound
#print axioms certify
end SciCert.UQ.CoupledGuardedObservationConflict
