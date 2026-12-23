import SciCert.UQ.CoupledStratigraphicOriginals
import SciCert.UQ.CoupledHistoryPriorAttainment

/-! Record attained branches and individual reading witnesses on the exact
dated prior of each cell. A named world ranges over its complete cell roster. -/
namespace SciCert.UQ.CoupledStratigraphicAttainment

open SciCert.Statistics
open AffineProjection (Interval covers)
open StratigraphicOriginals (Phase)
open CoupledHistoryOriginals (World)
open CoupledHistoryAttainment (individualWitness individual_exists)
open CoupledHistoryConflict (individual)
open CoupledStratigraphicOriginals

structure ReadingWitness where
  name : String
  band : Nat
  coordinates : List ℚ
  nominal : ℚ
  deriving DecidableEq

def ReadingWitness.checked {n} (w : World n) (r : ReadingWitness) : Bool :=
  w.channels.any fun c => c.name == r.name && individualWitness w c r.coordinates r.band r.nominal

def ReadingWitness.Realizes {n} (w : World n) (r : ReadingWitness) : Prop :=
  ∃ c ∈ w.channels, c.name = r.name ∧ individual w c

theorem ReadingWitness.sound {n} {w : World n} {r : ReadingWitness} (h : r.checked w = true) :
    r.Realizes w := by
  unfold ReadingWitness.checked at h
  obtain ⟨c,hc,checked⟩ := List.any_eq_true.mp h
  obtain ⟨name,ok⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨c,hc,beq_iff_eq.mp name,individual_exists w c r.coordinates r.band r.nominal ok⟩

structure CellRecord where
  key : CaseKey
  dated : Bool
  outer : List Interval
  jointWitness : Bool
  readings : List ReadingWitness
  deriving DecidableEq

structure CellSound (phase : Phase) (e : CellWorld) (r : CellRecord) : Prop where
  key : e.key = r.key
  outer : ∀ y, e.realizable phase y → covers y r.outer
  joint : r.jointWitness = true → ∃ y, e.realizable phase y
  noPrior : r.dated = false → ∀ y, ¬ e.world.realizable false y
  readings : ∀ read ∈ r.readings, read.Realizes e.world

def atEach (phase : Phase) (lookupAt : Nat → Option CellWorld) : List CellRecord → Prop
  | [] => True
  | r :: rs => (∃ e, lookupAt 0 = some e ∧ CellSound phase e r) ∧ atEach phase (fun i => lookupAt (i + 1)) rs

theorem paired {phase : Phase} {xs : List CellWorld} {rs : List CellRecord}
    (size : xs.length = rs.length) (sound : atEach phase (fun i => xs[i]?) rs) :
    List.Forall₂ (CellSound phase) xs rs := by
  induction rs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons _ _ => simp at size
  | cons r rs ih =>
    cases xs with
    | nil => simp at size
    | cons e xs =>
      obtain ⟨⟨found,lookup,fact⟩,tail⟩ := sound
      have same : e = found := Option.some.inj lookup
      subst found
      refine .cons fact (ih (Nat.succ.inj size) ?_)
      simpa only [List.getElem?_cons_succ] using tail

private theorem record_of_source {phase : Phase} {xs : List CellWorld} {rs : List CellRecord}
    (h : List.Forall₂ (CellSound phase) xs rs) {e : CellWorld} (used : e ∈ xs) :
    ∃ r ∈ rs, CellSound phase e r := by
  induction h with
  | nil => simp at used
  | @cons x r xs rs checked _ ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨r,by simp,checked⟩
    · obtain ⟨v,hv,ok⟩ := ih later
      exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

private theorem source_of_record {phase : Phase} {xs : List CellWorld} {rs : List CellRecord}
    (h : List.Forall₂ (CellSound phase) xs rs) {r : CellRecord} (used : r ∈ rs) :
    ∃ e ∈ xs, CellSound phase e r := by
  induction h with
  | nil => simp at used
  | @cons e x xs rs checked _ ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨e,by simp,checked⟩
    · obtain ⟨v,hv,ok⟩ := ih later
      exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

def CellRecord.belongs (archive world : String) (r : CellRecord) : Bool :=
  r.key.archive == archive && r.key.world == world

private theorem belongs_iff {r : CellRecord} {archive world : String} :
    r.belongs archive world = true ↔ r.key.archive = archive ∧ r.key.world = world := by
  simp [CellRecord.belongs,Bool.and_eq_true,beq_iff_eq]

def readingCell (rs : List CellRecord) (channel : String) : Option Nat :=
  (rs.find? fun r => r.readings.any (fun w => w.name == channel)).map (·.key.cell)

structure FitReport where
  status : String
  attained : List Nat
  possible : List Nat
  readings : List (String × Option Nat)
  deriving DecidableEq

def summarize (rs : List CellRecord) (archive world : String) (channels : List String) : FitReport :=
  let cases := rs.filter (CellRecord.belongs archive world)
  let attained := (cases.filter (·.jointWitness)).map (·.key.cell)
  let possible := (cases.filter (fun r => !r.outer.isEmpty)).map (·.key.cell)
  let readings := channels.map fun channel => (channel,readingCell cases channel)
  let status := if !attained.isEmpty then "attained"
    else if !possible.isEmpty then "unresolved"
    else if !(cases.any (·.dated)) then "no-dated-prior"
    else if readings.all (fun r => r.2.isSome) then "individually-attainable-jointly-incompatible"
    else "excluded"
  ⟨status,attained,possible,readings⟩

def namedCase (archive world : String) (e : CellWorld) : Prop :=
  e.key.archive = archive ∧ e.key.world = world

structure FitInterpretation (phase : Phase) (xs : List CellWorld) (archive world : String) (report : FitReport) : Prop where
  attained : ∀ cell ∈ report.attained,
    ∃ e ∈ xs, namedCase archive world e ∧ e.key.cell = cell ∧ ∃ y, e.realizable phase y
  excluded : report.possible = [] → ∀ e ∈ xs, namedCase archive world e → ∀ y, ¬ e.realizable phase y
  noDatedPrior : report.status = "no-dated-prior" → ∀ e ∈ xs, namedCase archive world e →
    ∀ y, ¬ e.world.realizable false y
  individual : ∀ channel cell, (channel,some cell) ∈ report.readings →
    ∃ e ∈ xs, namedCase archive world e ∧ e.key.cell = cell ∧
      ∃ c ∈ e.world.channels, c.name = channel ∧ individual e.world c

theorem summarize_sound {phase : Phase} {xs : List CellWorld} {rs : List CellRecord}
    (paired : List.Forall₂ (CellSound phase) xs rs) (archive world : String) (channels : List String) :
    FitInterpretation phase xs archive world (summarize rs archive world channels) := by
  let cases := rs.filter (CellRecord.belongs archive world)
  have source {r : CellRecord} (used : r ∈ cases) :
      ∃ e ∈ xs, namedCase archive world e ∧ CellSound phase e r := by
    obtain ⟨inList,inWorld⟩ := List.mem_filter.mp used
    obtain ⟨e,entered,fact⟩ := source_of_record paired inList
    refine ⟨e,entered,?_,fact⟩
    change e.key.archive = archive ∧ e.key.world = world
    rw [fact.key]
    exact belongs_iff.mp inWorld
  have record {e : CellWorld} (used : e ∈ xs) (inWorld : namedCase archive world e) :
      ∃ r ∈ cases, CellSound phase e r := by
    obtain ⟨r,entered,fact⟩ := record_of_source paired used
    refine ⟨r,List.mem_filter.mpr ⟨entered,belongs_iff.mpr ?_⟩,fact⟩
    change r.key.archive = archive ∧ r.key.world = world
    rw [← fact.key]
    exact inWorld
  refine ⟨?_,?_,?_,?_⟩
  · intro cell attained
    obtain ⟨r,entered,rfl⟩ := List.mem_map.mp attained
    obtain ⟨used,yes⟩ := List.mem_filter.mp entered
    obtain ⟨e,he,named,fact⟩ := source used
    exact ⟨e,he,named,congrArg (·.cell) fact.key,fact.joint yes⟩
  · intro empty e he named y present
    obtain ⟨r,used,fact⟩ := record he named
    have none : r.outer = [] := by
      cases list : r.outer with
      | nil => rfl
      | cons b bs =>
        have kept : (!r.outer.isEmpty) = true := by simp [list]
        have reported : r.key.cell ∈ (summarize rs archive world channels).possible :=
          List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨used,kept⟩,rfl⟩
        rw [empty] at reported
        exact False.elim (List.not_mem_nil reported)
    simpa [none,covers] using fact.outer y present
  · intro absent e he named y
    obtain ⟨r,used,fact⟩ := record he named
    have no : cases.any CellRecord.dated = false := by
      cases h : cases.any CellRecord.dated with
      | false => rfl
      | true =>
        unfold summarize at absent
        dsimp only at absent
        split at absent
        · simp at absent
        · split at absent
          · simp at absent
          · have seen : (rs.filter (CellRecord.belongs archive world)).any CellRecord.dated = true := h
            simp only [seen,Bool.not_true,Bool.false_eq_true,if_false] at absent
            split at absent <;> simp at absent
    apply fact.noPrior _ y
    cases found : r.dated with
    | false => rfl
    | true =>
      have yes : cases.any CellRecord.dated = true := List.any_eq_true.mpr ⟨r,used,found⟩
      rw [no] at yes
      contradiction
  · intro channel cell found
    obtain ⟨name,_,same⟩ := List.mem_map.mp found
    have named : name = channel := congrArg Prod.fst same
    subst name
    obtain ⟨r,selected,identity⟩ := Option.map_eq_some_iff.mp (congrArg Prod.snd same)
    obtain ⟨e,he,owner,fact⟩ := source (List.mem_of_find?_eq_some selected)
    have matched := List.find?_some (p := fun r : CellRecord => r.readings.any (fun w => w.name == channel)) selected
    obtain ⟨read,used,label⟩ := List.any_eq_true.mp matched
    have cellEq : e.key.cell = cell := (congrArg (·.cell) fact.key).trans identity
    have realizes := fact.readings read used
    unfold ReadingWitness.Realizes at realizes
    rw [beq_iff_eq.mp label] at realizes
    exact ⟨e,he,owner,cellEq,realizes⟩

/-- Each fitted reading can be witnessed in its own dated cell, while no
cell contains one assignment satisfying the whole registered world. -/
def NamedConflict (phase : Phase) (xs : List CellWorld) (archive world : String)
    (channels : List String) : Prop :=
  (∀ name ∈ channels, ∃ e ∈ xs, namedCase archive world e ∧
    ∃ c ∈ e.world.channels, c.name = name ∧ individual e.world c) ∧
  (∀ e ∈ xs, namedCase archive world e → ∀ y, ¬ e.realizable phase y)

theorem FitInterpretation.conflict {phase xs archive world report}
    (sound : FitInterpretation phase xs archive world report) (empty : report.possible = [])
    (complete : report.readings.all (fun r => r.2.isSome) = true) :
    NamedConflict phase xs archive world (report.readings.map Prod.fst) := by
  refine ⟨?_,sound.excluded empty⟩
  intro name registered
  obtain ⟨⟨label,cell⟩,used,rfl⟩ := List.mem_map.mp registered
  have picked := List.all_eq_true.mp complete (label,cell) used
  cases cell with
  | none => simp at picked
  | some index =>
    obtain ⟨e,he,owner,_,reading⟩ := sound.individual label index used
    exact ⟨e,he,owner,reading⟩

#print axioms ReadingWitness.sound
#print axioms paired
#print axioms summarize_sound
#print axioms FitInterpretation.conflict
end SciCert.UQ.CoupledStratigraphicAttainment
