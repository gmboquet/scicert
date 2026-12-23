import SciCert.Statistics.StagedContinuousCell

/-! Exhaustive closed stage assignment on a common nuisance domain. Each
pruned child needs a contradiction over the generated guards for that child. -/
namespace SciCert.Statistics.StagedContinuousPhases

open AffineFeasibility (Fits DualOK dual_sound entry)
open ContinuousForwardOriginals (Form Satisfies)
open StagedContinuousOriginals (Probe Stage Trajectory stage_covers)
open StagedContinuousStudy (Band NamedRow World)
open StagedContinuousCell (Support FormCoefficients ageRows)
open scoped BigOperators

private def intersecting (trajectory : Trajectory) (age : Band) : List Stage :=
  trajectory.stages.filter fun stage => decide (stage.start ≤ age.2 ∧ age.1 ≤ stage.finish)

def choices (trajectory : Trajectory) (age : Band) : List Stage :=
  let candidates := intersecting trajectory age
  if age.1 = age.2 then candidates.take 1 else candidates

theorem choices_cover (trajectory : Trajectory) (band : Band) (age : ℝ)
    (inside : (band.1 : ℝ) ≤ age ∧ age ≤ (band.2 : ℝ))
    (horizon : trajectory.start ≤ band.1 ∧ band.2 ≤ trajectory.finish) :
    ∃ stage ∈ choices trajectory band, (stage.start : ℝ) ≤ age ∧ age ≤ (stage.finish : ℝ) := by
  have bandStart : (trajectory.start : ℝ) ≤ (band.1 : ℝ) := by exact_mod_cast horizon.1
  have lower : (trajectory.start : ℝ) ≤ age := bandStart.trans inside.1
  have upper : age ≤ (trajectory.finish : ℝ) := inside.2.trans (by exact_mod_cast horizon.2)
  obtain ⟨stage, enrolled, left, right⟩ := stage_covers trajectory age lower upper
  have intersects : stage ∈ intersecting trajectory band := by
    have a : (stage.start : ℝ) ≤ (band.2 : ℝ) := left.trans inside.2
    have b : (band.1 : ℝ) ≤ (stage.finish : ℝ) := inside.1.trans right
    apply List.mem_filter.mpr
    exact ⟨enrolled, decide_eq_true ⟨by exact_mod_cast a, by exact_mod_cast b⟩⟩
  by_cases fixed : band.1 = band.2
  · cases roster : intersecting trajectory band with
    | nil => simp [roster] at intersects
    | cons first rest =>
      have firstMem : first ∈ intersecting trajectory band := by simp [roster]
      have firstFits : first.start ≤ band.2 ∧ band.1 ≤ first.finish :=
        of_decide_eq_true (List.mem_filter.mp firstMem).2
      have exactAge : age = (band.1 : ℝ) := by
        apply le_antisymm _ inside.1
        simpa only [← fixed] using inside.2
      have firstStart : first.start ≤ band.1 := by
        rw [fixed]
        exact firstFits.1
      refine ⟨first, by simp [choices, fixed, roster], ?_, ?_⟩
      · rw [exactAge]
        exact_mod_cast firstStart
      · rw [exactAge]
        exact_mod_cast firstFits.2
  · exact ⟨stage, by simpa only [choices, if_neg fixed] using intersects, left, right⟩

def FitsNamed {d : Nat} (rows : List NamedRow) (x : Fin d → ℝ) : Prop :=
  ∀ named ∈ rows, Satisfies x named.row

theorem fits_named_iff {d : Nat} (rows : List NamedRow) (x : Fin d → ℝ) :
    Fits d (rows.map NamedRow.row) x ↔ FitsNamed rows x := by
  have forRows : Fits d (rows.map NamedRow.row) x ↔
      ∀ row ∈ rows.map NamedRow.row, Satisfies x row := by
    constructor
    · intro fits row member
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
      exact fits i
    · intro fits i
      exact fits _ (List.get_mem _ _)
  rw [forRows]
  simp only [FitsNamed, List.forall_mem_map]

theorem negativeEntry (coeffs : List ℚ) (i : Nat) :
    entry (coeffs.map Neg.neg) i = -entry coeffs i := by
  simp only [entry, List.getElem?_map]
  cases coeffs[i]? <;> simp

theorem satisfies_age_rows {d : Nat} (role : List String) (probe : Probe) (bounds : Band)
    (x : Fin d → ℝ) :
    FitsNamed (ageRows d role probe bounds) x ↔
      (bounds.1 : ℝ) ≤ probe.age.value x ∧ probe.age.value x ≤ (bounds.2 : ℝ) := by
  simp only [ageRows, FitsNamed, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, and_true,
    Satisfies, Form.value, Rat.cast_sub, negativeEntry, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  simp only [FormCoefficients, entry, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
  constructor
  · rintro ⟨hi, lo⟩
    exact ⟨by linarith only [lo], by linarith only [hi]⟩
  · rintro ⟨lo, hi⟩
    exact ⟨by linarith only [hi], by linarith only [lo]⟩

structure PhaseProbe where
  role : List String
  probe : Probe

def WorldProbes (world : World) : List PhaseProbe :=
  ⟨["phase", "target"], world.target⟩ :: world.fitted.map (fun (name, reading) =>
    ⟨["phase", "channel", name], reading.probe⟩)

def branchRows (d : Nat) (trajectory : Trajectory) (probe : PhaseProbe) (band : Band)
    (rows : List NamedRow) (stage : Stage) : List NamedRow :=
  if (choices trajectory band).length = 1 ∧ stage.start ≤ band.1 ∧ band.2 ≤ stage.finish then rows
  else rows ++ ageRows d probe.role probe.probe (stage.start, stage.finish)

private theorem fits_branch {d : Nat} (trajectory : Trajectory) (probe : PhaseProbe) (band : Band)
    (rows : List NamedRow) (stage : Stage) (x : Fin d → ℝ) (prior : FitsNamed rows x)
    (phase : (stage.start : ℝ) ≤ probe.probe.age.value x ∧ probe.probe.age.value x ≤ (stage.finish : ℝ)) :
    FitsNamed (branchRows d trajectory probe band rows stage) x := by
  unfold branchRows
  split
  · exact prior
  · have fits := (satisfies_age_rows probe.role probe.probe (stage.start, stage.finish) x).mpr phase
    intro row used
    rcases List.mem_append.mp used with previous | added
    · exact prior row previous
    · exact fits row added

structure Leaf where
  stages : List String
  rows : List NamedRow

/-- Each branch uses exactly the selected stage roster. A branch without
leaves either carries a dual contradiction or is recursively certified. -/
def Covers (d : Nat) (trajectory : Trajectory) :
    List PhaseProbe → List String → List NamedRow → List Leaf → Prop
  | [], path, rows, leaves => leaves = [⟨path, rows⟩]
  | probe :: rest, path, rows, leaves =>
    ∃ (support : Support) (branches : List (Stage × List Leaf)),
      support.Checked d (rows.map NamedRow.row) probe.probe.age ∧
      (let age := support.band probe.probe.age
       trajectory.start ≤ age.1 ∧ age.2 ≤ trajectory.finish ∧
       branches.map Prod.fst = choices trajectory age ∧
       leaves = branches.flatMap Prod.snd ∧
       ∀ branch ∈ branches,
         let children := branchRows d trajectory probe age rows branch.1
         (branch.2 = [] ∧ ∃ weights, DualOK d (children.map NamedRow.row) weights) ∨
           Covers d trajectory rest (path ++ [branch.1.name]) children branch.2)

theorem leaf_covers {d : Nat} {trajectory : Trajectory} {probes : List PhaseProbe}
    {path : List String} {rows : List NamedRow} {leaves : List Leaf}
    (coverage : Covers d trajectory probes path rows leaves) {x : Fin d → ℝ}
    (prior : FitsNamed rows x) :
    ∃ leaf ∈ leaves, FitsNamed leaf.rows x := by
  induction probes generalizing path rows leaves with
  | nil =>
    change leaves = [⟨path, rows⟩] at coverage
    subst leaves
    exact ⟨_, List.mem_cons_self, prior⟩
  | cons probe rest ih =>
    rw [Covers] at coverage
    obtain ⟨support, branches, valid, schedule⟩ := coverage
    obtain ⟨start, finish, order, members, checked⟩ := schedule
    let band := support.band probe.probe.age
    have inside := Support.bounds valid ((fits_named_iff rows x).mpr prior)
    obtain ⟨stage, selected, stageLo, stageHi⟩ :=
      choices_cover trajectory band (probe.probe.age.value x) inside ⟨start, finish⟩
    rw [← order] at selected
    obtain ⟨branch, enrolled, same⟩ := List.mem_map.mp selected
    have phase : (branch.1.start : ℝ) ≤ probe.probe.age.value x ∧
        probe.probe.age.value x ≤ (branch.1.finish : ℝ) := by
      simpa only [same] using And.intro stageLo stageHi
    have childFits := fits_branch trajectory probe band rows branch.1 x prior phase
    rcases checked branch enrolled with ⟨_, weights, empty⟩ | child
    · exact False.elim (dual_sound empty ⟨x, (fits_named_iff _ x).mpr childFits⟩)
    · obtain ⟨leaf, fromChild, fit⟩ := ih child childFits
      refine ⟨leaf, ?_, fit⟩
      rw [members]
      exact List.mem_flatMap.mpr ⟨branch, enrolled, fromChild⟩

theorem leaf_retains_prior {d : Nat} {trajectory : Trajectory} {probes : List PhaseProbe}
    {path : List String} {rows : List NamedRow} {leaves : List Leaf}
    (coverage : Covers d trajectory probes path rows leaves) {leaf : Leaf}
    (member : leaf ∈ leaves) {row : NamedRow} (original : row ∈ rows) : row ∈ leaf.rows := by
  induction probes generalizing path rows leaves with
  | nil =>
    change leaves = [⟨path, rows⟩] at coverage
    rw [coverage] at member
    cases List.mem_singleton.mp member
    exact original
  | cons probe rest ih =>
    rw [Covers] at coverage
    obtain ⟨support, branches, _, _, _, _, joined, children⟩ := coverage
    rw [joined] at member
    obtain ⟨branch, enrolled, localLeaf⟩ := List.mem_flatMap.mp member
    rcases children branch enrolled with ⟨excluded, _⟩ | next
    · simp [excluded] at localLeaf
    · apply ih next localLeaf
      unfold branchRows
      split
      · exact original
      · exact List.mem_append.mpr (Or.inl original)

#print axioms choices_cover
#print axioms satisfies_age_rows
#print axioms leaf_covers
#print axioms leaf_retains_prior
end SciCert.Statistics.StagedContinuousPhases
