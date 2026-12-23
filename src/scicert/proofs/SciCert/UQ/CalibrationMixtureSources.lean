import SciCert.UQ.CalibrationMixturePosterior

/-! Collect the three integrals of each original calibration/world pair into
functions on the joint roster before weighting them by a registered prior. -/
namespace SciCert.UQ.CalibrationMixtureSources

open CalibrationMixturePosterior (Row RowBounds)
open CalibratedPosteriorBounds (MassBound)
open CalibratedPosteriorMixture (WorldId)

structure Cell where
  row : Row
  original : ℝ → ℝ → ℝ → Prop

def Certified (c : Cell) : Prop :=
  (∃ e a b, c.original e a b) ∧ ∀ e a b, c.original e a b →
    MassBound c.row.evidence e ∧ MassBound c.row.event a ∧ MassBound c.row.complement b ∧ e = a + b

def Represents (cells : List Cell) (e a b : WorldId → ℝ) : Prop :=
  ∀ c ∈ cells, c.original (e c.row.key) (a c.row.key) (b c.row.key)

theorem rowBounds (cells : List Cell) (h : ∀ c ∈ cells, Certified c) (e a b : WorldId → ℝ)
    (original : Represents cells e a b) : RowBounds (cells.map Cell.row) e a b := by
  intro row member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact (h c hc).2 _ _ _ (original c hc)

theorem exists_original (cells : List Cell) (h : ∀ c ∈ cells, Certified c)
    (unique : (cells.map (fun c => c.row.key)).Nodup) : ∃ e a b, Represents cells e a b := by
  revert h unique
  induction cells with
  | nil =>
    intro _ _
    exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ member => by cases member⟩
  | cons head tail ih =>
    intro h unique
    have nd := List.nodup_cons.mp (show (head.row.key :: tail.map (fun c => c.row.key)).Nodup from unique)
    obtain ⟨e,a,b,tailOriginal⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) nd.2
    obtain ⟨eh,ah,bh,headOriginal⟩ := (h head (by simp)).1
    refine ⟨fun k => if k = head.row.key then eh else e k,
      fun k => if k = head.row.key then ah else a k,
      fun k => if k = head.row.key then bh else b k,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | member
    · simpa only [if_pos rfl] using headOriginal
    · have ne : c.row.key ≠ head.row.key := fun eq => nd.1 (List.mem_map.mpr ⟨c,member,eq⟩)
      simpa only [if_neg ne] using tailOriginal c member

#print axioms rowBounds
#print axioms exists_original
end SciCert.UQ.CalibrationMixtureSources
