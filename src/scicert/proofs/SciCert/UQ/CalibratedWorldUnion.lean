import SciCert.Statistics.AffineProjection

namespace SciCert.UQ.CalibratedWorldUnion

open SciCert.Statistics.AffineProjection

/-- One named physical alternative and its certified target components. -/
structure World where
  name : String
  possible : ℝ → Prop
  bands : List Interval

def Every (p : World → Prop) : List World → Prop
  | [] => True
  | w :: rest => p w ∧ Every p rest

theorem Every.member {p ws} (h : Every p ws) {w : World} (hw : w ∈ ws) : p w := by
  induction ws with
  | nil => simp at hw
  | cons a rest ih =>
    rcases List.mem_cons.mp hw with rfl | hm
    · exact h.1
    · exact ih h.2 hm

def Encloses (w : World) := ∀ y, w.possible y → covers y w.bands
def Attained (w : World) := ∀ y, covers y w.bands → w.possible y

def possible (ws : List World) (y : ℝ) := ∃ w ∈ ws, w.possible y
/-- Physical membership depends only on the original alternatives' predicates. -/
def anyPhysical (predicates : List (ℝ → Prop)) (y : ℝ) := ∃ p ∈ predicates, p y

theorem possible_iff (ws : List World) (y : ℝ) :
    possible ws y ↔ anyPhysical (ws.map World.possible) y := by
  constructor
  · rintro ⟨w, hw, hy⟩
    exact ⟨w.possible, List.mem_map.mpr ⟨w, hw, rfl⟩, hy⟩
  · rintro ⟨p, hp, hy⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact ⟨w, hw, hy⟩

def feasible (ws : List World) (name : String) := ∃ w ∈ ws, w.name = name ∧ ∃ y, w.possible y
def intervals (ws : List World) := normalize (ws.flatMap World.bands)

private theorem covers_append (y : ℝ) (xs ys : List Interval) :
    covers y (xs ++ ys) ↔ covers y xs ∨ covers y ys := by
  induction xs with
  | nil => simp [covers]
  | cons a xs ih => simp only [List.cons_append, covers, ih, or_assoc]

theorem covers_intervals (ws : List World) (y : ℝ) :
    covers y (intervals ws) ↔ ∃ w ∈ ws, covers y w.bands := by
  unfold intervals
  rw [covers_normalize]
  induction ws with
  | nil => simp [covers]
  | cons a ws ih => simp [covers_append, ih]

theorem union_encloses {ws} (h : Every Encloses ws) (y : ℝ) :
    possible ws y → covers y (intervals ws) := by
  rintro ⟨w, hw, hy⟩
  exact (covers_intervals ws y).mpr ⟨w, hw, (Every.member h hw) y hy⟩

theorem union_exact {ws} (h : Every Encloses ws) (k : Every Attained ws) (y : ℝ) :
    possible ws y ↔ covers y (intervals ws) := by
  refine ⟨union_encloses h y, ?_⟩
  intro hy
  obtain ⟨w, hw, hm⟩ := (covers_intervals ws y).mp hy
  exact ⟨w, hw, (Every.member k hw) y hm⟩

def occupied (bands : List Interval) : Bool := bands.any (fun p => decide (p.1 ≤ p.2))

private theorem inside_some (p : Interval) : (∃ y, inside y p) ↔ p.1 ≤ p.2 := by
  constructor
  · rintro ⟨y, hl, hu⟩
    exact_mod_cast hl.trans hu
  · intro h
    exact ⟨(p.1 : ℝ), le_rfl, by exact_mod_cast h⟩

theorem occupied_iff (bands : List Interval) : occupied bands = true ↔ ∃ y, covers y bands := by
  induction bands with
  | nil => simp [occupied, covers]
  | cons p ps ih =>
    change ((decide (p.1 ≤ p.2)) || occupied ps) = true ↔ ∃ y, inside y p ∨ covers y ps
    simp only [Bool.or_eq_true, decide_eq_true_eq, exists_or, inside_some, ih]

def candidates (ws : List World) : List String :=
  (ws.filter (fun w => occupied w.bands)).map World.name

private theorem candidate_iff (ws : List World) (name : String) :
    name ∈ candidates ws ↔ ∃ w ∈ ws, w.name = name ∧ ∃ y, covers y w.bands := by
  simp only [candidates, List.mem_map, List.mem_filter, occupied_iff]
  constructor
  · rintro ⟨w, ⟨hw, hy⟩, hn⟩
    exact ⟨w, hw, hn, hy⟩
  · rintro ⟨w, hw, hn, hy⟩
    exact ⟨w, ⟨hw, hy⟩, hn⟩

theorem candidates_enclose {ws} (h : Every Encloses ws) (name : String) :
    feasible ws name → name ∈ candidates ws := by
  rintro ⟨w, hw, hn, y, hy⟩
  exact (candidate_iff ws name).mpr ⟨w, hw, hn, y, (Every.member h hw) y hy⟩

theorem candidates_exact {ws} (h : Every Encloses ws) (k : Every Attained ws) (name : String) :
    feasible ws name ↔ name ∈ candidates ws := by
  refine ⟨candidates_enclose h name, ?_⟩
  intro hm
  obtain ⟨w, hw, hn, y, hy⟩ := (candidate_iff ws name).mp hm
  exact ⟨w, hw, hn, y, (Every.member k hw) y hy⟩

theorem restrict_worlds {before after : List World}
    (h : List.Forall₂ (fun a b : World => ∀ y, a.possible y → b.possible y) after before)
    (y : ℝ) : possible after y → possible before y := by
  induction h with
  | nil => rintro ⟨w, hw, _⟩; simp at hw
  | cons hhead _ ih =>
    rintro ⟨w, hw, hy⟩
    rcases List.mem_cons.mp hw with rfl | hm
    · exact ⟨_, by simp, hhead y hy⟩
    · obtain ⟨v, hv, hz⟩ := ih ⟨w, hm, hy⟩
      exact ⟨v, List.mem_cons_of_mem _ hv, hz⟩

/-- A union of output components is contained in the formerly reported union. -/
def contained (after before : List Interval) : Bool :=
  after.all fun q => before.any fun p => decide (p.1 ≤ q.1 ∧ q.2 ≤ p.2)

private theorem covers_member (bands : List Interval) (y : ℝ) :
    covers y bands ↔ ∃ p ∈ bands, inside y p := by
  induction bands with
  | nil => simp [covers]
  | cons p ps ih =>
    constructor
    · rintro (hy | hy)
      · exact ⟨p, by simp, hy⟩
      · obtain ⟨q, hq, h⟩ := ih.mp hy
        exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · rintro ⟨q, hq, hy⟩
      rcases List.mem_cons.mp hq with rfl | hm
      · exact Or.inl hy
      · exact Or.inr (ih.mpr ⟨q, hm, hy⟩)

theorem contained_sound (after before : List Interval) (h : contained after before = true)
    (y : ℝ) (hy : covers y after) : covers y before := by
  obtain ⟨q, hq, insideQ⟩ := (covers_member after y).mp hy
  have allBands := (List.all_eq_true.mp h) q hq
  obtain ⟨p, hp, ok⟩ := List.any_eq_true.mp allBands
  obtain ⟨hl, hu⟩ : p.1 ≤ q.1 ∧ q.2 ≤ p.2 := of_decide_eq_true ok
  exact (covers_member before y).mpr ⟨p, hp, (by exact_mod_cast hl : (p.1 : ℝ) ≤ q.1).trans insideQ.1,
    insideQ.2.trans (by exact_mod_cast hu)⟩

#print axioms restrict_worlds
#print axioms possible_iff
#print axioms contained_sound
#print axioms union_encloses
#print axioms union_exact
#print axioms candidates_enclose
#print axioms candidates_exact

end SciCert.UQ.CalibratedWorldUnion
