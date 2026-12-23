import SciCert.UQ.CalibratedWorldUnion

/-! Target sets from alternative registrations. A common target can be
realized by a different physical history under each registration. -/
namespace SciCert.UQ.CalibratedSensitivity

open SciCert.Statistics.AffineProjection
open CalibratedWorldUnion

private def cut (a b : Interval) : List Interval :=
  let lo := max a.1 b.1
  let hi := min a.2 b.2
  if lo ≤ hi then [(lo, hi)] else []

private theorem covers_cut (a b : Interval) (y : ℝ) :
    covers y (cut a b) ↔ inside y a ∧ inside y b := by
  let lo := max a.1 b.1
  let hi := min a.2 b.2
  have joined : inside y (lo, hi) ↔ inside y a ∧ inside y b := by
    simp only [inside, lo, hi, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
    tauto
  change covers y (if lo ≤ hi then [(lo,hi)] else []) ↔ _
  by_cases ok : lo ≤ hi
  · simpa only [if_pos ok, covers, or_false] using joined
  · rw [if_neg ok]
    constructor
    · exact False.elim
    · intro both
      obtain ⟨left, right⟩ := joined.mpr both
      exact ok (by exact_mod_cast left.trans right)

private theorem covers_mem (y : ℝ) (ps : List Interval) :
    covers y ps ↔ ∃ p ∈ ps, inside y p := by
  induction ps with
  | nil => simp [covers]
  | cons p ps ih =>
    simp only [covers, ih]
    constructor
    · rintro (hy | ⟨q, hq, hy⟩)
      · exact ⟨p, by simp, hy⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩
    · rintro ⟨q, hq, hy⟩
      rcases List.mem_cons.mp hq with rfl | hm
      · exact Or.inl hy
      · exact Or.inr ⟨q, hm, hy⟩

private theorem covers_flatMap {α : Type} (y : ℝ) (xs : List α) (f : α → List Interval) :
    covers y (xs.flatMap f) ↔ ∃ a ∈ xs, covers y (f a) := by
  constructor
  · intro h
    obtain ⟨p, hp, hy⟩ := (covers_mem y _).mp h
    obtain ⟨a, ha, member⟩ := List.mem_flatMap.mp hp
    exact ⟨a, ha, (covers_mem y _).mpr ⟨p, member, hy⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨p, hp, hy⟩ := (covers_mem y _).mp h
    exact (covers_mem y _).mpr ⟨p, List.mem_flatMap.mpr ⟨a, ha, hp⟩, hy⟩

def meet (left right : List Interval) : List Interval :=
  normalize (left.flatMap (fun a => right.flatMap (cut a)))

theorem covers_meet (y : ℝ) (left right : List Interval) :
    covers y (meet left right) ↔ covers y left ∧ covers y right := by
  rw [meet, covers_normalize, covers_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, both⟩ := (covers_flatMap y right (cut a)).mp h
    obtain ⟨hl, hr⟩ := (covers_cut a b y).mp both
    exact ⟨(covers_mem y _).mpr ⟨a, ha, hl⟩, (covers_mem y _).mpr ⟨b, hb, hr⟩⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨a, ha, leftInside⟩ := (covers_mem y _).mp hl
    obtain ⟨b, hb, rightInside⟩ := (covers_mem y _).mp hr
    exact ⟨a, ha, (covers_flatMap y right (cut a)).mpr
      ⟨b, hb, (covers_cut a b y).mpr ⟨leftInside, rightInside⟩⟩⟩

private def withTail (seed : List Interval) : List World → List Interval
  | [] => seed
  | w :: rest => withTail (meet seed w.bands) rest

def intersection : List World → List Interval
  | [] => []
  | w :: ws => withTail w.bands ws

private theorem covers_tail (seed : List Interval) (ws : List World) (y : ℝ) :
    covers y (withTail seed ws) ↔ covers y seed ∧ ∀ w ∈ ws, covers y w.bands := by
  induction ws generalizing seed with
  | nil => simp [withTail]
  | cons w ws ih =>
    rw [withTail, ih, covers_meet]
    simp only [List.forall_mem_cons, and_assoc]

theorem covers_intersection {ws : List World} (nonempty : ws ≠ []) (y : ℝ) :
    covers y (intersection ws) ↔ ∀ w ∈ ws, covers y w.bands := by
  cases ws with
  | nil => exact False.elim (nonempty rfl)
  | cons w ws => simpa only [intersection, List.forall_mem_cons] using covers_tail w.bands ws y

def allPossible (ws : List World) (y : ℝ) := ∀ w ∈ ws, w.possible y

def namedFit (name : String) : List World → ℝ → Prop
  | [], _ => False
  | w :: ws, y => if w.name = name then w.possible y else namedFit name ws y

def allPhysical (predicates : List (ℝ → Prop)) (y : ℝ) := ∀ p ∈ predicates, p y

theorem allPossible_iff (ws : List World) (y : ℝ) :
    allPossible ws y ↔ allPhysical (ws.map World.possible) y := by
  constructor
  · intro h p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact h w hw
  · intro h w hw
    exact h w.possible (List.mem_map.mpr ⟨w, hw, rfl⟩)

theorem union_attains {ws} (h : Every Attained ws) (y : ℝ) :
    covers y (intervals ws) → possible ws y := by
  intro hy
  obtain ⟨w, hw, cover⟩ := (CalibratedWorldUnion.covers_intervals ws y).mp hy
  exact ⟨w, hw, (CalibratedWorldUnion.Every.member h hw) y cover⟩

theorem intersection_encloses {ws} (nonempty : ws ≠ []) (h : Every Encloses ws) (y : ℝ) :
    allPossible ws y → covers y (intersection ws) := by
  intro all
  exact (covers_intersection nonempty y).mpr (fun w hw => (CalibratedWorldUnion.Every.member h hw) y (all w hw))

theorem intersection_attains {ws} (nonempty : ws ≠ []) (h : Every Attained ws) (y : ℝ) :
    covers y (intersection ws) → allPossible ws y := by
  intro hy w hw
  exact (CalibratedWorldUnion.Every.member h hw) y ((covers_intersection nonempty y).mp hy w hw)

/-- Different numerical reductions may prove different facts about one physical predicate. -/
theorem pool_lower {ws : List World} {physical : ℝ → Prop}
    (h : Every (fun w => ∀ y, covers y w.bands → physical y) ws) (y : ℝ) :
    covers y (intervals ws) → physical y := by
  intro hy
  obtain ⟨w, hw, cover⟩ := (CalibratedWorldUnion.covers_intervals ws y).mp hy
  exact (Every.member h hw) y cover

theorem pool_upper {ws : List World} {physical : ℝ → Prop} (nonempty : ws ≠ [])
    (h : Every (fun w => ∀ y, physical y → covers y w.bands) ws) (y : ℝ) :
    physical y → covers y (intersection ws) := by
  intro hy
  exact (covers_intersection nonempty y).mpr (fun w hw => (Every.member h hw) y hy)

/-- Each source entry has a representative in the destination roster with the same
original real target predicate. Roster names, ordering, multiplicity and computed bands may differ. -/
def Represented (source dest : List World) :=
  Every (fun a => ∃ b ∈ dest, ∀ y, a.possible y ↔ b.possible y) source

theorem any_represented {source dest} (h : Represented source dest) (y : ℝ) :
    possible source y → possible dest y := by
  rintro ⟨a, ha, hy⟩
  obtain ⟨b, hb, eq⟩ := Every.member h ha
  exact ⟨b, hb, (eq y).mp hy⟩

theorem all_represented {source dest} (h : Represented source dest) (y : ℝ) :
    allPossible dest y → allPossible source y := by
  intro hy a ha
  obtain ⟨b, hb, eq⟩ := Every.member h ha
  exact (eq y).mpr (hy b hb)

theorem identical_by_representation {ws : List World} {g : World} (h : Represented ws [g])
    (a b : World) (ha : a ∈ ws) (hb : b ∈ ws) (y : ℝ) : a.possible y ↔ b.possible y := by
  obtain ⟨r, hr, ar⟩ := Every.member h ha
  obtain ⟨s, hs, bs⟩ := Every.member h hb
  have rg : r = g := by simpa using hr
  have sg : s = g := by simpa using hs
  subst r
  subst s
  exact (ar y).trans (bs y).symm

theorem identical_of_bounds {ws : List World} {outer inner : List Interval}
    (upper : ∀ y, possible ws y → covers y outer) (lower : ∀ y, covers y inner → allPossible ws y)
    (joined : outer = inner) (a b : World) (ha : a ∈ ws) (hb : b ∈ ws) (y : ℝ) :
    a.possible y ↔ b.possible y := by
  subst inner
  exact ⟨fun h => lower y (upper y ⟨a, ha, h⟩) b hb, fun h => lower y (upper y ⟨b, hb, h⟩) a ha⟩

#print axioms covers_meet
#print axioms covers_intersection
#print axioms allPossible_iff
#print axioms union_attains
#print axioms intersection_encloses
#print axioms intersection_attains
#print axioms pool_lower
#print axioms pool_upper
#print axioms any_represented
#print axioms all_represented
#print axioms identical_by_representation
#print axioms identical_of_bounds
end SciCert.UQ.CalibratedSensitivity
