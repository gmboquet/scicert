import SciCert.Statistics.AffineProjection

/-! A checked finite disjunction of shared affine sensor bands. Endpoint
certificates and Farkas certificates use the rows of the current branch in
their original order. A split accounts for every band of its sensor. -/
namespace SciCert.UQ.CalibratedProjection

open SciCert.Statistics.AffineFeasibility
open SciCert.Statistics.AffineProjection
open scoped BigOperators

structure Sensor where
  base : ℚ
  coefficients : List ℚ
  bands : List Interval
  deriving DecidableEq

structure Endpoint where
  value : ℚ
  point : List ℚ
  multipliers : List ℚ

inductive Tree where
  | exclude (weights : List ℚ)
  | leaf (low high : Endpoint)
  | split (children : List Tree)

/-- Every sensor sees the same real assignment in the model prior. -/
def nominalFits (n : Nat) (prior : List Row) (channels : List Sensor) (x : Fin n → ℝ) : Prop :=
  Fits n prior x ∧ ∀ s ∈ channels, covers (value n s.base s.coefficients x) s.bands

def possible (n : Nat) (prior : List Row) (offset : ℚ) (coeffs : List ℚ) (radius : ℚ)
    (channels : List Sensor) (y : ℝ) : Prop :=
  ∃ x, nominalFits n prior channels x ∧ |y - value n offset coeffs x| ≤ (radius : ℝ)

def bandRows (s : Sensor) (b : Interval) : List Row :=
  [⟨s.coefficients.map Neg.neg, s.base - b.1⟩, ⟨s.coefficients, b.2 - s.base⟩]

private theorem fits_mem {n : Nat} (rows : List Row) (x : Fin n → ℝ) :
    Fits n rows x ↔ ∀ r ∈ rows, (∑ j : Fin n, (entry r.coeffs j : ℝ) * x j) ≤ (r.bound : ℝ) := by
  constructor
  · intro h row hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

private theorem dot_neg {n : Nat} (as : List ℚ) (x : Fin n → ℝ) :
    (∑ j : Fin n, (entry (as.map Neg.neg) j : ℝ) * x j) =
      -∑ j : Fin n, (entry as j : ℝ) * x j := by
  have atEntry (i : Nat) : entry (as.map Neg.neg) i = -entry as i := by
    simp only [entry, List.getElem?_map]
    cases as[i]? <;> simp
  simp_rw [atEntry, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem fits_band {n : Nat} (rs : List Row) (s : Sensor) (b : Interval) (x : Fin n → ℝ) :
    Fits n (rs ++ bandRows s b) x ↔ Fits n rs x ∧ inside (value n s.base s.coefficients x) b := by
  simp only [fits_mem, List.forall_mem_append]
  apply and_congr_right
  intro _
  simp only [bandRows, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff,
    and_true, dot_neg, inside, value, Rat.cast_sub]
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith

private theorem exists_cons {α : Type} (p : α → Prop) (a : α) (as : List α) :
    (∃ b ∈ a :: as, p b) ↔ p a ∨ ∃ b ∈ as, p b := by
  constructor
  · rintro ⟨b, hb, hp⟩
    rcases List.mem_cons.mp hb with eq | hm
    · subst b
      exact Or.inl hp
    · exact Or.inr ⟨b, hm, hp⟩
  · rintro (h | ⟨b, hb, hp⟩)
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩

private theorem covers_mem (y : ℝ) (bands : List Interval) :
    covers y bands ↔ ∃ b ∈ bands, inside y b := by
  induction bands with
  | nil => simp [covers]
  | cons b bs ih => rw [exists_cons, ← ih]; rfl

private theorem covers_append (y : ℝ) (left right : List Interval) :
    covers y (left ++ right) ↔ covers y left ∨ covers y right := by
  induction left with
  | nil => simp [covers]
  | cons b bs ih => simp only [List.cons_append, covers, ih, or_assoc]

private theorem split_possible {n rs offset coeffs radius rest} (s : Sensor) (y : ℝ) :
    (∃ b ∈ s.bands, possible n (rs ++ bandRows s b) offset coeffs radius rest y) ↔
      possible n rs offset coeffs radius (s :: rest) y := by
  constructor
  · rintro ⟨b, hb, x, ⟨hx, tail⟩, target⟩
    obtain ⟨prior, band⟩ := (fits_band rs s b x).mp hx
    refine ⟨x, ⟨prior, ?_⟩, target⟩
    intro sensor hm
    rcases List.mem_cons.mp hm with eq | mem
    · subst sensor
      exact (covers_mem _ _).mpr ⟨b, hb, band⟩
    · exact tail sensor mem
  · rintro ⟨x, ⟨prior, sensors⟩, target⟩
    obtain ⟨b, hb, band⟩ := (covers_mem _ _).mp (sensors s (by simp))
    exact ⟨b, hb, x, ⟨(fits_band rs s b x).mpr ⟨prior, band⟩,
      fun sensor hm => sensors sensor (List.mem_cons_of_mem _ hm)⟩, target⟩

/-- Proofs carried by internal results erase from the executable certificate checker. -/
private abbrev Certified (P : ℝ → Prop) :=
  {ranges : List Interval // ∀ y, covers y ranges ↔ P y}

private def excluded (n : Nat) (rs : List Row) (o : ℚ) (c : List ℚ) (r : ℚ)
    (ss : List Sensor) (w : List ℚ) : Option (Certified (possible n rs o c r ss)) :=
  if h : DualOK n rs w then
    some ⟨[], by
      intro y
      constructor
      · intro hmem
        exact False.elim hmem
      · rintro ⟨x, fit, _⟩
        exact dual_sound h ⟨x, fit.1⟩⟩
  else none

private theorem leaf_exact {n rs o c r} (hr : (0 : ℚ) ≤ r) (l u : Endpoint)
    (hl : EndpointOK n rs o c (-1) l.value l.point l.multipliers)
    (hu : EndpointOK n rs o c 1 u.value u.point u.multipliers) (y : ℝ) :
    covers y [(l.value - r, u.value + r)] ↔ possible n rs o c r [] y := by
  have radius : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have range := range_exact hl hu
  have singleton : covers y [(l.value - r, u.value + r)] ↔
      (l.value : ℝ) - r ≤ y ∧ y ≤ (u.value : ℝ) + r := by
    simp [covers, inside]
  rw [singleton]
  constructor
  · rintro ⟨lower, upper⟩
    by_cases lo : y < (l.value : ℝ)
    · refine ⟨_, ⟨point_sound hl.1, by simp⟩, ?_⟩
      rw [endpoint_value hl, abs_le]
      constructor <;> linarith
    by_cases hi : (u.value : ℝ) < y
    · refine ⟨_, ⟨point_sound hu.1, by simp⟩, ?_⟩
      rw [endpoint_value hu, abs_le]
      constructor <;> linarith
    obtain ⟨x, hx, hval⟩ := (range y).mpr ⟨le_of_not_gt lo, le_of_not_gt hi⟩
    exact ⟨x, ⟨hx, by simp⟩, by simpa [hval] using radius⟩
  · rintro ⟨x, hx, herr⟩
    obtain ⟨lo, hi⟩ := (range _).mp ⟨x, hx.1, rfl⟩
    obtain ⟨a, b⟩ := abs_le.mp herr
    constructor <;> linarith

private def leafResult (n : Nat) (rs : List Row) (o : ℚ) (c : List ℚ) (r : ℚ)
    (hr : 0 ≤ r) (l u : Endpoint) : Option (Certified (possible n rs o c r [])) :=
  if hl : EndpointOK n rs o c (-1) l.value l.point l.multipliers then
    if hu : EndpointOK n rs o c 1 u.value u.point u.multipliers then
      some ⟨[(l.value - r, u.value + r)], leaf_exact hr l u hl hu⟩
    else none
  else none

/-- Zip all actual bands with certificates. Missing or extra child nodes fail. -/
private def checkBands (n : Nat) (rs : List Row) (o : ℚ) (c : List ℚ) (r : ℚ)
    (ss : List Sensor) (s : Sensor)
    (child : (rows : List Row) → Tree → Option (Certified (possible n rows o c r ss))) :
    (bands : List Interval) → List Tree →
      Option (Certified (fun y => ∃ b ∈ bands, possible n (rs ++ bandRows s b) o c r ss y))
  | [], [] => some ⟨[], by intro y; simp [covers]⟩
  | b :: bs, t :: ts => do
    let head ← child (rs ++ bandRows s b) t
    let tail ← checkBands n rs o c r ss s child bs ts
    return ⟨head.val ++ tail.val, by
      intro y
      rw [covers_append, head.property y, tail.property y]
      exact (exists_cons (fun band => possible n (rs ++ bandRows s band) o c r ss y) b bs).symm⟩
  | _, _ => none
  termination_by structural bands _ => bands

private def walk (n : Nat) (o : ℚ) (c : List ℚ) (r : ℚ) (hr : 0 ≤ r) :
    (ss : List Sensor) → (rs : List Row) → Tree → Option (Certified (possible n rs o c r ss))
  | [], rs, .exclude w => excluded n rs o c r [] w
  | [], rs, .leaf l u => leafResult n rs o c r hr l u
  | [], _, .split _ => none
  | s :: ss, rs, .exclude w => excluded n rs o c r (s :: ss) w
  | _ :: _, _, .leaf _ _ => none
  | s :: ss, rs, .split children => do
    let cert ← checkBands n rs o c r ss s (fun rows t => walk n o c r hr ss rows t) s.bands children
    return ⟨cert.val, fun y => (cert.property y).trans (split_possible s y)⟩
  termination_by structural ss _ _ => ss

def check (n : Nat) (prior : List Row) (offset : ℚ) (coeffs : List ℚ) (radius : ℚ)
    (channels : List Sensor) (tree : Tree) : Option (List Interval) :=
  if hr : 0 ≤ radius then
    (walk n offset coeffs radius hr channels prior tree).map fun out => normalize out.val
  else none

theorem check_iff {n prior offset coeffs radius channels tree ranges}
    (h : check n prior offset coeffs radius channels tree = some ranges) (hr : 0 ≤ radius)
    (y : ℝ) : covers y ranges ↔ possible n prior offset coeffs radius channels y := by
  unfold check at h
  rw [dif_pos hr] at h
  cases hw : walk n offset coeffs radius hr channels prior tree with
  | none => simp [hw] at h
  | some cert =>
    have eq : normalize cert.val = ranges := by simpa [hw] using h
    rw [← eq, covers_normalize]
    exact cert.property y

#print axioms check_iff
end SciCert.UQ.CalibratedProjection
