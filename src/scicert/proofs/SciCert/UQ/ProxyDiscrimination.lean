import SciCert.Statistics.AffineProjection

namespace SciCert.UQ.ProxyDiscrimination

open SciCert.Statistics.AffineProjection

/-- Pair roster in the named study order, restricted to nonempty fitted input sets. -/
def pairs : List String → List (String × String)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

def requiredPairs (worlds : List (String × List Interval)) : List (String × String) :=
  pairs ((worlds.filter (fun w => !w.2.isEmpty)).map Prod.fst)

private def ascending (lo : ℚ) : List Interval → Bool
  | [] => true
  | p :: ps => decide (lo ≤ p.1) && ascending p.1 ps

private def ordered : List Interval → Bool
  | [] => true
  | p :: ps => ascending p.1 ps

private theorem tail_ordered {p : Interval} {ps : List Interval}
    (h : ordered (p :: ps) = true) : ordered ps = true := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    change (decide (p.1 ≤ q.1) && ascending q.1 qs) = true at h
    exact (Bool.and_eq_true_iff.mp h).2

private theorem covers_lower (x : ℝ) (ps : List Interval) (lo : ℚ)
    (h : ascending lo ps = true) (hx : covers x ps) : (lo : ℝ) ≤ x := by
  induction ps generalizing lo with
  | nil => exact False.elim hx
  | cons p ps ih =>
    change (decide (lo ≤ p.1) && ascending p.1 ps) = true at h
    obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp h
    have hl : lo ≤ p.1 := of_decide_eq_true hp
    have hr : (lo : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hl
    rcases hx with hx | hx
    · exact hr.trans hx.1
    · exact hr.trans (ih p.1 hs hx)

private theorem head_lower (x : ℝ) {p : Interval} {ps : List Interval}
    (h : ordered (p :: ps) = true) (hx : covers x (p :: ps)) : (p.1 : ℝ) ≤ x := by
  rcases hx with hx | hx
  · exact hx.1
  · exact covers_lower x ps p.1 h hx

/-- Each successful comparison discards exactly one interval. -/
private def scan (g : ℚ) : Nat → List Interval → List Interval → Bool
  | _, [], _ => true
  | _, _ :: _, [] => true
  | 0, _ :: _, _ :: _ => false
  | f + 1, p :: ps, q :: qs =>
    if p.2 + g ≤ q.1 then scan g f ps (q :: qs)
    else if q.2 + g ≤ p.1 then scan g f (p :: ps) qs
    else false

private theorem left_gap (g : ℚ) (p q : Interval) (x y : ℝ)
    (hb : p.2 + g ≤ q.1) (hx : x ≤ (p.2 : ℝ)) (hy : (q.1 : ℝ) ≤ y) :
    (g : ℝ) ≤ |x - y| := by
  have hr : (p.2 : ℝ) + (g : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hb
  calc
    (g : ℝ) ≤ y - x := by linarith
    _ ≤ |y - x| := le_abs_self _
    _ = |x - y| := abs_sub_comm y x

private theorem scan_sound (g : ℚ) (x y : ℝ) (fuel : Nat) (xs ys : List Interval)
    (sx : ordered xs = true) (sy : ordered ys = true) (ok : scan g fuel xs ys = true)
    (hx : covers x xs) (hy : covers y ys) : (g : ℝ) ≤ |x - y| := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => exact False.elim hx
    | cons p ps =>
      cases ys with
      | nil => exact False.elim hy
      | cons q qs => simp [scan] at ok
  | succ f ih =>
    cases xs with
    | nil => exact False.elim hx
    | cons p ps =>
      cases ys with
      | nil => exact False.elim hy
      | cons q qs =>
        by_cases hl : p.2 + g ≤ q.1
        · have next : scan g f ps (q :: qs) = true := by simpa [scan, hl] using ok
          rcases hx with hx | hx
          · exact left_gap g p q x y hl hx.2 (head_lower y sy hy)
          · exact ih ps (q :: qs) (tail_ordered sx) sy next hx hy
        · by_cases hr : q.2 + g ≤ p.1
          · have next : scan g f (p :: ps) qs = true := by simpa [scan, hl, hr] using ok
            rcases hy with hy | hy
            · calc
                (g : ℝ) ≤ |y - x| := left_gap g q p y x hr hy.2 (head_lower x sx hx)
                _ = |x - y| := abs_sub_comm y x
            · exact ih (p :: ps) qs sx (tail_ordered sy) next hx hy
          · simp [scan, hl, hr] at ok

def separated (g : ℚ) (xs ys : List Interval) : Bool :=
  decide (0 < g ∧ ordered xs = true ∧ ordered ys = true ∧
    scan g (xs.length + ys.length) xs ys = true)

theorem separated_sound {g : ℚ} {xs ys : List Interval} (h : separated g xs ys = true) :
    0 < (g : ℝ) ∧ ∀ x y : ℝ, covers x xs → covers y ys → (g : ℝ) ≤ |x - y| := by
  unfold separated at h
  obtain ⟨hp, sx, sy, ok⟩ := of_decide_eq_true h
  constructor
  · exact_mod_cast hp
  · intro x y hx hy
    exact scan_sound g x y (xs.length + ys.length) xs ys sx sy ok hx hy

def contains (point : ℚ) : List Interval → Bool
  | [] => false
  | p :: ps => decide (p.1 ≤ point ∧ point ≤ p.2) || contains point ps

theorem contains_iff (point : ℚ) (bands : List Interval) :
    contains point bands = true ↔ covers (point : ℝ) bands := by
  induction bands with
  | nil => simp [contains, covers]
  | cons p ps ih =>
    have head : (p.1 ≤ point ∧ point ≤ p.2) ↔ inside (point : ℝ) p := by
      unfold inside
      constructor <;> rintro ⟨lo, hi⟩ <;> exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    simp only [contains, covers, Bool.or_eq_true, decide_eq_true_eq, ih, head]

theorem contains_sound {point : ℚ} {bands : List Interval} (h : contains point bands = true) :
    covers (point : ℝ) bands := (contains_iff point bands).mp h

#print axioms separated_sound
#print axioms contains_iff
#print axioms contains_sound

end SciCert.UQ.ProxyDiscrimination
