import SciCert.UQ.CalibratedProjection

namespace SciCert.UQ.WindowEvent

open SciCert.Statistics AffineFeasibility AffineProjection
open scoped BigOperators

/-- Ordered endpoint witnesses of the registered projection tree. Contradictory prefixes
have no endpoints. The maximum depth is the number of fitted sensors. -/
def endpoints : Nat → Bool → CalibratedProjection.Tree → List (ℚ × List ℚ)
  | _, upper, .leaf lo hi =>
    let e := if upper then hi else lo
    [(e.value, e.point)]
  | k+1, upper, .split children => children.flatMap (endpoints k upper)
  | _, _, _ => []

def atPoint (n : Nat) (base : ℚ) (cs p : List ℚ) : ℚ :=
  base + ∑ j : Fin n, entry cs j * entry p j

theorem atPoint_real (n : Nat) (base : ℚ) (cs p : List ℚ) :
    value n base cs (fun j => (entry p j : ℝ)) = (atPoint n base cs p : ℝ) := by
  simp [value, atPoint]

def contains (q : ℚ) (bands : List Interval) : Bool :=
  bands.any fun b => decide (b.1 ≤ q ∧ q ≤ b.2)

theorem contains_sound {q : ℚ} {bands : List Interval} (h : contains q bands = true) :
    covers (q : ℝ) bands := by
  induction bands with
  | nil => simp [contains] at h
  | cons b bs ih =>
    rw [contains, List.any_cons, Bool.or_eq_true] at h
    rcases h with left | right
    · obtain ⟨hl, hu⟩ := of_decide_eq_true left
      exact Or.inl ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    · exact Or.inr (ih right)

def verifies (n : Nat) (prior : List Row) (channels : List CalibratedProjection.Sensor)
    (base : ℚ) (coefficients p : List ℚ) (q : ℚ) : Bool :=
  (decide (PointOK n prior p) &&
    (channels.all fun c => contains (atPoint n c.base c.coefficients p) c.bands)) &&
    decide (atPoint n base coefficients p = q)

theorem verifies_sound {n prior channels base coefficients p q}
    (h : verifies n prior channels base coefficients p q = true) :
    CalibratedProjection.nominalFits n prior channels (fun j => (entry p j : ℝ)) ∧
      value n base coefficients (fun j => (entry p j : ℝ)) = (q : ℝ) := by
  have facts : (PointOK n prior p ∧ ∀ c ∈ channels, contains (atPoint n c.base c.coefficients p) c.bands = true) ∧
      atPoint n base coefficients p = q := by
    simpa only [verifies, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h
  refine ⟨⟨point_sound facts.1.1, ?_⟩, ?_⟩
  · intro c hc
    rw [atPoint_real]
    exact contains_sound (facts.1.2 c hc)
  · rw [atPoint_real, facts.2]

def holds (atLeast : Bool) (threshold : ℚ) (y : ℝ) : Prop :=
  if atLeast then (threshold : ℝ) ≤ y else y ≤ (threshold : ℝ)

def side (atLeast satisfying : Bool) (threshold : ℚ) (y : ℝ) : Prop :=
  if satisfying then holds atLeast threshold y else ¬ holds atLeast threshold y

def touches (atLeast satisfying : Bool) (threshold : ℚ) (b : Interval) : Bool :=
  if atLeast then
    if satisfying then decide (threshold ≤ b.2) else decide (b.1 < threshold)
  else
    if satisfying then decide (b.1 ≤ threshold) else decide (threshold < b.2)

def may (atLeast satisfying : Bool) (threshold : ℚ) (bands : List Interval) : Bool :=
  bands.any (touches atLeast satisfying threshold)

def classify (ge : Bool) (q : ℚ) (bands : List Interval) (hasYes hasNo : Bool) : String :=
  if bands.isEmpty then "empty-world-class" else
  if hasYes && hasNo then "contingent" else
  if hasYes && !may ge false q bands then "forced" else
  if hasNo && !may ge true q bands then "excluded" else "inconclusive"

def conclusion (status : String) (p : ℝ → Prop) (ge : Bool) (q : ℚ) : Prop :=
  if status = "empty-world-class" then ∀ y, ¬ p y else
  if status = "forced" then (∃ y, p y) ∧ ∀ y, p y → holds ge q y else
  if status = "excluded" then (∃ y, p y) ∧ ∀ y, p y → ¬ holds ge q y else
  if status = "contingent" then (∃ y, p y ∧ holds ge q y) ∧ (∃ y, p y ∧ ¬ holds ge q y)
  else status = "inconclusive"

theorem may_sound {ge yes threshold y bands} (hy : covers y bands) (hs : side ge yes threshold y) :
    may ge yes threshold bands = true := by
  induction bands with
  | nil => exact False.elim hy
  | cons b bs ih =>
    change inside y b ∨ covers y bs at hy
    rw [may, List.any_cons, Bool.or_eq_true]
    rcases hy with ⟨hl, hu⟩ | tail
    · left
      cases ge <;> cases yes
      · change ¬ y ≤ (threshold : ℝ) at hs
        exact decide_eq_true (by exact_mod_cast (lt_of_not_ge hs).trans_le hu)
      · change y ≤ (threshold : ℝ) at hs
        exact decide_eq_true (by exact_mod_cast hl.trans hs)
      · change ¬ (threshold : ℝ) ≤ y at hs
        exact decide_eq_true (by exact_mod_cast hl.trans_lt (lt_of_not_ge hs))
      · change (threshold : ℝ) ≤ y at hs
        exact decide_eq_true (by exact_mod_cast hs.trans hu)
    · exact Or.inr (ih tail)

#print axioms verifies_sound
#print axioms may_sound
end SciCert.UQ.WindowEvent
