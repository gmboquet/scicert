import SciCert.Statistics.AffineFeasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A scalar affine target on a nonempty real polyhedron attains the entire closed
interval between two primal points whose values agree with dual bounds. -/
namespace SciCert.Statistics.AffineProjection
open SciCert.Statistics.AffineFeasibility
open scoped BigOperators

def value (d : Nat) (offset : ℚ) (c : List ℚ) (x : Fin d → ℝ) : ℝ :=
  offset + ∑ j : Fin d, (entry c j : ℝ) * x j

abbrev EndpointOK (d : Nat) (rs : List Row) (o : ℚ) (c : List ℚ)
    (sign target : ℚ) (p w : List ℚ) :=
  PointOK d rs p ∧ c.length = d ∧
  o + (∑ j : Fin d, entry c j * entry p j) = target ∧
  w.length = rs.length ∧ (∀ i : Fin rs.length, 0 ≤ entry w i) ∧
  (∀ j : Fin d, (∑ i : Fin rs.length, entry w i * coeff (rs.get i) j) = sign * entry c j) ∧
  (∑ i : Fin rs.length, entry w i * (rs.get i).bound) = sign * (target - o)

theorem endpoint_value {d rs o c sign target p w} (h : EndpointOK d rs o c sign target p w) :
    value d o c (fun j => (entry p j : ℝ)) = (target : ℝ) := by
  unfold value
  dsimp only
  exact_mod_cast h.2.2.1

theorem endpoint_bound {d rs o c sign target p w} (h : EndpointOK d rs o c sign target p w)
    {x} (hx : Fits d rs x) : (sign : ℝ) * value d o c x ≤ sign * (target : ℝ) := by
  obtain ⟨_,_,_,_,nonneg,cols,tight⟩ := h
  have mat (j : Fin d) :
      (∑ i : Fin rs.length, (entry w i : ℝ) * (coeff (rs.get i) j : ℝ)) =
          (sign : ℝ) * entry c j := by exact_mod_cast cols j
  have rhs : (∑ i : Fin rs.length, (entry w i : ℝ) * ((rs.get i).bound : ℝ)) =
      (sign : ℝ) * ((target : ℝ) - o) := by exact_mod_cast tight
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin rs.length) _ =>
      mul_le_mul_of_nonneg_left (hx i) (show (0:ℝ) ≤ entry w i by exact_mod_cast nonneg i))
  simp_rw [Finset.mul_sum, ← mul_assoc] at bound
  rw [Finset.sum_comm] at bound
  simp_rw [← Finset.sum_mul, mat, mul_assoc] at bound
  rw [← Finset.mul_sum, rhs] at bound
  unfold value
  linarith only [bound]

private theorem blend_dot {d : Nat} (a x y : Fin d → ℝ) (t : ℝ) :
    (∑ j, a j * ((1-t)*x j + t*y j)) = (1-t) * (∑ j, a j*x j) + t * (∑ j, a j*y j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem interpolate {d rs o c} {x y : Fin d → ℝ} (hx : Fits d rs x) (hy : Fits d rs y)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    Fits d rs (fun j => (1-t)*x j + t*y j) ∧
    value d o c (fun j => (1-t)*x j + t*y j) = (1-t)*value d o c x + t*value d o c y := by
  constructor
  · intro i
    rw [blend_dot]
    have a := mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr hi)
    have b := mul_le_mul_of_nonneg_left (hy i) lo
    linarith only [a,b]
  · unfold value
    rw [blend_dot]
    ring

theorem range_exact {d rs o c l u pl pu wl wu}
    (hl : EndpointOK d rs o c (-1) l pl wl) (hu : EndpointOK d rs o c 1 u pu wu) (y : ℝ) :
    (∃ x, Fits d rs x ∧ value d o c x = y) ↔ (l:ℝ) ≤ y ∧ y ≤ (u:ℝ) := by
  have low := endpoint_value hl
  have high := endpoint_value hu
  have left := point_sound hl.1
  have right := point_sound hu.1
  constructor
  · rintro ⟨x,hx,rfl⟩
    constructor
    · simpa using endpoint_bound hl hx
    · simpa using endpoint_bound hu hx
  · rintro ⟨hly,hyu⟩
    by_cases same : (l:ℝ) = u
    · exact ⟨_,left,low.trans (by linarith)⟩
    have pos : 0 < (u:ℝ)-l := sub_pos.mpr (lt_of_le_of_ne (hly.trans hyu) same)
    let t := (y-l)/((u:ℝ)-l)
    have ta : 0 ≤ t := div_nonneg (sub_nonneg.mpr hly) pos.le
    have tb : t ≤ 1 := (div_le_one pos).mpr (by linarith)
    obtain ⟨ok,val⟩ := interpolate (o := o) (c := c) left right ta tb
    refine ⟨_,ok,val.trans ?_⟩
    rw [low,high]
    dsimp [t]
    field_simp [ne_of_gt pos]
    <;> ring

/-- A list of closed components denotes their union over the reals. -/
abbrev Interval := ℚ × ℚ
def inside (y : ℝ) (p : Interval) : Prop := (p.1 : ℝ) ≤ y ∧ y ≤ (p.2 : ℝ)
def covers (y : ℝ) : List Interval → Prop
  | [] => False
  | p :: ps => inside y p ∨ covers y ps
theorem covers_iff_member (y : ℝ) (intervals : List Interval) :
    covers y intervals ↔ ∃ interval ∈ intervals, inside y interval := by
  induction intervals with
  | nil => simp [covers]
  | cons interval rest ih =>
    simp only [covers, ih, List.mem_cons]
    constructor
    · rintro (head | ⟨band, member, there⟩)
      · exact ⟨interval, Or.inl rfl, head⟩
      · exact ⟨band, Or.inr member, there⟩
    · rintro ⟨band, rfl | member, there⟩
      · exact Or.inl there
      · exact Or.inr ⟨band, member, there⟩

def insertRange (p : Interval) : List Interval → List Interval
  | [] => [p]
  | q :: qs =>
    if p.2 < q.1 then p :: q :: qs else
    if q.2 < p.1 then q :: insertRange p qs else
    insertRange (min p.1 q.1, max p.2 q.2) qs

private theorem joint (y : ℝ) (p q : Interval) (h : ¬p.2 < q.1) (k : ¬q.2 < p.1) :
    inside y (min p.1 q.1, max p.2 q.2) ↔ inside y p ∨ inside y q := by
  have hp : (q.1 : ℝ) ≤ p.2 := by exact_mod_cast le_of_not_gt h
  have hq : (p.1 : ℝ) ≤ q.2 := by exact_mod_cast le_of_not_gt k
  simp only [inside, Rat.cast_min, Rat.cast_max, min_le_iff, le_max_iff]
  grind

theorem covers_insert (y : ℝ) (p : Interval) (ps : List Interval) :
    covers y (insertRange p ps) ↔ inside y p ∨ covers y ps := by
  induction ps generalizing p with
  | nil => simp [insertRange, covers]
  | cons q qs ih =>
    simp only [insertRange]
    split
    · rfl
    · rename_i h
      split
      · simp only [covers, ih]; tauto
      · rename_i k
        rw [ih, joint y p q h k]
        simp only [covers]; tauto
def normalize : List Interval → List Interval
  | [] => []
  | p :: ps => insertRange p (normalize ps)
theorem covers_normalize (y : ℝ) (ps : List Interval) :
    covers y (normalize ps) ↔ covers y ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [normalize, covers_insert, ih, covers]

#print axioms covers_normalize
#print axioms endpoint_value
#print axioms endpoint_bound
#print axioms interpolate
#print axioms range_exact
end SciCert.Statistics.AffineProjection
