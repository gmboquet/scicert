import SciCert.UQ.AffineRegionBounds
import SciCert.UQ.TriangularHistoryEnvelope

/-! Exact affine pieces of the lower and upper triangular densities. The
closed branch descriptions are used for polygon integration. Adjacent
pieces share only a null line unless the input is constant, in which case
the density is represented by a single constant piece. -/
namespace SciCert.UQ.AffineTriangularDensity

open AffinePolygonMoments AffineRegionBounds TriangularHistoryEnvelope
open SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped BigOperators

abbrev Piece := Form × List Form

private def ramp (f : Form) (width start stop : ℚ) : Piece :=
  let high := f.reverse.shift stop
  (high.scale (1 / width^2),[f.shift (-start),high])

private def plateau (f : Form) (width start : ℚ) : Piece :=
  (⟨width / width^2,0,0⟩,[f.reverse.shift start,f.shift start])

def pieces (residual : Form) (width radius : ℚ) (upper : Bool) : List Piece :=
  let start := if upper then radius else 0
  let stop := if upper then width + radius else width - radius
  if stop ≤ 0 then [] else
  if residual.constant then
    let density := min width (max 0 (stop - |residual.base|)) / width^2
    if density = 0 then [] else [(⟨density,0,0⟩,[])]
  else
    (if start = 0 then [] else [plateau residual width start]) ++
    [ramp residual width start stop, ramp residual.reverse width start stop]

noncomputable section
open Classical

def weight (branch : Piece) (x : Coordinates 2) : ℝ :=
  if x ∈ domain branch.2 then branch.1.realValue x else 0

private theorem ramp_weight (f : Form) (w a b : ℚ) (x : Coordinates 2) :
    weight (ramp f w a b) x =
      if (a : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (b : ℝ) then
        ((b : ℝ) - f.realValue x) / (w : ℝ)^2 else 0 := by
  have included : x ∈ domain [(f.shift (-a)),(f.reverse.shift b)] ↔
      (a : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (b : ℝ) := by
    simp only [mem_domain, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff,
      and_true, shift_value, reverse_value, Rat.cast_neg]
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith
  simp only [weight, ramp, included]
  split
  · rw [scale_value, shift_value, reverse_value, Rat.cast_div,Rat.cast_one,Rat.cast_pow]
    ring
  · rfl

private theorem plateau_weight (f : Form) (w a : ℚ) (x : Coordinates 2) :
    weight (plateau f w a) x =
      if |f.realValue x| ≤ (a : ℝ) then (w : ℝ) / (w : ℝ)^2 else 0 := by
  have included : x ∈ domain [f.reverse.shift a,f.shift a] ↔ |f.realValue x| ≤ (a : ℝ) := by
    simp only [mem_domain, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff,
      and_true, shift_value, reverse_value, abs_le]
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith
  simp only [weight, plateau, included]
  split
  · simp [Form.realValue,Rat.cast_div,Rat.cast_pow]
  · rfl

/-- Every retained branch factor is nonnegative on its own guards. This
also covers the plateau and constant-response branches. -/
theorem piece_nonnegative (f : Form) (w r : ℚ) (width : 0 < w) (upper : Bool)
    {p : Piece} (selected : p ∈ pieces f w r upper)
    {x : Coordinates 2} (inside : x ∈ domain p.2) : 0 ≤ p.1.realValue x := by
  let a : ℚ := if upper then r else 0
  let b : ℚ := if upper then w+r else w-r
  have rampNonneg (g : Form) (accepted : x ∈ domain (ramp g w a b).2) :
      0 ≤ (ramp g w a b).1.realValue x := by
    have high := (mem_domain _ x).mp accepted (g.reverse.shift b) (by simp [ramp])
    simp only [ramp, scale_value, Rat.cast_div, Rat.cast_one, Rat.cast_pow]
    exact mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) high
  have plateauNonneg : 0 ≤ (plateau f w a).1.realValue x := by
    have nonnegative : 0 ≤ w / w^2 := div_nonneg width.le (sq_nonneg _)
    have cast : (0 : ℝ) ≤ ((w / w^2 : ℚ) : ℝ) := by exact_mod_cast nonnegative
    simpa only [plateau, Form.realValue, Rat.cast_zero, zero_mul, add_zero] using cast
  by_cases small : b ≤ 0
  · have idle : pieces f w r upper = [] := by unfold pieces; exact if_pos small
    simp [idle] at selected
  by_cases constant : f.constant = true
  · let mass := min w (max 0 (b - |f.base|)) / w^2
    have decoded : pieces f w r upper = if mass = 0 then [] else [(⟨mass,0,0⟩,[])] := by
      unfold pieces
      change (if b ≤ 0 then [] else if f.constant then _ else _) = _
      rw [if_neg small, if_pos constant]
    by_cases zero : mass = 0
    · simp [decoded, zero] at selected
    · have same : p = (⟨mass,0,0⟩,[]) := by simpa [decoded, zero] using selected
      subst p
      have nonnegative : 0 ≤ mass := div_nonneg (le_min width.le (le_max_left _ _)) (sq_nonneg _)
      have cast : (0 : ℝ) ≤ (mass : ℝ) := by exact_mod_cast nonnegative
      simpa only [Form.realValue, Rat.cast_zero, zero_mul, add_zero] using cast
  · have decoded : pieces f w r upper =
        (if a = 0 then [] else [plateau f w a]) ++ [ramp f w a b, ramp f.reverse w a b] := by
      unfold pieces
      change (if b ≤ 0 then [] else if f.constant then _ else _) = _
      rw [if_neg small, if_neg constant]
    rw [decoded] at selected
    rcases List.mem_append.mp selected with plateauCase | rampCase
    · by_cases zero : a = 0
      · simp [zero] at plateauCase
      · have same : p = plateau f w a := by simpa [zero] using plateauCase
        subst p
        exact plateauNonneg
    · have variant : p = ramp f w a b ∨ p = ramp f.reverse w a b := by simpa using rampCase
      rcases variant with rfl | rfl
      · exact rampNonneg f inside
      · exact rampNonneg f.reverse inside

private theorem two_ramps (u w a b : ℝ) (start : 0 ≤ a) (notLeft : u ≠ -a) (notRight : u ≠ a) :
    (if a ≤ u ∧ u ≤ b then (b-u)/w^2 else 0) +
    (if a ≤ -u ∧ -u ≤ b then (b - (-u))/w^2 else 0) =
    (if a ≤ |u| ∧ |u| ≤ b then (b-|u|)/w^2 else 0) := by
  by_cases sign : 0 ≤ u
  · have no : ¬a ≤ -u := by
      intro h
      exact notLeft (by linarith)
    simp [abs_of_nonneg sign, no]
  · have nonpos : u ≤ 0 := le_of_not_ge sign
    have no : ¬a ≤ u := by linarith
    simp [abs_of_nonpos nonpos, no]

private theorem constant_density (w r u : ℝ) (width : 0 < w) (radius : 0 ≤ r) (upper : Bool) :
    min w (max 0 ((if upper then w+r else w-r) - |u|)) / w^2 =
      kernel w (if upper then max 0 (|u|-r) else |u|+r) := by
  cases upper
  · have within : max 0 (w-r-|u|) ≤ w :=
      max_le width.le (by linarith [abs_nonneg u])
    simp only [Bool.false_eq_true, if_false, min_eq_right within, kernel]
    rw [show w-r-|u| = w-(|u|+r) by ring]
  · by_cases near : |u| ≤ r
    · have left : w ≤ max 0 (w+r-|u|) := le_max_of_le_right (by linarith)
      simp [kernel,min_eq_left left,max_eq_left (sub_nonpos.mpr near),max_eq_right width.le]
    · have far : r ≤ |u| := le_of_not_ge near
      have within : max 0 (w+r-|u|) ≤ w := max_le width.le (by linarith)
      simp only [if_true,min_eq_right within,kernel,max_eq_right (sub_nonneg.mpr far)]
      rw [show w+r-|u| = w-(|u|-r) by ring]

private theorem sloped_density (w r u : ℝ) (width : 0 < w) (radius : 0 ≤ r) (upper : Bool) :
    let start := if upper then r else 0
    let stop := if upper then w+r else w-r
    0 < stop → |u| ≠ start →
    (if start = 0 then 0 else if |u| ≤ start then w/w^2 else 0) +
    (if start ≤ |u| ∧ |u| ≤ stop then (stop-|u|)/w^2 else 0) =
      kernel w (if upper then max 0 (|u|-r) else |u|+r) := by
  dsimp only
  cases upper with
  | false =>
    intro _ _
    by_cases within : |u| ≤ w-r
    · have valid : 0 ≤ w-(|u|+r) := by linarith
      simp [kernel, abs_nonneg, within, max_eq_right valid, sub_sub]
      <;> ring
    · have invalid : w-(|u|+r) ≤ 0 := by linarith
      simp [kernel, within, max_eq_left invalid]
  | true =>
    intro _ off
    by_cases inside : |u| ≤ r
    · have strict : |u| < r := lt_of_le_of_ne inside off
      have rpos : 0 < r := (abs_nonneg u).trans_lt strict
      simp [kernel, ne_of_gt rpos, inside, not_le.mpr strict, max_eq_left (sub_nonpos.mpr inside),
        max_eq_right width.le]
    · have far : r ≤ |u| := le_of_not_ge inside
      by_cases within : |u| ≤ w+r
      · have valid : 0 ≤ w-(|u|-r) := by linarith
        simp [kernel, inside, far, within, max_eq_right (sub_nonneg.mpr far), max_eq_right valid]
        <;> ring
      · have invalid : w-(|u|-r) ≤ 0 := by linarith
        simp [kernel, inside, within, max_eq_right (sub_nonneg.mpr far), max_eq_left invalid]

/-- The actual affine branch list denotes the desired density almost everywhere.
Both envelope proofs concern one common real nuisance point. -/
theorem pieces_envelope (f : Form) (w r : ℚ) (width : 0 < w) (radius : 0 ≤ r) (upper : Bool) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
      ((pieces f w r upper).map (fun branch => weight branch x)).sum =
        kernel (w : ℝ) (if upper then max 0 (|f.realValue x|-(r : ℝ)) else |f.realValue x|+(r : ℝ)) := by
  let a : ℚ := if upper then r else 0
  let b : ℚ := if upper then w+r else w-r
  have W : (0 : ℝ) < (w : ℝ) := by exact_mod_cast width
  have R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast radius
  have A : (0 : ℝ) ≤ (a : ℝ) := by cases upper <;> simp [a,R]
  by_cases small : b ≤ 0
  · have side : upper = false := by cases upper <;> simp_all [b]; linarith
    subst upper
    have inactive : w-r ≤ 0 := by simpa [b] using small
    have zero : (w : ℝ) - (r : ℝ) ≤ 0 := by exact_mod_cast inactive
    filter_upwards [] with x
    have outside : (w : ℝ) - (|f.realValue x|+(r : ℝ)) ≤ 0 := by linarith [abs_nonneg (f.realValue x)]
    simp [pieces,inactive,kernel,max_eq_left outside]
  have positive : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_not_ge small)
  by_cases const : f.constant = true
  · obtain ⟨first,second⟩ : f.first = 0 ∧ f.second = 0 := by
      simpa only [Form.constant,Bool.and_eq_true,beq_iff_eq] using const
    filter_upwards [] with x
    have evaluate : f.realValue x = (f.base : ℝ) := by simp [Form.realValue,first,second]
    let density := min w (max 0 (b - |f.base|)) / w^2
    have decoded : pieces f w r upper = if density = 0 then [] else [(⟨density,0,0⟩,[])] := by
      unfold pieces
      change (if b ≤ 0 then [] else if f.constant then _ else _) = _
      rw [if_neg small, if_pos const]
    have numeric : ((pieces f w r upper).map (fun branch => weight branch x)).sum = (density : ℝ) := by
      rw [decoded]
      by_cases zero : density = 0
      · simp [zero]
      · simp [zero,weight,domain,Form.realValue]
    rw [numeric,evaluate]
    have exact := constant_density (w : ℝ) (r : ℝ) (f.base : ℝ) W R upper
    cases upper <;> simpa [density,b,Rat.cast_min,Rat.cast_max,Rat.cast_sub,Rat.cast_add,
      Rat.cast_pow,Rat.cast_div,Rat.cast_abs] using exact
  have vary : nonconstant f = true := by
    by_cases first : f.first = 0 <;> by_cases second : f.second = 0 <;>
      simp_all [nonconstant,Form.constant]
  filter_upwards [avoids_level f a vary,avoids_level f (-a) vary] with x h₁ h₂
  have h₂' : f.realValue x ≠ -(a : ℝ) := by simpa only [Rat.cast_neg] using h₂
  have off : |f.realValue x| ≠ (a : ℝ) := by
    intro same
    by_cases nonnegative : 0 ≤ f.realValue x
    · exact h₁ (by simpa [abs_of_nonneg nonnegative] using same)
    · have negative := le_of_not_ge nonnegative
      rw [abs_of_nonpos negative] at same
      exact h₂' (by linarith)
  have decoded : pieces f w r upper =
      (if a = 0 then [] else [plateau f w a]) ++ [ramp f w a b,ramp f.reverse w a b] := by
    unfold pieces
    change (if b ≤ 0 then [] else if f.constant then _ else _) = _
    rw [if_neg small, if_neg const]
  have sumPieces :
      ((pieces f w r upper).map (fun branch => weight branch x)).sum =
        (if (a : ℝ) = 0 then 0 else
          if |f.realValue x| ≤ (a : ℝ) then (w : ℝ)/(w : ℝ)^2 else 0) +
          (if (a : ℝ) ≤ |f.realValue x| ∧ |f.realValue x| ≤ (b : ℝ) then
            ((b : ℝ)-|f.realValue x|)/(w : ℝ)^2 else 0) := by
    have ramps := two_ramps (f.realValue x) (w : ℝ) (a : ℝ) (b : ℝ) A h₂' h₁
    by_cases zero : a = 0
    · simpa [decoded,zero,ramp_weight,reverse_value] using ramps
    · have realNonzero : (a : ℝ) ≠ 0 := by exact_mod_cast zero
      simpa [decoded,zero,realNonzero,plateau_weight,ramp_weight,reverse_value,add_assoc]
        using congrArg (fun n => weight (plateau f w a) x + n) ramps
  rw [sumPieces]
  cases upper
  · simpa [a,b,Rat.cast_sub] using
      sloped_density (w : ℝ) (r : ℝ) (f.realValue x) W R false
        (by simpa [b,Rat.cast_sub] using positive) (by simpa [a] using off)
  · simpa [a,b,Rat.cast_add] using
      sloped_density (w : ℝ) (r : ℝ) (f.realValue x) W R true
        (by simpa [b,Rat.cast_add] using positive) (by simpa [a] using off)

/-- All fitted instruments use the same point. The product of their exact
piecewise densities is the joint triangular envelope under the adopted law. -/
theorem joint_envelope {ι : Type*} [Fintype ι] (residual : ι → Form) (w r : ι → ℚ)
    (width : ∀ i, 0 < w i) (radius : ∀ i, 0 ≤ r i) (upper : Bool) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
      (∏ i, ((pieces (residual i) (w i) (r i) upper).map fun p => weight p x).sum) =
      ∏ i, kernel (w i : ℝ) (if upper then max 0 (|(residual i).realValue x|-(r i : ℝ))
                            else |(residual i).realValue x|+(r i : ℝ)) := by
  have all := ae_all_iff.mpr (fun i => pieces_envelope (residual i) (w i) (r i) (width i) (radius i) upper)
  filter_upwards [all] with x hx
  exact Finset.prod_congr rfl (fun i _ => hx i)

#print axioms pieces_envelope
#print axioms joint_envelope
#print axioms piece_nonnegative
end
end SciCert.UQ.AffineTriangularDensity
