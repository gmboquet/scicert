import SciCert.UQ.AffineEventIntegral
import SciCert.UQ.TriangularReadingPrediction

/-! Exact rational integration of a fresh triangular reading probability.
The three squared positive parts of each CDF restrict an affine polynomial
to checked half-planes. The multiplying factors may be signed. -/
namespace SciCert.UQ.AffineTriangularPredictionIntegral

open MeasureTheory
open AffinePolygonMoments (Band Form triangles)
open AffineRegionBounds (domain realValue_continuous reverse_value shift_value)
open AffineTriangleFan (Region factorValue radial)
open AffineEventIntegral (strictPlan signed_integral signedValue)
open TriangularReadingPrediction (cdf cdf_formula probability probabilityQ probabilityQ_cast probability_continuous)

private def hingeIntegral (r : Region) (fs : List Form) (f : Form) : Option ℚ :=
  let plan := strictPlan r f
  if plan.valid then some (plan.evaluate r (f :: f :: fs) none) else none

private def cumulative (r : Region) (fs : List Form) (center : Form) (width cut : ℚ) : Option ℚ := do
  let offset := center.reverse.shift cut
  let left ← hingeIntegral r fs (offset.shift width)
  let middle ← hingeIntegral r fs offset
  let right ← hingeIntegral r fs (offset.shift (-width))
  return (left - 2*middle + right)/(2*width^2)

def integral (r : Region) (fs : List Form) (center : Form) (width : ℚ) (event : Band) : Option ℚ :=
  if r.verified && decide (0 < width ∧ event.1 ≤ event.2) then
    if event.1 = event.2 then some 0
    else if center.constant then some (probabilityQ width event.1 event.2 center.base * r.integral fs)
    else do return (← cumulative r fs center width event.2) - (← cumulative r fs center width event.1)
  else none

noncomputable section

private def square (x : ℝ) := (max 0 x)^2

private theorem cdf_square {w : ℝ} (hw : 0 < w) (x : ℝ) :
    cdf w x = (square (x+w) - 2*square x + square (x-w))/(2*w^2) := by
  rw [cdf_formula hw]
  by_cases a : x ≤ -w
  · have p : x+w ≤ 0 := by linarith
    have q : x ≤ 0 := by linarith
    have t : x-w ≤ 0 := by linarith
    simp [a,square,max_eq_left p,max_eq_left q,max_eq_left t]
  have p : 0 ≤ x+w := by linarith
  rw [if_neg a]
  by_cases b : x ≤ 0
  · have t : x-w ≤ 0 := by linarith
    simp only [if_pos b,square,max_eq_right p,max_eq_left b,max_eq_left t]
    ring
  have q : 0 ≤ x := le_of_not_ge b
  rw [if_neg b]
  by_cases c : x ≤ w
  · have t := sub_nonpos.mpr c
    simp only [if_pos c,square,max_eq_right p,max_eq_right q,max_eq_left t]
    field_simp [hw.ne'] <;> ring
  · have t : 0 ≤ x-w := sub_nonneg.mpr (le_of_not_ge c)
    simp only [if_neg c,square,max_eq_right p,max_eq_right q,max_eq_right t]
    field_simp [hw.ne'] <;> ring

private def weighted (fs : List Form) (f : Form) (x : Fin 2 → ℝ) := square (f.realValue x) * factorValue fs x

private theorem continuous_weight (r : Region) (base : r.verified = true) (fs : List Form)
    (g : (Fin 2 → ℝ) → ℝ) (hg : Continuous g) :
    IntegrableOn (fun x => g x * factorValue fs x) (domain r.rows) := by
  have factors : Continuous (factorValue fs) := by
    induction fs with
    | nil => exact continuous_const
    | cons f rest ih =>
      simpa only [factorValue,List.map_cons,List.prod_cons] using (realValue_continuous f).mul ih
  let tree := radial ((triangles r.vertices).filter (fun t => decide (t.det ≠ 0)))
  exact tree.integrable_sound r.rows _ base (hg.mul factors)

private theorem weighted_integrable (r : Region) (base : r.verified = true) (fs : List Form) (f : Form) :
    IntegrableOn (weighted fs f) (domain r.rows) :=
  continuous_weight r base fs _ ((continuous_const.max (realValue_continuous f)).pow 2)

theorem integrable_on (r : Region) (base : r.verified = true) (fs : List Form)
    (center : Form) (width : ℚ) (event : Band) (hw : 0 < width) :
    IntegrableOn (fun x => probability width event.1 event.2 (center.realValue x) * factorValue fs x)
      (domain r.rows) :=
  continuous_weight r base fs _ ((probability_continuous (by exact_mod_cast hw : 0 < (width : ℝ))
    (event.1 : ℝ) (event.2 : ℝ)).comp (realValue_continuous center))

private theorem hinge_sound (r : Region) (base : r.verified = true) (fs : List Form) (f : Form) {q : ℚ}
    (accepted : hingeIntegral r fs f = some q) :
    (q : ℝ) = ∫ x in domain r.rows, weighted fs f x := by
  by_cases valid : (strictPlan r f).valid = true
  · have eq : (strictPlan r f).evaluate r (f :: f :: fs) none = q := by
      simpa [hingeIntegral,valid] using accepted
    have integral := signed_integral r f (f :: fs) true base valid
    simp only [AffineEventIntegral.oriented, if_true] at integral
    rw [← eq, integral]
    apply integral_congr_ae
    filter_upwards [] with x
    change max 0 (f.realValue x) * (f.realValue x * factorValue fs x) =
      square (f.realValue x) * factorValue fs x
    by_cases pos : 0 ≤ f.realValue x
    · simp only [square,max_eq_right pos,pow_two,mul_assoc]
    · simp [square,max_eq_left (le_of_not_ge pos)]
  · simp [hingeIntegral,valid] at accepted

private theorem cumulative_sound (r : Region) (base : r.verified = true) (fs : List Form)
    (center : Form) (width cut : ℚ) (hw : 0 < width) {q : ℚ}
    (pass : cumulative r fs center width cut = some q) :
    let actual := fun x => cdf width ((cut : ℝ) - center.realValue x) * factorValue fs x
    IntegrableOn actual (domain r.rows) ∧ (q : ℝ) = ∫ x in domain r.rows, actual x := by
  let offset := center.reverse.shift cut
  let l := weighted fs (offset.shift width)
  let m := weighted fs offset
  let u := weighted fs (offset.shift (-width))
  obtain ⟨a,ha,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨b,hb,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨c,hc,finish⟩ := Option.bind_eq_some_iff.mp next
  have result : (a-2*b+c)/(2*width^2) = q := Option.some.inj finish
  have il : IntegrableOn l (domain r.rows) := weighted_integrable r base fs _
  have im : IntegrableOn m (domain r.rows) := weighted_integrable r base fs _
  have iu : IntegrableOn u (domain r.rows) := weighted_integrable r base fs _
  have el : (a : ℝ) = ∫ x in domain r.rows, l x := hinge_sound r base fs _ ha
  have em : (b : ℝ) = ∫ x in domain r.rows, m x := hinge_sound r base fs _ hb
  have eu : (c : ℝ) = ∫ x in domain r.rows, u x := hinge_sound r base fs _ hc
  have weights : (fun x => cdf width ((cut : ℝ) - center.realValue x) * factorValue fs x) =
      fun x => (l x - 2*m x + u x)/(2*(width:ℝ)^2) := by
    funext x
    have offsetValue : offset.realValue x = (cut : ℝ) - center.realValue x := by
      simp only [offset,shift_value,reverse_value]
      ring
    have shifted (d : ℚ) : (offset.shift d).realValue x = ((cut : ℝ) - center.realValue x) + (d : ℝ) := by
      rw [shift_value,offsetValue]
    rw [cdf_square (by exact_mod_cast hw)]
    simp only [l,m,u,weighted,shifted,offsetValue,Rat.cast_neg,sub_eq_add_neg]
    ring
  dsimp only
  rw [weights]
  refine ⟨((il.sub (im.const_mul 2)).add iu).div_const _,?_⟩
  have sum := integral_add (il.sub (im.const_mul 2)) iu
  change (∫ x in domain r.rows, l x - 2 * m x + u x) = _ at sum
  have difference := integral_sub il (im.const_mul 2)
  change (∫ x in domain r.rows, l x - 2 * m x) = _ at difference
  rw [integral_div, sum]
  simp only [Pi.sub_apply]
  rw [difference, integral_const_mul, ← result]
  push_cast
  rw [el,em,eu]

theorem integral_sound (r : Region) (fs : List Form) (center : Form) (width : ℚ) (event : Band)
    {q : ℚ} (accepted : integral r fs center width event = some q) (hw : 0 < width) (ordered : event.1 ≤ event.2) :
    (q : ℝ) = ∫ x in domain r.rows,
      probability width event.1 event.2 (center.realValue x) * factorValue fs x := by
  by_cases base : r.verified = true
  · by_cases point : event.1 = event.2
    · have zero : (0 : ℚ) = q := by simpa [integral,base,hw,ordered,point] using accepted
      simp [← zero,point]
    by_cases fixed : center.constant = true
    · have value : probabilityQ width event.1 event.2 center.base * r.integral fs = q := by
        simpa [integral,base,hw,ordered,point,fixed] using accepted
      have coordinates : center.first = 0 ∧ center.second = 0 := by simpa [Form.constant] using fixed
      have atCenter (x : Fin 2 → ℝ) : center.realValue x = (center.base : ℝ) := by
        simp [Form.realValue,coordinates.1,coordinates.2]
      simp only [← value,Rat.cast_mul,probabilityQ_cast hw,atCenter,integral_const_mul,Region.integral_sound base fs]
    have valid : (do return (← cumulative r fs center width event.2) - (← cumulative r fs center width event.1)) =
        some q := by simpa [integral,base,hw,ordered,point,fixed] using accepted
    obtain ⟨b,hb,next⟩ := Option.bind_eq_some_iff.mp valid
    obtain ⟨a,ha,finish⟩ := Option.bind_eq_some_iff.mp next
    have eq : b-a = q := Option.some.inj finish
    obtain ⟨ib,eb⟩ := cumulative_sound r base fs center width event.2 hw hb
    obtain ⟨ia,ea⟩ := cumulative_sound r base fs center width event.1 hw ha
    simp only [probability,sub_mul,integral_sub ib ia,← eq,Rat.cast_sub,eb,ea]
  · simp [integral,base] at accepted

#print axioms integral_sound
end
end SciCert.UQ.AffineTriangularPredictionIntegral
