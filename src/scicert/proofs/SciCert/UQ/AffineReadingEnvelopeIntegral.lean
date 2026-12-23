import SciCert.UQ.AffineTriangularPredictionIntegral

/-! Sharp conditional probability envelopes for a future triangular reading
whose calibrated center lies within a fixed radius of an affine response. -/
namespace SciCert.UQ.AffineReadingEnvelopeIntegral

open Set MeasureTheory
open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain domain_cons domain_closed nonconstant realValue_continuous shift_value reverse_value)
open AffineTriangleFan (Region factorValue)
open TriangularReadingPrediction (probability)

private abbrev X := Fin 2 → ℝ

private inductive Center where
  | shift (amount : ℚ)
  | fixed (center : ℚ)

private inductive Plan where
  | leaf (center : Center)
  | branch (cut : ℚ) (left right : Plan)

private def midpoint (event : Band) : ℚ := (event.1 + event.2) / 2

private def plan (radius : ℚ) (event : Band) (upper : Bool) : Plan :=
  if radius = 0 then .leaf (.shift 0)
  else if upper then
    .branch (midpoint event - radius) (.leaf (.shift radius))
      (.branch (midpoint event + radius) (.leaf (.fixed (midpoint event))) (.leaf (.shift (-radius))))
  else .branch (midpoint event) (.leaf (.shift (-radius))) (.leaf (.shift radius))

private def Center.affine (f : Form) : Center → Form
  | .shift q => f.shift q
  | .fixed q => ⟨q,0,0⟩

private def below (r : Region) (f : Form) (q : ℚ) := r.clip (f.reverse.shift q)
private def above (r : Region) (f : Form) (q : ℚ) := r.clip (f.shift (-q))

private def compute (fs : List Form) (f : Form) (width : ℚ) (event : Band) : Plan → Region → Option ℚ
  | .leaf k, r => AffineTriangularPredictionIntegral.integral r fs (k.affine f) width event
  | .branch cut left right, r =>
    if nonconstant f then do
      let a ← compute fs f width event left (below r f cut)
      let b ← compute fs f width event right (above r f cut)
      return a+b
    else if f.base ≤ cut then compute fs f width event left r else compute fs f width event right r

/-- Integrate the pointwise extremum across the original likelihood polygon.
A constant affine form selects one branch even when its value is a cut. -/
def integral (r : Region) (fs : List Form) (nominal : Form) (radius width : ℚ) (event : Band)
    (upper : Bool) : Option ℚ := do
  guard (r.verified && decide (0 ≤ radius ∧ 0 < width ∧ event.1 ≤ event.2))
  compute fs nominal width event (plan radius event upper) r

noncomputable section

private def Center.value : Center → ℝ → ℝ
  | .shift c, y => y+c
  | .fixed c, _ => c

private def Plan.center : Plan → ℝ → ℝ
  | .leaf k, y => k.value y
  | .branch q left right, y => if y ≤ (q : ℝ) then left.center y else right.center y

def envelope (radius width : ℚ) (event : Band) (upper : Bool) (nominal : ℝ) : ℝ :=
  probability width event.1 event.2 ((plan radius event upper).center nominal)

private theorem Plan.measurable (p : Plan) : Measurable p.center := by
  induction p with
  | leaf k => cases k with
    | shift c => exact measurable_id.add measurable_const
    | fixed c => exact measurable_const
  | branch cut left right hl hr => exact Measurable.ite (measurableSet_le measurable_id measurable_const) hl hr

theorem envelope_measurable (radius width : ℚ) (event : Band) (upper : Bool) (hw : 0 < width) :
    Measurable (envelope radius width event upper) :=
  (TriangularReadingPrediction.probability_continuous (by exact_mod_cast hw : 0 < (width : ℝ)) _ _).measurable.comp
    (plan radius event upper).measurable

theorem envelope_mem_unit (radius width : ℚ) (event : Band) (upper : Bool) (hw : 0 < width)
    (ordered : event.1 ≤ event.2) (nominal : ℝ) :
    0 ≤ envelope radius width event upper nominal ∧ envelope radius width event upper nominal ≤ 1 :=
  TriangularReadingPrediction.probability_mem_unit (by exact_mod_cast hw) (by exact_mod_cast ordered) _

private theorem reflection (w lo hi y : ℝ) :
    probability w lo hi (lo+hi-y) = probability w lo hi y := by
  let d := TriangularReadingPrediction.density w
  have cd : Continuous d := by
    unfold d TriangularReadingPrediction.density TriangularHistoryEnvelope.kernel
    fun_prop
  have interval (v : ℝ) : probability w lo hi v = ∫ u in (lo-v)..(hi-v), d u := by
    unfold probability TriangularReadingPrediction.cdf
    exact intervalIntegral.integral_interval_sub_left (cd.intervalIntegrable (-w) (hi-v))
      (cd.intervalIntegrable (-w) (lo-v))
  rw [interval (lo+hi-y),interval y,show lo-(lo+hi-y) = -(hi-y) by ring,show hi-(lo+hi-y) = -(lo-y) by ring,
    ← intervalIntegral.integral_comp_neg d]
  simp only [d,TriangularReadingPrediction.density,abs_neg]

/-- Every admissible center attains a probability between these two values.
The far endpoint for the lower envelope follows from both symmetry and
monotonicity on each side of the interval midpoint. -/
theorem encloses (radius width : ℚ) (event : Band) (hr : 0 ≤ radius) (hw : 0 < width)
    (ordered : event.1 ≤ event.2) (nominal actual : ℝ) (error : |actual - nominal| ≤ (radius : ℝ)) :
    envelope radius width event false nominal ≤ probability width event.1 event.2 actual ∧
      probability width event.1 event.2 actual ≤ envelope radius width event true nominal := by
  let δ := (radius : ℝ)
  let m := ((event.1 : ℝ) + (event.2 : ℝ)) / 2
  let H := probability (width : ℝ) (event.1 : ℝ) (event.2 : ℝ)
  have hm : (midpoint event : ℝ) = m := by simp [midpoint,m]
  have nonneg : 0 ≤ δ := by
    dsimp only [δ]
    exact_mod_cast hr
  have dist := abs_le.mp error
  have lo : nominal - δ ≤ actual := by dsimp only [δ]; linarith [dist.1]
  have hi : actual ≤ nominal + δ := by dsimp only [δ]; linarith [dist.2]
  have h := TriangularReadingPrediction.shape (w := (width : ℝ)) (lo := (event.1 : ℝ)) (hi := (event.2 : ℝ))
    (by exact_mod_cast hw) (by exact_mod_cast ordered)
  have left {x y : ℝ} (hx : x ≤ m) (hy : y ≤ m) (xy : x ≤ y) : H x ≤ H y := h.1 hx hy xy
  have right {x y : ℝ} (hx : m ≤ x) (hy : m ≤ y) (xy : x ≤ y) : H y ≤ H x := h.2 hx hy xy
  have reflect (y : ℝ) : H (2*m-y) = H y := by
    have mid : 2*m = (event.1 : ℝ) + event.2 := by dsimp [m]; ring
    rw [mid]
    exact reflection _ _ _ _
  by_cases zero : radius = 0
  · subst radius
    have flat : |actual - nominal| ≤ 0 := by simpa using error
    have same : actual = nominal := sub_eq_zero.mp (abs_nonpos_iff.mp flat)
    simp [envelope,plan,Plan.center,Center.value,same]
  have lower : envelope radius width event false nominal =
      (if nominal ≤ m then H (nominal-δ) else H (nominal+δ)) := by
    by_cases side : nominal ≤ m <;>
      simp only [envelope,plan,if_neg zero,Bool.false_eq_true,if_false,Plan.center,Center.value,hm,side,if_true] <;>
      simp [δ,H,sub_eq_add_neg]
  have upper : envelope radius width event true nominal =
      (if nominal ≤ m-δ then H (nominal+δ) else if nominal ≤ m+δ then H m else H (nominal-δ)) := by
    have lowCut : ((midpoint event-radius : ℚ) : ℝ) = m-δ := by simp only [Rat.cast_sub,hm,δ]
    have highCut : ((midpoint event+radius : ℚ) : ℝ) = m+δ := by simp only [Rat.cast_add,hm,δ]
    by_cases low : nominal ≤ m-δ <;> by_cases high : nominal ≤ m+δ <;>
      simp only [envelope,plan,if_neg zero,if_pos rfl,if_true,Plan.center,Center.value,lowCut,highCut,hm,
        low,high,if_false] <;> simp [H,δ,sub_eq_add_neg]
  rw [lower,upper]
  change (if nominal ≤ m then H (nominal-δ) else H (nominal+δ)) ≤ H actual ∧ _
  constructor
  · split
    · rename_i before
      by_cases side : actual ≤ m
      · exact left (by linarith) side lo
      · rw [← reflect actual]
        exact left (by linarith) (by linarith) (by linarith)
    · rename_i after
      by_cases side : m ≤ actual
      · exact right side (by linarith) hi
      · rw [← reflect actual]
        exact right (by linarith) (by linarith) (by linarith)
  · split
    · rename_i before
      exact left (by linarith) (by linarith) hi
    · rename_i later
      split
      · by_cases side : actual ≤ m
        · exact left side le_rfl side
        · exact right le_rfl (by linarith) (by linarith)
      · rename_i after
        exact right (by linarith) (by linarith) lo

@[simp] theorem envelope_zero (width : ℚ) (event : Band) (upper : Bool) (y : ℝ) :
    envelope 0 width event upper y = probability width event.1 event.2 y := by
  simp [envelope,plan,Plan.center,Center.value]

/-- The reported pointwise extremum is attained by an allowed calibrated
center even when a reading threshold or a clipping plane is met exactly. -/
theorem envelope_attained (radius width : ℚ) (event : Band) (upper : Bool) (hr : 0 ≤ radius) (y : ℝ) :
    ∃ actual : ℝ, |actual-y| ≤ (radius : ℝ) ∧
      probability width event.1 event.2 actual = envelope radius width event upper y := by
  refine ⟨(plan radius event upper).center y,?_,rfl⟩
  have rad : 0 ≤ (radius : ℝ) := by exact_mod_cast hr
  by_cases zero : radius = 0
  · simp [zero,plan,Plan.center,Center.value]
  apply abs_le.mpr
  cases upper <;>
    simp only [plan,if_neg zero,if_pos rfl,Bool.false_eq_true,if_false,if_true,Plan.center,Center.value,
      Rat.cast_sub,Rat.cast_add,Rat.cast_neg] <;>
    split_ifs <;> constructor <;> linarith

private theorem center_value (k : Center) (f : Form) (x : X) : (k.affine f).realValue x = k.value (f.realValue x) := by
  cases k with
  | shift c => exact shift_value _ _ _
  | fixed c => simp [Center.affine,Center.value,Form.realValue]

private theorem below_domain (r : Region) (f : Form) (cut : ℚ) :
    domain (below r f cut).rows = domain r.rows ∩ {x | f.realValue x ≤ (cut : ℝ)} := by
  change domain (f.reverse.shift cut :: r.rows) = _
  rw [domain_cons]
  ext x
  apply and_congr_right
  intro _
  change 0 ≤ (f.reverse.shift cut).realValue x ↔ f.realValue x ≤ (cut : ℝ)
  rw [shift_value,reverse_value]
  constructor <;> intro bound <;> linarith

private theorem above_domain (r : Region) (f : Form) (cut : ℚ) :
    domain (above r f cut).rows = domain r.rows ∩ {x | (cut : ℝ) ≤ f.realValue x} := by
  change domain (f.shift (-cut) :: r.rows) = _
  rw [domain_cons]
  ext x
  apply and_congr_right
  intro _
  change 0 ≤ (f.shift (-cut)).realValue x ↔ (cut : ℝ) ≤ f.realValue x
  rw [shift_value,Rat.cast_neg]
  constructor <;> intro bound <;> linarith

private theorem split_integral (r : Region) (f : Form) (cut : ℚ) (vary : nonconstant f = true)
    (left right : X → ℝ) (li : IntegrableOn left (domain r.rows)) (ri : IntegrableOn right (domain r.rows)) :
    (∫ x in domain r.rows, if f.realValue x ≤ (cut : ℝ) then left x else right x) =
      (∫ x in domain (below r f cut).rows, left x) + ∫ x in domain (above r f cut).rows, right x := by
  classical
  let A : Set X := {x | f.realValue x ≤ (cut : ℝ)}
  let D := domain r.rows
  have hm : MeasurableSet A := (isClosed_le (realValue_continuous f) continuous_const).measurableSet
  have lc : A ∩ D = domain (below r f cut).rows := by
    rw [below_domain]
    exact inter_comm _ _
  have rc : (Aᶜ ∩ D : Set X) =ᵐ[volume] domain (above r f cut).rows := by
    rw [above_domain]
    filter_upwards [AffineRegionBounds.avoids_level f cut vary] with x ne
    apply propext
    change (¬ f.realValue x ≤ (cut : ℝ)) ∧ x ∈ D ↔ x ∈ D ∧ (cut : ℝ) ≤ f.realValue x
    constructor
    · rintro ⟨outside,member⟩
      exact ⟨member,(lt_of_not_ge outside).le⟩
    · rintro ⟨member,bound⟩
      exact ⟨not_le.mpr (lt_of_le_of_ne bound ne.symm),member⟩
  have leftInt : Integrable left (volume.restrict D) := li
  have rightInt : Integrable right (volume.restrict D) := ri
  have joined := integral_piecewise (μ := volume.restrict D) (f := left) (g := right) hm
    leftInt.integrableOn rightInt.integrableOn
  rw [Measure.restrict_restrict hm,Measure.restrict_restrict hm.compl,lc,setIntegral_congr_set (f := right) rc] at joined
  exact joined

private def Plan.weight (p : Plan) (fs : List Form) (f : Form) (width : ℚ) (event : Band) (x : X) : ℝ :=
  probability width event.1 event.2 (p.center (f.realValue x)) * factorValue fs x

private theorem Plan.integrable (p : Plan) (fs : List Form) (f : Form) (r : Region) (width : ℚ) (event : Band)
    (hw : 0 < width) (ordered : event.1 ≤ event.2) (poly : IntegrableOn (factorValue fs) (domain r.rows)) :
    IntegrableOn (p.weight fs f width event) (domain r.rows) := by
  have pos : 0 < (width : ℝ) := by exact_mod_cast hw
  have ord : (event.1 : ℝ) ≤ (event.2 : ℝ) := by exact_mod_cast ordered
  let prob := fun x : X => probability width event.1 event.2 (p.center (f.realValue x))
  have hm : Measurable prob := ((TriangularReadingPrediction.probability_continuous pos _ _).measurable.comp p.measurable).comp
    (realValue_continuous f).measurable
  have integrable : Integrable (factorValue fs) (volume.restrict (domain r.rows)) := poly
  apply integrable.mono (hm.aestronglyMeasurable.mul integrable.aestronglyMeasurable)
  filter_upwards [] with x
  have bound : 0 ≤ prob x ∧ prob x ≤ 1 := TriangularReadingPrediction.probability_mem_unit pos ord _
  change ‖prob x * factorValue fs x‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (prob x),abs_of_nonneg bound.1]
  exact mul_le_of_le_one_left (norm_nonneg _) bound.2

/-- The envelope is integrable against any integrable polygon factor product. -/
theorem integrable_on (r : Region) (fs : List Form) (nominal : Form) (radius width : ℚ)
    (event : Band) (upper : Bool) (hw : 0 < width) (ordered : event.1 ≤ event.2)
    (poly : IntegrableOn (factorValue fs) (domain r.rows)) :
    IntegrableOn (fun x => envelope radius width event upper (nominal.realValue x) * factorValue fs x) (domain r.rows) :=
  (plan radius event upper).integrable fs nominal r width event hw ordered poly

private theorem compute_sound (p : Plan) (r : Region) (fs : List Form) (f : Form) (width : ℚ) (event : Band)
    (hw : 0 < width) (ordered : event.1 ≤ event.2) (poly : IntegrableOn (factorValue fs) (domain r.rows))
    {q : ℚ} (accepted : compute fs f width event p r = some q) :
    (q : ℝ) = ∫ x in domain r.rows, p.weight fs f width event x := by
  induction p generalizing r q with
  | leaf k =>
    have h := AffineTriangularPredictionIntegral.integral_sound r fs (k.affine f) width event accepted hw ordered
    simpa only [Plan.weight,Plan.center,center_value] using h
  | branch cut left right il ir =>
    by_cases varies : nonconstant f = true
    · have run : (do
        let a ← compute fs f width event left (below r f cut)
        let b ← compute fs f width event right (above r f cut)
        return a+b) = some q := by simpa only [compute,if_pos varies] using accepted
      obtain ⟨a,ha,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨b,hb,finish⟩ := Option.bind_eq_some_iff.mp next
      have eq : a + b = q := Option.some.inj finish
      have h₁ := il (below r f cut) (poly.mono_set (r.clip_subset _)) ha
      have h₂ := ir (above r f cut) (poly.mono_set (r.clip_subset _)) hb
      rw [← eq,Rat.cast_add,h₁,h₂]
      have split := split_integral r f cut varies (left.weight fs f width event) (right.weight fs f width event)
        (left.integrable fs f r width event hw ordered poly) (right.integrable fs f r width event hw ordered poly)
      rw [← split]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases side : f.realValue x ≤ (cut : ℝ) <;> simp only [Plan.weight,Plan.center,side,if_true,if_false]
    · have zeroAxes : f.first = 0 ∧ f.second = 0 := by
        constructor <;> by_contra nonzero <;> exact varies (by simp [nonconstant,nonzero])
      have constant (x : X) : f.realValue x = (f.base : ℝ) := by simp [Form.realValue,zeroAxes.1,zeroAxes.2]
      by_cases side : f.base ≤ cut
      · have run : compute fs f width event left r = some q := by simpa only [compute,if_neg varies,if_pos side] using accepted
        have realSide : (f.base : ℝ) ≤ (cut : ℝ) := by exact_mod_cast side
        simpa only [Plan.weight,Plan.center,constant,if_pos realSide] using il r poly run
      · have run : compute fs f width event right r = some q := by simpa only [compute,if_neg varies,if_neg side] using accepted
        have realSide : ¬ (f.base : ℝ) ≤ (cut : ℝ) := by exact_mod_cast side
        simpa only [Plan.weight,Plan.center,constant,if_neg realSide] using ir r poly run

theorem integral_sound (r : Region) (fs : List Form) (nominal : Form) (radius width : ℚ) (event : Band)
    (upper : Bool) {q : ℚ} (accepted : integral r fs nominal radius width event upper = some q)
    (_hr : 0 ≤ radius) (hw : 0 < width) (ordered : event.1 ≤ event.2) :
    (q : ℝ) = ∫ x in domain r.rows,
      envelope radius width event upper (nominal.realValue x) * factorValue fs x := by
  unfold integral at accepted
  obtain ⟨u,guarded,run⟩ := Option.bind_eq_some_iff.mp accepted
  have valid : r.verified = true := by
    by_contra bad
    cases eq : r.verified <;> simp [eq,guard] at bad guarded
  exact compute_sound (plan radius event upper) r fs nominal width event hw ordered (Region.integrable valid fs) run

#print axioms envelope_measurable
#print axioms envelope_mem_unit
#print axioms encloses
#print axioms envelope_attained
#print axioms integrable_on
#print axioms integral_sound

end
end SciCert.UQ.AffineReadingEnvelopeIntegral
