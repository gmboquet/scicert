import SciCert.UQ.AffineLikelihoodIntegral
import Mathlib.Data.Rat.BigOperators

/-! Event and signed product moments on a checked affine region. The
arithmetic shortcuts use the same extrema as the calibrated posterior replay. -/
namespace SciCert.UQ.AffineEventIntegral

open AffinePolygonMoments AffineRegionBounds
open AffineTriangleFan (Region factorValue)
open SciCert.FEM.SimplexIntegration
open MeasureTheory Set

inductive Plan where
  | zero
  | whole
  | clipped (region : Region)

def Plan.valid : Plan → Bool
  | .clipped region => region.verified
  | _ => true

def Plan.regions : Plan → List Region
  | .clipped region => [region]
  | _ => []

theorem Plan.valid_of_regions (plan : Plan) (checked : ∀ r ∈ plan.regions, r.verified = true) :
    plan.valid = true := by
  cases plan with
  | zero => rfl
  | whole => rfl
  | clipped region => exact checked region (by simp [Plan.regions])

def Plan.evaluate (r : Region) (fs : List Form) (cached : Option ℚ) : Plan → ℚ
  | .zero => 0
  | .whole => match cached with
    | some mass => mass
    | none => r.integral fs
  | .clipped region => region.integral fs

def clipBand (r : Region) (f : Form) (b : Band) : Region :=
  (r.clip (f.shift (-b.1))).clip (f.reverse.shift b.2)

def bandPlan (r : Region) (f : Form) (b : Band) : Plan :=
  let span := r.extent f
  if b.2 < b.1 ∨ span.2 < b.1 ∨ b.2 < span.1 then .zero
  else if b.1 ≤ span.1 ∧ span.2 ≤ b.2 then .whole
  else .clipped (clipBand r f b)

def strictPlan (r : Region) (f : Form) : Plan :=
  let span := r.extent f
  if span.2 ≤ 0 then .zero
  else if 0 ≤ span.1 then .whole
  else .clipped (r.clip f)

def oriented (f : Form) (positive : Bool) : Form := if positive then f else f.reverse

def tieMass (f : Form) (mass : ℚ) : ℚ := if f = ⟨0,0,0⟩ then mass else 0

def adjustedBand (b : Band) (radius : ℚ) (upper : Bool) : Band :=
  if upper then (b.1-radius, b.2+radius) else (b.1+radius, b.2-radius)

noncomputable section

private abbrev Lebesgue := (volume : Measure (Coordinates 2))

def bandDomain (r : Region) (f : Form) (b : Band) : Set (Coordinates 2) :=
  domain r.rows ∩ {x | (b.1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (b.2 : ℝ)}

theorem bandDomain_measurable (r : Region) (f : Form) (b : Band) : MeasurableSet (bandDomain r f b) := by
  have continuous := realValue_continuous f
  exact (domain_closed r.rows).measurableSet.inter
    ((isClosed_le continuous_const continuous).inter (isClosed_le continuous continuous_const)).measurableSet

/-- The band contraction and expansion used by replay account for all
target responses within the pointwise error radius. -/
theorem adjusted_bands_enclose (r : Region) (f : Form) (b : Band) (radius : ℚ)
    (actual : Coordinates 2 → ℝ)
    (error : ∀ x ∈ domain r.rows, |actual x - f.realValue x| ≤ (radius : ℝ)) :
    let event := domain r.rows ∩ {x | (b.1 : ℝ) ≤ actual x ∧ actual x ≤ (b.2 : ℝ)}
    bandDomain r f (adjustedBand b radius false) ⊆ event ∧
      event ⊆ bandDomain r f (adjustedBand b radius true) := by
  constructor
  · rintro x ⟨inside, witness⟩
    have bounded := TriangularHistoryEnvelope.closed_event_enclosed (lo := (b.1 : ℝ)) (hi := (b.2 : ℝ))
      (error x inside)
    refine ⟨inside, bounded.1 ?_⟩
    simpa [adjustedBand, Rat.cast_add, Rat.cast_sub] using witness
  · rintro x ⟨inside, witness⟩
    have bounded := TriangularHistoryEnvelope.closed_event_enclosed (lo := (b.1 : ℝ)) (hi := (b.2 : ℝ))
      (error x inside)
    refine ⟨inside, ?_⟩
    simpa [adjustedBand, Rat.cast_add, Rat.cast_sub] using bounded.2 witness

def strictDomain (r : Region) (f : Form) : Set (Coordinates 2) :=
  domain r.rows ∩ {x | 0 < f.realValue x}

def Plan.selected (r : Region) : Plan → Set (Coordinates 2)
  | .zero => ∅
  | .whole => domain r.rows
  | .clipped region => domain region.rows

private theorem Plan.integral_sound (p : Plan) (r : Region) (fs : List Form) (cached : Option ℚ)
    (saved : ∀ m, cached = some m → m = r.integral fs) (base : r.verified = true)
    (valid : p.valid = true) :
    (p.evaluate r fs cached : ℝ) = ∫ x in p.selected r, factorValue fs x := by
  cases p with
  | zero => simp [Plan.evaluate, Plan.selected]
  | whole =>
    cases cached with
    | none => exact Region.integral_sound base fs
    | some m =>
      change (m : ℝ) = ∫ x in domain r.rows, factorValue fs x
      rw [saved m rfl]
      exact Region.integral_sound base fs
  | clipped s => exact Region.integral_sound valid fs

theorem clipBand_domain (r : Region) (f : Form) (b : Band) :
    domain (clipBand r f b).rows = bandDomain r f b := by
  change domain (f.reverse.shift b.2 :: f.shift (-b.1) :: r.rows) = bandDomain r f b
  rw [domain_cons, domain_cons]
  ext x
  simp only [bandDomain, mem_inter_iff, mem_setOf_eq, shift_value, reverse_value, Rat.cast_neg]
  constructor
  · intro h
    exact ⟨h.1.1, by linarith only [h.1.2], by linarith only [h.2]⟩
  · intro h
    exact ⟨⟨h.1, by linarith only [h.2.1]⟩, by linarith only [h.2.2]⟩

private theorem band_selected (r : Region) (f : Form) (b : Band) (base : r.verified = true) :
    (bandPlan r f b).selected r =ᵐ[Lebesgue] bandDomain r f b := by
  let span := r.extent f
  have extent := ae_imp_of_ae_restrict (Region.extent_ae base f)
  change (if b.2 < b.1 ∨ span.2 < b.1 ∨ b.2 < span.1 then Plan.zero
    else if b.1 ≤ span.1 ∧ span.2 ≤ b.2 then Plan.whole
    else Plan.clipped (clipBand r f b)).selected r =ᵐ[Lebesgue]
      bandDomain r f b
  rw [Filter.eventuallyEq_set]
  by_cases outside : b.2 < b.1 ∨ span.2 < b.1 ∨ b.2 < span.1
  · rw [if_pos outside]
    filter_upwards [extent] with x hx
    change x ∈ (∅ : Set (Coordinates 2)) ↔ x ∈ bandDomain r f b
    constructor
    · exact False.elim
    · rintro ⟨inside, lower, upper⟩
      have bounds : (span.1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (span.2 : ℝ) := hx inside
      rcases outside with h | h | h
      · have disjoint : (b.2 : ℝ) < (b.1 : ℝ) := by exact_mod_cast h
        exact (not_lt_of_ge (lower.trans upper)) disjoint
      · have disjoint : (span.2 : ℝ) < (b.1 : ℝ) := by exact_mod_cast h
        exact (not_lt_of_ge (lower.trans bounds.2)) disjoint
      · have disjoint : (b.2 : ℝ) < (span.1 : ℝ) := by exact_mod_cast h
        exact (not_lt_of_ge (bounds.1.trans upper)) disjoint
  · rw [if_neg outside]
    by_cases enclosed : b.1 ≤ span.1 ∧ span.2 ≤ b.2
    · rw [if_pos enclosed]
      have low : (b.1 : ℝ) ≤ (span.1 : ℝ) := by exact_mod_cast enclosed.1
      have high : (span.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast enclosed.2
      filter_upwards [extent] with x hx
      change x ∈ domain r.rows ↔ x ∈ bandDomain r f b
      exact ⟨fun h => ⟨h, low.trans (hx h).1, (hx h).2.trans high⟩, And.left⟩
    · rw [if_neg enclosed]
      filter_upwards [] with x
      change x ∈ domain (clipBand r f b).rows ↔ x ∈ bandDomain r f b
      rw [clipBand_domain]

private theorem axes_zero (f : Form) (still : ¬nonconstant f = true) : f.first = 0 ∧ f.second = 0 := by
  constructor
  · by_contra h
    exact still (by simp [nonconstant, h])
  · by_contra h
    exact still (by simp [nonconstant, h])

private theorem avoids_zero (r : Region) (f : Form) (base : r.verified = true)
    (positiveMaximum : 0 < (r.extent f).2) :
    ∀ᵐ x ∂Lebesgue, x ∈ domain r.rows → f.realValue x ≠ 0 := by
  by_cases varying : nonconstant f = true
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (line_null varying)] with x away
    exact fun _ => away
  · have axes := axes_zero f varying
    have equal : (r.extent f).1 = (r.extent f).2 := extent_constant r.vertices f axes.1 axes.2
    have maximum : (0 : ℝ) < ((r.extent f).2 : ℝ) := by exact_mod_cast positiveMaximum
    filter_upwards [ae_imp_of_ae_restrict (Region.extent_ae base f)] with x hx
    intro inside
    have lower := (hx inside).1
    rw [equal] at lower
    exact ne_of_gt (maximum.trans_le lower)

theorem strict_selected (r : Region) (f : Form) (base : r.verified = true) :
    (strictPlan r f).selected r =ᵐ[Lebesgue] strictDomain r f := by
  let span := r.extent f
  have extent := ae_imp_of_ae_restrict (Region.extent_ae base f)
  change (if span.2 ≤ 0 then Plan.zero else if 0 ≤ span.1 then Plan.whole
    else Plan.clipped (r.clip f)).selected r =ᵐ[Lebesgue] strictDomain r f
  rw [Filter.eventuallyEq_set]
  by_cases nonpositive : span.2 ≤ 0
  · rw [if_pos nonpositive]
    have high : (span.2 : ℝ) ≤ 0 := by exact_mod_cast nonpositive
    filter_upwards [extent] with x hx
    change x ∈ (∅ : Set (Coordinates 2)) ↔ x ∈ strictDomain r f
    exact ⟨False.elim, fun ⟨h, event⟩ => (not_lt_of_ge ((hx h).2.trans high)) event⟩
  · rw [if_neg nonpositive]
    have away := avoids_zero r f base (lt_of_not_ge nonpositive)
    by_cases nonnegative : 0 ≤ span.1
    · rw [if_pos nonnegative]
      have low : (0 : ℝ) ≤ (span.1 : ℝ) := by exact_mod_cast nonnegative
      filter_upwards [extent, away] with x hx hz
      change x ∈ domain r.rows ↔ x ∈ strictDomain r f
      exact ⟨fun h => ⟨h, lt_of_le_of_ne (low.trans (hx h).1) (Ne.symm (hz h))⟩, And.left⟩
    · rw [if_neg nonnegative]
      filter_upwards [away] with x hz
      change x ∈ domain (f :: r.rows) ↔ x ∈ strictDomain r f
      rw [domain_cons]
      change (x ∈ domain r.rows ∧ 0 ≤ f.realValue x) ↔
        (x ∈ domain r.rows ∧ 0 < f.realValue x)
      exact ⟨fun ⟨h, bound⟩ => ⟨h, lt_of_le_of_ne bound (Ne.symm (hz h))⟩,
        fun ⟨h, bound⟩ => ⟨h, bound.le⟩⟩

/-- The replayed band mass integrates an inclusive event, including zero
mass for an inverted band and the full mass at a constant boundary. -/
theorem band_integral (r : Region) (f : Form) (b : Band) (fs : List Form) (cached : Option ℚ)
    (saved : ∀ m, cached = some m → m = r.integral fs) (base : r.verified = true)
    (valid : (bandPlan r f b).valid = true) :
    ((bandPlan r f b).evaluate r fs cached : ℝ) = ∫ x in bandDomain r f b, factorValue fs x :=
  (Plan.integral_sound _ r fs cached saved base valid).trans (setIntegral_congr_set (band_selected r f b base))

/-- Subtracting the inclusive band mass leaves the integral over its
complement within the same component. -/
theorem band_complement_integral (r : Region) (f : Form) (b : Band) (fs : List Form)
    (base : r.verified = true) (valid : (bandPlan r f b).valid = true) :
    ((r.integral fs - (bandPlan r f b).evaluate r fs (some (r.integral fs)) : ℚ) : ℝ) =
      ∫ x in domain r.rows \ bandDomain r f b, factorValue fs x := by
  have cached (m : ℚ) (equal : some (r.integral fs) = some m) : m = r.integral fs :=
    (Option.some.inj equal).symm
  rw [Rat.cast_sub, band_integral r f b fs _ cached base valid, Region.integral_sound base fs]
  exact (integral_diff (bandDomain_measurable r f b) (Region.integrable base fs) inter_subset_left).symm

def bandMass (out : AffineLikelihoodIntegral.Expansion) (f : Form) (b : Band) : ℚ :=
  (out.components.map fun c =>
    let mass := c.1.integral c.2
    if mass = 0 then 0 else (bandPlan c.1 f b).evaluate c.1 c.2 (some mass)).sum

structure BandRow where
  component : AffineLikelihoodIntegral.Component
  mass : ℚ
  selected : Plan
  omitted : Plan

def BandRow.moment (row : BandRow) (plan : Plan) : ℚ :=
  plan.evaluate row.component.1 row.component.2 (some row.mass)

private def bandRow (f : Form) (b : Band) (radius : ℚ) (upper : Bool)
    (c : AffineLikelihoodIntegral.Component) (mass : ℚ) : BandRow :=
  ⟨c, mass, bandPlan c.1 f (adjustedBand b radius upper), bandPlan c.1 f (adjustedBand b radius (!upper))⟩

private def bandRows (f : Form) (b : Band) (radius : ℚ) (upper : Bool) :
    List AffineLikelihoodIntegral.Component → List BandRow
  | [] => []
  | c :: rest =>
    let mass := c.1.integral c.2
    let tail := bandRows f b radius upper rest
    if mass = 0 then tail else bandRow f b radius upper c mass :: tail

structure BandReplay where
  rows : List BandRow

def replayBands (out : AffineLikelihoodIntegral.Expansion) (f : Form) (b : Band) (radius : ℚ)
    (upper : Bool) : BandReplay :=
  ⟨bandRows f b radius upper out.components⟩

def BandReplay.evidence (r : BandReplay) : ℚ := (r.rows.map BandRow.mass).sum

def BandReplay.event (r : BandReplay) : ℚ := (r.rows.map fun row => row.moment row.selected).sum

private def BandReplay.excluded (r : BandReplay) : ℚ := (r.rows.map fun row => row.moment row.omitted).sum

def BandReplay.complement (r : BandReplay) : ℚ := r.evidence - r.excluded

def BandReplay.regions (r : BandReplay) : List Region :=
  r.rows.flatMap fun row => row.selected.regions ++ row.omitted.regions

private theorem bandRows_evidence (cs : List AffineLikelihoodIntegral.Component)
    (f : Form) (b : Band) (radius : ℚ) (upper : Bool) :
    ((bandRows f b radius upper cs).map BandRow.mass).sum =
      (cs.map fun c => c.1.integral c.2).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases zero : c.1.integral c.2 = 0 <;> simp [bandRows, bandRow, zero, ih]

private theorem bandRows_event (cs : List AffineLikelihoodIntegral.Component)
    (f : Form) (b : Band) (radius : ℚ) (upper : Bool) (selected : Bool) :
    ((bandRows f b radius upper cs).map fun row =>
      row.moment (if selected then row.selected else row.omitted)).sum =
      (cs.map fun c =>
        let mass := c.1.integral c.2
        if mass = 0 then 0 else
          (bandPlan c.1 f (adjustedBand b radius (if selected then upper else !upper))).evaluate
            c.1 c.2 (some mass)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases zero : c.1.integral c.2 = 0
    · simp only [bandRows, if_pos zero, List.map_cons, List.sum_cons, zero_add]
      exact ih
    · simp only [bandRows, if_neg zero, List.map_cons, List.sum_cons]
      rw [ih] <;> cases selected <;> rfl

private theorem bandRows_mem (cs : List AffineLikelihoodIntegral.Component) (f : Form) (b : Band)
    (radius : ℚ) (upper : Bool) {c : AffineLikelihoodIntegral.Component} (used : c ∈ cs)
    (nonzero : c.1.integral c.2 ≠ 0) :
    bandRow f b radius upper c (c.1.integral c.2) ∈ bandRows f b radius upper cs := by
  induction cs with
  | nil => simp at used
  | cons d ds ih =>
    rcases List.mem_cons.mp used with rfl | later
    · simp [bandRows, nonzero]
    · by_cases zero : d.1.integral d.2 = 0
      · simpa only [bandRows, if_pos zero] using ih later
      · rw [bandRows, if_neg zero]
        exact List.mem_cons.mpr (Or.inr (ih later))

private theorem replayBands_clip_valid (out : AffineLikelihoodIntegral.Expansion) (f : Form) (b : Band)
    (radius : ℚ) (upper wide : Bool) (c : AffineLikelihoodIntegral.Component) (used : c ∈ out.components)
    (nonzero : c.1.integral c.2 ≠ 0)
    (checked : ∀ r ∈ (replayBands out f b radius upper).regions, r.verified = true) :
    (bandPlan c.1 f (adjustedBand b radius wide)).valid = true := by
  let row := bandRow f b radius upper c (c.1.integral c.2)
  have included : row ∈ (replayBands out f b radius upper).rows :=
    bandRows_mem out.components f b radius upper used nonzero
  apply Plan.valid_of_regions
  intro r recorded
  apply checked r
  change r ∈ (replayBands out f b radius upper).rows.flatMap
    (fun entry => entry.selected.regions ++ entry.omitted.regions)
  apply List.mem_flatMap.mpr
  refine ⟨row, included, ?_⟩
  rw [List.mem_append]
  cases upper <;> cases wide <;> (first | exact Or.inl recorded | exact Or.inr recorded)

theorem replayBands_values (out : AffineLikelihoodIntegral.Expansion) (f : Form) (b : Band) (radius : ℚ)
    (upper : Bool) :
    let replay := replayBands out f b radius upper
    replay.evidence = out.mass ∧
      replay.event = bandMass out f (adjustedBand b radius upper) ∧
      replay.complement = out.mass - bandMass out f (adjustedBand b radius (!upper)) := by
  have mass := bandRows_evidence out.components f b radius upper
  have event := bandRows_event out.components f b radius upper true
  have other := bandRows_event out.components f b radius upper false
  exact ⟨mass, event, congrArg₂ (· - ·) mass other⟩

/-- Summing the replay's nonzero component masses integrates the joint
triangular envelope over the inclusive event on a fixed calibration region. -/
theorem triangular_band_integral (r : Region) (observations : List AffineLikelihoodIntegral.Observation)
    (upper : Bool) (f : Form) (b : Band)
    (valid : ∀ o ∈ observations, 0 < o.width ∧ 0 ≤ o.radius)
    (checked : ∀ q ∈ (AffineLikelihoodIntegral.triangular r observations upper).regions, q.verified = true)
    (checkedBands : ∀ c ∈ (AffineLikelihoodIntegral.triangular r observations upper).components,
      c.1.integral c.2 ≠ 0 → (bandPlan c.1 f b).valid = true) :
    (bandMass (AffineLikelihoodIntegral.triangular r observations upper) f b : ℝ) =
      ∫ x in bandDomain r f b, AffineLikelihoodIntegral.jointEnvelope observations upper x := by
  let event := {x : Coordinates 2 | (b.1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (b.2 : ℝ)}
  have sumEvent := AffineLikelihoodIntegral.triangular_setIntegral r observations upper event valid checked
  change _ = ∫ x in domain r.rows ∩ event, AffineLikelihoodIntegral.jointEnvelope observations upper x
  rw [bandMass, sumEvent, Rat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have geometry := checked c.1 (AffineLikelihoodIntegral.expand_records _ r hc)
  change ((if c.1.integral c.2 = 0 then 0 else
    (bandPlan c.1 f b).evaluate c.1 c.2 (some (c.1.integral c.2)) : ℚ) : ℝ) =
    if c.1.integral c.2 = 0 then 0 else ∫ x in bandDomain c.1 f b, factorValue c.2 x
  by_cases zero : c.1.integral c.2 = 0
  · simp [zero]
  · simp only [if_neg zero]
    exact band_integral c.1 f b c.2 _ (fun _ h => (Option.some.inj h).symm)
      geometry (checkedBands c hc zero)

private theorem event_mass_le {base s t : Set (Coordinates 2)} {f g : Coordinates 2 → ℝ}
    (includes : s ⊆ t) (within : t ⊆ base) (fi : IntegrableOn f base) (gi : IntegrableOn g base)
    (bound : f ≤ᵐ[Lebesgue.restrict base] g) (nonnegative : ∀ x, 0 ≤ g x) :
    (∫ x in s, f x) ≤ ∫ x in t, g x := by
  have smaller := includes.trans within
  exact (integral_mono_ae (fi.mono_set smaller) (gi.mono_set smaller)
    (ae_restrict_of_ae_restrict_of_subset smaller bound)).trans
      (setIntegral_mono_set (gi.mono_set within) (Filter.Eventually.of_forall nonnegative)
        (Filter.Eventually.of_forall fun _ hx => includes hx))

open AffineLikelihoodIntegral (Realization triangular realizedLikelihood jointEnvelope)

/-- The same replay encloses both the event and its complement before
normalization, using opposite target-band adjustments in the two differences. -/
theorem triangular_event_enclosed (r : Region) (sensors : List Realization) (f : Form) (b : Band)
    (radius : ℚ) (actual : Coordinates 2 → ℝ)
    (valid : ∀ s ∈ sensors, 0 < s.observation.width ∧ 0 ≤ s.observation.radius)
    (checked : ∀ upper q, q ∈ (triangular r (sensors.map Realization.observation) upper).regions →
      q.verified = true)
    (checkedBands : ∀ upper wide c, c ∈ (triangular r (sensors.map Realization.observation) upper).components →
      c.1.integral c.2 ≠ 0 → (bandPlan c.1 f (adjustedBand b radius wide)).valid = true)
    (targetError : ∀ x ∈ domain r.rows, |actual x - f.realValue x| ≤ (radius : ℝ))
    (readingErrors : ∀ᵐ x ∂(Lebesgue.restrict (domain r.rows)),
      ∀ s ∈ sensors, |s.residual x - s.observation.residual.realValue x| ≤ (s.observation.radius : ℝ))
    (integrable : IntegrableOn (realizedLikelihood sensors) (domain r.rows)) :
    let observations := sensors.map Realization.observation
    let lo := triangular r observations false
    let hi := triangular r observations true
    let inner := adjustedBand b radius false
    let outer := adjustedBand b radius true
    let event := domain r.rows ∩ {x | (b.1 : ℝ) ≤ actual x ∧ actual x ≤ (b.2 : ℝ)}
    (bandMass lo f inner : ℝ) ≤ (∫ x in event, realizedLikelihood sensors x) ∧
      (∫ x in event, realizedLikelihood sensors x) ≤ (bandMass hi f outer : ℝ) ∧
      ((lo.mass - bandMass lo f outer : ℚ) : ℝ) ≤ (∫ x in domain r.rows \ event, realizedLikelihood sensors x) ∧
      (∫ x in domain r.rows \ event, realizedLikelihood sensors x) ≤ ((hi.mass - bandMass hi f inner : ℚ) : ℝ) := by
  let observations := sensors.map Realization.observation
  let event := domain r.rows ∩ {x | (b.1 : ℝ) ≤ actual x ∧ actual x ≤ (b.2 : ℝ)}
  let inner := bandDomain r f (adjustedBand b radius false)
  let outer := bandDomain r f (adjustedBand b radius true)
  have good (o : AffineLikelihoodIntegral.Observation) (picked : o ∈ observations) :
      0 < o.width ∧ 0 ≤ o.radius := by
    obtain ⟨s, member, rfl⟩ := List.mem_map.mp picked
    exact valid s member
  have masses (upper : Bool) := AffineLikelihoodIntegral.triangular_integral r observations upper good (checked upper)
  have bandValue (upper wide : Bool) :
      (bandMass (triangular r observations upper) f (adjustedBand b radius wide) : ℝ) =
        ∫ x in bandDomain r f (adjustedBand b radius wide), jointEnvelope observations upper x :=
    triangular_band_integral r observations upper f (adjustedBand b radius wide) good
      (checked upper) (checkedBands upper wide)
  have otherValue (upper wide : Bool) :
      (((triangular r observations upper).mass -
        bandMass (triangular r observations upper) f (adjustedBand b radius wide) : ℚ) : ℝ) =
        ∫ x in domain r.rows \ bandDomain r f (adjustedBand b radius wide), jointEnvelope observations upper x := by
    rw [Rat.cast_sub, (masses upper).2, bandValue upper wide]
    exact (integral_diff (bandDomain_measurable r f _) (masses upper).1 inter_subset_left).symm
  have includes : inner ⊆ event ∧ event ⊆ outer := adjusted_bands_enclose r f b radius actual targetError
  have compInner : domain r.rows \ outer ⊆ domain r.rows \ event :=
    fun _ ⟨member, outside⟩ => ⟨member, fun h => outside (includes.2 h)⟩
  have compOuter : domain r.rows \ event ⊆ domain r.rows \ inner :=
    fun _ ⟨member, outside⟩ => ⟨member, fun h => outside (includes.1 h)⟩
  have likelihoodBounds (x : Coordinates 2) :=
    AffineLikelihoodIntegral.realizedLikelihood_enclosed sensors x (fun s hs => (valid s hs).1)
  have low : jointEnvelope observations false ≤ᵐ[Lebesgue.restrict (domain r.rows)] realizedLikelihood sensors :=
    readingErrors.mono (fun x pointwise => (likelihoodBounds x pointwise).1)
  have high : realizedLikelihood sensors ≤ᵐ[Lebesgue.restrict (domain r.rows)] jointEnvelope observations true :=
    readingErrors.mono (fun x pointwise => (likelihoodBounds x pointwise).2)
  have trueNonnegative := AffineLikelihoodIntegral.realizedLikelihood_nonnegative sensors
  have outerNonnegative := AffineLikelihoodIntegral.jointEnvelope_nonnegative observations true
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bandValue false false]
    exact event_mass_le includes.1 inter_subset_left (masses false).1 integrable low trueNonnegative
  · rw [bandValue true true]
    exact event_mass_le includes.2 inter_subset_left integrable (masses true).1 high outerNonnegative
  · rw [otherValue false true]
    exact event_mass_le compInner diff_subset (masses false).1 integrable low trueNonnegative
  · rw [otherValue true false]
    exact event_mass_le compOuter diff_subset integrable (masses true).1 high outerNonnegative

/-- The replay used for posterior accumulation supplies all three bands
and checks every clipping decision through its recorded regions. -/
theorem replayBands_enclosed (r : Region) (sensors : List Realization) (f : Form) (b : Band)
    (radius : ℚ) (actual : Coordinates 2 → ℝ)
    (valid : ∀ s ∈ sensors, 0 < s.observation.width ∧ 0 ≤ s.observation.radius)
    (checked : ∀ upper q,
      let plan := triangular r (sensors.map Realization.observation) upper
      q ∈ plan.regions ++ (replayBands plan f b radius upper).regions → q.verified = true)
    (targetError : ∀ x ∈ domain r.rows, |actual x - f.realValue x| ≤ (radius : ℝ))
    (readingErrors : ∀ᵐ x ∂(Lebesgue.restrict (domain r.rows)),
      ∀ s ∈ sensors, |s.residual x - s.observation.residual.realValue x| ≤ (s.observation.radius : ℝ))
    (integrable : IntegrableOn (realizedLikelihood sensors) (domain r.rows)) :
    let plan := fun upper => triangular r (sensors.map Realization.observation) upper
    let lo := replayBands (plan false) f b radius false
    let hi := replayBands (plan true) f b radius true
    let event := domain r.rows ∩ {x | (b.1 : ℝ) ≤ actual x ∧ actual x ≤ (b.2 : ℝ)}
    let likelihood := realizedLikelihood sensors
    ((lo.evidence : ℝ) ≤ (∫ x in domain r.rows, likelihood x) ∧
      (∫ x in domain r.rows, likelihood x) ≤ (hi.evidence : ℝ)) ∧
    ((lo.event : ℝ) ≤ (∫ x in event, likelihood x) ∧
      (∫ x in event, likelihood x) ≤ (hi.event : ℝ)) ∧
    ((lo.complement : ℝ) ≤ (∫ x in domain r.rows \ event, likelihood x) ∧
      (∫ x in domain r.rows \ event, likelihood x) ≤ (hi.complement : ℝ)) := by
  let plan := fun upper => triangular r (sensors.map Realization.observation) upper
  have baseGeometry (upper : Bool) (q : Region) (seen : q ∈ (plan upper).regions) : q.verified = true :=
    checked upper q (List.mem_append.mpr (Or.inl seen))
  have bandGeometry (upper wide : Bool) (c : AffineLikelihoodIntegral.Component)
      (used : c ∈ (plan upper).components) (nonzero : c.1.integral c.2 ≠ 0) :
      (bandPlan c.1 f (adjustedBand b radius wide)).valid = true :=
    replayBands_clip_valid (plan upper) f b radius upper wide c used nonzero
      (fun q seen => checked upper q (List.mem_append.mpr (Or.inr seen)))
  have lo := replayBands_values (plan false) f b radius false
  have hi := replayBands_values (plan true) f b radius true
  have total := AffineLikelihoodIntegral.triangular_evidence_enclosed r sensors valid baseGeometry
    readingErrors integrable
  have bounds := triangular_event_enclosed r sensors f b radius actual valid baseGeometry bandGeometry
    targetError readingErrors integrable
  dsimp only at lo hi ⊢
  rw [lo.1, hi.1, lo.2.1, hi.2.1, lo.2.2, hi.2.2]
  exact ⟨total, ⟨bounds.1, bounds.2.1⟩, bounds.2.2.1, bounds.2.2.2⟩

/-- Strict precedence removes the equality set before integrating. A
nonconstant affine equality is a null line, and a constant zero lag is excluded. -/
theorem strict_integral (r : Region) (f : Form) (fs : List Form) (cached : Option ℚ)
    (saved : ∀ m, cached = some m → m = r.integral fs) (base : r.verified = true)
    (valid : (strictPlan r f).valid = true) :
    ((strictPlan r f).evaluate r fs cached : ℝ) = ∫ x in strictDomain r f, factorValue fs x :=
  (Plan.integral_sound _ r fs cached saved base valid).trans (setIntegral_congr_set (strict_selected r f base))

theorem tie_integral (r : Region) (f : Form) (fs : List Form) (base : r.verified = true) :
    (tieMass f (r.integral fs) : ℝ) = ∫ x in domain r.rows ∩ line f, factorValue fs x := by
  by_cases zero : f = ⟨0,0,0⟩
  · subst f
    have all : line (⟨0,0,0⟩ : Form) = univ := by ext x; simp [line, Form.realValue]
    simpa [tieMass, all] using Region.integral_sound base fs
  · have null : Lebesgue (line f) = 0 := by
      by_cases varying : nonconstant f = true
      · exact line_null varying
      · have axes := axes_zero f varying
        have bias : f.base ≠ 0 := by
          intro isZero
          apply zero
          cases f
          simp_all
        have nonzero : (f.base : ℝ) ≠ 0 := by exact_mod_cast bias
        have noTies : line f = ∅ := by
          ext x
          simp [line, Form.realValue, axes.1, axes.2, nonzero]
        rw [noTies, measure_empty]
    simp only [tieMass, if_neg zero, Rat.cast_zero]
    exact (setIntegral_measure_zero _ (measure_mono_null inter_subset_right null)).symm

def signedValue (positive : Bool) (v : ℝ) : ℝ := if positive then max 0 v else min 0 v

theorem signed_integral (r : Region) (f : Form) (fs : List Form) (positive : Bool)
    (base : r.verified = true) (valid : (strictPlan r (oriented f positive)).valid = true) :
    ((strictPlan r (oriented f positive)).evaluate r (f :: fs) none : ℝ) =
      ∫ x in domain r.rows, signedValue positive (f.realValue x) * factorValue fs x := by
  let g := oriented f positive
  let accepted := {x | 0 < g.realValue x}
  have measurable : MeasurableSet accepted := (isOpen_lt continuous_const (realValue_continuous g)).measurableSet
  have indicator := integral_indicator (μ := Lebesgue.restrict (domain r.rows))
    (f := factorValue (f :: fs)) measurable
  rw [Measure.restrict_restrict measurable, inter_comm accepted] at indicator
  calc
    _ = ∫ x in strictDomain r g, factorValue (f :: fs) x :=
      strict_integral r g (f :: fs) none (by simp) base valid
    _ = ∫ x in domain r.rows, accepted.indicator (factorValue (f :: fs)) x := indicator.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      cases positive with
      | false =>
        have member : x ∈ accepted ↔ f.realValue x < 0 := by
          change 0 < f.reverse.realValue x ↔ f.realValue x < 0
          rw [reverse_value, neg_pos]
        by_cases negative : f.realValue x < 0
        · rw [Set.indicator_of_mem (member.mpr negative)]
          simp [signedValue, min_eq_right negative.le, factorValue]
        · rw [Set.indicator_of_notMem (fun h => negative (member.mp h))]
          simp [signedValue, min_eq_left (le_of_not_gt negative)]
      | true =>
        have member : x ∈ accepted ↔ 0 < f.realValue x := Iff.rfl
        by_cases pos : 0 < f.realValue x
        · rw [Set.indicator_of_mem (member.mpr pos)]
          simp [signedValue, max_eq_right pos.le, factorValue]
        · rw [Set.indicator_of_notMem (fun h => pos (member.mp h))]
          simp [signedValue, max_eq_left (le_of_not_gt pos)]

#print axioms band_integral
#print axioms band_complement_integral
#print axioms triangular_band_integral
#print axioms triangular_event_enclosed
#print axioms replayBands_enclosed
#print axioms adjusted_bands_enclose
#print axioms strict_integral
#print axioms tie_integral
#print axioms signed_integral
end
end SciCert.UQ.AffineEventIntegral
