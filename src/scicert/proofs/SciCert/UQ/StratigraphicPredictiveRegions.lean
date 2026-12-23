import SciCert.UQ.CalibratedReadingEnvelope
import SciCert.UQ.CalibratedForecastInstruments
import SciCert.UQ.StratigraphicMomentMeasure

/-! Integrate a fresh withheld reading over the original disjoint dated cells.
Positive-area cells retain the original physical-prior density. Null cells
carry zero mass even when their limiting reading differs from adjacent cells. -/
namespace SciCert.UQ.StratigraphicPredictiveRegions

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor Response addBand)
open CalibratedPredictiveMeasure (Masses replay Enclosed)
open CalibratedPosteriorMeasure
open CalibratedMomentMeasure (RepresentsAE bounded_product_integrable)
open ProxyCalibration (inside)

abbrev Point := CalibratedForecastInstruments.Point
abbrev Instrument := CalibratedForecastInstruments.Instrument

namespace Instrument
export CalibratedForecastInstruments.Instrument (mk name width interval)
end Instrument

def zero : Masses := ⟨(0,0),(0,0),(0,0)⟩

private def scale (q : ℚ) (x : Masses) : Masses :=
  let mul (b : Band) : Band := (q*b.1,q*b.2)
  ⟨mul x.evidence,mul x.event,mul x.complement⟩

private def add (a b : Masses) : Masses :=
  ⟨addBand a.evidence b.evidence,addBand a.event b.event,addBand a.complement b.complement⟩

def scaleCell (replay : Region → Option Masses) (d : Region) : Option Masses :=
  if 0 < d.integral [] then (replay d).map (scale (d.integral [])) else some zero

def cell (d : Region) (registered : List Sensor) (q : CalibratedForecastInstruments.Instrument) : Option Masses :=
  scaleCell (fun r => replay r registered q.name q.width q.interval CalibratedReadingEnvelope.cellMasses) d

private def sum (calculate : Region → Option Masses) : List Region → Option Masses
  | [] => some zero
  | d :: rest => do
    let base ← calculate d
    let tail ← sum calculate rest
    return add base tail

def integrateWith (prior : Region) (regions : List Region) (calculate : Region → Option Masses) : Option Masses :=
  (sum calculate regions).map (scale (1 / prior.integral []))

def integrate (prior : Region) (regions : List Region) (registered : List Sensor) (q : CalibratedForecastInstruments.Instrument) : Option Masses :=
  integrateWith prior regions (fun d => cell d registered q)

noncomputable section

abbrev chance := CalibratedForecastInstruments.chance

theorem chanceIntegrable (q : CalibratedForecastInstruments.Instrument) (center : Point → ℝ) (f : Point → ℝ)
    (measured : Measurable center) (width : 0 < q.width) (ordered : q.interval.1 ≤ q.interval.2)
    (d : Region) (fi : IntegrableOn f (domain d.rows)) :
    IntegrableOn (fun x => chance q center x * f x) (domain d.rows) ∧
    IntegrableOn (fun x => (1 - chance q center x) * f x) (domain d.rows) := by
  have realWidth : (0 : ℝ) < q.width := by exact_mod_cast width
  have realOrder : (q.interval.1 : ℝ) ≤ q.interval.2 := by exact_mod_cast ordered
  have hm : Measurable (chance q center) :=
    (TriangularReadingPrediction.probability_continuous realWidth _ _).measurable.comp measured
  have unit (x) : 0 ≤ chance q center x ∧ chance q center x ≤ 1 :=
    TriangularReadingPrediction.probability_mem_unit realWidth realOrder _
  refine ⟨bounded_product_integrable d (chance q center) f 1 hm ?_ fi,
    bounded_product_integrable d (fun x => 1 - chance q center x) f 1 (measurable_const.sub hm) ?_ fi⟩
  · exact Filter.Eventually.of_forall (fun x => by rw [abs_of_nonneg (unit x).1]; exact (unit x).2)
  · exact Filter.Eventually.of_forall (fun x => by
      rw [abs_of_nonneg (sub_nonneg.mpr (unit x).2)]
      linarith [(unit x).1])

private theorem scaled {b : Band} {q : ℚ} {v : ℝ} (positive : 0 < q)
    (within : inside b (v / (q : ℝ))) :
    inside (q*b.1,q*b.2) v := by
  have h : (0 : ℝ) < q := by exact_mod_cast positive
  simp only [inside,Rat.cast_mul]
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ h).mp within.1,
    by rw [mul_comm]; exact (div_le_iff₀ h).mp within.2⟩

theorem scale_cell_sound (d : Region) (verified : d.verified = true)
    (compute : Region → Option Masses) (f a b : Point → ℝ)
    {m : Masses} (accepted : scaleCell compute d = some m)
    (sound : ∀ raw, compute d = some raw →
      Enclosed raw (∫ x in domain d.rows, f x ∂uniformPrior d)
        (∫ x in domain d.rows, a x ∂uniformPrior d) (∫ x in domain d.rows, b x ∂uniformPrior d)) :
    Enclosed m (∫ x in domain d.rows, f x) (∫ x in domain d.rows, a x) (∫ x in domain d.rows, b x) := by
  by_cases area : 0 < d.integral []
  · have run : (compute d).map (scale (d.integral [])) = some m := by simpa [scaleCell,area] using accepted
    obtain ⟨raw,computed,published⟩ := Option.map_eq_some_iff.mp run
    have eq : scale (d.integral []) raw = m := published
    subst m
    have bound := sound raw computed
    simp only [uniformPrior_integral d verified (domain d.rows) Subset.rfl] at bound
    exact ⟨scaled area bound.1,scaled area bound.2.1,scaled area bound.2.2⟩
  · have eq : zero = m := by simpa [scaleCell,area] using accepted
    subst m
    have null := Region.null_of_nonpositive_area verified (le_of_not_gt area)
    dsimp only [Enclosed,zero]
    simp [Measure.restrict_eq_zero.mpr null,inside]

private theorem cell_sound (d : Region) (verified : d.verified = true) (registered : List Sensor)
    (q : CalibratedForecastInstruments.Instrument) (reading : String → Point → ℝ) (center : Point → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (adopted : FittedReadings d registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (measurable : Measurable center) (represented : RepresentsAE d registered target (some q.name) center)
    {m : Masses} (accepted : cell d registered q = some m) :
    let f := registeredLikelihood registered reading
    Enclosed m (∫ x in domain d.rows, f x)
      (∫ x in domain d.rows, chance q center x * f x)
      (∫ x in domain d.rows, (1 - chance q center x) * f x) := by
  change scaleCell (fun d => replay d registered q.name q.width q.interval CalibratedReadingEnvelope.cellMasses) d =
    some m at accepted
  exact scale_cell_sound d verified _ _ _ _ accepted (fun raw computed => by
    have bound := CalibratedPredictiveMeasure.replay_sound_with_ae CalibratedReadingEnvelope.cellMasses
      CalibratedReadingEnvelope.cell_sound_ae d registered q.name q.width q.interval computed
      reading center target positive adopted measured measurable represented
    exact ⟨bound.1,bound.2.1,bound.2.2.1⟩)

private theorem addition {m n : Masses} {e a b E A B : ℝ}
    (x : Enclosed m e a b) (y : Enclosed n E A B) : Enclosed (add m n) (e+E) (a+A) (b+B) := by
  have plus {p q : Band} {u v : ℝ} (h : inside p u) (k : inside q v) : inside (addBand p q) (u+v) := by
    simpa only [inside,addBand,Rat.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
  exact ⟨plus x.1 y.1,plus x.2.1 y.2.1,plus x.2.2 y.2.2⟩

private theorem sum_sound (regions : List Region) (compute : Region → Option Masses)
    (f p : Point → ℝ) {m : Masses} (accepted : sum compute regions = some m)
    (each : ∀ d ∈ regions, ∀ raw, compute d = some raw →
      Enclosed raw (∫ x in domain d.rows, f x) (∫ x in domain d.rows, p x * f x)
        (∫ x in domain d.rows, (1 - p x) * f x)) :
    Enclosed m (regionalIntegral regions f) (regionalIntegral regions (fun x => p x * f x))
      (regionalIntegral regions (fun x => (1 - p x) * f x)) := by
  induction regions generalizing m with
  | nil =>
    have eq : zero = m := Option.some.inj accepted
    subst m
    simp [Enclosed,zero,regionalIntegral,inside]
  | cons d rest ih =>
    unfold sum at accepted
    obtain ⟨base,checked,next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail,later,published⟩ := Option.bind_eq_some_iff.mp next
    have eq : add base tail = m := Option.some.inj published
    subst m
    exact addition (each d (by simp) base checked) (ih later (fun r used => each r (List.mem_cons_of_mem _ used)))

theorem integrate_weighted_sound (prior : Region) (priorOK : prior.verified = true) (area : 0 < prior.integral [])
    (regions : List Region) (geometry : ∀ d ∈ regions, d.verified = true)
    (contained : ∀ d ∈ regions, domain d.rows ⊆ domain prior.rows)
    (disjoint : regions.Pairwise (fun d r => AEDisjoint (volume : Measure Point) (domain d.rows) (domain r.rows)))
    (registered : List Sensor) (reading : String → Point → ℝ) (p : Point → ℝ)
    (measured : ∀ d ∈ regions, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (pm : Measurable p) (unit : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (compute : Region → Option Masses)
    (each : ∀ d ∈ regions, ∀ raw, compute d = some raw →
      let f := registeredLikelihood registered reading
      Enclosed raw (∫ x in domain d.rows, f x) (∫ x in domain d.rows, p x * f x)
        (∫ x in domain d.rows, (1 - p x) * f x))
    {m : Masses} (accepted : integrateWith prior regions compute = some m) :
    let f := registeredLikelihood registered reading
    let μ := (uniformPrior prior).restrict (datedSupport regions)
    Enclosed m (∫ x, f x ∂μ) (∫ x, p x * f x ∂μ) (∫ x, (1 - p x) * f x ∂μ) ∧ Integrable f μ := by
  obtain ⟨raw,computed,published⟩ := Option.map_eq_some_iff.mp accepted
  have eq : scale (1 / prior.integral []) raw = m := published
  subst m
  let f := registeredLikelihood registered reading
  have localInt (d : Region) (used : d ∈ regions) : IntegrableOn f (domain d.rows) :=
    registeredLikelihood_integrable d (geometry d used) registered reading (measured d used)
  have supported := (regionalIntegral_support regions f disjoint localInt)
  have bounds := sum_sound regions compute f p computed each
  have includeSupport := datedSupport_subset regions contained
  have uniform (g : Point → ℝ) (fi : ∀ d ∈ regions, IntegrableOn g (domain d.rows)) :
      (∫ x in datedSupport regions, g x ∂uniformPrior prior) =
        regionalIntegral regions g / (prior.integral [] : ℝ) := by
    rw [uniformPrior_integral prior priorOK _ includeSupport, (regionalIntegral_support regions g disjoint fi).2]
  have probabilities (d : Region) (used : d ∈ regions) :
      IntegrableOn (fun x => p x * f x) (domain d.rows) ∧
      IntegrableOn (fun x => (1 - p x) * f x) (domain d.rows) := by
    refine ⟨bounded_product_integrable d p f 1 pm ?_ (localInt d used),
      bounded_product_integrable d (fun x => 1-p x) f 1 (measurable_const.sub pm) ?_ (localInt d used)⟩
    · exact Filter.Eventually.of_forall (fun x => by rw [abs_of_nonneg (unit x).1]; exact (unit x).2)
    · exact Filter.Eventually.of_forall (fun x => by
        rw [abs_of_nonneg (sub_nonneg.mpr (unit x).2)]
        linarith [(unit x).1])
  constructor
  · change Enclosed _ (∫ x in datedSupport regions, f x ∂uniformPrior prior)
      (∫ x in datedSupport regions, p x * f x ∂uniformPrior prior)
      (∫ x in datedSupport regions, (1 - p x) * f x ∂uniformPrior prior)
    rw [uniform f localInt,uniform _ (fun d hd => (probabilities d hd).1),
      uniform _ (fun d hd => (probabilities d hd).2)]
    have h : (0 : ℝ) < (prior.integral [] : ℝ) := by exact_mod_cast area
    have divide {band : Band} {x : ℝ} (bounded : inside band x) :
        inside (1 / prior.integral [] * band.1,1 / prior.integral [] * band.2) (x / (prior.integral [] : ℝ)) := by
      simpa only [inside,Rat.cast_mul,Rat.cast_div,Rat.cast_one,one_div,inv_mul_eq_div] using
        And.intro (div_le_div_of_nonneg_right bounded.1 h.le) (div_le_div_of_nonneg_right bounded.2 h.le)
    exact ⟨divide bounds.1,divide bounds.2.1,divide bounds.2.2⟩
  · exact uniformPrior_integrableOn prior priorOK area includeSupport supported.1

theorem integrate_sound (prior : Region) (priorOK : prior.verified = true) (area : 0 < prior.integral [])
    (regions : List Region) (geometry : ∀ d ∈ regions, d.verified = true)
    (contained : ∀ d ∈ regions, domain d.rows ⊆ domain prior.rows)
    (disjoint : regions.Pairwise (fun d r => AEDisjoint (volume : Measure Point) (domain d.rows) (domain r.rows)))
    (registered : List Sensor) (q : CalibratedForecastInstruments.Instrument) (width : 0 < q.width) (ordered : q.interval.1 ≤ q.interval.2)
    (reading : String → Point → ℝ) (center : Point → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (adopted : ∀ d ∈ regions, FittedReadings d registered reading)
    (measured : ∀ d ∈ regions, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (measurable : Measurable center) (represented : ∀ d ∈ regions, RepresentsAE d registered target (some q.name) center)
    {m : Masses} (accepted : integrate prior regions registered q = some m) :
    let f := registeredLikelihood registered reading
    let μ := (uniformPrior prior).restrict (datedSupport regions)
    Enclosed m (∫ x, f x ∂μ) (∫ x, chance q center x * f x ∂μ) (∫ x, (1 - chance q center x) * f x ∂μ) ∧
      Integrable f μ := by
  have rwpos : (0 : ℝ) < q.width := by exact_mod_cast width
  have realOrder : (q.interval.1 : ℝ) ≤ q.interval.2 := by exact_mod_cast ordered
  exact integrate_weighted_sound prior priorOK area regions geometry contained disjoint registered reading
    (chance q center) measured ((TriangularReadingPrediction.probability_continuous rwpos _ _).measurable.comp measurable)
    (fun x => TriangularReadingPrediction.probability_mem_unit rwpos realOrder (center x))
    (fun d => cell d registered q)
    (fun d used _ h => cell_sound d (geometry d used) registered q reading center target positive
      (adopted d used) (measured d used) measurable (represented d used) h) accepted

#print axioms integrate_sound
#print axioms integrate_weighted_sound
end
end SciCert.UQ.StratigraphicPredictiveRegions
