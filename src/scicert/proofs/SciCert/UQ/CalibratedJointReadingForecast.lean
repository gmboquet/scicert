import SciCert.UQ.StratigraphicPredictiveRegions

/-! A rectangle of fresh observations has a product chance conditional on
the common physical state. Each calibration cell bounds this product and
integrates both sides against the same fitted likelihood. -/
namespace SciCert.UQ.CalibratedJointReadingForecast

open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor Response LocalSensor PreparedSensor partitionCalibration localLikelihood)
open CalibratedPredictiveMeasure
open CalibratedPosteriorMeasure
open CalibratedMomentMeasure (RepresentsAE localForm form_error_ae)
open StratigraphicPredictiveRegions (Point)
open CalibratedForecastInstruments (Instrument)
open ProxyCalibration (inside)
open MeasureTheory Set

abbrev InstrumentValid := CalibratedForecastInstruments.InstrumentValid
abbrev unitBand := CalibratedForecastInstruments.unitBand
abbrev bands := CalibratedForecastInstruments.bands

private def productBand : List (Instrument × Band) → Band
  | [] => (1,1)
  | (_,b) :: rest => (b.1 * (productBand rest).1,b.2 * (productBand rest).2)

def cellMasses (q : List Instrument) : CellRule := fun _ _ _ c => do
  let chosen ← bands c q
  let lo := localLikelihood c.1 c.2 false
  let hi := localLikelihood c.1 c.2 true
  guard (((c.1.verified && lo.regions.all Region.verified) && hi.regions.all Region.verified) = true)
  let odds := productBand chosen
  let e := (lo.mass,hi.mass)
  return ⟨e,weighted e odds,weighted e (opposite odds)⟩

def replayCell (d : Region) (registered : List Sensor) (qs : List Instrument) : Option Masses := do
  let first ← qs.head?
  replay d registered first.name first.width first.interval (cellMasses qs)

def integrate (prior : Region) (regions : List Region) (registered : List Sensor) (qs : List Instrument) :
    Option Masses :=
  StratigraphicPredictiveRegions.integrateWith prior regions
    (StratigraphicPredictiveRegions.scaleCell (fun d => replayCell d registered qs))

private theorem guard_passed {p : Prop} [Decidable p] {v : Unit} (accepted : (guard p : Option Unit) = some v) : p := by
  by_contra invalid
  simp [guard,invalid] at accepted

private theorem positive_product (qs : List (Instrument × Band)) (valid : ∀ q b, (q,b) ∈ qs → unitBand b) :
    unitBand (productBand qs) := by
  induction qs with
  | nil => simp [productBand,unitBand,CalibratedForecastInstruments.unitBand]
  | cons item rest ih =>
    obtain ⟨q,b⟩ := item
    obtain ⟨a,h,j⟩ := valid q b (by simp)
    obtain ⟨c,k,l⟩ := ih (fun q b used => valid q b (List.mem_cons_of_mem _ used))
    exact ⟨mul_nonneg a c,mul_le_mul h k c (a.trans h),by
      simpa using mul_le_mul j l (c.trans k) (by norm_num : (0 : ℚ) ≤ 1)⟩

noncomputable section

def chance (qs : List Instrument) (centers : String → Point → ℝ) (x : Point) : ℝ :=
  (qs.map (fun q => StratigraphicPredictiveRegions.chance q (centers q.name) x)).prod

/-- Conditional on the one physical state, the adopted independent instrument
errors give the product of the original translated interval masses. -/
theorem chance_noise (qs : List Instrument) (centers : String → Point → ℝ)
    (valid : ∀ q ∈ qs, InstrumentValid q) (x : Point) :
    chance qs centers x = (qs.map (fun q =>
      (TriangularReadingPrediction.noise q.width
        {e | (q.interval.1 : ℝ) ≤ centers q.name x + e ∧ centers q.name x + e ≤ (q.interval.2 : ℝ)}).toReal)).prod := by
  unfold chance
  apply congrArg List.prod
  apply List.map_congr_left
  intro q member
  have hw : (0 : ℝ) < q.width := by exact_mod_cast (valid q member).1
  have order : (q.interval.1 : ℝ) ≤ q.interval.2 := by exact_mod_cast (valid q member).2
  simp only [StratigraphicPredictiveRegions.chance,CalibratedForecastInstruments.chance,
    TriangularReadingPrediction.noise_reading_probability hw order,
    ENNReal.toReal_ofReal (TriangularReadingPrediction.probability_mem_unit hw order _).1]

theorem chance_measurable (qs : List Instrument) (centers : String → Point → ℝ)
    (valid : ∀ q ∈ qs, InstrumentValid q) (measured : ∀ q ∈ qs, Measurable (centers q.name)) :
    Measurable (chance qs centers) := by
  induction qs with
  | nil => exact measurable_const
  | cons q rest ih =>
    have width : (0 : ℝ) < q.width := by exact_mod_cast (valid q (by simp)).1
    exact ((TriangularReadingPrediction.probability_continuous width _ _).measurable.comp
      (measured q (by simp))).mul
      (ih (fun p h => valid p (List.mem_cons_of_mem _ h)) (fun p h => measured p (List.mem_cons_of_mem _ h)))

theorem chance_unit (qs : List Instrument) (centers : String → Point → ℝ) (valid : ∀ q ∈ qs, InstrumentValid q)
    (x : Point) : 0 ≤ chance qs centers x ∧ chance qs centers x ≤ 1 := by
  induction qs with
  | nil => simp [chance]
  | cons q rest ih =>
    have width : (0 : ℝ) < q.width := by exact_mod_cast (valid q (by simp)).1
    have order : (q.interval.1 : ℝ) ≤ q.interval.2 := by exact_mod_cast (valid q (by simp)).2
    have a := TriangularReadingPrediction.probability_mem_unit width order (centers q.name x)
    have b := ih (fun p h => valid p (List.mem_cons_of_mem _ h))
    refine ⟨mul_nonneg a.1 b.1,?_⟩
    simpa only [chance,List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul a.2 b.2 b.1 (by norm_num : (0 : ℝ) ≤ 1)

private theorem product_enclosed (entries : List (Instrument × Band)) (value : Instrument → ℝ)
    (bounds : ∀ q b, (q,b) ∈ entries → unitBand b ∧ inside b (value q)) :
    inside (productBand entries) ((entries.map (fun p => value p.1)).prod) := by
  induction entries with
  | nil => simp [productBand,inside]
  | cons item rest ih =>
    obtain ⟨q,b⟩ := item
    have head := bounds q b (by simp)
    have tailCheck := positive_product rest (fun q b used => (bounds q b (List.mem_cons_of_mem _ used)).1)
    have tail := ih (fun q b used => bounds q b (List.mem_cons_of_mem _ used))
    have headLow : (0 : ℝ) ≤ b.1 := by exact_mod_cast head.1.1
    have tailLow : (0 : ℝ) ≤ (productBand rest).1 := by exact_mod_cast tailCheck.1
    have headHigh : (0 : ℝ) ≤ b.2 := headLow.trans (head.2.1.trans head.2.2)
    simp only [productBand,inside,Rat.cast_mul,List.map_cons,List.prod_cons]
    exact ⟨mul_le_mul head.2.1 tail.1 tailLow (headLow.trans head.2.1),
      mul_le_mul head.2.2 tail.2 (tailLow.trans tail.1) headHigh⟩

export CalibratedForecastInstruments (marginal_bounds)

private theorem chance_bound {qs : List Instrument} {d : Region} (ps : List (PreparedSensor d)) (c : Cell)
    (member : c ∈ (partitionCalibration ps d).components) (centers : String → Point → ℝ) (target : Response)
    (verified : c.1.verified = true) (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE d (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    {entries : List (Instrument × Band)} (opened : bands c qs = some entries) :
    unitBand (productBand entries) ∧
      ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside (productBand entries) (chance qs centers x) := by
  obtain ⟨roster,unit,all⟩ := marginal_bounds ps c member centers target verified valid represented opened
  refine ⟨positive_product entries (fun q b used => unit (q,b) used),?_⟩
  filter_upwards [all] with x bounded
  have enclosed := product_enclosed entries (fun q => StratigraphicPredictiveRegions.chance q (centers q.name) x)
    (fun q b used => ⟨unit (q,b) used,bounded (q,b) used⟩)
  simpa only [chance,← roster,List.map_map,Function.comp_def] using enclosed

theorem cell_sound (qs : List Instrument) (d : Region) (ps : List (PreparedSensor d)) (c : Cell)
    (member : c ∈ (partitionCalibration ps d).components) (name : String) (width : ℚ) (event : Band)
    (f : Point → ℝ) (centers : String → Point → ℝ) (target : Response)
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE d (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    (law : CellLikelihood c f) (nonnegative : ∀ x, 0 ≤ f x)
    (fi : IntegrableOn f (domain c.1.rows))
    (ai : IntegrableOn (fun x => chance qs centers x * f x) (domain c.1.rows))
    (bi : IntegrableOn (fun x => (1 - chance qs centers x) * f x) (domain c.1.rows))
    {raw : Masses} (accepted : cellMasses qs name width event c = some raw) :
    Enclosed raw (∫ x in domain c.1.rows, f x)
      (∫ x in domain c.1.rows, chance qs centers x * f x)
      (∫ x in domain c.1.rows, (1 - chance qs centers x) * f x) := by
  unfold cellMasses at accepted
  obtain ⟨entries,decoded,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,trace,finish⟩ := Option.bind_eq_some_iff.mp rest
  let z := ((localLikelihood c.1 c.2 false).mass,(localLikelihood c.1 c.2 true).mass)
  let b := productBand entries
  have shape : (⟨z,weighted z b,weighted z (opposite b)⟩ : Masses) = raw := Option.some.inj finish
  subst raw
  have checked : ((c.1.verified && (localLikelihood c.1 c.2 false).regions.all Region.verified) &&
      (localLikelihood c.1 c.2 true).regions.all Region.verified) = true := guard_passed trace
  obtain ⟨basis,upper⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨geometry,lower⟩ := Bool.and_eq_true_iff.mp basis
  have evidence := cell_evidence c f law fi (fun flag => by cases flag <;> first | exact lower | exact upper)
  obtain ⟨bound,pointwise⟩ := chance_bound ps c member centers target geometry valid represented decoded
  have outside : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside (opposite b) (1 - chance qs centers x) :=
    pointwise.mono fun _ h => by
      simp only [opposite,inside,Rat.cast_sub,Rat.cast_one]
      exact ⟨sub_le_sub_left h.2 1,sub_le_sub_left h.1 1⟩
  exact ⟨evidence,weight_bound c.1 (chance qs centers) f z b bound.1 (bound.1.trans bound.2.1)
    fi ai nonnegative evidence pointwise,
    weight_bound c.1 _ f z (opposite b) (sub_nonneg.mpr bound.2.2) (sub_nonneg.mpr (bound.2.1.trans bound.2.2))
      fi bi nonnegative evidence outside⟩

theorem integrate_sound (prior : Region) (root : prior.verified = true) (area : 0 < prior.integral [])
    (regions : List Region) (geometry : ∀ d ∈ regions, d.verified = true)
    (contained : ∀ d ∈ regions, domain d.rows ⊆ domain prior.rows)
    (disjoint : regions.Pairwise (fun d r => AEDisjoint (volume : Measure Point) (domain d.rows) (domain r.rows)))
    (registered : List Sensor) (qs : List Instrument) (valid : ∀ q ∈ qs, InstrumentValid q)
    (reading centers : String → Point → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (adopted : ∀ d ∈ regions, FittedReadings d registered reading)
    (measured : ∀ d ∈ regions, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (hm : ∀ q ∈ qs, Measurable (centers q.name))
    (represented : ∀ d ∈ regions, ∀ q ∈ qs, RepresentsAE d registered target (some q.name) (centers q.name))
    {out : Masses} (accepted : integrate prior regions registered qs = some out) :
    let f := registeredLikelihood registered reading
    let μ := (uniformPrior prior).restrict (datedSupport regions)
    Enclosed out (∫ x, f x ∂μ) (∫ x, chance qs centers x * f x ∂μ) (∫ x, (1-chance qs centers x)*f x ∂μ) ∧
      Integrable f μ := by
  have p := chance_measurable qs centers valid hm
  have u := chance_unit qs centers valid
  refine StratigraphicPredictiveRegions.integrate_weighted_sound prior root area regions geometry contained disjoint
    registered reading (chance qs centers) measured p u _ ?_ accepted
  intro d used raw checked
  refine StratigraphicPredictiveRegions.scale_cell_sound d (geometry d used) _ _ _ _ checked ?_
  intro scaled run
  obtain ⟨q,_,computed⟩ := Option.bind_eq_some_iff.mp run
  have bound := replay_weighted_sound (cellMasses qs) d registered q.name q.width q.interval computed
    reading (chance qs centers) positive (adopted d used) (measured d used) p u
    (fun ps c member roster law nonnegative fi ai bi _ done =>
      cell_sound qs d ps c member q.name q.width q.interval _ centers target valid
        (fun sensor enrolled => by simpa only [roster] using represented d used sensor enrolled)
        law nonnegative fi ai bi done)
  exact ⟨bound.1,bound.2.1,bound.2.2.1⟩

#print axioms chance_noise
#print axioms cell_sound
#print axioms integrate_sound
end
end SciCert.UQ.CalibratedJointReadingForecast
