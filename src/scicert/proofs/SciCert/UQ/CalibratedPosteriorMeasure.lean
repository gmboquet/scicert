import SciCert.UQ.CalibratedPolygonPosterior

/-! Assemble the event, complement and total evidence carried by the
actual calibration-cell replays on a common dated region. -/
namespace SciCert.UQ.CalibratedPosteriorMeasure

open CalibratedPolygonPosterior
open AffinePolygonMoments
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open AffineEventIntegral (BandReplay)
open AffineLikelihoodIntegral (Realization realizedLikelihood)
open SciCert.FEM.SimplexIntegration (Coordinates)
open MeasureTheory Set

private def datedExtent (coordinate : Form) (r : Region) : Option Band :=
  if 0 < r.integral [] then some (r.extent coordinate) else none

private def orderedBands : Option Band → Option Band → Bool
  | some a, some b => decide (a.2 ≤ b.1)
  | _, _ => true

/-- Date cells can share an affine clock boundary. Positive-area cells
must have ordered clock intervals, and the geometry certifies their ranges. -/
def datedSeparation (domains : List Region) (coordinate : Form) : Bool :=
  AffineRegionBounds.nonconstant coordinate &&
    decide ((domains.map (datedExtent coordinate)).Pairwise (fun a b => orderedBands a b = true))

noncomputable section

private abbrev Lebesgue := (volume : Measure (Coordinates 2))

def targetEvent (actual : Coordinates 2 → ℝ) (event : Band) : Set (Coordinates 2) :=
  {x | ProxyCalibration.inside event (actual x)}

/-- The original fitted readings use the replayed local observations
and yield the same true likelihood on every calibration cell. -/
def CellLikelihood (cell : Region × List LocalSensor) (likelihood : Coordinates 2 → ℝ) : Prop :=
  ∃ readings : List Realization,
    readings.map Realization.observation = (cell.2.filter LocalSensor.fitted).map likelihoodObservation ∧
    (∀ s ∈ readings, 0 < s.observation.width ∧ 0 ≤ s.observation.radius) ∧
    (∀ᵐ x ∂(Lebesgue.restrict (domain cell.1.rows)),
      ∀ s ∈ readings, |s.residual x - s.observation.residual.realValue x| ≤ (s.observation.radius : ℝ)) ∧
    realizedLikelihood readings =ᵐ[Lebesgue.restrict (domain cell.1.rows)] likelihood

private def readingDensity (reported : Band) (value : ℝ) : ℝ :=
  TriangularHistoryEnvelope.kernel (readingWidth reported) |value - (readingCenter reported : ℝ)|

/-- The actual likelihood uses the fitted original readings, in registry
order, at a single physical nuisance point. -/
def registeredLikelihood {X : Type*} (sensors : List Sensor) (actual : String → X → ℝ)
    (x : X) : ℝ :=
  ((sensors.filter Sensor.fitted).map fun s => readingDensity s.reading (actual s.name x)).prod

/-- Only the fitted reading names and observed bands enter the physical likelihood.
The response enclosures are used to bound this likelihood. -/
def fittedReadings (sensors : List Sensor) : List (String × Band) :=
  (sensors.filter Sensor.fitted).map fun s => (s.name,s.reading)

def fittedLikelihood {X : Type*} (readings : List (String × Band)) (actual : String → X → ℝ)
    (x : X) : ℝ :=
  (readings.map fun r => readingDensity r.2 (actual r.1 x)).prod

theorem registeredLikelihood_from_readings {X : Type*} (sensors : List Sensor)
    (actual : String → X → ℝ) (x : X) :
    registeredLikelihood sensors actual x = fittedLikelihood (fittedReadings sensors) actual x := by
  simp only [registeredLikelihood,fittedLikelihood,fittedReadings,List.map_map]
  rfl

theorem registeredLikelihood_extend {X : Type*} (added old : List Sensor)
    (enabled : ∀ s ∈ added, s.fitted = true) (actual : String → X → ℝ) (x : X) :
    registeredLikelihood (added ++ old.filter Sensor.fitted) actual x =
      ((added.map fun s => TriangularHistoryEnvelope.kernel (readingWidth s.reading)
        |actual s.name x - (readingCenter s.reading : ℝ)|).prod * registeredLikelihood old actual x) := by
  have retained : (old.filter Sensor.fitted).filter Sensor.fitted = old.filter Sensor.fitted := by
    induction old with
    | nil => rfl
    | cons s rest ih =>
      by_cases fit : s.fitted = true <;> simp [fit,ih]
  have all : added.filter Sensor.fitted = added := by
    induction added with
    | nil => rfl
    | cons s rest ih =>
      have head : s.fitted = true := enabled s (by simp)
      have tail : ∀ t ∈ rest, t.fitted = true := fun t h => enabled t (List.mem_cons_of_mem _ h)
      simp [head,ih tail]
  simp only [registeredLikelihood,List.filter_append,retained,all,List.map_append,List.prod_append,readingDensity]

theorem registeredLikelihood_add_fitted {X : Type*} (head : Sensor) (enabled : head.fitted = true)
    (sensors : List Sensor) (actual : String → X → ℝ) (x : X) :
    registeredLikelihood (head :: sensors.filter Sensor.fitted) actual x =
      TriangularHistoryEnvelope.kernel (readingWidth head.reading)
        |actual head.name x - (readingCenter head.reading : ℝ)| * registeredLikelihood sensors actual x := by
  have fitted (p : Sensor) (used : p ∈ [head]) : p.fitted = true := by
    rw [List.mem_singleton.mp used]
    exact enabled
  simpa using registeredLikelihood_extend [head] sensors fitted actual x

private theorem readingDensity_nonnegative (reported : Band) (value : ℝ) : 0 ≤ readingDensity reported value :=
  TriangularHistoryEnvelope.kernel_nonneg _ _

private theorem readingDensity_bound (reported : Band) (value : ℝ) :
    readingDensity reported value ≤ TriangularHistoryEnvelope.kernel (readingWidth reported) 0 := by
  unfold readingDensity TriangularHistoryEnvelope.kernel
  exact div_le_div_of_nonneg_right (max_le_max (le_refl _) (sub_le_sub_left (abs_nonneg _) _)) (sq_nonneg _)

private theorem readingDensity_continuous (reported : Band) : Continuous (readingDensity reported) := by
  unfold readingDensity TriangularHistoryEnvelope.kernel
  exact (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)).div_const _

theorem registeredLikelihood_measurable {X : Type*} [MeasurableSpace X] (sensors : List Sensor)
    (actual : String → X → ℝ) (reading : ∀ s ∈ sensors, s.fitted = true → Measurable (actual s.name)) :
    Measurable (registeredLikelihood sensors actual) := by
  let density := fun s : Sensor => fun z => readingDensity s.reading (actual s.name z)
  have product (rows : List Sensor) (hm : ∀ s ∈ rows, Measurable (density s)) :
      Measurable (fun z => (rows.map fun s => density s z).prod) := by
    induction rows with
    | nil => exact measurable_const
    | cons s tail ih =>
      exact (hm s (by simp)).mul (ih (fun t ht => hm t (List.mem_cons_of_mem _ ht)))
  apply product (sensors.filter Sensor.fitted)
  intro s hs
  obtain ⟨member,fit⟩ := List.mem_filter.mp hs
  exact (readingDensity_continuous s.reading).measurable.comp (reading s member fit)

private theorem product_bounds (rows : List Sensor) (actual : String → ℝ) :
    let product := (rows.map fun s => readingDensity s.reading (actual s.name)).prod
    0 ≤ product ∧ product ≤
      (rows.map fun s => TriangularHistoryEnvelope.kernel (readingWidth s.reading) 0).prod := by
  induction rows with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons s tail ih =>
    have base := readingDensity_nonnegative s.reading (actual s.name)
    have bound := readingDensity_bound s.reading (actual s.name)
    exact ⟨mul_nonneg base ih.1,mul_le_mul bound ih.2 ih.1 (base.trans bound)⟩

theorem registeredLikelihood_nonnegative {X : Type*} (sensors : List Sensor) (actual : String → X → ℝ)
    (x : X) : 0 ≤ registeredLikelihood sensors actual x := by
  exact (product_bounds (sensors.filter Sensor.fitted) (fun name => actual name x)).1

/-- A fitted triangular likelihood is bounded by the product of its registered
instrument peaks. Its measurable realizations are integrable under every finite prior. -/
theorem registeredLikelihood_integrable_of_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (sensors : List Sensor) (actual : String → X → ℝ)
    (measured : AEMeasurable (registeredLikelihood sensors actual) μ) :
    Integrable (registeredLikelihood sensors actual) μ := by
  let fitted := sensors.filter Sensor.fitted
  let cap := fun s : Sensor => TriangularHistoryEnvelope.kernel (readingWidth s.reading) 0
  apply (integrable_const (μ := μ) (fitted.map cap).prod).mono' measured.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (registeredLikelihood_nonnegative sensors actual x)]
  exact (product_bounds fitted (fun name => actual name x)).2

/-- A checked dated region has finite Lebesgue measure. The bounded
triangular product is therefore integrable on it for measurable readings. -/
theorem registeredLikelihood_integrable (base : Region) (checked : base.verified = true)
    (sensors : List Sensor) (actual : String → Coordinates 2 → ℝ)
    (readingMeasurable : ∀ s ∈ sensors, s.fitted = true →
      AEMeasurable (actual s.name) (Lebesgue.restrict (domain base.rows))) :
    IntegrableOn (registeredLikelihood sensors actual) (domain base.rows) := by
  let μ := Lebesgue.restrict (domain base.rows)
  let fitted := sensors.filter Sensor.fitted
  let h := fun s : Sensor => fun x => readingDensity s.reading (actual s.name x)
  have measures (s : Sensor) (inList : s ∈ fitted) : AEMeasurable (h s) μ := by
    obtain ⟨registered, enabled⟩ := List.mem_filter.mp inList
    exact (readingDensity_continuous s.reading).measurable.comp_aemeasurable
      (readingMeasurable s registered enabled)
  have productMeasured (rows : List Sensor) (included : ∀ s ∈ rows, AEMeasurable (h s) μ) :
      AEMeasurable (fun x => (rows.map fun s => h s x).prod) μ := by
    induction rows with
    | nil => simpa only [List.map_nil, List.prod_nil] using
        (aemeasurable_const : AEMeasurable (fun _ : Coordinates 2 => (1 : ℝ)) μ)
    | cons s rest ih =>
      exact (included s (by simp)).mul (ih (fun t ht => included t (List.mem_cons.mpr (Or.inr ht))))
  have unit : Integrable (fun _ : Coordinates 2 => (1 : ℝ)) μ := by
    simpa only [AffineTriangleFan.factorValue, List.map_nil, List.prod_nil] using
      (Region.integrable checked [])
  letI : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp unit
  exact registeredLikelihood_integrable_of_finite μ sensors actual (productMeasured fitted measures)

def FittedReadings (base : Region) (sensors : List Sensor) (actual : String → Coordinates 2 → ℝ) : Prop :=
  ∀ᵐ x ∂(Lebesgue.restrict (domain base.rows)),
    ∀ s ∈ sensors, s.fitted = true → s.Realizes x (actual s.name x)

private def realizedReading (actual : String → Coordinates 2 → ℝ) (sensor : LocalSensor) : Realization :=
  ⟨likelihoodObservation sensor, fun x => actual sensor.name x - (readingCenter sensor.reading : ℝ)⟩

private theorem roster_member {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (paired : List.Forall₂ R as bs) {b : β} (used : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction paired with
  | nil => simp at used
  | @cons a d as ds head tail ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨a, by simp, head⟩
    · obtain ⟨p, hp, link⟩ := ih later
      exact ⟨p, List.mem_cons.mpr (Or.inr hp), link⟩

private theorem realized_density {root region : Region} (sensors : List (PreparedSensor root))
    (locals : List LocalSensor) (paired : List.Forall₂ (PreparedSensor.matchesOn region) sensors locals)
    (actual : String → Coordinates 2 → ℝ) (x : Coordinates 2) :
    realizedLikelihood (locals.map (realizedReading actual)) x =
      (sensors.map fun p => readingDensity p.sensor.reading (actual p.sensor.name x)).prod := by
  have aligned : List.Forall₂ (fun a b : ℝ => a = b)
      (locals.map fun l => (realizedReading actual l).density x)
      (sensors.map fun p => readingDensity p.sensor.reading (actual p.sensor.name x)) := by
    apply List.rel_map _ paired.flip
    intro l p linked
    obtain ⟨s, _, rfl, _⟩ := linked
    rfl
  rw [List.forall₂_eq_eq_eq] at aligned
  simpa only [realizedLikelihood, List.map_map, Function.comp_def] using congrArg List.prod aligned

/-- Each actual replay cell gets its likelihood and error bounds from the
same fitted roster and original response functions. -/
theorem partitionCalibration_likelihood (base : Region) (sensors : List (PreparedSensor base))
    (actual : String → Coordinates 2 → ℝ)
    (positive : ∀ s ∈ sensors.map PreparedSensor.sensor, s.fitted = true → s.reading.1 < s.reading.2)
    (adopted : FittedReadings base (sensors.map PreparedSensor.sensor) actual)
    (cell : Region × List LocalSensor) (used : cell ∈ (partitionCalibration sensors base).components) :
    CellLikelihood cell (registeredLikelihood (sensors.map PreparedSensor.sensor) actual) := by
  obtain ⟨included, sources⟩ := partitionCalibration_roster sensors base used
  let fitted := sensors.filter fun p => p.sensor.fitted
  let locals := cell.2.filter LocalSensor.fitted
  let readings := locals.map (realizedReading actual)
  have paired : List.Forall₂ (PreparedSensor.matchesOn cell.1) fitted locals := by
    apply List.rel_filter _ sources
    intro p l linked
    obtain ⟨s, _, rfl, _⟩ := linked
    exact Iff.rfl
  have original (p : PreparedSensor base) (member : p ∈ fitted) :
      p.sensor ∈ sensors.map PreparedSensor.sensor ∧ p.sensor.fitted = true := by
    obtain ⟨entered, fit⟩ := List.mem_filter.mp member
    exact ⟨List.mem_map.mpr ⟨p, entered, rfl⟩, fit⟩
  refine ⟨readings, ?_, ?_, ?_, ?_⟩
  · simp only [readings, locals, List.map_map, Function.comp_def, realizedReading]
  · intro reading member
    obtain ⟨l, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, entered, linked⟩ := roster_member paired present
    obtain ⟨s, _, rfl, _⟩ := linked
    have width := positive p.sensor (original p entered).1 (original p entered).2
    change 0 < readingWidth p.sensor.reading ∧ 0 ≤ p.curve.radius
    exact ⟨by unfold readingWidth; linarith, p.curve.radius_nonnegative⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset included adopted,
        ae_restrict_mem (AffineRegionBounds.domain_closed cell.1.rows).measurableSet] with x law point
    intro reading member
    obtain ⟨l, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, entered, linked⟩ := roster_member paired present
    obtain ⟨s, selected, rfl, covers⟩ := linked
    have raw := law p.sensor (original p entered).1 (original p entered).2
    have bounded := p.curve.realized_error x (included point) s selected (covers x point)
      (actual p.sensor.name x) raw
    have residual :
        (realizedReading actual (p.localSensor s)).residual x -
            (likelihoodObservation (p.localSensor s)).residual.realValue x =
          actual p.sensor.name x - (branchOutput p.sensor.response.nominal s).realValue x := by
      simp only [realizedReading, likelihoodObservation, PreparedSensor.localSensor, AffineRegionBounds.shift_value,
        Rat.cast_neg]
      ring
    change |(realizedReading actual (p.localSensor s)).residual x -
      (likelihoodObservation (p.localSensor s)).residual.realValue x| ≤ (p.curve.radius : ℝ)
    rw [residual]
    exact bounded
  · filter_upwards [] with x
    simpa only [readings, registeredLikelihood, List.filter_map, List.map_map, Function.comp_def, fitted] using
      realized_density fitted locals paired actual x

private theorem indicator_integral (s t : Set (Coordinates 2)) (measurable : MeasurableSet t)
    (weight : Coordinates 2 → ℝ) :
    (∫ x in s, t.indicator weight x) = ∫ x in s ∩ t, weight x := by
  rw [integral_indicator measurable, Measure.restrict_restrict measurable, inter_comm t]

theorem replayCalibrationCell_enclosed (cell : Region × List LocalSensor) (target : Response) (event : Band)
    (actual likelihood : Coordinates 2 → ℝ)
    (measurable : MeasurableSet (targetEvent actual event))
    (integrable : IntegrableOn likelihood (domain cell.1.rows))
    (model : CellLikelihood cell likelihood)
    (targetError : ∀ x ∈ domain cell.1.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ))
    (checked : ∀ r ∈ (replayCalibrationCell target event cell).lower.2 ++
        (replayCalibrationCell target event cell).upper.2, r.verified = true) :
    let replay := replayCalibrationCell target event cell
    let band := fun f : BandReplay → ℚ => (f replay.lower.1, f replay.upper.1)
    ProxyCalibration.inside (band BandReplay.evidence) (∫ x in domain cell.1.rows, likelihood x) ∧
    ProxyCalibration.inside (band BandReplay.event)
      (∫ x in domain cell.1.rows, (targetEvent actual event).indicator likelihood x) ∧
    ProxyCalibration.inside (band BandReplay.complement)
      (∫ x in domain cell.1.rows, (targetEvent actual event)ᶜ.indicator likelihood x) := by
  obtain ⟨readings, roster, valid, errors, agreement⟩ := model
  let s := domain cell.1.rows
  let selected := targetEvent actual event
  have geometry (upper : Bool) (r : Region)
      (seen : let plan := AffineLikelihoodIntegral.triangular cell.1 (readings.map Realization.observation) upper
        r ∈ plan.regions ++ (AffineEventIntegral.replayBands plan target.nominal event target.radius upper).regions) :
      r.verified = true := by
    apply checked r
    cases upper with
    | false =>
      apply List.mem_append.mpr
      left
      simpa only [replayCalibrationCell, localLikelihood, roster] using seen
    | true =>
      apply List.mem_append.mpr
      right
      simpa only [replayCalibrationCell, localLikelihood, roster] using seen
  have trueIntegrable : IntegrableOn (realizedLikelihood readings) s := Integrable.congr integrable agreement.symm
  have bounds := AffineEventIntegral.replayBands_enclosed cell.1 readings target.nominal event
    target.radius actual valid geometry targetError errors trueIntegrable
  have total : (∫ x in s, realizedLikelihood readings x) = ∫ x in s, likelihood x :=
    integral_congr_ae agreement
  have inside : (∫ x in s ∩ selected, realizedLikelihood readings x) = ∫ x in s ∩ selected, likelihood x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left agreement)
  have other : (∫ x in s \ (s ∩ selected), realizedLikelihood readings x) = ∫ x in s ∩ selectedᶜ, likelihood x := by
    have sets : s \ (s ∩ selected) = s ∩ selectedᶜ := by
      ext x
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [sets]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left agreement)
  rw [indicator_integral _ _ measurable, indicator_integral _ _ measurable.compl]
  dsimp only at bounds
  dsimp only [s, selected, targetEvent, ProxyCalibration.inside] at inside other
  rw [total, inside, other] at bounds
  simpa only [ProxyCalibration.inside, replayCalibrationCell, localLikelihood, roster] using bounds

private theorem sum_inside {α : Type*} (rows : List α) (lower upper : α → ℚ) (actual : α → ℝ)
    (bounded : ∀ row ∈ rows, ProxyCalibration.inside (lower row, upper row) (actual row)) :
    ProxyCalibration.inside ((rows.map lower).sum, (rows.map upper).sum) (rows.map actual).sum := by
  induction rows with
  | nil => simp [ProxyCalibration.inside]
  | cons row rows ih =>
    have head := bounded row (by simp)
    have tail := ih (fun r used => bounded r (List.mem_cons.mpr (Or.inr used)))
    simp only [List.map_cons, List.sum_cons, ProxyCalibration.inside, Rat.cast_add]
    exact ⟨add_le_add head.1 tail.1, add_le_add head.2 tail.2⟩

private theorem replayTotals_inside (cells : List (Region × List LocalSensor)) (target : Response) (event : Band)
    (field : BandReplay → ℚ) (actual : (Region × List LocalSensor) → ℝ)
    (bounds : ∀ cell ∈ cells, let replay := replayCalibrationCell target event cell
      ProxyCalibration.inside (field replay.lower.1, field replay.upper.1) (actual cell)) :
    ProxyCalibration.inside (replayTotals (cells.map (replayCalibrationCell target event)) field)
      (cells.map actual).sum := by
  simp only [replayTotals, List.map_map, Function.comp_def]
  exact sum_inside cells _ _ actual bounds

/-- Sum the published per-cell plans over one checked dated region. Both
event sides use one true likelihood and one target response across its cells. -/
theorem replayCalibration_enclosed (base : Region) (sensors : List (PreparedSensor base))
    (target : Response) (event : Band) (actual likelihood : Coordinates 2 → ℝ)
    (measurable : MeasurableSet (targetEvent actual event))
    (integrable : IntegrableOn likelihood (domain base.rows))
    (targetError : ∀ x ∈ domain base.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ))
    (geometry : ∀ r ∈ (partitionCalibration sensors base).regions, r.verified = true)
    (checked : ∀ cell ∈ (partitionCalibration sensors base).components,
      let replay := replayCalibrationCell target event cell
      ∀ r ∈ replay.lower.2 ++ replay.upper.2, r.verified = true)
    (model : ∀ cell ∈ (partitionCalibration sensors base).components, CellLikelihood cell likelihood) :
    let replays := (partitionCalibration sensors base).components.map (replayCalibrationCell target event)
    ProxyCalibration.inside (replayTotals replays BandReplay.evidence) (∫ x in domain base.rows, likelihood x) ∧
    ProxyCalibration.inside (replayTotals replays BandReplay.event)
      (∫ x in domain base.rows, (targetEvent actual event).indicator likelihood x) ∧
    ProxyCalibration.inside (replayTotals replays BandReplay.complement)
      (∫ x in domain base.rows, (targetEvent actual event)ᶜ.indicator likelihood x) := by
  let cells := (partitionCalibration sensors base).components
  let selected := targetEvent actual event
  let mass (weight : Coordinates 2 → ℝ) (cell : Region × List LocalSensor) :=
    ∫ x in domain cell.1.rows, weight x
  have bounds (cell : Region × List LocalSensor) (member : cell ∈ cells) :
      let replay := replayCalibrationCell target event cell
      let band := fun f : BandReplay → ℚ => (f replay.lower.1, f replay.upper.1)
      ProxyCalibration.inside (band BandReplay.evidence) (mass likelihood cell) ∧
      ProxyCalibration.inside (band BandReplay.event) (mass (selected.indicator likelihood) cell) ∧
      ProxyCalibration.inside (band BandReplay.complement) (mass (selectedᶜ.indicator likelihood) cell) := by
    have included : domain cell.1.rows ⊆ domain base.rows :=
      (partitionCalibration_roster sensors base member).1
    exact replayCalibrationCell_enclosed cell target event actual likelihood measurable
      (integrable.mono_set included) (model cell member) (fun x hx => targetError x (included hx)) (checked cell member)
  have split (weight : Coordinates 2 → ℝ) (fi : IntegrableOn weight (domain base.rows)) :
      (∫ x in domain base.rows, weight x) = (cells.map (mass weight)).sum := by
    dsimp only [cells, mass]
    exact partitionCalibration_setIntegral (root := base) sensors base (fun _ h => h) geometry weight fi
  dsimp only
  rw [split likelihood integrable, split (selected.indicator likelihood) (integrable.indicator measurable),
    split (selectedᶜ.indicator likelihood) (integrable.indicator measurable.compl)]
  exact ⟨replayTotals_inside cells target event BandReplay.evidence (mass likelihood) (fun c h => (bounds c h).1),
    replayTotals_inside cells target event BandReplay.event (mass (selected.indicator likelihood))
      (fun c h => (bounds c h).2.1),
    replayTotals_inside cells target event BandReplay.complement (mass (selectedᶜ.indicator likelihood))
      (fun c h => (bounds c h).2.2)⟩

private theorem add_inside {b c : Band} {x y : ℝ}
    (first : ProxyCalibration.inside b x) (second : ProxyCalibration.inside c y) :
    ProxyCalibration.inside (addBand b c) (x + y) := by
  simp only [ProxyCalibration.inside, addBand, Rat.cast_add]
  exact ⟨add_le_add first.1 second.1, add_le_add first.2 second.2⟩

def EvidenceEnclosed (output : Masses) (e a b : ℝ) : Prop :=
  ProxyCalibration.inside output.evidence e ∧
    ProxyCalibration.inside output.event a ∧ ProxyCalibration.inside output.complement b

def ExtendsEvidence (output : Masses) (base : Region) (event : Band) (actual likelihood : Coordinates 2 → ℝ)
    (e a b : ℝ) : Prop :=
  EvidenceEnclosed output (e + ∫ x in domain base.rows, likelihood x)
    (a + ∫ x in domain base.rows, (targetEvent actual event).indicator likelihood x)
    (b + ∫ x in domain base.rows, (targetEvent actual event)ᶜ.indicator likelihood x)

/-- The actual dated-region replay adds valid event, complement and total
evidence bounds to the running mass. Its final trace supplies all geometry checks. -/
theorem replayCalibratedRegion_enclosed (base : Region) (sensors : List (PreparedSensor base))
    (target : Response) (event : Band) (lag : Option Form) (seed : Masses) (trace : List Region)
    (actual likelihood : Coordinates 2 → ℝ) (e a b : ℝ)
    (seedEvidence : ProxyCalibration.inside seed.evidence e)
    (seedEvent : ProxyCalibration.inside seed.event a)
    (seedComplement : ProxyCalibration.inside seed.complement b)
    (measurable : MeasurableSet (targetEvent actual event))
    (integrable : IntegrableOn likelihood (domain base.rows))
    (targetError : ∀ x ∈ domain base.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ))
    (model : ∀ cell ∈ (partitionCalibration sensors base).components, CellLikelihood cell likelihood)
    (geometry : (replayCalibratedRegion (partitionCalibration sensors base) target event lag seed trace).2.all
      Region.verified = true) :
    let output := (replayCalibratedRegion (partitionCalibration sensors base) target event lag seed trace).1
    ExtendsEvidence output base event actual likelihood e a b := by
  let plan := partitionCalibration sensors base
  have recorded (r : Region)
      (member : r ∈ trace ∨ r ∈ plan.regions ∨ ∃ cell ∈ plan.components,
        let pass := replayCalibrationCell target event cell
        r ∈ pass.lower.2 ++ pass.upper.2) : r.verified = true :=
    List.all_eq_true.mp geometry r (replayCalibratedRegion_records plan target event lag seed trace r member)
  have bounds := replayCalibration_enclosed base sensors target event actual likelihood measurable
    integrable targetError
      (fun r h => recorded r (Or.inr (Or.inl h)))
      (fun cell member r h => recorded r (Or.inr (Or.inr ⟨cell, member, h⟩))) model
  have values := replayCalibratedRegion_totals plan target event lag seed trace
  dsimp only at values bounds ⊢
  unfold ExtendsEvidence EvidenceEnclosed
  rw [values.1, values.2.1, values.2.2]
  exact ⟨add_inside seedEvidence bounds.1, add_inside seedEvent bounds.2.1, add_inside seedComplement bounds.2.2⟩

/-- Bind the dated-region mass theorem to the registered roster selected by
the replay's preparation step. Every retained cell uses the same readings. -/
theorem replayRegisteredReadings_enclosed (base : Region) (registered : List Sensor)
    (sensors : List (PreparedSensor base)) (prepared : registered.mapM (prepareSensor base) = some sensors)
    (reading : String → Coordinates 2 → ℝ) (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (adopted : FittedReadings base registered reading)
    (target : Response) (event : Band) (lag : Option Form) (seed : Masses) (trace : List Region)
    (actual : Coordinates 2 → ℝ) (e a b : ℝ)
    (seedEvidence : ProxyCalibration.inside seed.evidence e)
    (seedEvent : ProxyCalibration.inside seed.event a)
    (seedComplement : ProxyCalibration.inside seed.complement b)
    (measurable : MeasurableSet (targetEvent actual event))
    (readingMeasurable : ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain base.rows)))
    (targetError : ∀ x ∈ domain base.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ))
    (geometry : (replayCalibratedRegion (partitionCalibration sensors base) target event lag seed trace).2.all
      Region.verified = true) :
    let output := (replayCalibratedRegion (partitionCalibration sensors base) target event lag seed trace).1
    ExtendsEvidence output base event actual (registeredLikelihood registered reading) e a b := by
  have roster := preparedSensors_source base registered prepared
  have baseRecorded : base ∈ (partitionCalibration sensors base).regions := by
    cases sensors <;> simp [partitionCalibration]
  have baseChecked : base.verified = true := List.all_eq_true.mp geometry base
    (replayCalibratedRegion_records (partitionCalibration sensors base) target event lag seed trace base
      (Or.inr (Or.inl baseRecorded)))
  have integrable := registeredLikelihood_integrable base baseChecked registered reading readingMeasurable
  have model (cell : Region × List LocalSensor) (used : cell ∈ (partitionCalibration sensors base).components) :
      CellLikelihood cell (registeredLikelihood registered reading) := by
    have widths : ∀ s ∈ sensors.map PreparedSensor.sensor, s.fitted = true → s.reading.1 < s.reading.2 := by
      simpa only [roster] using positive
    have readings : FittedReadings base (sensors.map PreparedSensor.sensor) reading := by
      simpa only [roster] using adopted
    simpa only [roster] using partitionCalibration_likelihood base sensors reading widths readings cell used
  exact replayCalibratedRegion_enclosed base sensors target event lag seed trace actual
    (registeredLikelihood registered reading) e a b seedEvidence seedEvent seedComplement
    measurable integrable targetError model geometry

def regionalIntegral (domains : List Region) (weight : Coordinates 2 → ℝ) : ℝ :=
  (domains.map fun r => ∫ x in domain r.rows, weight x).sum

/-- The successive numerical states enclose the total integrals over the
dated-region list. A skipped region of checked zero area contributes zero. -/
theorem replayRegions_enclosed (registered : List Sensor) (target : Response) (event : Band) (lag : Option Form)
    (reading : String → Coordinates 2 → ℝ) (actual : Coordinates 2 → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (measurable : MeasurableSet (targetEvent actual event))
    (domains : List Region) (state : Integrated) {result : Integrated}
    (accepted : replayRegions registered target event lag domains state = some result)
    (geometry : result.geometry = true)
    (recorded : ∀ d ∈ domains, d ∈ state.regions)
    (e a b : ℝ) (seed : EvidenceEnclosed state.masses e a b)
    (adopted : ∀ d ∈ domains, FittedReadings d registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain d.rows)))
    (within : ∀ d ∈ domains, ∀ x ∈ domain d.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ)) :
    let likelihood := registeredLikelihood registered reading
    let selected := targetEvent actual event
    EvidenceEnclosed result.masses (e + regionalIntegral domains likelihood)
      (a + regionalIntegral domains (selected.indicator likelihood))
      (b + regionalIntegral domains (selectedᶜ.indicator likelihood)) := by
  let likelihood := registeredLikelihood registered reading
  let selected := targetEvent actual event
  induction domains generalizing state result e a b with
  | nil =>
    have same : state = result := Option.some.inj accepted
    simpa [regionalIntegral, same] using seed
  | cons base rest ih =>
    have baseRecorded : base ∈ state.regions := recorded base (by simp)
    have checked : base.verified = true := List.all_eq_true.mp geometry base
      (replayRegions_keeps registered target event lag (base :: rest) state accepted baseRecorded)
    have listed (d : Region) (used : d ∈ rest) : d ∈ base :: rest := List.mem_cons.mpr (Or.inr used)
    have laterAdopted (d : Region) (used : d ∈ rest) := adopted d (listed d used)
    have laterMeasured (d : Region) (used : d ∈ rest) := measured d (listed d used)
    have laterWithin (d : Region) (used : d ∈ rest) := within d (listed d used)
    by_cases active : 0 < base.integral []
    · rw [replayRegions, if_pos active] at accepted
      cases prepared : registered.mapM (prepareSensor base) with
      | none => simp [prepared] at accepted
      | some sensors =>
        let next := replayRegion base sensors target event lag state
        have runTail : replayRegions registered target event lag rest next = some result := by
          simpa only [prepared, next] using accepted
        have nextChecked : next.geometry = true :=
          List.all_eq_true.mpr fun r used => List.all_eq_true.mp geometry r
            (replayRegions_keeps registered target event lag rest next runTail used)
        have nextRecorded (d : Region) (used : d ∈ rest) : d ∈ next.regions :=
          replayCalibratedRegion_records (partitionCalibration sensors base) target event lag state.masses state.regions
            d (Or.inl (recorded d (listed d used)))
        have accrued := replayRegisteredReadings_enclosed base registered sensors prepared reading positive
          (adopted base (by simp)) target event lag state.masses state.regions actual e a b seed.1 seed.2.1 seed.2.2
          measurable (measured base (by simp)) (within base (by simp)) nextChecked
        have tailBounds := ih (state := next) (result := result) (accepted := runTail) (geometry := geometry)
          (recorded := nextRecorded)
          (e := e + ∫ x in domain base.rows, likelihood x)
          (a := a + ∫ x in domain base.rows, selected.indicator likelihood x)
          (b := b + ∫ x in domain base.rows, selectedᶜ.indicator likelihood x)
          (seed := accrued) (adopted := laterAdopted) (measured := laterMeasured) (within := laterWithin)
        simpa only [regionalIntegral, List.map_cons, List.sum_cons, add_assoc] using tailBounds
    · rw [replayRegions, if_neg active] at accepted
      have null := Region.null_of_nonpositive_area checked (le_of_not_gt active)
      have integralZero (weight : Coordinates 2 → ℝ) : (∫ x in domain base.rows, weight x) = 0 :=
        setIntegral_measure_zero _ null
      have tailBounds := ih (state := state) (result := result) (accepted := accepted) (geometry := geometry)
        (recorded := fun d used => recorded d (listed d used)) (e := e) (a := a) (b := b)
        (seed := seed) (adopted := laterAdopted) (measured := laterMeasured) (within := laterWithin)
      simpa only [regionalIntegral, List.map_cons, List.sum_cons, integralZero, zero_add] using tailBounds

private theorem normalized_inside {band : Band} {value : ℝ} {area : ℚ} (positive : 0 < area)
    (bounded : ProxyCalibration.inside band value) :
    ProxyCalibration.inside (band.1 / area, band.2 / area) (value / (area : ℝ)) := by
  have scale : (0 : ℝ) ≤ (area : ℝ) := by exact_mod_cast positive.le
  simp only [ProxyCalibration.inside, Rat.cast_div]
  exact ⟨div_le_div_of_nonneg_right bounded.1 scale, div_le_div_of_nonneg_right bounded.2 scale⟩

/-- The public polygon integration uses the same positive prior area for
all dated regions and all three posterior evidence quantities. -/
theorem integrate_normalized_enclosed (domains : List Region) (area : ℚ) (target : Response) (event : Band)
    (registered : List Sensor) (lag : Option Form) {result : Integrated}
    (accepted : integrate domains area target event registered lag = some result) (geometry : result.geometry = true)
    (reading : String → Coordinates 2 → ℝ) (actual : Coordinates 2 → ℝ)
    (measurable : MeasurableSet (targetEvent actual event))
    (adopted : ∀ d ∈ domains, FittedReadings d registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain d.rows)))
    (within : ∀ d ∈ domains, ∀ x ∈ domain d.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ)) :
    let likelihood := registeredLikelihood registered reading
    let selected := targetEvent actual event
    EvidenceEnclosed result.masses (regionalIntegral domains likelihood / (area : ℝ))
      (regionalIntegral domains (selected.indicator likelihood) / (area : ℝ))
      (regionalIntegral domains (selectedᶜ.indicator likelihood) / (area : ℝ)) := by
  obtain ⟨positive, widths, replay, recorded, rfl⟩ := integrate_valid accepted
  have seed : EvidenceEnclosed (initialReplay domains registered).masses 0 0 0 := by
    simp [initialReplay, empty, EvidenceEnclosed, ProxyCalibration.inside]
  have unscaled := replayRegions_enclosed registered target event lag reading actual widths measurable domains
    (initialReplay domains registered) recorded geometry (fun _ used => used) 0 0 0 seed adopted measured within
  dsimp only at unscaled ⊢
  simp only [zero_add] at unscaled
  exact ⟨normalized_inside positive unscaled.1, normalized_inside positive unscaled.2.1,
    normalized_inside positive unscaled.2.2⟩

def datedSupport : List Region → Set (Coordinates 2)
  | [] => ∅
  | d :: rest => domain d.rows ∪ datedSupport rest

theorem mem_datedSupport (domains : List Region) (x : Coordinates 2) :
    x ∈ datedSupport domains ↔ ∃ d ∈ domains, x ∈ domain d.rows := by
  induction domains with
  | nil => simp [datedSupport]
  | cons d rest ih =>
    rw [datedSupport, Set.mem_union, ih]
    constructor
    · rintro (inside | ⟨q, used, inside⟩)
      · exact ⟨d, by simp, inside⟩
      · exact ⟨q, List.mem_cons.mpr (Or.inr used), inside⟩
    · rintro ⟨q, used, inside⟩
      rcases List.mem_cons.mp used with rfl | later
      · exact Or.inl inside
      · exact Or.inr ⟨q, later, inside⟩

theorem datedSupport_measurable (domains : List Region) : MeasurableSet (datedSupport domains) := by
  induction domains with
  | nil => exact MeasurableSet.empty
  | cons d rest ih => exact (AffineRegionBounds.domain_closed d.rows).measurableSet.union ih

theorem datedSupport_subset (domains : List Region) {s : Set (Coordinates 2)}
    (included : ∀ d ∈ domains, domain d.rows ⊆ s) : datedSupport domains ⊆ s := by
  induction domains with
  | nil => exact empty_subset _
  | cons d rest ih =>
    exact union_subset (included d (by simp)) (ih (fun q used => included q (List.mem_cons.mpr (Or.inr used))))

private theorem datedPair_disjoint (coordinate : Form) (vary : AffineRegionBounds.nonconstant coordinate = true)
    (a b : Region) (aChecked : a.verified = true) (bChecked : b.verified = true)
    (ordered : orderedBands (datedExtent coordinate a) (datedExtent coordinate b) = true) :
    AEDisjoint Lebesgue (domain a.rows) (domain b.rows) := by
  by_cases aActive : 0 < a.integral []
  · by_cases bActive : 0 < b.integral []
    · have separated : (a.extent coordinate).2 ≤ (b.extent coordinate).1 := by
        simpa [datedExtent, orderedBands, aActive, bActive] using ordered
      have between : ((a.extent coordinate).2 : ℝ) ≤ ((b.extent coordinate).1 : ℝ) := by
        exact_mod_cast separated
      change Lebesgue (domain a.rows ∩ domain b.rows) = 0
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_imp_of_ae_restrict (Region.extent_ae aChecked coordinate),
        ae_imp_of_ae_restrict (Region.extent_ae bChecked coordinate),
        AffineRegionBounds.avoids_level coordinate (a.extent coordinate).2 vary] with x ar br away
      rintro ⟨ha, hb⟩
      exact away (le_antisymm (ar ha).2 (between.trans (br hb).1))
    · exact measure_mono_null inter_subset_right (Region.null_of_nonpositive_area bChecked (le_of_not_gt bActive))
  · exact measure_mono_null inter_subset_left (Region.null_of_nonpositive_area aChecked (le_of_not_gt aActive))

theorem datedSeparation_sound (domains : List Region) (coordinate : Form)
    (geometry : ∀ r ∈ domains, r.verified = true) (pass : datedSeparation domains coordinate = true) :
    domains.Pairwise (fun a b => AEDisjoint Lebesgue (domain a.rows) (domain b.rows)) := by
  simp only [datedSeparation, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_map] at pass
  obtain ⟨vary, ordered⟩ := pass
  induction domains with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    refine List.pairwise_cons.mpr ⟨?_, ih (fun b used => geometry b (List.mem_cons.mpr (Or.inr used))) tail⟩
    intro b used
    exact datedPair_disjoint coordinate vary a b (geometry a (by simp))
      (geometry b (List.mem_cons.mpr (Or.inr used))) (before b used)

private theorem aedisjoint_datedSupport (s : Set (Coordinates 2)) (domains : List Region)
    (disjoint : ∀ d ∈ domains, AEDisjoint Lebesgue s (domain d.rows)) : AEDisjoint Lebesgue s (datedSupport domains) := by
  induction domains with
  | nil => simp [datedSupport, AEDisjoint]
  | cons d rest ih =>
    exact (disjoint d (by simp)).union_right (ih (fun q used => disjoint q (List.mem_cons.mpr (Or.inr used))))

theorem regionalIntegral_support (domains : List Region) (weight : Coordinates 2 → ℝ)
    (disjoint : domains.Pairwise (fun d r => AEDisjoint Lebesgue (domain d.rows) (domain r.rows)))
    (integrable : ∀ d ∈ domains, IntegrableOn weight (domain d.rows)) :
    IntegrableOn weight (datedSupport domains) ∧
      regionalIntegral domains weight = ∫ x in datedSupport domains, weight x := by
  induction domains with
  | nil => simp [regionalIntegral, datedSupport]
  | cons d rest ih =>
    obtain ⟨separated, later⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨tailInt, tailValue⟩ := ih later (fun q used => integrable q (List.mem_cons.mpr (Or.inr used)))
    have headInt := integrable d (by simp)
    refine ⟨headInt.union tailInt, ?_⟩
    change (∫ x in domain d.rows, weight x) + regionalIntegral rest weight =
      ∫ x in domain d.rows ∪ datedSupport rest, weight x
    rw [tailValue, integral_union_ae (aedisjoint_datedSupport (domain d.rows) rest separated)
      (datedSupport_measurable rest).nullMeasurableSet headInt tailInt]

def uniformPrior (prior : Region) : Measure (Coordinates 2) :=
  (Lebesgue (domain prior.rows))⁻¹ • Lebesgue.restrict (domain prior.rows)

private theorem prior_area_nonzero (prior : Region) (checked : prior.verified = true)
    (positive : 0 < prior.integral []) : Lebesgue (domain prior.rows) ≠ 0 := by
  intro empty
  have area := Region.area_sound checked
  rw [Measure.real, empty, ENNReal.toReal_zero] at area
  exact (ne_of_gt positive) (by exact_mod_cast area)

theorem uniformPrior_univ (prior : Region) (checked : prior.verified = true) (positive : 0 < prior.integral []) :
    uniformPrior prior univ = 1 := by
  rw [uniformPrior, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (prior_area_nonzero prior checked positive) (Region.area_finite checked)

theorem uniformPrior_integrableOn (prior : Region) (checked : prior.verified = true)
    (positive : 0 < prior.integral []) {s : Set (Coordinates 2)} (included : s ⊆ domain prior.rows)
    {f : Coordinates 2 → ℝ} (integrable : IntegrableOn f s) :
    IntegrableOn f s (uniformPrior prior) := by
  unfold IntegrableOn uniformPrior
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset included]
  exact integrable.smul_measure (ENNReal.inv_ne_top.mpr (prior_area_nonzero prior checked positive))

theorem uniformPrior_integral (prior : Region) (checked : prior.verified = true) (s : Set (Coordinates 2))
    (included : s ⊆ domain prior.rows) (weight : Coordinates 2 → ℝ) :
    (∫ x in s, weight x ∂(uniformPrior prior)) = (∫ x in s, weight x) / (prior.integral [] : ℝ) := by
  rw [uniformPrior, Measure.restrict_smul, Measure.restrict_restrict_of_subset included, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  change (Lebesgue.real (domain prior.rows))⁻¹ * (∫ x in s, weight x) = _
  rw [← Region.area_sound checked, div_eq_mul_inv, mul_comm]

/-- The actual replay encloses evidence on the true conditioned support
under the uniform physical prior, including both sides of the target event. -/
theorem integrate_uniform_enclosed (prior : Region) (priorChecked : prior.verified = true)
    (domains : List Region) (target : Response) (event : Band) (registered : List Sensor) (lag : Option Form)
    {result : Integrated}
    (accepted : integrate domains (prior.integral []) target event registered lag = some result)
    (geometry : result.geometry = true)
    (contained : ∀ d ∈ domains, domain d.rows ⊆ domain prior.rows)
    (disjoint : domains.Pairwise (fun a b => AEDisjoint Lebesgue (domain a.rows) (domain b.rows)))
    (reading : String → Coordinates 2 → ℝ) (actual : Coordinates 2 → ℝ)
    (measurable : MeasurableSet (targetEvent actual event))
    (adopted : ∀ d ∈ domains, FittedReadings d registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain d.rows)))
    (within : ∀ d ∈ domains, ∀ x ∈ domain d.rows, |actual x - target.nominal.realValue x| ≤ (target.radius : ℝ)) :
    let likelihood := registeredLikelihood registered reading
    let selected := targetEvent actual event
    EvidenceEnclosed result.masses
      (∫ x in datedSupport domains, likelihood x ∂(uniformPrior prior))
      (∫ x in datedSupport domains, selected.indicator likelihood x ∂(uniformPrior prior))
      (∫ x in datedSupport domains, selectedᶜ.indicator likelihood x ∂(uniformPrior prior)) := by
  let likelihood := registeredLikelihood registered reading
  let selected := targetEvent actual event
  have localIntegral (d : Region) (used : d ∈ domains) : IntegrableOn likelihood (domain d.rows) :=
    registeredLikelihood_integrable d (List.all_eq_true.mp geometry d (integrate_records accepted used))
      registered reading (measured d used)
  have uniform (weight : Coordinates 2 → ℝ) (fi : ∀ d ∈ domains, IntegrableOn weight (domain d.rows)) :
      (∫ x in datedSupport domains, weight x ∂(uniformPrior prior)) =
        regionalIntegral domains weight / (prior.integral [] : ℝ) := by
    rw [uniformPrior_integral prior priorChecked _ (datedSupport_subset domains contained),
      (regionalIntegral_support domains weight disjoint fi).2]
  dsimp only
  rw [uniform likelihood localIntegral,
    uniform (selected.indicator likelihood) (fun d used => (localIntegral d used).indicator measurable),
    uniform (selectedᶜ.indicator likelihood) (fun d used => (localIntegral d used).indicator measurable.compl)]
  exact integrate_normalized_enclosed domains (prior.integral []) target event registered lag
    accepted geometry reading actual measurable adopted measured within

#print axioms partitionCalibration_likelihood
#print axioms registeredLikelihood_integrable
#print axioms replayCalibrationCell_enclosed
#print axioms replayCalibration_enclosed
#print axioms replayCalibratedRegion_enclosed
#print axioms replayRegisteredReadings_enclosed
#print axioms replayRegions_enclosed
#print axioms integrate_normalized_enclosed
#print axioms uniformPrior_univ
#print axioms datedSeparation_sound
#print axioms integrate_uniform_enclosed
end
end SciCert.UQ.CalibratedPosteriorMeasure
