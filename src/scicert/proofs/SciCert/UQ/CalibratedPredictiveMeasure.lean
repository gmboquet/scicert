import SciCert.UQ.CalibratedMomentMeasure
import SciCert.UQ.TriangularReadingPrediction

/-! The probability of a fresh triangular reading in an adopted interval is
integrated against the likelihood of the fitted instruments. The withheld
instrument's calibrated center and its uncertainty are recovered on each
calibration cell before forming either side of the prediction. -/
namespace SciCert.UQ.CalibratedPredictiveMeasure

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor Response LocalSensor PreparedSensor partitionCalibration prepareSensor
  preparedSensors_source partitionCalibration_roster partitionCalibration_setIntegral localLikelihood addBand)
open CalibratedPosteriorMeasure (registeredLikelihood registeredLikelihood_integrable registeredLikelihood_nonnegative
  FittedReadings CellLikelihood uniformPrior uniformPrior_integral partitionCalibration_likelihood)
open CalibratedMomentMeasure (Represents RepresentsAE)
open ProxyCalibration (inside)
open TriangularReadingPrediction (bounds probability)

abbrev X := Fin 2 → ℝ
abbrev Cell := Region × List LocalSensor

structure Masses where
  evidence : Band
  event : Band
  complement : Band
  deriving DecidableEq

private def Masses.add (a b : Masses) : Masses :=
  ⟨addBand a.evidence b.evidence,addBand a.event b.event,addBand a.complement b.complement⟩

private def divide (b : Band) (area : ℚ) : Band := (b.1 / area,b.2 / area)

private def Masses.normalize (a : Masses) (area : ℚ) : Masses :=
  ⟨divide a.evidence area,divide a.event area,divide a.complement area⟩

def centerBand (r : Region) (s : LocalSensor) : Band :=
  let support := r.extent s.nominal
  (support.1 - s.radius,support.2 + s.radius)

def weighted (e p : Band) : Band := (e.1 * p.1,e.2 * p.2)

def opposite (p : Band) : Band := (1 - p.2,1 - p.1)

abbrev CellRule := String → ℚ → Band → Cell → Option Masses

def cellMasses (name : String) (width : ℚ) (event : Band) (c : Cell) : Option Masses := do
  let s ← c.2.find? (fun s => !s.fitted && s.name == name)
  let lo := localLikelihood c.1 c.2 false
  let hi := localLikelihood c.1 c.2 true
  let b := centerBand c.1 s
  let p := bounds width event.1 event.2 b.1 b.2
  guard (((c.1.verified && lo.regions.all Region.verified) && hi.regions.all Region.verified) &&
    decide (0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1))
  let e := (lo.mass,hi.mass)
  return ⟨e,weighted e p,weighted e (opposite p)⟩

private def total (evaluateCell : Cell → Option Masses) : List Cell → Option Masses
  | [] => some ⟨(0,0),(0,0),(0,0)⟩
  | c :: rest => do return (← evaluateCell c).add (← total evaluateCell rest)

/-- Reconstruct all three normalized bands directly from the original
calibration roster. The withheld sensor contributes no factor to evidence. -/
def replay (base : Region) (registered : List Sensor) (name : String) (width : ℚ) (event : Band)
    (rule : CellRule := cellMasses) : Option Masses := do
  guard (base.verified && decide (0 < base.integral [] ∧ 0 < width ∧ event.1 ≤ event.2))
  let selectedSensors := registered.filter (fun s => s.name == name)
  guard (selectedSensors.map (fun s => (s.fitted,s.instrumentWidth)) = [(false,width)] ∧
    ∀ s ∈ registered, s.fitted = true → s.intervalNoiseWidth = none)
  let sensors ← registered.mapM (prepareSensor base)
  let plan := partitionCalibration sensors base
  guard (plan.regions.all Region.verified)
  let raw ← total (rule name width event) plan.components
  return raw.normalize (base.integral [])

noncomputable section

def Enclosed (raw : Masses) (e a b : ℝ) : Prop :=
  inside raw.evidence e ∧ inside raw.event a ∧ inside raw.complement b

private theorem guard_passed {p : Prop} [Decidable p] {u : Unit} (pass : (guard p : Option Unit) = some u) : p := by
  by_contra missing
  simp [guard,missing] at pass

theorem replay_domain {base registered name width event output} {rule : CellRule}
    (accepted : replay base registered name width event rule = some output) :
    base.verified = true ∧ 0 < base.integral [] ∧ 0 < width ∧ event.1 ≤ event.2 := by
  unfold replay at accepted
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some_iff.mp accepted
  have valid : (base.verified && decide (0 < base.integral [] ∧ 0 < width ∧ event.1 ≤ event.2)) = true :=
    guard_passed checked
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using valid

/-- The adopted width is the original instrument's triangular half-width.
Exactly one named row is selected, and that row is absent from the fit. -/
theorem replay_instrument {base registered name width event output} {rule : CellRule}
    (accepted : replay base registered name width event rule = some output) :
    ((registered.filter fun s => s.name == name).map fun s => (s.fitted,s.instrumentWidth)) =
      [(false,width)] := by
  unfold replay at accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,selected,_⟩ := Option.bind_eq_some_iff.mp rest
  exact (guard_passed selected).1

theorem replay_fitted_points {base registered name width event output} {rule : CellRule}
    (accepted : replay base registered name width event rule = some output) :
    ∀ s ∈ registered, s.fitted = true → s.intervalNoiseWidth = none := by
  unfold replay at accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,selected,_⟩ := Option.bind_eq_some_iff.mp rest
  exact (guard_passed selected).2

theorem cell_evidence (c : Cell) (f : X → ℝ) (model : CellLikelihood c f)
    (fi : IntegrableOn f (domain c.1.rows))
    (valid : ∀ flag, (localLikelihood c.1 c.2 flag).regions.all Region.verified = true) :
    inside ((localLikelihood c.1 c.2 false).mass,(localLikelihood c.1 c.2 true).mass)
      (∫ x in domain c.1.rows, f x) := by
  obtain ⟨readings,roster,widths,errors,agree⟩ := model
  have enclosed := AffineLikelihoodIntegral.triangular_evidence_enclosed c.1 readings widths
    (fun flag r seen => List.all_eq_true.mp (valid flag) r
      (by simpa only [localLikelihood,← roster] using seen))
    errors (fi.congr agree.symm)
  rw [integral_congr_ae agree] at enclosed
  simpa only [inside,localLikelihood,roster] using enclosed

theorem weight_bound (r : Region) (weight f : X → ℝ) (e p : Band)
    (pLo : 0 ≤ p.1) (pHi : 0 ≤ p.2)
    (fi : IntegrableOn f (domain r.rows)) (wi : IntegrableOn (fun x => weight x * f x) (domain r.rows))
    (nonnegative : ∀ x, 0 ≤ f x) (ev : inside e (∫ x in domain r.rows, f x))
    (points : ∀ᵐ x ∂(volume.restrict (domain r.rows)), inside p (weight x)) :
    inside (weighted e p) (∫ x in domain r.rows, weight x * f x) := by
  have lo : (p.1 : ℝ) * (∫ x in domain r.rows, f x) ≤ ∫ x in domain r.rows, weight x * f x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (fi.const_mul _) wi
      (points.mono fun x hx => mul_le_mul_of_nonneg_right hx.1 (nonnegative x))
  have hi : (∫ x in domain r.rows, weight x * f x) ≤ (p.2 : ℝ) * (∫ x in domain r.rows, f x) := by
    rw [← integral_const_mul]
    exact integral_mono_ae wi (fi.const_mul _)
      (points.mono fun x hx => mul_le_mul_of_nonneg_right hx.2 (nonnegative x))
  simp only [weighted,inside,Rat.cast_mul]
  rw [mul_comm (e.1 : ℝ),mul_comm (e.2 : ℝ)]
  exact ⟨(mul_le_mul_of_nonneg_left ev.1 (by exact_mod_cast pLo)).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left ev.2 (by exact_mod_cast pHi))⟩

abbrev Representation := Region → List Sensor → Response → Option String → (X → ℝ) → Prop

private def cellIntegral (c : Cell) (integrand : X → ℝ) : ℝ :=
  ∫ x in domain c.1.rows, integrand x

private def complementLikelihood (width : ℚ) (event : Band) (observable f : X → ℝ) (x : X) : ℝ :=
  (1 - probability width event.1 event.2 (observable x)) * f x

def CellRuleAdmits (representation : Representation) (rule : CellRule) : Prop :=
  ∀ (base : Region) (ps : List (PreparedSensor base)) (c : Cell)
    (member : c ∈ (partitionCalibration ps base).components) (name : String) (width : ℚ) (event : Band)
    (hw : 0 < width) (he : event.1 ≤ event.2) (f observable : X → ℝ) (target : Response)
    (realizes : representation base (ps.map PreparedSensor.sensor) target (some name) observable)
    (law : CellLikelihood c f) (nonnegative : ∀ x, 0 ≤ f x)
    (fi : IntegrableOn f (domain c.1.rows))
    (ai : IntegrableOn (fun x => probability width event.1 event.2 (observable x) * f x) (domain c.1.rows))
    (bi : IntegrableOn (complementLikelihood width event observable f) (domain c.1.rows))
    {raw : Masses} (_run : rule name width event c = some raw),
    Enclosed raw (cellIntegral c f)
      (cellIntegral c (fun x => probability width event.1 event.2 (observable x) * f x))
      (cellIntegral c (complementLikelihood width event observable f))

abbrev CellRuleSound := CellRuleAdmits Represents
abbrev CellRuleSoundAE := CellRuleAdmits RepresentsAE

theorem cell_sound : CellRuleSound cellMasses := by
  intro base ps c member name width event hw he f observable target realizes law nonnegative fi ai bi raw run
  unfold cellMasses at run
  obtain ⟨s,found,next⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,passed,finish⟩ := Option.bind_eq_some_iff.mp next
  let e := ((localLikelihood c.1 c.2 false).mass,(localLikelihood c.1 c.2 true).mass)
  let b := centerBand c.1 s
  let p := bounds width event.1 event.2 b.1 b.2
  have shape : (⟨e,weighted e p,weighted e (opposite p)⟩ : Masses) = raw := Option.some.inj finish
  subst raw
  have gate : (((c.1.verified && (localLikelihood c.1 c.2 false).regions.all Region.verified) &&
      (localLikelihood c.1 c.2 true).regions.all Region.verified) &&
      decide (0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1)) = true := guard_passed passed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at gate
  have ok := gate
  have ev := cell_evidence c f law fi (fun flag => by cases flag <;> first | exact ok.1.1.2 | exact ok.1.2)
  have selected : CalibratedMomentMeasure.localForm target (some name) c.2 = some (s.nominal,s.radius) := by
    simp [CalibratedMomentMeasure.localForm,found]
  have error := CalibratedMomentMeasure.form_error base ps target (some name) observable realizes c member selected
  let weight := fun x => probability width event.1 event.2 (observable x)
  have centered : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside p (weight x) := by
    filter_upwards [Region.extent_ae ok.1.1.1 s.nominal,ae_restrict_mem (domain_closed c.1.rows).measurableSet]
      with x nominal hx
    have dist := abs_le.mp (error x hx)
    apply TriangularReadingPrediction.bounds_sound (a := b.1) (b := b.2) hw he
    simp only [b,centerBand,Rat.cast_sub,Rat.cast_add]
    exact ⟨by linarith [nominal.1,dist.1],by linarith [nominal.2,dist.2]⟩
  have complement : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside (opposite p) (1 - weight x) :=
    centered.mono fun x hx => by
      simp only [opposite,inside,Rat.cast_sub,Rat.cast_one]
      exact ⟨sub_le_sub_left hx.2 1,sub_le_sub_left hx.1 1⟩
  have pr := ok.2
  exact ⟨ev,weight_bound c.1 weight f e p pr.1 (pr.1.trans pr.2.1) fi ai nonnegative ev centered,
    weight_bound c.1 (fun x => 1 - weight x) f e (opposite p)
      (sub_nonneg.mpr pr.2.2) (sub_nonneg.mpr (pr.2.1.trans pr.2.2)) fi bi nonnegative ev complement⟩

private theorem add_inside {a b : Band} {x y : ℝ} (ha : inside a x) (hb : inside b y) :
    inside (addBand a b) (x+y) := by
  simpa only [inside,addBand,Rat.cast_add] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

private theorem total_sound (cs : List Cell) (evaluateCell : Cell → Option Masses) (e a b : Cell → ℝ)
    (valid : ∀ c ∈ cs, ∀ {v}, evaluateCell c = some v → Enclosed v (e c) (a c) (b c))
    {out : Masses} (run : total evaluateCell cs = some out) :
    Enclosed out (cs.map e).sum (cs.map a).sum (cs.map b).sum := by
  induction cs generalizing out with
  | nil =>
    have eq : (⟨(0,0),(0,0),(0,0)⟩ : Masses) = out := Option.some.inj run
    simp [← eq,Enclosed,inside]
  | cons c rest ih =>
    obtain ⟨head,chosen,remaining⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨tail,next,finish⟩ := Option.bind_eq_some_iff.mp remaining
    have eq : head.add tail = out := Option.some.inj finish
    obtain ⟨he,ha,hb⟩ := valid c (by simp) chosen
    obtain ⟨te,ta,tb⟩ := ih (fun cell member => valid cell (List.mem_cons_of_mem _ member)) next
    simpa only [← eq,Enclosed,Masses.add,List.map_cons,List.sum_cons] using
      And.intro (add_inside he te) (And.intro (add_inside ha ta) (add_inside hb tb))

private theorem normalized_inside {b : Band} {q : ℝ} {area : ℚ} (positive : 0 < area)
    (bounded : inside b q) : inside (divide b area) (q / (area : ℝ)) := by
  have nonnegative : (0 : ℝ) ≤ area := by exact_mod_cast positive.le
  simpa only [inside,divide,Rat.cast_div] using
    And.intro (div_le_div_of_nonneg_right bounded.1 nonnegative) (div_le_div_of_nonneg_right bounded.2 nonnegative)

/-- A common verified calibration partition integrates any three enclosed
integrands over the original prior. The denominator is the original area. -/
theorem replay_partition_sound (rule : CellRule) (base : Region) (registered : List Sensor)
    (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event rule = some output)
    (f a b : X → ℝ) (fi : IntegrableOn f (domain base.rows))
    (ai : IntegrableOn a (domain base.rows)) (bi : IntegrableOn b (domain base.rows))
    (correct : ∀ (ps : List (PreparedSensor base)) (c : Cell),
      c ∈ (partitionCalibration ps base).components → ps.map PreparedSensor.sensor = registered →
      ∀ {raw}, rule name width event c = some raw →
        Enclosed raw (cellIntegral c f) (cellIntegral c a) (cellIntegral c b)) :
    Enclosed output (∫ x in domain base.rows, f x ∂(uniformPrior base))
      (∫ x in domain base.rows, a x ∂(uniformPrior base)) (∫ x in domain base.rows, b x ∂(uniformPrior base)) := by
  unfold replay at accepted
  obtain ⟨_,baseGuard,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ps,prepared,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,planGuard,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨raw,computed,finish⟩ := Option.bind_eq_some_iff.mp rest
  have eq : raw.normalize (base.integral []) = output := Option.some.inj finish
  subst output
  have baseCheck : (base.verified && decide (0 < base.integral [] ∧ 0 < width ∧ event.1 ≤ event.2)) = true :=
    guard_passed baseGuard
  simp only [Bool.and_eq_true,decide_eq_true_eq] at baseCheck
  obtain ⟨verified,area,_,_⟩ := baseCheck
  let cells := (partitionCalibration ps base).components
  have roster := preparedSensors_source base registered prepared
  have planCheck : (partitionCalibration ps base).regions.all Region.verified = true := guard_passed planGuard
  let part := fun (g : X → ℝ) (c : Cell) => cellIntegral c g
  have bounded : Enclosed raw (cells.map (part f)).sum (cells.map (part a)).sum (cells.map (part b)).sum := by
    refine total_sound cells (rule name width event) (part f) (part a) (part b) ?_ computed
    intro c member v chosen
    exact correct ps c member roster chosen
  have split (g : X → ℝ) (hi : IntegrableOn g (domain base.rows)) :
      (∫ x in domain base.rows, g x) = (cells.map (part g)).sum := by
    dsimp only [cells, part, cellIntegral]
    exact partitionCalibration_setIntegral (root := base) ps base Subset.rfl
      (List.all_eq_true.mp planCheck) g hi
  rw [← split f fi,← split a ai,← split b bi] at bounded
  unfold Enclosed
  simp only [Masses.normalize,uniformPrior_integral base verified (domain base.rows) Subset.rfl]
  exact ⟨normalized_inside area bounded.1,normalized_inside area bounded.2.1,normalized_inside area bounded.2.2⟩

/-- A bounded measurable chance at the common physical coordinates can
weight the fitted law on any checked calibration cell. -/
theorem replay_weighted_sound (rule : CellRule) (base : Region) (registered : List Sensor)
    (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event rule = some output)
    (reading : String → X → ℝ) (p : X → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (pm : Measurable p) (unit : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (correct : ∀ (ps : List (PreparedSensor base)) (c : Cell)
      (member : c ∈ (partitionCalibration ps base).components),
      ps.map PreparedSensor.sensor = registered →
      let f := registeredLikelihood registered reading
      CellLikelihood c f → (∀ x, 0 ≤ f x) →
      IntegrableOn f (domain c.1.rows) →
      IntegrableOn (fun x => p x * f x) (domain c.1.rows) →
      IntegrableOn (fun x => (1 - p x) * f x) (domain c.1.rows) →
      ∀ {raw}, rule name width event c = some raw →
        Enclosed raw (∫ x in domain c.1.rows, f x)
          (∫ x in domain c.1.rows, p x * f x) (∫ x in domain c.1.rows, (1 - p x) * f x)) :
    let f := registeredLikelihood registered reading
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, p x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1 - p x) * f x ∂(uniformPrior base)
    inside output.evidence e ∧ inside output.event a ∧ inside output.complement b ∧ e = a + b := by
  obtain ⟨verified,_,_,_⟩ := replay_domain accepted
  let f := registeredLikelihood registered reading
  let a := fun x => p x * f x
  let b := fun x => (1 - p x) * f x
  have cf : IntegrableOn f (domain base.rows) := registeredLikelihood_integrable base verified registered reading measured
  have nonneg (x : X) : 0 ≤ f x := registeredLikelihood_nonnegative registered reading x
  have ai : IntegrableOn a (domain base.rows) :=
    CalibratedMomentMeasure.bounded_product_integrable base p f 1 pm
      (Filter.Eventually.of_forall (fun x => by rw [abs_of_nonneg (unit x).1]; exact (unit x).2)) cf
  have bi : IntegrableOn b (domain base.rows) :=
    CalibratedMomentMeasure.bounded_product_integrable base (fun x => 1 - p x) f 1 (measurable_const.sub pm)
      (Filter.Eventually.of_forall (fun x => by
        rw [abs_of_nonneg (sub_nonneg.mpr (unit x).2)]
        linarith [(unit x).1])) cf
  have bounded := replay_partition_sound rule base registered name width event accepted f a b cf ai bi
    (fun ps c member roster _ chosen => by
      have included := (partitionCalibration_roster ps base member).1
      have model := partitionCalibration_likelihood base ps reading (by simpa only [roster] using positive)
        (by simpa only [roster] using fitted) c member
      exact correct ps c member roster (by simpa only [roster,f] using model) nonneg
        (cf.mono_set included) (ai.mono_set included) (bi.mono_set included) chosen)
  have partition : (∫ x in domain base.rows, f x) = (∫ x in domain base.rows, a x) + ∫ x in domain base.rows, b x := by
    rw [← integral_add ai bi]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [a,b]
    ring
  refine ⟨bounded.1,bounded.2.1,bounded.2.2,?_⟩
  change (∫ x in domain base.rows, f x ∂(uniformPrior base)) =
    (∫ x in domain base.rows, a x ∂(uniformPrior base)) + ∫ x in domain base.rows, b x ∂(uniformPrior base)
  simp only [uniformPrior_integral base verified (domain base.rows) Subset.rfl,partition,add_div]

private theorem replay_sound_provided (represents : Representation) (rule : CellRule)
    (correct : CellRuleAdmits represents rule) (base : Region) (registered : List Sensor)
    (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event rule = some output)
    (reading : String → X → ℝ) (observable : X → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (hm : Measurable observable) (rep : represents base registered target (some name) observable) :
    let f := registeredLikelihood registered reading
    let p := fun x => probability width event.1 event.2 (observable x)
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, p x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1 - p x) * f x ∂(uniformPrior base)
    inside output.evidence e ∧ inside output.event a ∧ inside output.complement b ∧ e = a + b := by
  obtain ⟨_,_,hw,he⟩ := replay_domain accepted
  have rwpos : 0 < (width : ℝ) := by exact_mod_cast hw
  have realOrder : (event.1 : ℝ) ≤ event.2 := by exact_mod_cast he
  exact replay_weighted_sound rule base registered name width event accepted reading
    (fun x => probability width event.1 event.2 (observable x)) positive fitted measured
    ((TriangularReadingPrediction.probability_continuous rwpos _ _).measurable.comp hm)
    (fun x => TriangularReadingPrediction.probability_mem_unit rwpos realOrder (observable x))
    (fun ps c member roster law nonneg fi ai bi _ chosen =>
      correct base ps c member name width event hw he _ observable target
        (by simpa only [roster] using rep) law nonneg fi ai bi chosen)

theorem replay_sound_with (rule : CellRule) (correct : CellRuleSound rule) (base : Region)
    (registered : List Sensor) (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event rule = some output)
    (reading : String → X → ℝ) (observable : X → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (hm : Measurable observable) (rep : Represents base registered target (some name) observable) :
    let f := registeredLikelihood registered reading
    let p := fun x => probability width event.1 event.2 (observable x)
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, p x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1 - p x) * f x ∂(uniformPrior base)
    inside output.evidence e ∧ inside output.event a ∧ inside output.complement b ∧ e = a + b :=
  replay_sound_provided Represents rule correct base registered name width event accepted reading observable target
    positive fitted measured hm rep

theorem replay_sound_with_ae (rule : CellRule) (correct : CellRuleSoundAE rule) (base : Region)
    (registered : List Sensor) (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event rule = some output)
    (reading : String → X → ℝ) (observable : X → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (hm : Measurable observable) (rep : RepresentsAE base registered target (some name) observable) :
    let f := registeredLikelihood registered reading
    let p := fun x => probability width event.1 event.2 (observable x)
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, p x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1 - p x) * f x ∂(uniformPrior base)
    inside output.evidence e ∧ inside output.event a ∧ inside output.complement b ∧ e = a + b :=
  replay_sound_provided RepresentsAE rule correct base registered name width event accepted reading observable target
    positive fitted measured hm rep

theorem replay_sound (base : Region) (registered : List Sensor) (name : String) (width : ℚ) (event : Band)
    {output : Masses} (accepted : replay base registered name width event = some output)
    (reading : String → X → ℝ) (observable : X → ℝ) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (hm : Measurable observable) (rep : Represents base registered target (some name) observable) :
    let f := registeredLikelihood registered reading
    let p := fun x => probability width event.1 event.2 (observable x)
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, p x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1 - p x) * f x ∂(uniformPrior base)
    inside output.evidence e ∧ inside output.event a ∧ inside output.complement b ∧ e = a + b :=
  replay_sound_with cellMasses cell_sound base registered name width event accepted reading observable target
    positive fitted measured hm rep

/-- Conditional on the actual center, integrate the independently drawn
instrument error over the translated original reading interval. -/
theorem fresh_event_integral (base : Region) (width : ℚ) (event : Band) (hw : 0 < width) (he : event.1 ≤ event.2)
    (observable likelihood : X → ℝ) :
    (∫ x in domain base.rows, probability width event.1 event.2 (observable x) * likelihood x ∂(uniformPrior base)) =
      ∫ x in domain base.rows, (∫ e in Icc ((event.1 : ℝ) - observable x) ((event.2 : ℝ) - observable x),
        TriangularHistoryEnvelope.kernel width |e|) * likelihood x ∂(uniformPrior base) := by
  apply integral_congr_ae
  filter_upwards [] with x
  rw [TriangularReadingPrediction.probability_integral (w := (width : ℝ)) (lo := (event.1 : ℝ))
    (hi := (event.2 : ℝ)) (by exact_mod_cast hw) (by exact_mod_cast he) (observable x)]

#print axioms replay_instrument
#print axioms replay_fitted_points
#print axioms replay_sound
#print axioms replay_sound_with_ae
#print axioms replay_weighted_sound
#print axioms fresh_event_integral

end
end SciCert.UQ.CalibratedPredictiveMeasure
