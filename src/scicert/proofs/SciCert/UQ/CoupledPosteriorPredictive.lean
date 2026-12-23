import SciCert.UQ.CalibratedPredictiveMeasure
import SciCert.UQ.CoupledPosteriorReadingLaw

/-! Posterior probabilities for a new reading of an original withheld instrument.
The fitted readings and both predictive masses use the same physical history.
Conditioning requires positive lower evidence under the named prior. -/
namespace SciCert.UQ.CoupledPosteriorPredictive

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics MeasureTheory
open AffinePolygonMoments (Band)
open CalibratedPredictiveMeasure (CellRule CellRuleSound)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction reconstruct)
open CoupledPosteriorMeasure (registeredSensors physicalLikelihood likelihood_measurable replay_inputs)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CalibratedPosteriorBounds (Contains MassBound weightedBand weightedMass)
open CalibratedPosteriorMixture (Prior)

structure Registration where
  channel : String
  chart : Value
  lower : ℚ
  upper : ℚ
  interval : Band
  source : String
  calibration : String

/-- Bind the reported interval to the original channel chart, reading and calibration. -/
def readInstrument (f : List (String × Value)) (wrapper model : Value) : Option Registration := do
  let channel ← AffineMeasurementOriginals.label? (← field? f "channel")
  let chart ← field? f "unit"
  let u ← MeasureSource.unit? 256 chart
  let lo ← rational? 256 (← field? f "lower")
  let hi ← rational? 256 (← field? f "upper")
  let .object m := model | none
  let .object cs ← field? m "channels" | none
  let sensor ← object? ["quantity","unit","support","source"] (← field? cs channel)
  let original ← MeasureSource.unit? 256 (← field? sensor "unit")
  guard (lo ≤ hi ∧ original.type = u.type)
  let .string pin ← field? sensor "source" | none
  let .object w := wrapper | none
  let .object curves ← field? w "calibrations" | none
  let .string curve ← field? curves channel | none
  return ⟨channel,chart,lo,hi,(u.scale*lo+u.offset,u.scale*hi+u.offset),pin,curve⟩

def registration (request wrapper model : Value) (integrated : Bool := false) : Option Registration := do
  let .object q := request | none
  literal? (if integrated then "scicert-coupled-history-posterior-request/4" else
    "scicert-coupled-history-posterior-request/3") (← field? q "format")
  let f ← object? ["channel","unit","lower","upper","noise_law"] (← field? q "future_reading")
  literal? "fresh-conditionally-independent-triangular-reading/v1" (← field? f "noise_law")
  let item ← readInstrument f wrapper model
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  guard (item.channel ∈ withheld)
  return item

abbrev Rows := List (String × (Band × Band))
abbrev Reports := List (String × Option Band)

def bands (rows : Rows) (w : WorldIntegrals) : Band × Band :=
  (rows.lookup w.name).getD ((0,0),(0,0))

def expected (rows : Rows) (w : WorldIntegrals) : CalibratedPredictiveMeasure.Masses :=
  ⟨w.integral.masses.evidence,(bands rows w).1,(bands rows w).2⟩

def rowsOK {n} (s : Reconstruction) (lookup : String → String → Option (World n)) (query : Registration)
    (width : ℚ) (rows : Rows) (rule : CellRule := CalibratedPredictiveMeasure.cellMasses) : Bool :=
  decide (query.channel ∈ s.withheld ∧ 0 < width ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
    (rows.map Prod.fst).Nodup) && s.worlds.all fun row =>
    match lookup row.name row.lawPin with
    | none => false
    | some w =>
      let m := expected rows row
      decide (0 ≤ m.evidence.1 ∧ 0 ≤ m.event.1 ∧ 0 ≤ m.complement.1 ∧
        CalibratedPredictiveMeasure.replay row.base (registeredSensors w s.withheld)
          query.channel width query.interval rule = some m)

private def weight (p : Prior) (w : WorldIntegrals) : ℚ := (p.lookup ("",w.name)).getD 0
def evidence (w : WorldIntegrals) : Band := w.integral.masses.evidence

private def prediction (s : Reconstruction) (rows : Rows) (p : Prior) : Option Band :=
  if 0 < (weightedBand s.worlds (weight p) evidence).1 then
    some (CalibratedPosteriorMixture.probability (weightedBand s.worlds (weight p) (fun w => (bands rows w).1))
      (weightedBand s.worlds (weight p) (fun w => (bands rows w).2)))
  else none

def report (s : Reconstruction) (rows : Rows) : Option Reports :=
  some (s.priors.map fun (k,p) => (k,prediction s rows p))

def hull (reports : Reports) : Option Band :=
  if reports.all (fun r => r.2.isSome) then CalibratedPosteriorStudy.hull? (reports.filterMap Prod.snd)
  else none

def kind (fitted : String) (reports : Reports) : String :=
  if fitted == "exact-model-conditional-posterior" && reports.any (fun r =>
    match r.2 with | some b => b.1 != b.2 | none => false) then "outer-enclosure" else fitted

noncomputable section

variable {n : Nat} {w : World n} {withheld : List String}

private def chance (m : ForecastModel w withheld) (q : Registration) (width : ℚ) (z : Fin n → ℝ) : ℝ :=
  TriangularReadingPrediction.probability width q.interval.1 q.interval.2 (m.calibrated q.channel z)

/-- Integrated probability of the queried future reading, or its complement, on the original physical prior. -/
def readingMass (m : ForecastModel w withheld) (q : Registration) (width : ℚ) (event : Bool) : ℝ :=
  ∫ z, (if event then chance m q width z else 1 - chance m q width z) *
    physicalLikelihood m.toWorldModel z ∂(CoupledPosteriorPrior.originalPrior w)

def Physical {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (q : Registration) (width : ℚ) (a b : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
    a row.name = readingMass m q width true ∧ b row.name = readingMass m q width false

private theorem original_bounds (rule : CellRule) (correct : CellRuleSound rule) {s : Reconstruction} {q : Registration} {width : ℚ} {rows : Rows}
    (lookup : String → String → Option (World n)) (dimension : n = 1 ∨ n = 2)
    (roster : CoupledPosteriorPhysicalMixture.OriginalRoster s lookup)
    (checked : rowsOK s lookup q width rows rule = true) (a b : String → ℝ) (models : Physical s lookup q width a b)
    (row : WorldIntegrals) (member : row ∈ s.worlds) :
    MassBound (evidence row) (a row.name + b row.name) ∧
    MassBound (bands rows row).1 (a row.name) ∧ MassBound (bands rows row).2 (b row.name) ∧
    ∃ w, lookup row.name row.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
      m.originalEvidence = a row.name + b row.name ∧
      CoupledPosteriorReadingLaw.eventMass m q.channel width q.interval = ENNReal.ofReal (a row.name) := by
  obtain ⟨source,found,run⟩ := roster row member
  obtain ⟨w,hw,m,ha,hb⟩ := models row member
  cases Option.some.inj (found.symm.trans hw)
  have checks := Bool.and_eq_true_iff.mp checked
  have selected : q.channel ∈ s.withheld ∧ 0 < width ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
      (rows.map Prod.fst).Nodup := of_decide_eq_true checks.1
  have memberKey : some q.channel ∈ none :: s.withheld.map some := by simp [selected.1]
  have rowCheck := List.all_eq_true.mp checks.2 row member
  simp only [found,decide_eq_true_eq] at rowCheck
  obtain ⟨elow,alow,blow,accepted⟩ := rowCheck
  obtain ⟨base,_,integrated⟩ := replay_inputs row.name row.lawPin s.eventBand s.order run
  have measurable := (m.original_measurable memberKey).comp (CoupledPosteriorDomain.clocks_continuous n).measurable
  have domain := CalibratedPredictiveMeasure.replay_domain accepted
  have product := CoupledPosteriorReadingLaw.original_reading_event m q.channel width q.interval
    dimension base domain.1 domain.2.1 selected.1 domain.2.2.1 domain.2.2.2
  have bound := CalibratedPredictiveMeasure.replay_sound_with rule correct row.base _ q.channel width q.interval accepted
    m.toWorldModel.reading (m.observable (some q.channel)) (CalibratedPosteriorSensors.response source.target)
    (CalibratedPolygonPosterior.integrate_valid integrated).2.1 (m.toWorldModel.fittedReadings dimension base)
    (fun sensor hs fit => (m.toWorldModel.reading_measurable sensor hs fit).aemeasurable)
    measurable (CoupledPosteriorPhysicalMoments.represents m dimension base _ memberKey)
  have hm : Measurable (chance m q width) :=
    (TriangularReadingPrediction.probability_continuous (by exact_mod_cast selected.2.1)
      (q.interval.1 : ℝ) q.interval.2).measurable.comp (m.withheldMeasurable _ selected.1)
  have hl := likelihood_measurable m.toWorldModel
  have e := CoupledPosteriorPrior.original_prior_integral source dimension base _ hl
  have ev := CoupledPosteriorPrior.original_prior_integral source dimension base _ (hm.mul hl)
  have co := CoupledPosteriorPrior.original_prior_integral source dimension base _
    (((measurable_const : Measurable (fun _ : Fin n → ℝ => (1:ℝ))).sub hm).mul hl)
  obtain ⟨eb,ab,bb,split⟩ := bound
  change _ = m.originalEvidence at e
  change _ = readingMass m q width true at ev
  change _ = readingMass m q width false at co
  rw [ha,hb]
  have ea : ProxyCalibration.inside (evidence row) m.originalEvidence := by rw [← e]; exact eb
  have aa : ProxyCalibration.inside (bands rows row).1 (readingMass m q width true) := by rw [← ev]; exact ab
  have ba : ProxyCalibration.inside (bands rows row).2 (readingMass m q width false) := by rw [← co]; exact bb
  have part : m.originalEvidence = readingMass m q width true + readingMass m q width false := by
    rw [← e,← ev,← co]
    exact split
  rw [part] at ea
  exact ⟨⟨elow,ea.1,ea.2⟩,⟨alow,aa.1,aa.2⟩,⟨blow,ba.1,ba.2⟩,source,found,m,part,product⟩

private theorem original_sum (s : Reconstruction) (p : Prior) (a : String → ℝ) :
    s.trueMass p a = weightedMass s.worlds (weight p) (fun r => a r.name) := by
  simp only [CoupledPosteriorOriginals.Reconstruction.trueMass,CalibratedPosteriorStudy.Study.trueMass,
    CalibratedPosteriorStudy.Study.integralRows,CoupledPosteriorOriginals.Reconstruction.study,
    weightedMass,List.map_map,Function.comp_def] <;> rfl

def NamedBounds (s : Reconstruction) (rows : Rows) (a b : String → ℝ) : Prop :=
    ∀ rs, report s rows = some rs → ∀ name p, (name,p) ∈ s.priors →
      let normalizer := s.trueMass p a + s.trueMass p b
      let probability := s.trueMass p a / normalizer
      ∃ band : Option Band, (name,band) ∈ rs ∧
        (∀ v, band = some v → 0 < normalizer ∧ Contains v probability) ∧
        (∀ h, hull rs = some h → 0 < normalizer ∧ Contains h probability)

/-- The true probability uses the same evidence as the fitted problem. Named
priors with undefined conditionals also suppress the across-prior enclosure. -/
def Sound {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (q : Registration) (width : ℚ) (rows : Rows) : Prop :=
  ∀ a b : String → ℝ, Physical s lookup q width a b →
    (∀ row ∈ s.worlds, MassBound (evidence row) (a row.name + b row.name) ∧
      MassBound (bands rows row).1 (a row.name) ∧ MassBound (bands rows row).2 (b row.name) ∧
      ∃ w, lookup row.name row.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
        m.originalEvidence = a row.name + b row.name ∧
        CoupledPosteriorReadingLaw.eventMass m q.channel width q.interval = ENNReal.ofReal (a row.name)) ∧
    NamedBounds s rows a b

theorem named_bounds (s : Reconstruction) (rows : Rows) (a b : String → ℝ)
    (weights : s.registeredWeightsOK = true)
    (rowBounds : ∀ r ∈ s.worlds, MassBound (evidence r) (a r.name+b r.name) ∧
      MassBound (bands rows r).1 (a r.name) ∧ MassBound (bands rows r).2 (b r.name)) :
    NamedBounds s rows a b := by
  intro rs result name p member
  have named : (name,prediction s rows p) ∈ rs := by
    have same : (s.priors.map fun (k,p) => (k,prediction s rows p)) = rs := Option.some.inj result
    rw [← same]
    exact List.mem_map.mpr ⟨(name,p),member,rfl⟩
  have positiveWeight (r : WorldIntegrals) (mem : r ∈ s.worlds) : 0 ≤ weight p r := by
    have checks := List.all_eq_true.mp weights (name,p) member
    have inRows : (("",r.name),r.integral) ∈ s.integralRows := List.mem_map.mpr ⟨r,mem,rfl⟩
    have good := List.all_eq_true.mp checks _ inRows
    cases h : p.lookup ("",r.name) with
    | none => simp [h] at good
    | some v => simpa [weight,h] using (show 0 ≤ v by simpa [h] using good)
  have split := CalibratedPosteriorBounds.weightedMass_add s.worlds (weight p) (fun r => a r.name) (fun r => b r.name)
  have ev := CalibratedPosteriorBounds.weighted_mass_enclosed s.worlds (weight p) evidence
    (fun r => a r.name + b r.name) positiveWeight (fun r mem => (rowBounds r mem).1)
  rw [split,← original_sum s p a,← original_sum s p b] at ev
  have conditional (v : Band) (published : prediction s rows p = some v) :
      0 < s.trueMass p a + s.trueMass p b ∧ Contains v (s.trueMass p a / (s.trueMass p a + s.trueMass p b)) := by
    unfold prediction at published
    split at published
    · rename_i positive
      cases Option.some.inj published
      have pos := ev.positive_of_lower positive
      refine ⟨pos,?_⟩
      rw [original_sum s p a,original_sum s p b] at pos ⊢
      exact CalibratedPosteriorBounds.weighted_probability_encloses _ _ _ _ _ _ positiveWeight
        (fun r mem => (rowBounds r mem).2.1) (fun r mem => (rowBounds r mem).2.2) pos
    · contradiction
  refine ⟨prediction s rows p,named,conditional,?_⟩
  intro h computed
  unfold hull at computed
  split at computed
  · rename_i allDefined
    have defined := List.all_eq_true.mp allDefined _ named
    cases hv : prediction s rows p with
    | none => simp [hv] at defined
    | some v =>
      have inside := conditional v hv
      have present : v ∈ rs.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,named,hv⟩
      exact ⟨inside.1,CalibratedPosteriorStudy.hull_contains computed present _ inside.2⟩
  · contradiction

theorem reconstructed_prediction_with (rule : CellRule) (correct : CellRuleSound rule) {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction} {q : Registration}
    {width : ℚ} {rows : Rows} (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (weights : s.registeredWeightsOK = true)
    (checked : rowsOK s (requestWorld request recover) q width rows rule = true) :
    Sound s (requestWorld request recover) q width rows := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  intro a b models
  have rowBounds := original_bounds rule correct _ dim (original_roster_of_reconstruct parsed) checked a b models
  refine ⟨rowBounds,?_⟩
  exact named_bounds s rows a b weights fun r h => ⟨(rowBounds r h).1,(rowBounds r h).2.1,(rowBounds r h).2.2.1⟩

theorem reconstructed_prediction {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction} {q : Registration}
    {width : ℚ} {rows : Rows} (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (weights : s.registeredWeightsOK = true)
    (checked : rowsOK s (requestWorld request recover) q width rows = true) :
    Sound s (requestWorld request recover) q width rows :=
  reconstructed_prediction_with CalibratedPredictiveMeasure.cellMasses CalibratedPredictiveMeasure.cell_sound
    parsed weights checked

#print axioms named_bounds
#print axioms reconstructed_prediction_with
#print axioms reconstructed_prediction
end
end SciCert.UQ.CoupledPosteriorPredictive
