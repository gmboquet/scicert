import SciCert.Statistics.FloodCohortInference
import SciCert.Statistics.Risk

/-! Simultaneous coverage for the two registered weighted population means.

The four cell samples use a common probability measure. Independence is a
within-cell premise only. Every observed band must enclose its corresponding
fixed-roster block loss almost surely. The resulting guarantee counts an
absent interval as a failure, in addition to a reported interval missing a
population mean. The theorem does not certify the applied study premises.
-/
namespace SciCert.Statistics.FloodCohortCoverage

open MeasureTheory ProbabilityTheory FloodCohortInference
open scoped BigOperators

abbrev Claim := BoundedIIDSource.Claim

/-- The original claim has zero extra numerical error. The random measurement
bands account for enclosure separately from the registered sampling radius. -/
def ExactLoss (claim : Claim) : Prop :=
  claim.numericalError = 0 ∧ claim.totalRadius = claim.samplingRadius

instance (claim : Claim) : Decidable (ExactLoss claim) := by
  unfold ExactLoss
  infer_instance

def RegisteredPremises (study : Inputs) (risk : Rat) : Prop :=
  0 ≤ study.storm.weight ∧ 0 ≤ study.noFlood.weight ∧
    ExactLoss study.storm.forecast.claim ∧ ExactLoss study.storm.paired.claim ∧
    ExactLoss study.noFlood.forecast.claim ∧ ExactLoss study.noFlood.paired.claim ∧
    (study.storm.forecast.claim.risk + study.storm.paired.claim.risk) +
      (study.noFlood.forecast.claim.risk + study.noFlood.paired.claim.risk) ≤ risk

instance (study : Inputs) (risk : Rat) : Decidable (RegisteredPremises study risk) := by
  unfold RegisteredPremises
  infer_instance

structure CellSample {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (claim : Claim) where
  losses : Fin claim.count → Ω → ℝ
  population : ℝ
  independent : iIndepFun losses μ
  measurable : ∀ i, AEMeasurable (losses i) μ
  supported : ∀ i, ∀ᵐ ω ∂μ, losses i ω ∈ Set.Icc (claim.lower : ℝ) (claim.upper : ℝ)
  expectation : ∀ i, ∫ ω, losses i ω ∂μ = population
  populationSupported : population ∈ Set.Icc (claim.lower : ℝ) (claim.upper : ℝ)

structure ObservationBands where
  stormForecast : List Band
  stormPaired : List Band
  noFloodForecast : List Band
  noFloodPaired : List Band

def withObservations (study : Inputs) (bands : ObservationBands) : Inputs :=
  replaceBands study bands.stormForecast bands.stormPaired bands.noFloodForecast bands.noFloodPaired

def weightedPopulation (study : Inputs) (storm noFlood : ℝ) : ℝ :=
  (study.storm.weight : ℝ) * storm + (study.noFlood.weight : ℝ) * noFlood

def InBand (band : Band) (value : ℝ) : Prop :=
  value ∈ Set.Icc (band.lower : ℝ) (band.upper : ℝ)

def JointResult (study : Inputs) (bands : ObservationBands) (forecastMean pairedMean : ℝ) : Prop :=
  ∃ forecast paired, computeBands (withObservations study bands) = some (forecast, paired) ∧
    InBand forecast forecastMean ∧ InBand paired pairedMean

def ObservationsEnclose {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (study : Inputs)
    (sf : CellSample μ study.storm.forecast.claim) (sp : CellSample μ study.storm.paired.claim)
    (nf : CellSample μ study.noFlood.forecast.claim) (np : CellSample μ study.noFlood.paired.claim)
    (bands : ObservationBands) (ω : Ω) : Prop :=
  let observed := withObservations study bands
  BlockEncloses observed.storm.forecast (fun i => sf.losses i ω) ∧
  BlockEncloses observed.storm.paired (fun i => sp.losses i ω) ∧
  BlockEncloses observed.noFlood.forecast (fun i => nf.losses i ω) ∧
  BlockEncloses observed.noFlood.paired (fun i => np.losses i ω)

/-- Family-wise coverage of the computed forecast and paired-error intervals.
The supplied band inventory is indexed by the registered fixed-count families
and may depend on any outcome of the common experiment. -/
def JointCoverage (study : Inputs) (risk : Rat) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sf : CellSample μ study.storm.forecast.claim) (sp : CellSample μ study.storm.paired.claim)
    (nf : CellSample μ study.noFlood.forecast.claim) (np : CellSample μ study.noFlood.paired.claim)
    (bands : Ω → ObservationBands),
    (∀ᵐ ω ∂μ, ObservationsEnclose study sf sp nf np (bands ω) ω) →
    μ.real {ω | ¬ JointResult study (bands ω) (weightedPopulation study sf.population nf.population)
      (weightedPopulation study sp.population np.population)} ≤ (risk : ℝ)

private def Close {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {claim : Claim}
    (sample : CellSample μ claim) (ω : Ω) : Prop :=
  (∑ i, sample.losses i ω) / (claim.count : ℝ) - (claim.samplingRadius : ℝ) ≤ sample.population ∧
    sample.population ≤ (∑ i, sample.losses i ω) / (claim.count : ℝ) + (claim.samplingRadius : ℝ)

private def badTail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {claim : Claim}
    (sample : CellSample μ claim) : Set Ω := {ω | ¬ Close sample ω}

private theorem tail_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {claim : Claim} (sample : CellSample μ claim) (exactLoss : ExactLoss claim)
    (coverage : claim.coverage) : Risk.Bound μ (badTail sample) (claim.risk : ℝ) := by
  have numerical : ∀ i ω, |sample.losses i ω - sample.losses i ω| ≤ (claim.numericalError : ℝ) := by
    intro i ω
    simp [exactLoss.1]
  have tail := coverage μ sample.losses sample.losses sample.population sample.independent
    sample.measurable sample.supported sample.expectation numerical
  change μ.real {ω | ¬ ((∑ i, sample.losses i ω) / (claim.count : ℝ) - (claim.totalRadius : ℝ) ≤
    sample.population ∧ sample.population ≤ (∑ i, sample.losses i ω) / (claim.count : ℝ) +
      (claim.totalRadius : ℝ))} ≤ (claim.risk : ℝ) at tail
  exact ⟨by simpa only [badTail, Close, exactLoss.2] using tail⟩

private theorem union_four {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b c d : Set Ω} {ra rb rc rd risk : ℝ}
    (first : Risk.Bound μ a ra) (second : Risk.Bound μ b rb)
    (third : Risk.Bound μ c rc) (fourth : Risk.Bound μ d rd)
    (allocation : (ra + rb) + (rc + rd) ≤ risk) :
    μ.real ((a ∪ b) ∪ (c ∪ d)) ≤ risk := by
  have all := Risk.union μ (Risk.union μ first second) (Risk.union μ third fourth)
  refine all.bound.trans ((min_le_right _ _).trans ?_)
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans allocation

private theorem weighted_contains {study : Inputs} {storm noFlood : Band} {first second : ℝ}
    (stormWeight : 0 ≤ study.storm.weight) (noFloodWeight : 0 ≤ study.noFlood.weight)
    (stormInside : InBand storm first) (noFloodInside : InBand noFlood second) :
    InBand (combine study storm noFlood) (weightedPopulation study first second) := by
  have hs : (0 : ℝ) ≤ (study.storm.weight : ℝ) := by exact_mod_cast stormWeight
  have hn : (0 : ℝ) ≤ (study.noFlood.weight : ℝ) := by exact_mod_cast noFloodWeight
  rcases stormInside with ⟨sl, su⟩
  rcases noFloodInside with ⟨nl, nu⟩
  change ((combine study storm noFlood).lower : ℝ) ≤ weightedPopulation study first second ∧
    weightedPopulation study first second ≤ ((combine study storm noFlood).upper : ℝ)
  simp only [combine, weightedPopulation, Rat.cast_add, Rat.cast_mul]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left sl hs) (mul_le_mul_of_nonneg_left nl hn),
    add_le_add (mul_le_mul_of_nonneg_left su hs) (mul_le_mul_of_nonneg_left nu hn)⟩

/-- Simultaneous coverage from the four exact conditional tail guarantees.
No cross-cell independence or identical-distribution premise is used. -/
theorem joint_coverage (study : Inputs) (risk : Rat) (registered : RegisteredPremises study risk)
    (sfCoverage : study.storm.forecast.claim.coverage) (spCoverage : study.storm.paired.claim.coverage)
    (nfCoverage : study.noFlood.forecast.claim.coverage) (npCoverage : study.noFlood.paired.claim.coverage) :
    JointCoverage study risk := by
  classical
  rcases registered with ⟨stormWeight, noFloodWeight, sfExact, spExact, nfExact, npExact, allocation⟩
  intro Ω _ μ _ sf sp nf np bands measurement
  have total : μ.real ((badTail sf ∪ badTail sp) ∪ (badTail nf ∪ badTail np)) ≤ (risk : ℝ) := by
    refine union_four μ (tail_bound μ sf sfExact sfCoverage) (tail_bound μ sp spExact spCoverage)
      (tail_bound μ nf nfExact nfCoverage) (tail_bound μ np npExact npCoverage) ?_
    exact_mod_cast allocation
  have inclusion : ∀ᵐ ω ∂μ, ¬ JointResult study (bands ω) (weightedPopulation study sf.population nf.population)
        (weightedPopulation study sp.population np.population) →
      ω ∈ (badTail sf ∪ badTail sp) ∪ (badTail nf ∪ badTail np) := by
    filter_upwards [measurement, ae_all_iff.mpr sf.supported, ae_all_iff.mpr sp.supported,
      ae_all_iff.mpr nf.supported, ae_all_iff.mpr np.supported] with ω measured sfs sps nfs nps
    rintro misses
    by_contra outside
    have sfClose : Close sf ω := not_not.mp (fun h => outside (Or.inl (Or.inl h)))
    have spClose : Close sp ω := not_not.mp (fun h => outside (Or.inl (Or.inr h)))
    have nfClose : Close nf ω := not_not.mp (fun h => outside (Or.inr (Or.inl h)))
    have npClose : Close np ω := not_not.mp (fun h => outside (Or.inr (Or.inr h)))
    rcases measured with ⟨sfObserved, spObserved, nfObserved, npObserved⟩
    obtain ⟨sfBand, sfComputed⟩ := withinSupport_exists sfObserved sfs
    obtain ⟨spBand, spComputed⟩ := withinSupport_exists spObserved sps
    obtain ⟨nfBand, nfComputed⟩ := withinSupport_exists nfObserved nfs
    obtain ⟨npBand, npComputed⟩ := withinSupport_exists npObserved nps
    have sfInside := withinSupport_contains sfComputed sfObserved sfs sf.populationSupported sfClose
    have spInside := withinSupport_contains spComputed spObserved sps sp.populationSupported spClose
    have nfInside := withinSupport_contains nfComputed nfObserved nfs nf.populationSupported nfClose
    have npInside := withinSupport_contains npComputed npObserved nps np.populationSupported npClose
    let observed := withObservations study (bands ω)
    refine misses ⟨combine observed sfBand nfBand, combine observed spBand npBand, ?_, ?_, ?_⟩
    · change computeBands observed = some (combine observed sfBand nfBand, combine observed spBand npBand)
      simp [computeBands, observed, sfComputed, nfComputed, spComputed, npComputed]
    · exact weighted_contains (study := study) stormWeight noFloodWeight sfInside nfInside
    · exact weighted_contains (study := study) stormWeight noFloodWeight spInside npInside
  apply le_trans ?_ total
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  exact measure_mono_ae inclusion

/-- Arithmetic premises that connect the reported lower bound to the exact
registered plan and to a threshold margin for each population alternative. -/
def RegisteredPowerPremises (study : Inputs) (registered : Plan) : Prop :=
  plan study = some registered ∧ registered.adequatePower = true ∧
    registered.forecastGuard = forecastGuard study ∧ registered.pairedGuard = pairedGuard study ∧
    study.forecastAlternative + registered.forecastGuard ≤ study.forecastThreshold ∧
    study.pairedAlternative + registered.pairedGuard ≤ study.pairedThreshold ∧
    registered.positivePower ≤ 1 - registered.familyRisk

instance (study : Inputs) (registered : Plan) : Decidable (RegisteredPowerPremises study registered) := by
  unfold RegisteredPowerPremises
  infer_instance

/-- Check width limits against the corresponding block's average registered
radius. Absolute forecast error is 1-Lipschitz and the paired error is
2-Lipschitz, so the allowed full widths use factors two and four. -/
def ObservationWidths (study : Inputs) (bands : ObservationBands) : Prop :=
  let observed := withObservations study bands
  BlockWidths observed.storm.forecast study.storm.radii 2 ∧
  BlockWidths observed.storm.paired study.storm.radii 4 ∧
  BlockWidths observed.noFlood.forecast study.noFlood.radii 2 ∧
  BlockWidths observed.noFlood.paired study.noFlood.radii 4

def PositiveResult (study : Inputs) (bands : ObservationBands) : Prop :=
  ∃ forecast paired : Band, conditional (withObservations study bands) = some (forecast, paired, 0)

/-- Positive power applies to the actual registered verdict, with any absent
or other verdict in the failure event. The two population means must be no
greater than the registered alternatives in the common experiment. The
complement bound also gives a lower bound for inner probability when the
success event has not been shown measurable. -/
def PositivePower (study : Inputs) (registered : Plan) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sf : CellSample μ study.storm.forecast.claim) (sp : CellSample μ study.storm.paired.claim)
    (nf : CellSample μ study.noFlood.forecast.claim) (np : CellSample μ study.noFlood.paired.claim)
    (bands : Ω → ObservationBands),
    (∀ᵐ ω ∂μ, ObservationsEnclose study sf sp nf np (bands ω) ω) →
    (∀ᵐ ω ∂μ, ObservationWidths study (bands ω)) →
    weightedPopulation study sf.population nf.population ≤ (study.forecastAlternative : ℝ) →
    weightedPopulation study sp.population np.population ≤ (study.pairedAlternative : ℝ) →
    let success : Set Ω := {ω | PositiveResult study (bands ω)}
    μ.real successᶜ ≤ (registered.familyRisk : ℝ) ∧
      (registered.positivePower : ℝ) ≤ μ.real success

private theorem power_cell_upper {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {cell : Cell}
    {sample : CellSample μ cell.claim} {ω : Ω} {band : Band} {radii : List (List Rat)} {factor : Rat}
    (computed : withinSupport cell = some band)
    (observed : BlockEncloses cell (fun i => sample.losses i ω))
    (widths : BlockWidths cell radii factor) (tail : Close sample ω) :
    (band.upper : ℝ) ≤ sample.population + 2 * (cell.claim.samplingRadius : ℝ) +
      ((factor * mean (radii.map mean) : Rat) : ℝ) := by
  have expanded := withinSupport_upper computed observed widths
  have near : (∑ i, sample.losses i ω) / (cell.claim.count : ℝ) -
      (cell.claim.samplingRadius : ℝ) ≤ sample.population := tail.1
  linarith only [expanded, near]

private theorem weighted_power_upper {study : Inputs} {first second : Band} {storm noFlood : ℝ}
    (metric : Stratum → Cell) (factor : Rat)
    (stormWeight : 0 ≤ study.storm.weight) (noFloodWeight : 0 ≤ study.noFlood.weight)
    (stormUpper : (first.upper : ℝ) ≤ storm + 2 * ((metric study.storm).claim.samplingRadius : ℝ) +
      ((factor * mean (study.storm.radii.map mean) : Rat) : ℝ))
    (noFloodUpper : (second.upper : ℝ) ≤ noFlood + 2 * ((metric study.noFlood).claim.samplingRadius : ℝ) +
      ((factor * mean (study.noFlood.radii.map mean) : Rat) : ℝ)) :
    ((combine study first second).upper : ℝ) ≤ weightedPopulation study storm noFlood +
      ((2 * weighted study (fun s => (metric s).claim.samplingRadius) +
        factor * measurementRadius study : Rat) : ℝ) := by
  have hs : (0 : ℝ) ≤ (study.storm.weight : ℝ) := by exact_mod_cast stormWeight
  have hn : (0 : ℝ) ≤ (study.noFlood.weight : ℝ) := by exact_mod_cast noFloodWeight
  rw [show ((combine study first second).upper : ℝ) =
    (study.storm.weight : ℝ) * (first.upper : ℝ) + (study.noFlood.weight : ℝ) * (second.upper : ℝ) by
      simp only [combine, Rat.cast_add, Rat.cast_mul]]
  exact (add_le_add (mul_le_mul_of_nonneg_left stormUpper hs)
    (mul_le_mul_of_nonneg_left noFloodUpper hn)).trans (le_of_eq (by
      simp only [weightedPopulation, weighted, measurementRadius, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      ring))

/-- Enclosing observations of bounded width keep both upper endpoints below
the thresholds on the simultaneous sampling event. -/
theorem positive_power (study : Inputs) (registered : Plan)
    (coverage : RegisteredPremises study registered.familyRisk)
    (power : RegisteredPowerPremises study registered)
    (sfCoverage : study.storm.forecast.claim.coverage) (spCoverage : study.storm.paired.claim.coverage)
    (nfCoverage : study.noFlood.forecast.claim.coverage) (npCoverage : study.noFlood.paired.claim.coverage) :
    PositivePower study registered := by
  classical
  rcases coverage with ⟨stormWeight, noFloodWeight, sfExact, spExact, nfExact, npExact, allocation⟩
  rcases power with ⟨planned, ready, forecastGuardEq, pairedGuardEq, forecastMet, pairedMet, lowerPower⟩
  rw [forecastGuardEq] at forecastMet
  rw [pairedGuardEq] at pairedMet
  have forecastThreshold : (study.forecastAlternative : ℝ) + (forecastGuard study : ℝ) ≤
      (study.forecastThreshold : ℝ) := by exact_mod_cast forecastMet
  have pairedThreshold : (study.pairedAlternative : ℝ) + (pairedGuard study : ℝ) ≤
      (study.pairedThreshold : ℝ) := by exact_mod_cast pairedMet
  intro Ω _ μ _ sf sp nf np bands measurement widths forecastAlternative pairedAlternative
  let success : Set Ω := {ω | PositiveResult study (bands ω)}
  have total : μ.real ((badTail sf ∪ badTail sp) ∪ (badTail nf ∪ badTail np)) ≤
      (registered.familyRisk : ℝ) := by
    refine union_four μ (tail_bound μ sf sfExact sfCoverage) (tail_bound μ sp spExact spCoverage)
      (tail_bound μ nf nfExact nfCoverage) (tail_bound μ np npExact npCoverage) ?_
    exact_mod_cast allocation
  have inclusion : ∀ᵐ ω ∂μ, ω ∈ successᶜ →
      ω ∈ (badTail sf ∪ badTail sp) ∪ (badTail nf ∪ badTail np) := by
    filter_upwards [measurement, widths, ae_all_iff.mpr sf.supported, ae_all_iff.mpr sp.supported,
      ae_all_iff.mpr nf.supported, ae_all_iff.mpr np.supported] with ω measured narrow sfs sps nfs nps
    intro misses
    change ¬ PositiveResult study (bands ω) at misses
    by_contra outside
    have sfClose : Close sf ω := not_not.mp (fun h => outside (Or.inl (Or.inl h)))
    have spClose : Close sp ω := not_not.mp (fun h => outside (Or.inl (Or.inr h)))
    have nfClose : Close nf ω := not_not.mp (fun h => outside (Or.inr (Or.inl h)))
    have npClose : Close np ω := not_not.mp (fun h => outside (Or.inr (Or.inr h)))
    rcases measured with ⟨sfObserved, spObserved, nfObserved, npObserved⟩
    rcases narrow with ⟨sfWidths, spWidths, nfWidths, npWidths⟩
    obtain ⟨sfBand, sfComputed⟩ := withinSupport_exists sfObserved sfs
    obtain ⟨spBand, spComputed⟩ := withinSupport_exists spObserved sps
    obtain ⟨nfBand, nfComputed⟩ := withinSupport_exists nfObserved nfs
    obtain ⟨npBand, npComputed⟩ := withinSupport_exists npObserved nps
    let observed := withObservations study (bands ω)
    have sfUpper := power_cell_upper (cell := observed.storm.forecast) (sample := sf) (ω := ω)
      sfComputed sfObserved sfWidths sfClose
    have spUpper := power_cell_upper (cell := observed.storm.paired) (sample := sp) (ω := ω)
      spComputed spObserved spWidths spClose
    have nfUpper := power_cell_upper (cell := observed.noFlood.forecast) (sample := nf) (ω := ω)
      nfComputed nfObserved nfWidths nfClose
    have npUpper := power_cell_upper (cell := observed.noFlood.paired) (sample := np) (ω := ω)
      npComputed npObserved npWidths npClose
    let forecast := combine observed sfBand nfBand
    let paired := combine observed spBand npBand
    have calculated : computeBands observed = some (forecast, paired) := by
      simp [computeBands, observed, forecast, paired, sfComputed, nfComputed, spComputed, npComputed]
    have observedPlan : plan observed = some registered :=
      plan_replace_bands (sf := (bands ω).stormForecast) (sp := (bands ω).stormPaired)
        (nf := (bands ω).noFloodForecast) (np := (bands ω).noFloodPaired)
        planned sfObserved spObserved nfObserved npObserved
    have forecastUpper : (forecast.upper : ℝ) ≤
        weightedPopulation study sf.population nf.population + (forecastGuard study : ℝ) := by
      change ((combine study sfBand nfBand).upper : ℝ) ≤
        weightedPopulation study sf.population nf.population + (forecastGuard study : ℝ)
      simpa only [forecastGuard] using
        (weighted_power_upper (study := study) (first := sfBand) (second := nfBand)
          (storm := sf.population) (noFlood := nf.population)
          Stratum.forecast 2 stormWeight noFloodWeight sfUpper nfUpper)
    have pairedUpper : (paired.upper : ℝ) ≤
        weightedPopulation study sp.population np.population + (pairedGuard study : ℝ) := by
      change ((combine study spBand npBand).upper : ℝ) ≤
        weightedPopulation study sp.population np.population + (pairedGuard study : ℝ)
      simpa only [pairedGuard] using
        (weighted_power_upper (study := study) (first := spBand) (second := npBand)
          (storm := sp.population) (noFlood := np.population)
          Stratum.paired 4 stormWeight noFloodWeight spUpper npUpper)
    have forecastOK : forecast.upper ≤ observed.forecastThreshold := by
      change forecast.upper ≤ study.forecastThreshold
      have bound := forecastUpper.trans ((add_le_add_right forecastAlternative (forecastGuard study : ℝ)).trans
        forecastThreshold)
      exact_mod_cast bound
    have pairedOK : paired.upper ≤ observed.pairedThreshold := by
      change paired.upper ≤ study.pairedThreshold
      have bound := pairedUpper.trans ((add_le_add_right pairedAlternative (pairedGuard study : ℝ)).trans
        pairedThreshold)
      exact_mod_cast bound
    exact misses ⟨forecast, paired, conditional_meets observedPlan ready calculated forecastOK pairedOK⟩
  have failureBound : μ.real successᶜ ≤ (registered.familyRisk : ℝ) := by
    apply le_trans ?_ total
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    exact measure_mono_ae inclusion
  have covered : 1 ≤ μ.real success + μ.real successᶜ := by
    simpa only [Set.union_compl_self, measureReal_univ_eq_one] using
      (measureReal_union_le (μ := μ) success successᶜ)
  have plannedPower : (registered.positivePower : ℝ) ≤ 1 - (registered.familyRisk : ℝ) := by
    exact_mod_cast lowerPower
  exact ⟨failureBound, by linarith only [covered, failureBound, plannedPower]⟩

#print axioms joint_coverage
#print axioms positive_power

end SciCert.Statistics.FloodCohortCoverage
