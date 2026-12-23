import SciCert.UQ.CalibratedCensoredPosterior
import SciCert.UQ.CoupledJointPrediction
import SciCert.UQ.CoupledCensoredReports

/-! An adopted rectangle coarsens the observed readings on selected channels.
The fitted sensors, the coarsened reports and the scientific target share one
physical history and the same history-dependent joint instrument law. -/
namespace SciCert.UQ.CoupledCensoredPosterior

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open CalibratedPosteriorBounds (MassBound)
open CalibratedPosteriorMeasure (uniformPrior)
open CoupledPosteriorPredictive (Registration)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction reconstruct)
open CoupledPosteriorMeasure (physicalLikelihood likelihood_measurable registeredSensors replay_inputs)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct OriginalRoster)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorOriginals (clocks)
open CoupledPosteriorPrior (originalPrior)
open CalibratedForecastInstruments (Instrument)
open CoupledJointPredictionLaw (Coupling)
open CoupledJointPrediction (instruments originalsOK jointMass)
open ProxyCalibrationOriginals (DatedObservation ObservationValue readDatedObservation)
open CoupledCensoredReports (rowMasses NamedBounds)

abbrev Rows := CoupledCensoredReports.Rows
abbrev View := CoupledCensoredReports.View
abbrev Reports := CoupledCensoredReports.Reports
abbrev report := CoupledCensoredReports.report
abbrev hull := CoupledCensoredReports.hull
abbrev kind := CoupledCensoredReports.kind

private def acceptsChart (q : Registration) (d : DatedObservation) : Option Unit := do
  literal? q.channel (← field? d.fields "channel")
  let chart ← MeasureSource.unit? 256 q.chart
  guard (d.unit.type = chart.type)

private def observation (q : Registration) (reading : Value) : Option DatedObservation := do
  let d ← readDatedObservation reading
  let _ ← acceptsChart q d
  return d

def agrees (q : Registration) : ObservationValue → Prop
  | .point z => q.interval.1 ≤ z ∧ z ≤ q.interval.2
  | .interval b => b = q.interval

instance (q : Registration) (v : ObservationValue) : Decidable (agrees q v) := by
  cases v <;> unfold agrees <;> infer_instance

def form : ObservationValue → String
  | .point _ => "coarsened-point"
  | .interval _ => "reported-interval"

/-- A recorded point can be coarsened to a containing interval. A source
which only reported an interval must authenticate both adopted endpoints. -/
def observationForm (q : Registration) (reading : Value) : Option String := do
  let d ← observation q reading
  if 0 < d.width ∧ agrees q d.observed then some (form d.observed) else none

private theorem observationForm_sound {q reading tag} (ok : observationForm q reading = some tag) :
    ∃ d, observation q reading = some d ∧ 0 < d.width ∧ agrees q d.observed ∧ tag = form d.observed := by
  unfold observationForm at ok
  obtain ⟨d,hd,finish⟩ := Option.bind_eq_some_iff.mp ok
  split at finish
  · rename_i valid
    exact ⟨d,hd,valid.1,valid.2,(Option.some.inj finish).symm⟩
  · contradiction

private def «matches» (docs : String → Option Value) (q : Registration) : Bool :=
  ((docs q.source).bind (observationForm q)).isSome

private def decode (request wrapper model : Value) : Option (List Registration) := do
  let entries ← CoupledPosteriorOriginals.censoredReadings? request
  entries.mapM fun row => do
    let f ← object? ["channel","unit","lower","upper"] row
    CoupledPosteriorPredictive.readInstrument f wrapper model

def registration (request wrapper model : Value) (docs : String → Option Value) :
    Option (List Registration) := do
  let qs ← decode request wrapper model
  if qs.all («matches» docs) then some qs else none

theorem registration_observations {request wrapper model docs qs}
    (ok : registration request wrapper model docs = some qs) (q : Registration) (used : q ∈ qs) :
    ∃ reading d, docs q.source = some reading ∧ readDatedObservation reading = some d ∧
      0 < d.width ∧ agrees q d.observed ∧ observationForm q reading = some (form d.observed) := by
  unfold registration at ok
  obtain ⟨entries,_,finish⟩ := Option.bind_eq_some_iff.mp ok
  split at finish
  · rename_i accepted
    cases Option.some.inj finish
    have good := List.all_eq_true.mp accepted q used
    cases h : docs q.source with
    | none => simp [«matches»,h] at good
    | some reading =>
      cases tag : observationForm q reading with
      | none => simp [«matches»,h,tag] at good
      | some name =>
        obtain ⟨d,source,width,accept,eq⟩ := observationForm_sound tag
        unfold observation at source
        obtain ⟨raw,decoded,rest⟩ := Option.bind_eq_some_iff.mp source
        obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp rest
        have same : raw = d := Option.some.inj finish
        subst raw
        exact ⟨reading,d,rfl,decoded,width,accept,eq ▸ tag⟩
  · contradiction

/-- This decoder opens an interval-only role only on a channel selected by
the original /10 request. Each original curve and dated probe is then
reconstructed against its physical state, support, age, chart and source pin. -/
def reconstructWorld (wrapper model law request : Value) (curves readings : List (String × Value))
    (wrapperPin physicalPin lawPin targetId world : String) (axes constraints channels : List String) :
    Option (World axes.length) := do
  let registered ← registration request wrapper model (fun pin => readings.lookup pin)
  let mesh ← CoupledPosteriorOriginals.meshRequest? request
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  if fmt = CoupledPosteriorOriginals.comparisonFormat then
    let _ ← CoupledPosteriorOriginals.comparisonRegistration request model
    pure ()
  let bands := registered.map fun q => (q.channel,q.interval)
  CoupledHistoryOriginals.reconstructWithIntervals bands wrapper model law mesh curves readings
    wrapperPin physicalPin lawPin targetId world axes constraints channels

def selectionOK (s : Reconstruction) (qs : List Registration) (widths : List ℚ) : Prop :=
  qs.length = widths.length ∧ 1 ≤ qs.length ∧ qs.length ≤ 8 ∧
  ((instruments qs widths).map Instrument.name).Nodup ∧
  ∀ i ∈ instruments qs widths, 0 < i.width ∧ i.interval.1 ≤ i.interval.2 ∧ i.name ∈ s.withheld

instance (s : Reconstruction) (qs : List Registration) (widths : List ℚ) :
    Decidable (selectionOK s qs widths) := by unfold selectionOK; infer_instance

def intervalRolesOK {n} (w : World n) (qs : List Registration) : Bool :=
  w.channels.all fun c =>
    match c.calibration.intervalObservation with
    | none => true
    | some (b,width) => decide ((c.name,b) ∈ qs.map (fun q => (q.channel,q.interval)) ∧
        0 < width ∧ c.calibration.readingBand = (b.1-width,b.2+width))

private def sourceOK {n} (w : World n) (s : Reconstruction) (qs : List Registration) (widths : List ℚ) : Bool :=
  originalsOK w s.withheld (instruments qs widths) && intervalRolesOK w qs

def rowsOK {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Bool :=
  decide (selectionOK s qs widths ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
    (rows.map Prod.fst).Nodup) && s.worlds.all fun row =>
    match lookup row.name row.lawPin with
    | none => false
    | some w =>
      let t := rowMasses rows row
      sourceOK w s qs widths && decide (0 ≤ t.evidence.1 ∧ 0 ≤ t.event.1 ∧
        0 ≤ t.complement.1 ∧ CalibratedCensoredPosterior.replay row.base (registeredSensors w s.withheld)
          (CalibratedPosteriorSensors.response w.target) s.eventBand (instruments qs widths) = some t)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {rows : Rows}

private theorem selection (ok : rowsOK s lookup qs widths rows = true) : selectionOK s qs widths :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 :
    selectionOK s qs widths ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
      (rows.map Prod.fst).Nodup).1

private theorem row_checked (ok : rowsOK s lookup qs widths rows = true)
    (row : WorldIntegrals) (hr : row ∈ s.worlds) (w : World n) (hw : lookup row.name row.lawPin = some w) :
    let t := rowMasses rows row
    sourceOK w s qs widths = true ∧ 0 ≤ t.evidence.1 ∧ 0 ≤ t.event.1 ∧
      0 ≤ t.complement.1 ∧ CalibratedCensoredPosterior.replay row.base (registeredSensors w s.withheld)
        (CalibratedPosteriorSensors.response w.target) s.eventBand (instruments qs widths) = some t := by
  have accepted := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 row hr
  simpa only [hw,Bool.and_eq_true,decide_eq_true_eq] using accepted

theorem coupling_exists (checked : rowsOK s lookup qs widths rows = true)
    (w : World n) (m : ForecastModel w s.withheld) :
    Nonempty (Coupling (instruments qs widths) m.calibrated) := by
  obtain ⟨_,_,_,names,valid⟩ := selection checked
  exact ⟨CoupledJointPredictionWitness.commonNoiseCoupling _ _ (fun i hi => (valid i hi).1) names
    (fun i hi => m.withheldMeasurable i.name (valid i hi).2.2)⟩

def targetSet {w : World n} {held} (m : ForecastModel w held) (event : Band) :
    Set (Fin n → ℝ) := (m.originalObservable none) ⁻¹' Icc (event.1 : ℝ) (event.2 : ℝ)

theorem targetSet_measurable {w : World n} {held} (m : ForecastModel w held) (event : Band) :
    MeasurableSet (targetSet m event) :=
  (m.original_measurable (key := none) (by simp)) measurableSet_Icc

def targetMass {w : World n} {held is} (m : ForecastModel w held) (c : Coupling is m.calibrated)
    (event : Band) (hit : Bool) : ℝ :=
  ∫ z, (if hit then targetSet m event else (targetSet m event)ᶜ).indicator
    (fun x => c.chance x * physicalLikelihood m.toWorldModel x) z ∂(originalPrior w)

theorem transport (w : World n) (dim : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (t : Set (Fin n → ℝ)) (ht : MeasurableSet t) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x in domain base.rows, (clocks ⁻¹' t).indicator (fun y => f (clocks y)) x ∂uniformPrior base) =
      ∫ z, t.indicator f z ∂originalPrior w := by
  have pull : (clocks ⁻¹' t).indicator (fun y => f (clocks y)) = fun x => t.indicator f (clocks x) := by
    funext x
    by_cases h : clocks x ∈ t
    · rw [indicator_of_mem (show x ∈ clocks ⁻¹' t from h),indicator_of_mem h]
    · rw [indicator_of_notMem (show x ∉ clocks ⁻¹' t from h),indicator_of_notMem h]
  rw [pull]
  exact CoupledPosteriorPrior.original_prior_integral w dim built _ (hf.indicator ht)

def Physical (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (z a b : String → ℝ) : Prop :=
  ∀ r ∈ s.worlds, ∃ w, lookup r.name r.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
    ∃ c : Coupling (instruments qs widths) m.calibrated, z r.name = jointMass m c true ∧
      a r.name = targetMass m c s.eventBand true ∧ b r.name = targetMass m c s.eventBand false

def WorldBounds {w : World n} {held is} (m : ForecastModel w held) (c : Coupling is m.calibrated)
    (event : Band) (t : CalibratedPredictiveMeasure.Masses) : Prop :=
  MassBound t.evidence (jointMass m c true) ∧ MassBound t.event (targetMass m c event true) ∧
    MassBound t.complement (targetMass m c event false) ∧
    jointMass m c true = targetMass m c event true + targetMass m c event false

private theorem physical_bounds (dim : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup)
    (checked : rowsOK s lookup qs widths rows = true) (row : WorldIntegrals) (hr : row ∈ s.worlds)
    (w : World n) (found : lookup row.name row.lawPin = some w) (m : ForecastModel w s.withheld)
    (c : Coupling (instruments qs widths) m.calibrated) : WorldBounds m c s.eventBand (rowMasses rows row) := by
  obtain ⟨_,_,_,_,valid⟩ := selection checked
  obtain ⟨source,original,run⟩ := roster row hr
  have same : w = source := Option.some.inj (found.symm.trans original)
  subst source
  obtain ⟨_,el,al,bl,accepted⟩ := row_checked checked row hr w found
  obtain ⟨base,_,integrated⟩ := replay_inputs row.name row.lawPin s.eventBand s.order run
  let k := c.pullback clocks (CoupledPosteriorDomain.clocks_continuous n).measurable
  have bounded := CalibratedCensoredPosterior.replay_sound row.base _ _ s.eventBand _ accepted
    m.toWorldModel.reading (fun ch x => m.calibrated ch (clocks x)) k m.toWorldModel.target
    (CalibratedPolygonPosterior.integrate_valid integrated).2.1 (m.toWorldModel.fittedReadings dim base)
    (fun sensor used fit => (m.toWorldModel.reading_measurable sensor used fit).aemeasurable)
    m.toWorldModel.target_measurable (m.toWorldModel.target_enclosed dim base)
    (fun i hi => ⟨(valid i hi).1,(valid i hi).2.1⟩)
    (fun i hi => (CoupledPosteriorPhysicalMoments.represents m dim base (some i.name) (by simp [(valid i hi).2.2])).ae)
  let f := fun z => c.chance z * physicalLikelihood m.toWorldModel z
  have hf : Measurable f := c.measured.mul (likelihood_measurable m.toWorldModel)
  have evidence := CoupledPosteriorPrior.original_prior_integral w dim base f hf
  have yes := transport w dim base (targetSet m s.eventBand) (targetSet_measurable m _) f hf
  have no := transport w dim base (targetSet m s.eventBand)ᶜ (targetSet_measurable m _).compl f hf
  change _ = jointMass m c true at evidence
  change _ = targetMass m c s.eventBand true at yes
  change _ = targetMass m c s.eventBand false at no
  obtain ⟨⟨eb,ab,bb⟩,partition⟩ := bounded
  have he : ProxyCalibration.inside (rowMasses rows row).evidence (jointMass m c true) := by rw [← evidence]; exact eb
  have ha : ProxyCalibration.inside (rowMasses rows row).event (targetMass m c s.eventBand true) := by rw [← yes]; exact ab
  have hb : ProxyCalibration.inside (rowMasses rows row).complement (targetMass m c s.eventBand false) := by rw [← no]; exact bb
  refine ⟨⟨el,he.1,he.2⟩,⟨al,ha.1,ha.2⟩,⟨bl,hb.1,hb.2⟩,?_⟩
  rw [← evidence,← yes,← no]
  exact partition

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Prop where
  selected : selectionOK s qs widths
  worldNames : (s.worlds.map WorldIntegrals.name).Nodup
  originalWidths : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w → ∀ i ∈ instruments qs widths,
    ((w.channels.filter fun c => c.name == i.name).map fun c =>
      c.calibration.instrumentWidth) = [i.width]
  originalIntervals : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w → ∀ c ∈ w.channels,
    ∀ b width, c.calibration.intervalObservation = some (b,width) →
      (c.name,b) ∈ qs.map (fun q => (q.channel,q.interval)) ∧ 0 < width ∧
        c.calibration.readingBand = (b.1-width,b.2+width)
  canonical : ∀ r ∈ s.worlds, ∃ w, lookup r.name r.lawPin = some w ∧
    ∃ m : ForecastModel w s.withheld, CoupledPosteriorCanonical.IsCanonical w s.withheld m.toWorldModel ∧
      Nonempty (Coupling (instruments qs widths) m.calibrated)
  worldBounds : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w → ∀ (m : ForecastModel w s.withheld)
    (c : Coupling (instruments qs widths) m.calibrated), WorldBounds m c s.eventBand (rowMasses rows r)
  posterior : ∀ z a b, Physical s lookup qs widths z a b → NamedBounds s rows z a b

theorem reconstructed_posterior {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (_geometry : s.geometry = true) (weights : s.registeredWeightsOK = true)
    (checked : rowsOK s (requestWorld request recover) qs widths rows = true) :
    Sound s (requestWorld request recover) qs widths rows := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  have bounds := physical_bounds dim roster checked
  have keys := (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1 :
    selectionOK s qs widths ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
      (rows.map Prod.fst).Nodup).2
  refine ⟨selection checked,keys.1 ▸ keys.2,?_,?_,?_,bounds,?_⟩
  · intro r hr w hw i hi
    have ok := (Bool.and_eq_true_iff.mp (row_checked checked r hr w hw).1).1
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i hi)
  · intro r hr w hw c hc b width report
    have roles := (Bool.and_eq_true_iff.mp (row_checked checked r hr w hw).1).2
    have accepts := List.all_eq_true.mp roles c hc
    simpa only [report,decide_eq_true_eq] using accepts
  · intro row member
    obtain ⟨w,found,_⟩ := roster row member
    have ok := (Bool.and_eq_true_iff.mp (row_checked checked row member w found).1).1
    have pass := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
    have ready := pass.1
    have held : ∀ k ∈ s.withheld, k ∈ w.channels.map (·.name) := of_decide_eq_true pass.2
    obtain ⟨m,canonical⟩ := CoupledPosteriorCanonical.exists_canonical w dim s.withheld ready
    let model : ForecastModel w s.withheld := {
        toWorldModel := m
        withheldMeasurable := by
          intro k mem
          obtain ⟨c,hc,eq⟩ := List.mem_map.mp (held k mem)
          rw [← eq,canonical.2 c hc]
          exact CoupledPosteriorCanonical.calibratedInput_measurable w c
        withheldPhysical := by
          intro c hc _ z fits
          rw [canonical.2 c hc]
          exact CoupledPosteriorCanonical.calibratedInput_physical w dim ready c hc z fits }
    exact ⟨w,found,model,canonical,coupling_exists checked w model⟩
  · intro z a b fitted
    apply CoupledCensoredReports.named_bounds _ _ _ _ _ weights
    intro row member
    obtain ⟨w,found,m,c,hz,ha,hb⟩ := fitted row member
    rw [hz,ha,hb]
    exact bounds row member w found m c

#print axioms registration_observations
#print axioms coupling_exists
#print axioms reconstructed_posterior
end
end SciCert.UQ.CoupledCensoredPosterior
