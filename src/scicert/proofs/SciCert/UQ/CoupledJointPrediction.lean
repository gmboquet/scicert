import SciCert.UQ.CalibratedJointPredictionMeasure
import SciCert.UQ.CoupledJointPredictionWitness
import SciCert.UQ.CoupledPosteriorCanonical
import SciCert.UQ.CoupledPosteriorPredictive

/-! Original-input posterior forecast for a finite rectangle of withheld readings.
All queried readings share the latent history and the fitted evidence. -/
namespace SciCert.UQ.CoupledJointPrediction

open SciCert.Wire SciCert.Wire.Fields MeasureTheory
open AffinePolygonMoments (Band)
open CoupledPosteriorPredictive (Registration Rows Reports expected bands evidence NamedBounds)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction reconstruct)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct OriginalRoster)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorMeasure (physicalLikelihood likelihood_measurable registeredSensors replay_inputs)
open CalibratedPosteriorBounds (MassBound)
open CalibratedForecastInstruments (Instrument)
open CoupledJointPredictionLaw (Coupling)

def registration (request wrapper model : Value) : Option (List Registration) := do
  let entries ← CoupledPosteriorOriginals.jointForecastReadings? request
  entries.mapM fun row => do
    let f ← object? ["channel","unit","lower","upper"] row
    CoupledPosteriorPredictive.readInstrument f wrapper model

def instruments (qs : List Registration) (widths : List ℚ) : List Instrument :=
  qs.zipWith (fun q width => ⟨q.channel,width,q.interval⟩) widths

def selectionOK (s : Reconstruction) (qs : List Registration) (widths : List ℚ) : Prop :=
  qs.length = widths.length ∧ 2 ≤ qs.length ∧ qs.length ≤ 8 ∧
  ((instruments qs widths).map Instrument.name).Nodup ∧
  ∀ i ∈ instruments qs widths, 0 < i.width ∧ i.interval.1 ≤ i.interval.2 ∧ i.name ∈ s.withheld

instance (s : Reconstruction) (qs : List Registration) (widths : List ℚ) : Decidable (selectionOK s qs widths) := by unfold selectionOK; infer_instance

def originalsOK {n} (w : World n) (held : List String) (is : List Instrument) : Bool :=
  CoupledPosteriorCanonical.ready w && decide (∀ k ∈ held, k ∈ w.channels.map (·.name)) &&
    is.all fun i => decide (((w.channels.filter fun c => c.name == i.name).map fun c =>
      c.calibration.instrumentWidth) = [i.width])

def rowsOK {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Bool :=
  decide (selectionOK s qs widths ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
    (rows.map Prod.fst).Nodup) && s.worlds.all fun row =>
    match lookup row.name row.lawPin with
    | none => false
    | some w =>
      let v := expected rows row
      originalsOK w s.withheld (instruments qs widths) && decide (0 ≤ v.evidence.1 ∧ 0 ≤ v.event.1 ∧
        0 ≤ v.complement.1 ∧ CalibratedJointPredictionMeasure.replay row.base
          (registeredSensors w s.withheld) (instruments qs widths) = some v)

def predictionKind (rs : Reports) : String :=
  if rs.all (fun r => r.2.isSome) then
    if rs.all (fun r => match r.2 with | some b => b.1 == b.2 | none => false) then
      "exact-posterior-quantities" else "outer-enclosure"
  else "unresolved"

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {rows : Rows}

private theorem selection (checked : rowsOK s lookup qs widths rows = true) : selectionOK s qs widths :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1 :
    selectionOK s qs widths ∧ rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
      (rows.map Prod.fst).Nodup).1

private theorem row_checked (checked : rowsOK s lookup qs widths rows = true)
    (row : WorldIntegrals) (member : row ∈ s.worlds) (w : World n) (found : lookup row.name row.lawPin = some w) :
    let v := expected rows row
    originalsOK w s.withheld (instruments qs widths) = true ∧ 0 ≤ v.evidence.1 ∧
    0 ≤ v.event.1 ∧ 0 ≤ v.complement.1 ∧ CalibratedJointPredictionMeasure.replay row.base
      (registeredSensors w s.withheld) (instruments qs widths) = some v := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 row member
  simpa only [found,Bool.and_eq_true,decide_eq_true_eq] using h

theorem coupling_exists (checked : rowsOK s lookup qs widths rows = true) (w : World n)
    (m : ForecastModel w s.withheld) : Nonempty (Coupling (instruments qs widths) m.calibrated) := by
  obtain ⟨_,_,_,names,valid⟩ := selection checked
  exact ⟨CoupledJointPredictionWitness.commonNoiseCoupling _ _ (fun i hi => (valid i hi).1) names
    (fun i hi => m.withheldMeasurable i.name (valid i hi).2.2)⟩

/-- The kernel probability of the entire fresh rectangle is weighted by the
original, common likelihood before averaging over the physical prior. -/
def jointMass {w : World n} {held : List String} {is : List Instrument}
    (m : ForecastModel w held) (c : Coupling is m.calibrated) (hit : Bool) : ℝ :=
  ∫ z, (if hit then c.chance z else 1-c.chance z) * physicalLikelihood m.toWorldModel z
    ∂(CoupledPosteriorPrior.originalPrior w)

def Physical (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (a b : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
    ∃ joint : Coupling (instruments qs widths) m.calibrated,
      a row.name = jointMass m joint true ∧ b row.name = jointMass m joint false

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Prop where
  selected : selectionOK s qs widths
  originalWidths : ∀ row ∈ s.worlds, ∀ w, lookup row.name row.lawPin = some w →
    ∀ i ∈ instruments qs widths, ((w.channels.filter fun c => c.name == i.name).map fun c =>
      c.calibration.instrumentWidth) = [i.width]
  canonical : ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    ∃ m : ForecastModel w s.withheld, CoupledPosteriorCanonical.IsCanonical w s.withheld m.toWorldModel ∧
      Nonempty (Coupling (instruments qs widths) m.calibrated)
  worldBounds : ∀ row ∈ s.worlds, ∀ w, lookup row.name row.lawPin = some w → ∀ (m : ForecastModel w s.withheld)
    (joint : Coupling (instruments qs widths) m.calibrated),
    MassBound (evidence row) m.originalEvidence ∧
    MassBound (bands rows row).1 (jointMass m joint true) ∧
    MassBound (bands rows row).2 (jointMass m joint false) ∧
    m.originalEvidence = jointMass m joint true + jointMass m joint false
  posterior : ∀ a b, Physical s lookup qs widths a b → NamedBounds s rows a b

private theorem physical_bounds (dim : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup)
    (checked : rowsOK s lookup qs widths rows = true) (row : WorldIntegrals) (member : row ∈ s.worlds)
    (w : World n) (found : lookup row.name row.lawPin = some w) (m : ForecastModel w s.withheld)
    (joint : Coupling (instruments qs widths) m.calibrated) :
    MassBound (evidence row) m.originalEvidence ∧ MassBound (bands rows row).1 (jointMass m joint true) ∧
    MassBound (bands rows row).2 (jointMass m joint false) ∧
    m.originalEvidence = jointMass m joint true + jointMass m joint false := by
  obtain ⟨_,_,_,_,valid⟩ := selection checked
  obtain ⟨source,original,run⟩ := roster row member
  have same : w = source := Option.some.inj (found.symm.trans original)
  subst source
  obtain ⟨_,elow,alow,blow,accepted⟩ := row_checked checked row member _ found
  obtain ⟨base,_,integrated⟩ := replay_inputs row.name row.lawPin s.eventBand s.order run
  let clocks := CoupledPosteriorOriginals.clocks (n := n)
  let kernel := joint.pullback clocks (CoupledPosteriorDomain.clocks_continuous n).measurable
  have bounded := CalibratedJointPredictionMeasure.replay_sound row.base _ _ accepted m.toWorldModel.reading
    (fun k x => m.calibrated k (clocks x)) kernel (CalibratedPosteriorSensors.response w.target)
    (CalibratedPolygonPosterior.integrate_valid integrated).2.1 (m.toWorldModel.fittedReadings dim base)
    (fun sensor hs fit => (m.toWorldModel.reading_measurable sensor hs fit).aemeasurable)
    (fun i hi => ⟨(valid i hi).1,(valid i hi).2.1⟩) (fun i hi =>
      (CoupledPosteriorPhysicalMoments.represents m dim base (some i.name) (by simp [(valid i hi).2.2])).ae)
  have hl := likelihood_measurable m.toWorldModel
  have e := CoupledPosteriorPrior.original_prior_integral w dim base _ hl
  have a := CoupledPosteriorPrior.original_prior_integral w dim base _ (joint.measured.mul hl)
  have b := CoupledPosteriorPrior.original_prior_integral w dim base _
    (((measurable_const : Measurable (fun _ : Fin n → ℝ => (1:ℝ))).sub joint.measured).mul hl)
  change _ = m.originalEvidence at e
  change _ = jointMass m joint true at a
  change _ = jointMass m joint false at b
  obtain ⟨⟨be,ba,bb⟩,split⟩ := bounded
  have he : ProxyCalibration.inside (evidence row) m.originalEvidence := by rw [← e]; exact be
  have ha : ProxyCalibration.inside (bands rows row).1 (jointMass m joint true) := by rw [← a]; exact ba
  have hb : ProxyCalibration.inside (bands rows row).2 (jointMass m joint false) := by rw [← b]; exact bb
  refine ⟨⟨elow,he.1,he.2⟩,⟨alow,ha.1,ha.2⟩,⟨blow,hb.1,hb.2⟩,?_⟩
  rw [← e,← a,← b]
  exact split

theorem reconstructed_prediction {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (weights : s.registeredWeightsOK = true)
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
  refine ⟨selection checked,?_,?_,bounds,?_⟩
  · intro row member w found i used
    have ok := (row_checked checked row member w found).1
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i used)
  · intro row member
    obtain ⟨w,found,_⟩ := roster row member
    have ok := (row_checked checked row member w found).1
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
  · intro a b models
    apply CoupledPosteriorPredictive.named_bounds _ _ _ _ weights
    intro row member
    obtain ⟨w,h,m,c,ha,hb⟩ := models row member
    obtain ⟨ev,ye,no,partition⟩ := bounds row member w h m c
    rw [ha,hb]
    exact ⟨partition ▸ ev,ye,no⟩

#print axioms coupling_exists
#print axioms reconstructed_prediction

end
end SciCert.UQ.CoupledJointPrediction
