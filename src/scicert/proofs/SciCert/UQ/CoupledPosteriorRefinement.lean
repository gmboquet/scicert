import SciCert.UQ.CoupledCalibrationSensitivity
import SciCert.UQ.CoupledChronologyMixture

/-! A mesh-independent physical model for comparing two posterior integrations.
The structural and instrument discrepancies remain the same functions of the
same nuisance assignment. The Euler responses used to bound them can differ. -/
namespace SciCert.UQ.CoupledPosteriorRefinement

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics MeasureTheory Set
open AffineFeasibility (Fits)
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound Contains meetBand)
open CalibratedPosteriorMeasure (fittedReadings fittedLikelihood registeredLikelihood_from_readings)
open CoupledCalibrationSensitivity (Signature Observation observation signal)
open CoupledHistoryOriginals (World Channel)
open CoupledPosteriorMeasure (WorldModel ReadingAt physicalLikelihood registeredSensors)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorPrior (originalPrior originalSupport)
open CoupledChronologyPrior (Row priorMeasure sameWindow priorMeasure_same_inputs)
open CoupledLagWindowMeasure (Bands targetSet)

def requests (request : Value) (model target : String) : Option (Value × Value) := do
  let fields ← object? ["format","model_digest","target_id","coarse_steps","fine_steps","law",
    "history_priors","event","withheld_channels","chronology_prior"] request
  literal? "scicert-refined-coupled-history-posterior-request/1" (← field? fields "format")
  literal? model (← field? fields "model_digest")
  literal? target (← field? fields "target_id")
  let coarse ← natural? 4096 (← field? fields "coarse_steps")
  let fine ← natural? 4096 (← field? fields "fine_steps")
  guard (0 < coarse ∧ coarse < fine ∧ fine % coarse = 0)
  let chronology ← field? fields "chronology_prior"
  let event ← field? fields "event"
  let priors ← field? fields "history_priors"
  let law ← field? fields "law"
  let withheld ← field? fields "withheld_channels"
  let child (steps : Nat) := Value.object [("chronology_prior",chronology),("event",event),
    ("format",.string "scicert-coupled-history-posterior-request/6"),("history_priors",priors),
    ("law",law),("model_digest",.string model),("steps",.integer (Int.ofNat steps)),
    ("target_id",.string target),("withheld_channels",withheld)]
  return (child coarse,child fine)

structure OriginalInputs (n : Nat) where
  physical : Signature n
  withheld : List String
  readings : List (String × Band)
  deriving DecidableEq

def originalInputs {n} (w : World n) (withheld : List String) : OriginalInputs n :=
  ⟨CoupledCalibrationSensitivity.signature w,withheld,fittedReadings (registeredSensors w withheld)⟩

def aligned {n} (left right : Option (World n)) (withheld : List String) : Bool :=
  match left, right with
  | some a, some b => decide (originalInputs a withheld = originalInputs b withheld)
  | _, _ => false

noncomputable section

variable {n : Nat}

def originalReadingAt (s : OriginalInputs n) (c : Observation s.physical.1)
    (z : Fin n → ℝ) (value : ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ (c.probe.structural : ℝ) ∧ ∃ seg ∈ c.segments,
    ProxyCalibration.inside (seg.x0,seg.x1) (signal c.probe s.physical.2.start z (s.physical.2.law.trajectory z) d) ∧
    |value - seg.value (signal c.probe s.physical.2.start z (s.physical.2.law.trajectory z) d)| ≤ (c.discrepancy : ℝ)

structure OriginalModel (s : OriginalInputs n) where
  targetOffset : (Fin n → ℝ) → ℝ
  targetMeasurable : Measurable targetOffset
  targetBound : ∀ z, Fits n s.physical.2.prior z → |targetOffset z| ≤ (s.physical.2.target.structural : ℝ)
  calibrated : String → (Fin n → ℝ) → ℝ
  calibratedMeasurable : ∀ c ∈ s.physical.2.channels, (!s.withheld.contains c.name) = true →
    Measurable (calibrated c.name)
  calibratedPhysical : ∀ c ∈ s.physical.2.channels, (!s.withheld.contains c.name) = true →
    ∀ z, Fits n s.physical.2.prior z → originalReadingAt s c z (calibrated c.name z)

private theorem source_observation {w : World n} {withheld : List String}
    {c : Observation w.states.length} (member : c ∈ (originalInputs w withheld).physical.2.channels) :
    ∃ probe ∈ w.channels, observation probe = c :=
  List.mem_map.mp (List.mem_toFinset.mp member)

private theorem observation_member {w : World n} {withheld : List String}
    {c : Channel w.law w.box w.start w.h w.steps} (member : c ∈ w.channels) :
    observation c ∈ (originalInputs w withheld).physical.2.channels :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,member,rfl⟩)

private def ofWorld {w : World n} {withheld : List String} (m : WorldModel w withheld) :
    OriginalModel (originalInputs w withheld) where
  targetOffset := m.targetOffset
  targetMeasurable := m.targetMeasurable
  targetBound := m.targetBound
  calibrated := m.calibrated
  calibratedMeasurable := by
    intro c member fitted
    obtain ⟨probe,known,rfl⟩ := source_observation (w := w) (withheld := withheld) member
    exact m.calibratedMeasurable probe known fitted
  calibratedPhysical := by
    intro c member fitted z fits
    obtain ⟨probe,known,rfl⟩ := source_observation (w := w) (withheld := withheld) member
    exact m.calibratedPhysical probe known fitted z fits

private def toWorld {w : World n} {withheld : List String} (m : OriginalModel (originalInputs w withheld)) :
    WorldModel w withheld where
  targetOffset := m.targetOffset
  targetMeasurable := m.targetMeasurable
  targetBound := m.targetBound
  calibrated := m.calibrated
  calibratedMeasurable := fun c member fitted => m.calibratedMeasurable (observation c) (observation_member member) fitted
  calibratedPhysical := fun c member fitted z fits =>
    m.calibratedPhysical (observation c) (observation_member member) fitted z fits

private def OriginalModel.likelihood {s : OriginalInputs n} (m : OriginalModel s) : (Fin n → ℝ) → ℝ :=
  fittedLikelihood s.readings m.calibrated

private def OriginalModel.event {s : OriginalInputs n} (m : OriginalModel s) (event : Band) : Set (Fin n → ℝ) :=
  {z | ProxyCalibration.inside event
    (signal s.physical.2.target s.physical.2.start z (s.physical.2.law.trajectory z) (m.targetOffset z))}

private theorem toWorld_likelihood {w : World n} {withheld : List String}
    (m : OriginalModel (originalInputs w withheld)) : physicalLikelihood (toWorld m) = m.likelihood := by
  funext z
  exact registeredLikelihood_from_readings (registeredSensors w withheld) m.calibrated z

private theorem ofWorld_likelihood {w : World n} {withheld : List String}
    (m : WorldModel w withheld) : (ofWorld m).likelihood = physicalLikelihood m := by
  funext z
  exact (registeredLikelihood_from_readings (registeredSensors w withheld) m.calibrated z).symm

private theorem transported_likelihood {a b : OriginalInputs n} (same : a = b) (m : OriginalModel a) :
    (same ▸ m : OriginalModel b).likelihood = m.likelihood := by cases same; rfl

private theorem transported_event {a b : OriginalInputs n} (same : a = b) (m : OriginalModel a) (event : Band) :
    (same ▸ m : OriginalModel b).event event = m.event event := by cases same; rfl

/-- Take the same target offset and actual calibrated reading functions to a
second registered mesh without attaching a law to either discrepancy. -/
def transport {a b : World n} {withheld : List String} (same : aligned (some a) (some b) withheld = true)
    (m : WorldModel a withheld) : WorldModel b withheld :=
  let inputs : originalInputs a withheld = originalInputs b withheld := of_decide_eq_true same
  toWorld (inputs ▸ ofWorld m)

theorem transport_likelihood {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) (m : WorldModel a withheld) :
    physicalLikelihood (transport same m) = physicalLikelihood m := by
  rw [transport,toWorld_likelihood,transported_likelihood,ofWorld_likelihood]

theorem transport_target {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) (m : WorldModel a withheld) (event : Band) :
    targetSet (transport same m) event = targetSet m event := by
  have inputs : originalInputs a withheld = originalInputs b withheld := of_decide_eq_true same
  change (inputs ▸ ofWorld m : OriginalModel (originalInputs b withheld)).event event = (ofWorld m).event event
  exact transported_event inputs (ofWorld m) event

theorem same_original_prior {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) : originalPrior a = originalPrior b := by
  have inputs : originalInputs a withheld = originalInputs b withheld := of_decide_eq_true same
  have rows : a.prior = b.prior := congrArg (fun v => v.physical.2.prior) inputs
  simp only [originalPrior,originalSupport,rows]

theorem same_chronology_prior {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) (first second : Clock)
    {left right : List Row} (windows : List.Forall₂ sameWindow left right) :
    priorMeasure a first second left = priorMeasure b first second right :=
  priorMeasure_same_inputs (same_original_prior same) first second windows

structure FitMasses where
  evidence : ℝ
  event : ℝ
  complement : ℝ

def fitMasses {w : World n} {withheld : List String} (m : WorldModel w withheld)
    (μ : Measure (Fin n → ℝ)) (event : Band) : FitMasses :=
  ⟨∫ z, physicalLikelihood m z ∂μ, ∫ z in targetSet m event, physicalLikelihood m z ∂μ,
    ∫ z in (targetSet m event)ᶜ, physicalLikelihood m z ∂μ⟩

theorem transport_masses {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) (m : WorldModel a withheld) (event : Band)
    (first second : Clock) {left right : List Row} (windows : List.Forall₂ sameWindow left right) :
    fitMasses (transport same m) (priorMeasure b first second right) event =
      fitMasses m (priorMeasure a first second left) event := by
  simp only [fitMasses,transport_likelihood same m,transport_target same m event,same_chronology_prior same first second windows]

def Holds (bounds : Bands) (actual : FitMasses) : Prop :=
  MassBound bounds.evidence actual.evidence ∧ MassBound bounds.event actual.event ∧
    MassBound bounds.complement actual.complement

/-- The original-input child certificate supplies the mass bounds for its
registered clocks, world, and chronology mixture. -/
theorem original_holds {q : CoupledChronologyOriginals.Registration}
    {lookup : String → String → Option (World n)} {row : CoupledChronologyMixture.Entry}
    {pin : String} {w : World n} {first second : Clock}
    (registered : q.roster.lookup row.1 = some pin) (recovered : lookup row.1 pin = some w)
    (clocks : NamedClocks w q.first q.second first second)
    (proved : CoupledChronologyMixture.WorldSound q lookup row) :
    ∀ m : WorldModel w q.withheld,
      let actual := fitMasses m (priorMeasure w first second (CoupledChronologyMixture.components q row)) q.event
      Holds row.2.bands actual ∧ actual.evidence = actual.event + actual.complement := by
  obtain ⟨_,p,v,hp,hv,_,a,b,named,_,_,bounds⟩ := proved
  cases Option.some.inj (registered.symm.trans hp)
  cases Option.some.inj (recovered.symm.trans hv)
  obtain ⟨u,t,hu,ht,_,_,rfl,rfl⟩ := clocks
  obtain ⟨u',t',hu',ht',_,_,rfl,rfl⟩ := named
  cases Option.some.inj (hu.symm.trans hu')
  cases Option.some.inj (ht.symm.trans ht')
  intro m
  exact ⟨⟨(bounds m).1,(bounds m).2.1,(bounds m).2.2.1⟩,(bounds m).2.2.2⟩

def combine (coarse fine : Bands) : Bands :=
  ⟨meetBand coarse.evidence fine.evidence,meetBand coarse.event fine.event,meetBand coarse.complement fine.complement⟩

/-- Intersect the original evidence, event and complement envelopes before
normalizing. A fine mesh can supply a positive lower normalizer when the
coarse envelope could only certify a possible fit. -/
theorem paired {a b : World n} {withheld : List String}
    (same : aligned (some a) (some b) withheld = true) (event : Band) (first second : Clock)
    {left right : List Row} (windows : List.Forall₂ sameWindow left right) (coarse fine : Bands)
    (hc : ∀ m : WorldModel a withheld, Holds coarse (fitMasses m (priorMeasure a first second left) event))
    (hf : ∀ m : WorldModel b withheld, Holds fine (fitMasses m (priorMeasure b first second right) event)) :
    ∀ m : WorldModel a withheld, Holds (combine coarse fine) (fitMasses m (priorMeasure a first second left) event) := by
  intro m
  obtain ⟨ze,ae,be⟩ := hc m
  have refined := hf (transport same m)
  rw [transport_masses same m event first second windows] at refined
  exact ⟨ze.meet refined.1,ae.meet refined.2.1,be.meet refined.2.2⟩

def conditional (bounds : Bands) : Option Band :=
  if 0 < bounds.evidence.1 then
    some (CalibratedPosteriorMixture.probability bounds.event bounds.complement)
  else none

theorem conditional_sound {bounds : Bands} {actual : FitMasses} (holds : Holds bounds actual)
    (partition : actual.evidence = actual.event + actual.complement) {band : Band}
    (issued : conditional bounds = some band) :
    0 < actual.evidence ∧ Contains band (actual.event/actual.evidence) := by
  unfold conditional at issued
  split at issued
  · rename_i positive
    cases Option.some.inj issued
    have denominator := holds.1.positive_of_lower positive
    refine ⟨denominator,?_⟩
    rw [partition]
    apply CalibratedPosteriorBounds.probability_encloses holds.2.1 holds.2.2
    exact partition ▸ denominator
  · cases issued

open CoupledChronologyMixture (Rows Entry components Physical ReportsSound)
open CoupledChronologyOriginals (Registration)

def clockForms? (w : World n) (first second : String) : Option (Clock × Clock) := do
  let a ← w.channels.find? (fun c => c.name == first)
  let b ← w.channels.find? (fun c => c.name == second)
  if a.calibration.timeDatum = w.datum ∧ b.calibration.timeDatum = w.datum then
    some (a.probe.age,b.probe.age)
  else none

theorem clockForms_eq {w : World n} {first second : String} {a b : Clock} :
    clockForms? w first second = some (a,b) ↔ NamedClocks w first second a b := by
  constructor
  · intro found
    unfold clockForms? at found
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i dates
      have equal := Prod.mk.inj (Option.some.inj rest)
      exact ⟨u,v,hu,hv,dates.1,dates.2,equal.1.symm,equal.2.symm⟩
    · cases rest
  · rintro ⟨u,v,hu,hv,du,dv,rfl,rfl⟩
    simp [clockForms?,hu,hv,du,dv]

private def windowKey (r : Row) := (r.1,r.2.band,r.2.probability)

private theorem matched_windows {left right : List Row} (same : left.map windowKey = right.map windowKey) :
    List.Forall₂ sameWindow left right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact .nil
    | cons _ _ => simp at same
  | cons a rest ih =>
    cases right with
    | nil => simp at same
    | cons b remaining =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have matching : sameWindow a b := by
        simpa only [sameWindow,windowKey,Prod.mk.injEq] using head
      exact .cons matching (ih tail)

def pairChecks (q : Registration) (coarse fine : String → String → Option (World n)) (left right : Rows) : Bool :=
  left.all fun r => match q.roster.lookup r.1, right.lookup r.1 with
    | some pin, some s => match coarse r.1 pin, fine r.1 pin with
      | some a, some b => aligned (some a) (some b) q.withheld &&
        decide (clockForms? a q.first q.second = clockForms? b q.first q.second ∧
          (components q r).map windowKey = (components q (r.1,s)).map windowKey)
      | _, _ => false
    | _, _ => false

def refinedBands (left right : Rows) : List (String × Bands) :=
  left.map fun r => (r.1,combine r.2.bands ((right.lookup r.1).getD r.2).bands)

def refinedRows (left right : Rows) : Rows :=
  left.map fun r =>
    let band := combine r.2.bands ((right.lookup r.1).getD r.2).bands
    (r.1,⟨r.2.components,band.evidence,band.event,band.complement⟩)

def Sound (q : Registration) (coarse : String → String → Option (World n)) (left right : Rows) : Prop :=
  ∀ e a b, Physical q coarse left e a b → ReportsSound q (refinedRows left right) e a b

/-- Reconstruct the refined normalized quantities for any physical realization
admitted by the coarse original, using the same realization on the fine mesh. -/
theorem reconstructed_refinement (q : Registration) (fineSteps : Nat)
    (coarse fine : String → String → Option (World n)) (left right : Rows)
    (pairedOK : pairChecks q coarse fine left right = true)
    (reportsOK : CoupledChronologyMixture.reportInputsOK q (refinedRows left right) = true)
    (hc : CoupledChronologyMixture.Sound q coarse left)
    (hf : CoupledChronologyMixture.Sound {q with steps := fineSteps} fine right) :
    Sound q coarse left right := by
  intro e a b physical
  apply CoupledChronologyMixture.reports_reconstructed q _ reportsOK e a b
  intro rs member
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp member
  obtain ⟨pin,w,hp,hw,m,u,v,clock,he,ha,hb⟩ := physical r used
  have check := List.all_eq_true.mp pairedOK r used
  cases found : right.lookup r.1 with
  | none => simp [hp,found] at check
  | some s =>
    cases lifted : fine r.1 pin with
    | none => simp [hp,found,hw,lifted] at check
    | some w' =>
      have ok : aligned (some w) (some w') q.withheld = true ∧
          (clockForms? w q.first q.second = clockForms? w' q.first q.second ∧
            (components q r).map windowKey = (components q (r.1,s)).map windowKey) := by
        simpa [hp,found,hw,lifted] using check
      have clock' : NamedClocks w' q.first q.second u v :=
        clockForms_eq.mp (ok.2.1.symm.trans (clockForms_eq.mpr clock))
      have good : (r.1,s) ∈ right := by
        obtain ⟨front,back,rfl,_⟩ := List.lookup_eq_some_iff.mp found
        simp
      have first := original_holds hp hw clock (hc.1 r used)
      have second := original_holds (row := (r.1,s)) (show ({q with steps := fineSteps} : Registration).roster.lookup r.1 = some pin from hp)
        lifted clock' (hf.1 (r.1,s) good)
      have bound := paired ok.1 q.event u v (matched_windows ok.2.2) r.2.bands s.bands
        (fun x => (first x).1) (fun x => (second x).1) m
      simpa only [found,Option.getD_some,he,ha,hb,fitMasses] using
        And.intro bound.1 (And.intro bound.2.1 (And.intro bound.2.2 (first m).2))

end

#print axioms transport_likelihood
#print axioms transport_target
#print axioms same_original_prior
#print axioms transport_masses
#print axioms original_holds
#print axioms paired
#print axioms conditional_sound
#print axioms reconstructed_refinement
end SciCert.UQ.CoupledPosteriorRefinement
