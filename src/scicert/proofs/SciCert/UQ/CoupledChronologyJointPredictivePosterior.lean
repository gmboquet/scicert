import SciCert.UQ.CoupledChronologyJointPredictiveOriginals
import SciCert.UQ.CoupledChronologyJointPredictiveMeasure
import SciCert.UQ.CoupledChronologyPredictivePosterior

/-! Mix original chronology-conditioned rectangle masses at the fitted evidence
scale. Reported probabilities enclose every coupling of the registered triangular
marginals, with the original clocks, calibration and fitted likelihood. -/
namespace SciCert.UQ.CoupledChronologyJointPredictivePosterior

open MeasureTheory Set
open scoped BigOperators
open AffinePolygonMoments (Band)
open CalibratedForecastInstruments (Instrument)
open CalibratedPredictiveMeasure (Masses)
open CalibratedPosteriorMixture (Prior)
open CalibratedPosteriorBounds (MassBound weightedBand)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Entry Rows weight rowsOK)
open CoupledChronologyPosteriorLaw (Family canonicalChecks unnormalized)
open CoupledChronologyPredictivePosterior
  (Extensions ForecastRows Reported aggregate evidence extend_model fitted_evidence forecast
    hull report scenario sourceWeight)
open CoupledHistoryOriginals (World)
open CoupledJointPredictionLaw (Coupling)
open CoupledChronologyJointPredictiveMeasure (WorldSound rectangleMass world? world_sound)
open CoupledPosteriorMeasure (physicalLikelihood)

abbrev Query := CoupledPosteriorPredictive.Registration

def rowChecks {n} (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) (queries : List Query) (widths : List ℚ) (fs : ForecastRows) : Bool :=
  let is := CoupledJointPrediction.instruments queries widths
  decide (queries.length = widths.length ∧ 2 ≤ queries.length ∧ queries.length ≤ 8 ∧
    (is.map Instrument.name).Nodup ∧
    (∀ i ∈ is, 0 < i.width ∧ i.name ∈ q.withheld) ∧
    fs.map Prod.fst = rows.map Prod.fst ∧ (fs.map Prod.fst).Nodup) &&
  rows.all fun r => match (q.roster.lookup r.1).bind (lookup r.1), fs.lookup r.1 with
    | some w, some v => decide (∀ k ∈ q.withheld, k ∈ w.channels.map (·.name)) &&
        decide ((world? w q r v.components is).map (fun m => (m.event,m.complement)) =
          some (v.event,v.complement))
    | _, _ => false

noncomputable section

variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}
variable {queries : List Query} {widths : List ℚ} {fs : ForecastRows}

abbrev Couplings (f : Family q lookup rows) (g : Extensions f) (is : List Instrument) :=
  (i : Fin rows.length) → Coupling is (g i).val.calibrated

private theorem admitted (checked : rowChecks q lookup rows queries widths fs = true)
    (f : Family q lookup rows) (i : Fin rows.length) :
    let r := rows.get i
    let v := forecast fs r
    fs.lookup r.1 = some v ∧ (∀ k ∈ q.withheld, k ∈ (f i).world.channels.map (·.name)) ∧
      ∃ m, world? (f i).world q r v.components (CoupledJointPrediction.instruments queries widths) = some m ∧
        (m.event,m.complement) = (v.event,v.complement) := by
  have passed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ (List.get_mem rows i)
  simp only [← List.get_eq_getElem] at passed
  cases found : fs.lookup (rows.get i).1 with
  | none => simp only [(f i).registered, Option.bind_some, (f i).recovered, found, Bool.false_eq_true] at passed
  | some v =>
    have good : (∀ k ∈ q.withheld, k ∈ (f i).world.channels.map (·.name)) ∧
        (world? (f i).world q (rows.get i) v.components
          (CoupledJointPrediction.instruments queries widths)).map (fun m => (m.event,m.complement)) =
            some (v.event,v.complement) := by
      simpa only [(f i).registered, Option.bind_some, (f i).recovered, found,
        Bool.and_eq_true, decide_eq_true_eq] using passed
    simp only [forecast,found,Option.getD_some]
    exact ⟨trivial,good.1,Option.map_eq_some_iff.mp good.2⟩

private theorem coupling (checked : rowChecks q lookup rows queries widths fs = true)
    (f : Family q lookup rows) (g : Extensions f) :
    Nonempty (Couplings f g (CoupledJointPrediction.instruments queries widths)) := by
  have roster : queries.length = widths.length ∧ 2 ≤ queries.length ∧ queries.length ≤ 8 ∧
      ((CoupledJointPrediction.instruments queries widths).map Instrument.name).Nodup ∧
      (∀ i ∈ CoupledJointPrediction.instruments queries widths, 0 < i.width ∧ i.name ∈ q.withheld) ∧
      fs.map Prod.fst = rows.map Prod.fst ∧ (fs.map Prod.fst).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨_,_,_,names,valid,_,_⟩ := roster
  exact ⟨fun i => CoupledJointPredictionWitness.commonNoiseCoupling _ _
    (fun k used => (valid k used).1) names
    (fun k used => (g i).val.withheldMeasurable k.name (valid k used).2)⟩

def WorldReport (f : Family q lookup rows) (g : Extensions f) {is : List Instrument}
    (j : Couplings f g is) (fs : ForecastRows) (i : Fin rows.length) : Prop :=
  let r := rows.get i
  let v := forecast fs r
  fs.lookup r.1 = some v ∧ ∃ m,
    (m.event,m.complement) = (v.event,v.complement) ∧
    WorldSound q r v.components (g i).val (j i) (f i).first (f i).second m

def jointMass (f : Family q lookup rows) (g : Extensions f) {is : List Instrument}
    (j : Couplings f g is) (p : Prior) (hit : Bool) : ℝ :=
  ∑ i, (weight p (rows.get i) : ℝ) * rectangleMass (g i).val (j i) (f i).prior hit

structure ScenarioSound (f : Family q lookup rows) (g : Extensions f) {is : List Instrument}
    (j : Couplings f g is) (p : Prior) (fs : ForecastRows) : Prop where
  evidence : MassBound (weightedBand rows (weight p) evidence) ((unnormalized f p).real univ)
  event : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).event)) (jointMass f g j p true)
  complement : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).complement))
    (jointMass f g j p false)
  partition : (unnormalized f p).real univ = jointMass f g j p true + jointMass f g j p false
  probability : Reported (scenario rows fs p) (jointMass f g j p true) ((unnormalized f p).real univ)
  across : Reported (hull (report q rows fs)) (jointMass f g j p true) ((unnormalized f p).real univ)

def Sound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (qs : List Query) (widths : List ℚ) (fs : ForecastRows) : Prop :=
  let is := CoupledJointPrediction.instruments qs widths
  (∃ (f : Family q lookup rows) (g : Extensions f) (_ : Couplings f g is),
    ∀ i, CoupledPosteriorCanonical.IsCanonical (f i).world q.withheld (f i).model) ∧
  ∀ (f : Family q lookup rows) (g : Extensions f) (j : Couplings f g is),
    (∀ i, WorldReport f g j fs i) ∧ ∀ name p, (name,p) ∈ q.priors → ScenarioSound f g j p fs

theorem reconstructed_prediction (q : Registration) (lookup : String → String → Option (World n))
    (dim : n = 1 ∨ n = 2) (rows : Rows) (checked : rowsOK q lookup rows = true)
    (canonical : canonicalChecks q lookup rows = true) (qs : List Query) (widths : List ℚ)
    (fs : ForecastRows) (accepted : rowChecks q lookup rows qs widths fs = true) :
    Sound q lookup rows qs widths fs := by
  have fitted := CoupledChronologyMixture.reconstructed_mixture q lookup dim rows checked
  obtain ⟨_,⟨family,coherent⟩,_⟩ :=
    CoupledChronologyPosteriorLaw.reconstructed_posterior q lookup dim rows checked canonical
  obtain ⟨g⟩ := extend_model family dim canonical (fun i => (admitted accepted family i).2.1) coherent
  obtain ⟨joint⟩ := coupling accepted family g
  refine ⟨⟨family,g,joint,coherent⟩,?_⟩
  intro f g j
  have projected (i : Fin rows.length) : WorldReport f g j fs i := by
    obtain ⟨found,_,m,run,bands⟩ := admitted accepted f i
    exact ⟨found,m,bands,world_sound dim q (rows.get i) (forecast fs (rows.get i)).components
      (g i).val (j i) (f i).first (f i).second (f i).clocks run⟩
  refine ⟨projected,?_⟩
  intro name p hp
  have weightOK := sourceWeight p name hp checked
  let c := CoupledChronologyPosteriorLaw.component f p
  have positiveWeight (i : Fin rows.length) : 0 ≤ (c i).weight := by
    change (0 : ℝ) ≤ (weight p (rows.get i) : ℝ)
    exact_mod_cast weightOK _ (List.get_mem rows i)
  have evidenceI (i : Fin rows.length) := fitted_evidence (f i) (fitted.1 _ (List.get_mem rows i))
  have regular (i : Fin rows.length) : Integrable (c i).likelihood (c i).prior := by
    letI := (evidenceI i).1
    exact CoupledChronologyPrior.likelihood_integrable (f i).model (f i).prior
  have normalizer := LikelihoodMixtureMeasure.joint_mass c positiveWeight
    (fun i z => CoupledChronologyPrior.likelihood_nonnegative (f i).model z) regular
  change (unnormalized f p).real univ = ∑ i, (weight p (rows.get i) : ℝ) *
    ∫ z, physicalLikelihood (f i).model z ∂(f i).prior at normalizer
  have z := aggregate evidence _ weightOK (fun i => (evidenceI i).2)
  rw [← normalizer] at z
  have a : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).event)) (jointMass f g j p true) := by
    apply aggregate _ _ weightOK
    intro i
    obtain ⟨_,m,bands,sound⟩ := projected i
    have band : m.event = (forecast fs (rows.get i)).event := congrArg Prod.fst bands
    rw [← band]
    exact sound.event
  have b : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).complement))
      (jointMass f g j p false) := by
    apply aggregate _ _ weightOK
    intro i
    obtain ⟨_,m,bands,sound⟩ := projected i
    have band : m.complement = (forecast fs (rows.get i)).complement := congrArg Prod.snd bands
    rw [← band]
    exact sound.complement
  have split : (unnormalized f p).real univ = jointMass f g j p true + jointMass f g j p false := by
    rw [normalizer]
    unfold jointMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨_,m,_,sound⟩ := projected i
    rw [← mul_add]
    apply congrArg ((weight p (rows.get i) : ℝ) * ·)
    conv_lhs => rw [← (g i).property]
    exact sound.partition
  have conditional : Reported (scenario rows fs p) (jointMass f g j p true) ((unnormalized f p).real univ) := by
    intro band issued
    unfold scenario at issued
    split at issued
    · rename_i positive
      cases Option.some.inj issued
      have denom := z.positive_of_lower positive
      refine ⟨denom,?_⟩
      rw [split]
      exact CalibratedPosteriorBounds.probability_encloses a b (split ▸ denom)
    · contradiction
  refine ⟨z,a,b,split,conditional,?_⟩
  intro band issued
  have member : (name,scenario rows fs p) ∈ report q rows fs := List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  obtain ⟨bs,complete,built⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨localBand,used,found⟩ := CalibratedPosteriorStudy.map_some_member
    (Prod.snd : String × Option Band → Option Band) (report q rows fs) complete member
  obtain ⟨pos,inside⟩ := conditional localBand found
  exact ⟨pos,CalibratedPosteriorStudy.hull_contains built used _ inside⟩

#print axioms reconstructed_prediction
end
end SciCert.UQ.CoupledChronologyJointPredictivePosterior
