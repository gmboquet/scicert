import SciCert.UQ.CoupledPosteriorPhysicalMixture

/-! A named world's posterior probability under each registered finite prior.
The denominator includes the selected world's contribution; its complementary
evidence interval is computed by removing that same contribution endpointwise. -/
namespace SciCert.UQ.CoupledPosteriorWorldWeights

open SciCert.Wire
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass scaleBand selected_probability_encloses)
open CalibratedPosteriorMixture (Prior FlatConditional ScenarioView probability subtractEndpoints)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction reconstruct)
open CoupledHistoryOriginals (World)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood likelihood_measurable)
open MeasureTheory

private def weight (p : Prior) (row : WorldIntegrals) : ℚ := (p.lookup ("",row.name)).getD 0
private def evidence (row : WorldIntegrals) : Band := row.integral.masses.evidence

private def rowOK (p : Prior) (c : FlatConditional) (total : Band) (row : WorldIntegrals) : Bool :=
  match p.lookup ("",row.name), c.worlds.lookup row.name with
  | some q, some published =>
    let selected := scaleBand q (evidence row)
    decide (0 ≤ q ∧ published = probability selected (subtractEndpoints total selected) ∧
      (q = 0 → published = (0,0)))
  | _, _ => false

/-- Check the complete named world roster, each original prior weight, and
the arithmetic of each published world band whenever conditioning is defined. -/
def worldWeightsOK (s : Reconstruction) : Bool :=
  match s.scenarioViews with
  | none => false
  | some views => s.priors.all fun (k,p) =>
    match views.lookup k with
    | none => false
    | some v => match v.conditional with
      | none => true
      | some c =>
        let total := weightedBand s.worlds (weight p) evidence
        decide (c.worlds.map Prod.fst = s.worlds.map WorldIntegrals.name) &&
          s.worlds.all (rowOK p c total)

private theorem row_info {p : Prior} {c : FlatConditional} {total : Band} {row : WorldIntegrals}
    (checked : rowOK p c total row = true) :
    ∃ q b, p.lookup ("",row.name) = some q ∧ c.worlds.lookup row.name = some b ∧ 0 ≤ q ∧
      b = probability (scaleBand q (evidence row)) (subtractEndpoints total (scaleBand q (evidence row))) ∧
      (q = 0 → b = (0,0)) := by
  cases hq : p.lookup ("",row.name) with
  | none => simp [rowOK,hq] at checked
  | some q =>
    cases hb : c.worlds.lookup row.name with
    | none => simp [rowOK,hq,hb] at checked
    | some b =>
      exact ⟨q,b,rfl,rfl,by simpa only [rowOK,hq,hb,decide_eq_true_eq] using checked⟩

private theorem source_sum (s : Reconstruction) (p : Prior) (e : String → ℝ) :
    s.trueMass p e = weightedMass s.worlds (weight p) (fun r => e r.name) := by
  simp only [CoupledPosteriorOriginals.Reconstruction.trueMass, CalibratedPosteriorStudy.Study.trueMass,
    CalibratedPosteriorStudy.Study.integralRows, CoupledPosteriorOriginals.Reconstruction.study,
    weightedMass,List.map_map,Function.comp_def] <;> rfl

/-- Each evidence is the likelihood integral over the original nuisance coordinates
of the named dynamics and calibrated fitted readings. -/
def PhysicalEvidence {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (e : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    ∃ model : WorldModel w s.withheld, e row.name = ∫ z, physicalLikelihood model z ∂(CoupledPosteriorPrior.originalPrior w)

def WorldWeightsSound {n} (s : Reconstruction) (lookup : String → String → Option (World n)) : Prop :=
  ∀ (name : String) (p : Prior) (views : List (String × ScenarioView)) (v : ScenarioView) (c : FlatConditional),
    s.priors.lookup name = some p → s.scenarioViews = some views → views.lookup name = some v →
    v.conditional = some c → c.worlds.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
    ∀ e : String → ℝ, PhysicalEvidence s lookup e → 0 < s.trueMass p e ∧
      ∀ row ∈ s.worlds, ∃ q b, p.lookup ("",row.name) = some q ∧ c.worlds.lookup row.name = some b ∧
        Contains b ((q : ℝ)*e row.name / s.trueMass p e) ∧ (q = 0 → b = (0,0))

theorem reconstructed_world_weights {n : Nat} {request physicalModel : Value} {wrapperPin targetId : String}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true) (lowers : s.worldMassLowersOK = true)
    (checked : worldWeightsOK s = true) : WorldWeightsSound s (requestWorld request recover) := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  intro name p views v c selected reported named published
  have hp : (name,p) ∈ s.priors := by
    obtain ⟨a,b,splitAtName,_⟩ := List.lookup_eq_some_iff.mp selected
    simp [splitAtName]
  simp only [worldWeightsOK,reported] at checked
  have scenario := List.all_eq_true.mp checked (name,p) hp
  simp only [named,published,Bool.and_eq_true,decide_eq_true_eq] at scenario
  refine ⟨scenario.1,?_⟩
  intro e models
  have bounded (row : WorldIntegrals) (member : row ∈ s.worlds) : MassBound (evidence row) (e row.name) := by
    obtain ⟨source,hs,run⟩ := roster row member
    obtain ⟨w,hw,model,he⟩ := models row member
    cases Option.some.inj (hs.symm.trans hw)
    have fit := CoupledPosteriorMeasure.replay_inputs row.name row.lawPin s.eventBand s.order run
    have transport : model.evidence row.base = ∫ z, physicalLikelihood model z ∂(CoupledPosteriorPrior.originalPrior source) :=
      CoupledPosteriorPrior.original_prior_integral source dim fit.1 _ (likelihood_measurable model)
    have g := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).2
    have bound := (CoupledPosteriorMeasure.original_world_masses source dim row.name row.lawPin s.eventBand
      s.withheld s.order model run g).1
    have lower : 0 ≤ row.integral.masses.evidence.1 ∧
        0 ≤ row.integral.masses.event.1 ∧ 0 ≤ row.integral.masses.complement.1 :=
      of_decide_eq_true (List.all_eq_true.mp lowers row member)
    rw [he,← transport]
    exact ⟨lower.1,bound.1,bound.2⟩
  have normalizer := s.study.normalizer_encloses weights selected reported named e bounded
  have positive := normalizer.positive_of_lower (s.study.normalizer_positive_of_conditional
    weights selected reported named published)
  refine ⟨positive,?_⟩
  have info (row : WorldIntegrals) (member : row ∈ s.worlds) :=
    row_info (List.all_eq_true.mp scenario.2 row member)
  have nonnegative (row : WorldIntegrals) (member : row ∈ s.worlds) : 0 ≤ weight p row := by
    obtain ⟨q,b,hq,_,hqpos,_,_⟩ := info row member
    simpa only [weight,hq,Option.getD_some] using hqpos
  intro row member
  obtain ⟨q,b,hq,hb,_,eq,zero⟩ := info row member
  refine ⟨q,b,hq,hb,?_,zero⟩
  have qeq : weight p row = q := by simp [weight,hq]
  have probabilityBound := selected_probability_encloses s.worlds (weight p) evidence (fun r => e r.name)
    nonnegative bounded (by simpa only [source_sum s p e] using positive) row member
  simpa only [← source_sum s p e,qeq,← eq] using probabilityBound

#print axioms reconstructed_world_weights
end SciCert.UQ.CoupledPosteriorWorldWeights
