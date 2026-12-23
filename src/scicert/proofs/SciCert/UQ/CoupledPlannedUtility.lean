import SciCert.UQ.CoupledPlannedPosterior
import SciCert.UQ.CoupledPlannedBrier

/-! Expected reduction in the optimal Brier loss of the physical target
when only the planned binary instrument outcome will be revealed. -/
namespace SciCert.UQ.CoupledPlannedUtility

open Set MeasureTheory
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains)
open CalibratedPosteriorMixture (Prior)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction)
open CoupledPosteriorPredictive (Registration)
open CoupledCensoredReports (Rows Reports View hull)
open CoupledCensoredPosteriorLaw (Family)
open CoupledPlannedReports (Question scenario)
open CoupledPlannedLaw (raw law event)
open CoupledPlannedBrier (gain gainBand optimalRisk valid)

def conditionalBand (v : View) : Band := v.probability.getD (0,1)

def estimate (forecast yes no : View) : Option Band := do
  let p ← forecast.probability
  let a := conditionalBand yes
  let b := conditionalBand no
  if valid p ∧ valid a ∧ valid b then some (gainBand p a b) else none

def view (s : Reconstruction) (inside outside : Rows) (p : Prior) : View :=
  let v := scenario s inside outside .forecast p
  { v with probability := estimate v (scenario s inside outside .targetInside p) (scenario s inside outside .targetOutside p) }

def report (s : Reconstruction) (inside outside : Rows) : Reports :=
  s.priors.map fun (name,p) => (name,view s inside outside p)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {inside outside : Rows}

def prob (f : Family s lookup qs widths) (p : Prior) (q : Question) : ℝ :=
  (law f p q).real (event f q)

def improvement (f : Family s lookup qs widths) (p : Prior) : ℝ :=
  optimalRisk ((law f p .forecast).real (event f .targetInside)) -
    (prob f p .forecast * optimalRisk (prob f p .targetInside) +
     (1-prob f p .forecast) * optimalRisk (prob f p .targetOutside))

private theorem in_unit (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) (f : Family s lookup qs widths) {name p}
    (hp : (name,p) ∈ s.priors) (q : Question) : prob f p q ∈ Icc 0 1 := by
  by_cases hz : 0 < (raw f p q).real univ
  · letI := (CoupledPlannedLaw.normalized_event f p q hz).1
    exact ⟨measureReal_nonneg,(measureReal_mono (μ := law f p q) (subset_univ _)).trans
      (by simp)⟩
  · have finite := (CoupledPlannedLaw.reconstructed_masses cert.experiment weights f hp q).finite
    have empty := (CoupledPlannedLaw.zero_law f p q finite (le_antisymm (le_of_not_gt hz) measureReal_nonneg)).2
    simp [prob,empty,Measure.real]

private theorem actual_gain (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (p : Prior) (positive : 0 < (raw f p .forecast).real univ) :
    improvement f p = gain (prob f p .forecast) (prob f p .targetInside) (prob f p .targetOutside) := by
  unfold improvement
  rw [CoupledPlannedLaw.target_probability cert.experiment f p positive]
  exact CoupledPlannedBrier.risk_reduction _ _ _

private theorem fitted (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) {name p} (hp : (name,p) ∈ s.priors) (q : Question) {I : Band}
    (defined : (scenario s inside outside q p).probability = some I) :
    0 < (raw f p q).real univ ∧ Contains I (prob f p q) := by
  let rs := s.priors.map fun (k,t) => (k,scenario s inside outside q t)
  have result := cert.scenarios f q name p hp rs rfl
  have conditional := result.conditional
  rw [defined] at conditional
  exact ⟨conditional.2.1,conditional.2.2.2⟩

private theorem selected_bound (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) (f : Family s lookup qs widths) {name p}
    (hp : (name,p) ∈ s.priors) (q : Question) :
    Contains (conditionalBand (scenario s inside outside q p)) (prob f p q) := by
  cases h : (scenario s inside outside q p).probability with
  | some b => simpa [conditionalBand,h] using (fitted cert f hp q h).2
  | none => simpa [conditionalBand,h,Contains] using in_unit cert weights f hp q

private theorem enclosed (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) (f : Family s lookup qs widths) {name p}
    (hp : (name,p) ∈ s.priors) {band : Band} (published : (view s inside outside p).probability = some band) :
    0 < (raw f p .forecast).real univ ∧ Contains band (improvement f p) := by
  change estimate _ _ _ = some band at published
  unfold estimate at published
  obtain ⟨b,declared,accepted⟩ := Option.bind_eq_some_iff.mp published
  dsimp only at accepted
  split at accepted
  · rename_i good
    cases Option.some.inj accepted
    obtain ⟨pos,pp⟩ := fitted cert f hp .forecast declared
    refine ⟨pos,?_⟩
    rw [actual_gain cert f p pos]
    exact CoupledPlannedBrier.gain_enclosed _ _ _ _ _ _ good.1 good.2.1 good.2.2 pp
      (selected_bound cert weights f hp .targetInside) (selected_bound cert weights f hp .targetOutside)
  · contradiction

/-- Under each positively normalized physical law this risk is the integral
of the squared error of a probability forecast for the original target. -/
theorem expected_target_loss (f : Family s lookup qs widths) (p : Prior) (q : Question)
    (positive : 0 < (raw f p q).real univ) (prediction : ℝ) :
    CoupledPlannedBrier.risk ((law f p q).real (event f .targetInside)) prediction =
      ∫ x, ((event f .targetInside).indicator (fun _ => (1 : ℝ)) x - prediction)^2 ∂law f p q := by
  letI := (CoupledPlannedLaw.normalized_event f p q positive).1
  have measurableTarget : MeasurableSet (event f .targetInside) :=
    LikelihoodMixtureEvents.section_measurable _ (fun i =>
      measurable_fst (CoupledCensoredPosterior.targetSet_measurable (f i).model s.eventBand))
  exact CoupledPlannedBrier.expected_loss _ _ measurableTarget prediction

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (inside outside : Rows) : Prop where
  posterior : CoupledPlannedPosterior.Sound s lookup qs widths inside outside
  expectedLoss : ∀ f : Family s lookup qs widths, ∀ p q, 0 < (raw f p q).real univ → ∀ prediction : ℝ,
    CoupledPlannedBrier.risk ((law f p q).real (event f .targetInside)) prediction =
      ∫ x, ((event f .targetInside).indicator (fun _ => (1 : ℝ)) x - prediction)^2 ∂law f p q
  proper : ∀ f : Family s lookup qs widths, ∀ name p, (name,p) ∈ s.priors → 0 < (raw f p .forecast).real univ →
    improvement f p = gain (prob f p .forecast) (prob f p .targetInside) (prob f p .targetOutside) ∧
    0 ≤ improvement f p ∧ improvement f p ≤ 1/4
  conditional : ∀ f : Family s lookup qs widths, ∀ name p, (name,p) ∈ s.priors → ∀ b,
    (view s inside outside p).probability = some b → 0 < (raw f p .forecast).real univ ∧ Contains b (improvement f p)
  allPriors : ∀ f : Family s lookup qs widths, ∀ name p, (name,p) ∈ s.priors → ∀ b,
    hull (report s inside outside) = some b → 0 < (raw f p .forecast).real univ ∧ Contains b (improvement f p)

theorem reconstructed_utility (cert : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) : Sound s lookup qs widths inside outside := by
  refine ⟨cert,expected_target_loss,?_,fun f _ _ hp _ h => enclosed cert weights f hp h,?_⟩
  · intro f name p hp positive
    have eq := actual_gain cert f p positive
    refine ⟨eq,?_⟩
    rw [eq]
    exact CoupledPlannedBrier.gain_unit _ _ _ (in_unit cert weights f hp .forecast)
      (in_unit cert weights f hp .targetInside) (in_unit cert weights f hp .targetOutside)
  · intro f name p hp b accepted
    let rs := (report s inside outside).map fun (k,v) => (k,v.probability)
    have member : (name,(view s inside outside p).probability) ∈ rs :=
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨(name,p),hp,rfl⟩,rfl⟩
    change CoupledPosteriorPredictive.hull rs = some b at accepted
    unfold CoupledPosteriorPredictive.hull at accepted
    split at accepted
    · rename_i all
      have has := List.all_eq_true.mp all _ member
      cases hv : (view s inside outside p).probability with
      | none => simp [hv] at has
      | some v =>
        obtain ⟨pos,hb⟩ := enclosed cert weights f hp hv
        exact ⟨pos,CalibratedPosteriorStudy.hull_contains accepted (List.mem_filterMap.mpr ⟨_,member,hv⟩) _ hb⟩
    · contradiction

#print axioms expected_target_loss
#print axioms reconstructed_utility
end
end SciCert.UQ.CoupledPlannedUtility
