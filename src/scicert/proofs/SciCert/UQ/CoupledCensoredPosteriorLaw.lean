import SciCert.UQ.CoupledCensoredPosterior
import SciCert.UQ.LikelihoodMixtureEvents

/-! Conditioning on reported reading intervals assigns a single normalized law
to the tagged original world and its shared nuisance coordinates. -/
namespace SciCert.UQ.CoupledCensoredPosteriorLaw

open MeasureTheory Set
open scoped BigOperators
open SciCert.Wire (Value)
open AffinePolygonMoments (Band)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals reconstruct)
open CoupledPosteriorPhysicalMixture (OriginalRoster original_roster_of_reconstruct requestWorld)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorPredictive (Registration)
open CoupledPosteriorMeasure (physicalLikelihood likelihood_measurable)
open CoupledPosteriorPrior (originalPrior)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionLaw (Coupling)
open CoupledCensoredReports (Rows Reports report scenario hull)
open CoupledCensoredPosterior (targetSet targetSet_measurable targetMass)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedPosteriorMixture (Prior)
open LikelihoodMixtureMeasure (Component)
open LikelihoodMixtureEvents (sectionEvent)

abbrev Point (n : Nat) := Fin n → ℝ
abbrev State (n : Nat) (s : Reconstruction) := Fin s.worlds.length × Point n

def label (s : Reconstruction) (i : Fin s.worlds.length) : String := (s.worlds.get i).name

/-- No world may substitute another world's source dynamics or fitted record. -/
structure Realization {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (r : WorldIntegrals) where
  world : World n
  recovered : lookup r.name r.lawPin = some world
  model : ForecastModel world s.withheld
  coupling : Coupling (instruments qs widths) model.calibrated

abbrev Family {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) :=
  (i : Fin s.worlds.length) → Realization s lookup qs widths (s.worlds.get i)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ}

def weight (p : Prior) (r : WorldIntegrals) : ℚ := (p.lookup ("",r.name)).getD 0

def component (f : Family s lookup qs widths) (p : Prior) (i : Fin s.worlds.length) : Component (Point n) :=
  ⟨originalPrior (f i).world,fun z => (f i).coupling.chance z * physicalLikelihood (f i).model.toWorldModel z,
   weight p (s.worlds.get i)⟩

def unnormalized (f : Family s lookup qs widths) (p : Prior) : Measure (State n s) :=
  LikelihoodMixtureMeasure.joint (component f p)

def law (f : Family s lookup qs widths) (p : Prior) : Measure (State n s) :=
  LikelihoodMixtureMeasure.posterior (component f p)

def target (f : Family s lookup qs widths) : Set (State n s) :=
  sectionEvent (fun i => targetSet (f i).model s.eventBand)

def evidence (f : Family s lookup qs widths) (i : Fin s.worlds.length) : ℝ := jointMass (f i).model (f i).coupling true

def part (f : Family s lookup qs widths) (hit : Bool) (i : Fin s.worlds.length) : ℝ :=
  targetMass (f i).model (f i).coupling s.eventBand hit

def named (s : Reconstruction) (a : Fin s.worlds.length → ℝ) : String → ℝ :=
  Function.extend (label s) a (fun _ => 0)

theorem label_injective (names : (s.worlds.map WorldIntegrals.name).Nodup) : Function.Injective (label s) := by
  intro j k same
  let j' : Fin (s.worlds.map WorldIntegrals.name).length := ⟨j.val,by simpa using j.isLt⟩
  let k' : Fin (s.worlds.map WorldIntegrals.name).length := ⟨k.val,by simpa using k.isLt⟩
  have equal : (s.worlds.map WorldIntegrals.name).get j' = (s.worlds.map WorldIntegrals.name).get k' := by
    simpa [j',k',label,List.get_eq_getElem] using same
  have eq := congrArg Fin.val (names.get_inj_iff.mp equal)
  exact Fin.ext eq

theorem named_at (unique : Function.Injective (label s)) (a : Fin s.worlds.length → ℝ) (i : Fin s.worlds.length) :
    named s a (label s i) = a i := by simp only [named,unique.extend_apply]

private theorem named_physical (f : Family s lookup qs widths) (unique : Function.Injective (label s)) :
    CoupledCensoredPosterior.Physical s lookup qs widths (named s (evidence f)) (named s (part f true))
      (named s (part f false)) := by
  intro r member
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
  exact ⟨(f i).world,(f i).recovered,(f i).model,(f i).coupling,named_at unique _ i,named_at unique _ i,
    named_at unique _ i⟩

theorem sum_named (p : Prior) (unique : Function.Injective (label s)) (g : Fin s.worlds.length → ℝ) :
    s.trueMass p (named s g) = ∑ i : Fin s.worlds.length, (weight p (s.worlds.get i) : ℝ) * g i := by
  let summand := fun r : WorldIntegrals => (weight p r : ℝ) * named s g r.name
  have source : s.trueMass p (named s g) = (s.worlds.map summand).sum := by
    simp only [CoupledPosteriorOriginals.Reconstruction.trueMass,CalibratedPosteriorStudy.Study.trueMass,
      CalibratedPosteriorStudy.Study.integralRows,CoupledPosteriorOriginals.Reconstruction.study,
      CalibratedPosteriorBounds.weightedMass,List.map_map,Function.comp_def] <;> rfl
  rw [source,((congrArg List.sum (List.ofFn_getElem_eq_map s.worlds summand)).symm).trans (Fin.sum_ofFn _)]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((weight p (s.worlds.get i) : ℝ) * ·) (named_at unique g i)

theorem weights_nonnegative (f : Family s lookup qs widths) (weights : s.registeredWeightsOK = true)
    {name : String} {p : Prior} (hp : (name,p) ∈ s.priors) (i : Fin s.worlds.length) :
    0 ≤ (component f p i).weight := by
  let r := s.worlds.get i
  have chosen := List.all_eq_true.mp weights (name,p) hp
  have member : (("",r.name),r.integral) ∈ s.integralRows := List.mem_map.mpr ⟨r,List.get_mem _ i,rfl⟩
  have good := List.all_eq_true.mp chosen _ member
  change 0 ≤ (weight p r : ℝ)
  have h : 0 ≤ weight p r := by
    cases hv : p.lookup ("",r.name) with
    | none => simp [hv] at good
    | some v => simpa [weight,hv] using (show 0 ≤ v by simpa [hv] using good)
  exact_mod_cast h

theorem nonnegative (f : Family s lookup qs widths) (p : Prior) (i : Fin s.worlds.length) (z : Point n) :
    0 ≤ (component f p i).likelihood z :=
  mul_nonneg ((f i).coupling.unit z).1 (CalibratedPosteriorMeasure.registeredLikelihood_nonnegative _ _ z)

theorem integrable (f : Family s lookup qs widths) (p : Prior) (dim : n = 1 ∨ n = 2)
    (roster : OriginalRoster s lookup) (geometry : s.geometry = true) (i : Fin s.worlds.length) :
    Integrable (component f p i).likelihood (component f p i).prior := by
  let r := s.worlds.get i
  have hr := List.get_mem s.worlds i
  obtain ⟨w,hw,run⟩ := roster r hr
  have same : w = (f i).world := Option.some.inj (hw.symm.trans (f i).recovered)
  subst w
  obtain ⟨built,_,integrated⟩ := CoupledPosteriorMeasure.replay_inputs r.name r.lawPin s.eventBand s.order run
  have verified := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry r hr)).1
  have hf := CoupledPosteriorMeasure.physical_likelihood_integrable (f i).model.toWorldModel dim built verified
    (CalibratedPolygonPosterior.integrate_valid integrated).1
  apply hf.mono' (((f i).coupling.measured.mul (likelihood_measurable (f i).model.toWorldModel)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    change |(component f p i).likelihood z| ≤ _
    rw [abs_of_nonneg (nonnegative f p i z)]
    simpa using mul_le_mul_of_nonneg_right ((f i).coupling.unit z).2
      (CalibratedPosteriorMeasure.registeredLikelihood_nonnegative
        (CoupledPosteriorMeasure.registeredSensors (f i).world s.withheld) (f i).model.calibrated z)

private theorem raw_masses (f : Family s lookup qs widths) (p : Prior) (unique : Function.Injective (label s))
    (hw : ∀ i, 0 ≤ (component f p i).weight)
    (hi : ∀ i, Integrable (component f p i).likelihood (component f p i).prior) :
    (unnormalized f p).real univ = s.trueMass p (named s (evidence f)) ∧
    (unnormalized f p).real (target f) = s.trueMass p (named s (part f true)) := by
  constructor
  · rw [sum_named p unique]
    exact LikelihoodMixtureMeasure.joint_mass (component f p) hw (nonnegative f p) hi
  · rw [sum_named p unique]
    unfold unnormalized target
    rw [LikelihoodMixtureEvents.joint_section _ _ (fun i => targetSet_measurable (f i).model s.eventBand) hw
      (nonnegative f p) hi]
    apply Finset.sum_congr rfl
    intro i _
    let t := targetSet (f i).model s.eventBand
    have indicator : (∫ z, t.indicator (component f p i).likelihood z ∂(component f p i).prior) =
        ∫ z in t, (component f p i).likelihood z ∂(component f p i).prior :=
      integral_indicator (targetSet_measurable (f i).model s.eventBand)
    exact congrArg ((weight p (s.worlds.get i) : ℝ) * ·) indicator.symm

/-- Every actual positive normalizer defines a probability measure, including
a realization whose numerical lower bound is zero. Numerical probability
bands retain their registered positive-lower-bound admission rule. -/
structure ScenarioLaw (f : Family s lookup qs widths) (rows : Rows) (rs : Reports) (name : String) (p : Prior) : Prop where
  reported : (name,scenario s rows p) ∈ rs
  originalEvidence : (unnormalized f p).real univ = s.trueMass p (named s (evidence f))
  originalTarget : (unnormalized f p).real (target f) = s.trueMass p (named s (part f true))
  partition : (unnormalized f p).real univ = (unnormalized f p).real (target f) + s.trueMass p (named s (part f false))
  evidenceBound : MassBound (scenario s rows p).evidence ((unnormalized f p).real univ)
  positive : 0 < (unnormalized f p).real univ → IsProbabilityMeasure (law f p) ∧
    (law f p).real (target f) = s.trueMass p (named s (part f true)) / s.trueMass p (named s (evidence f))
  conditional : match (scenario s rows p).probability with
    | some b => (scenario s rows p).status = "BOUNDED" ∧ IsProbabilityMeasure (law f p) ∧
        Contains b ((law f p).real (target f))
    | none => ((scenario s rows p).status = "ZERO_EVIDENCE" ∧ unnormalized f p = 0 ∧ law f p = 0) ∨
        ((scenario s rows p).status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧
          (scenario s rows p).evidence.1 = 0 ∧ 0 < (scenario s rows p).evidence.2)
  allPriors : ∀ b, hull rs = some b → IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (target f))

structure LawSound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Prop where
  worldNames : Function.Injective (label s)
  canonical : ∃ f : Family s lookup qs widths, ∀ i,
    CoupledPosteriorCanonical.IsCanonical (f i).world s.withheld (f i).model.toWorldModel
  scenarios : ∀ f : Family s lookup qs widths, ∀ name p, (name,p) ∈ s.priors →
    ∀ rs, report s rows = some rs → ScenarioLaw f rows rs name p

theorem reconstructed_law {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {rows : Rows}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true)
    (posterior : CoupledCensoredPosterior.Sound s (requestWorld request recover) qs widths rows) :
    LawSound s (requestWorld request recover) qs widths rows := by
  classical
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have unique := label_injective posterior.worldNames
  have roster := original_roster_of_reconstruct parsed
  refine ⟨unique,?_,?_⟩
  · have perWorld (i : Fin s.worlds.length) :
        ∃ v : Realization s (requestWorld request recover) qs widths (s.worlds.get i),
          CoupledPosteriorCanonical.IsCanonical v.world s.withheld v.model.toWorldModel := by
      obtain ⟨w,found,m,coherent,⟨c⟩⟩ := posterior.canonical (s.worlds.get i) (List.get_mem _ i)
      exact ⟨⟨w,found,m,c⟩,coherent⟩
    choose f hf using perWorld
    exact ⟨f,hf⟩
  · intro f name p hp rs published
    obtain ⟨member,split,view,across⟩ := posterior.posterior _ _ _ (named_physical f unique) rs published name p hp
    have hw := weights_nonnegative f weights hp
    have hi := integrable f p dim roster geometry
    obtain ⟨total,selected⟩ := raw_masses f p unique hw hi
    have pos (mass : 0 < (unnormalized f p).real univ) :
        IsProbabilityMeasure (law f p) ∧ (law f p).real (target f) =
          s.trueMass p (named s (part f true)) / s.trueMass p (named s (evidence f)) := by
      have measured : MeasurableSet (target f) := LikelihoodMixtureEvents.section_measurable _ (fun i => targetSet_measurable (f i).model s.eventBand)
      have normalized := LikelihoodMixtureMeasure.posterior_probability (component f p) mass
      letI : IsProbabilityMeasure (law f p) := normalized
      refine ⟨normalized,?_⟩
      calc
        _ = ∫ x, (target f).indicator 1 x ∂law f p := (integral_indicator_one measured).symm
        _ = (∫ x, (target f).indicator 1 x ∂unnormalized f p) / (unnormalized f p).real univ :=
          LikelihoodMixtureMeasure.posterior_integral (component f p) _
        _ = _ := by rw [integral_indicator_one measured,selected,total]
    have bounded (b : Band) (hz : 0 < s.trueMass p (named s (evidence f)))
        (band : Contains b (s.trueMass p (named s (part f true)) / s.trueMass p (named s (evidence f)))) :
        IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (target f)) := by
      have result := pos (total.symm ▸ hz)
      exact ⟨result.1,result.2.symm ▸ band⟩
    refine ⟨member,total,selected,?_,total.symm ▸ view.1,pos,?_,?_⟩
    · rw [total,selected]
      exact split
    · have v := view.2
      cases h : (scenario s rows p).probability with
      | some b =>
        rw [h] at v
        exact ⟨v.1,bounded b v.2.1 v.2.2⟩
      | none =>
        rw [h] at v
        rcases v with ⟨status,_,hz⟩ | unresolved
        · have finite := LikelihoodMixtureMeasure.joint_finite (component f p) hw (nonnegative f p) hi
          have zero : unnormalized f p = 0 := Measure.measure_univ_eq_zero.mp
            (((ENNReal.toReal_eq_zero_iff _).mp (total.trans hz)).resolve_right finite)
          refine Or.inl ⟨status,zero,?_⟩
          change ((unnormalized f p univ)⁻¹) • unnormalized f p = 0
          rw [zero,smul_zero]
        · exact Or.inr unresolved
    · intro b hh
      obtain ⟨hz,hb⟩ := across b hh
      exact bounded b hz hb

#print axioms reconstructed_law

end
end SciCert.UQ.CoupledCensoredPosteriorLaw
