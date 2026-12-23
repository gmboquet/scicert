import SciCert.UQ.CoupledCensoredPosteriorLaw

/-! Posterior probabilities of the original labelled worlds after observing
the registered interval rectangle. Each tag refers to a whole physical
world with its own law and shared nuisance coordinates. -/
namespace SciCert.UQ.CoupledCensoredWorldWeights

open MeasureTheory Set
open scoped BigOperators
open SciCert.Wire (Value)
open AffinePolygonMoments (Band)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals reconstruct)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorPredictive (Registration)
open CoupledCensoredReports (Rows rowMasses)
open CoupledCensoredPosteriorLaw (State Point Family label law unnormalized component weight evidence named)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass scaleBand)
open CalibratedPosteriorMixture (Prior probability subtractEndpoints)

abbrev WorldBands := List (String × Band)
abbrev Reports := List (String × Option WorldBands)

def total (s : Reconstruction) (rows : Rows) (p : Prior) : Band :=
  weightedBand s.worlds (weight p) (fun r => (rowMasses rows r).evidence)

def worldBand (rows : Rows) (p : Prior) (all : Band) (r : WorldIntegrals) : Band :=
  let selected := scaleBand (weight p r) (rowMasses rows r).evidence
  probability selected (subtractEndpoints all selected)

theorem zero_weight_band (rows : Rows) (p : Prior) (all : Band) (r : WorldIntegrals)
    (absent : weight p r = 0) (positive : 0 < all.1) : worldBand rows p all r = (0,0) := by
  simp [worldBand,scaleBand,absent,probability,subtractEndpoints,ne_of_gt positive]

def scenario (s : Reconstruction) (rows : Rows) (p : Prior) : Option WorldBands :=
  let all := total s rows p
  if 0 < all.1 then some (s.worlds.map fun r => (r.name,worldBand rows p all r)) else none

def report (s : Reconstruction) (rows : Rows) : Reports :=
  s.priors.map fun (name,p) => (name,scenario s rows p)

def worldProbability (name : String) (result : Option WorldBands) : Option Band :=
  result.bind fun ws => ws.lookup name

private def worldHull (rs : Reports) (name : String) : Option Band := do
  let bands ← rs.mapM fun v => worldProbability name v.2
  CalibratedPosteriorStudy.hull? bands

def hull (s : Reconstruction) (rs : Reports) : Option WorldBands := do
  guard (rs.all (fun r => r.2.isSome) = true)
  (s.worlds.map WorldIntegrals.name).mapM fun name => do return (name, ← worldHull rs name)

def kind (s : Reconstruction) (rows : Rows) : String :=
  let rs := report s rows
  if s.priors.all (fun p => (CoupledCensoredReports.scenario s rows p.2).status == "ZERO_EVIDENCE") then "zero-evidence"
  else if rs.all (fun r => r.2.isNone) then "unresolved"
  else if rs.any (fun r => r.2.isNone) then "partially-defined-posterior"
  else if rs.all (fun r => match r.2 with
    | some ws => ws.all (fun v => v.2.1 == v.2.2) | none => false) then "exact-posterior-quantities"
  else "outer-enclosure"

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {rows : Rows}

/-- The section contains every physical nuisance assignment of the original
named world and no assignments of any other world. -/
def tag (n : Nat) (s : Reconstruction) (name : String) : Set (State n s) :=
  LikelihoodMixtureEvents.sectionEvent fun i => if label s i = name then (univ : Set (Point n)) else ∅

theorem tag_probability (f : Family s lookup qs widths) (p : Prior) (i : Fin s.worlds.length)
    (unique : Function.Injective (label s)) (hw : ∀ j, 0 ≤ (component f p j).weight)
    (hi : ∀ j, Integrable (component f p j).likelihood (component f p j).prior)
    (hz : 0 < (unnormalized f p).real univ) :
    (law f p).real (tag n s (label s i)) =
      (weight p (s.worlds.get i) : ℝ) * evidence f i / (unnormalized f p).real univ := by
  classical
  let sets := fun j : Fin s.worlds.length => if label s j = label s i then (univ : Set (Point n)) else ∅
  have measured (j) : MeasurableSet (sets j) := by by_cases h : label s j = label s i <;> simp [sets,h]
  change (LikelihoodMixtureMeasure.posterior (component f p)).real (LikelihoodMixtureEvents.sectionEvent sets) = _
  rw [LikelihoodMixtureEvents.posterior_section _ sets measured hw (CoupledCensoredPosteriorLaw.nonnegative f p) hi hz]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [sets,component,evidence,CoupledJointPrediction.jointMass]
  · intro j _ different
    have no : label s j ≠ label s i := fun h => different (unique h)
    simp [sets,no]
  · simp

private theorem lookup_world {rs : List WorldIntegrals} (b : WorldIntegrals → Band)
    (unique : (rs.map WorldIntegrals.name).Nodup) {r : WorldIntegrals} (hr : r ∈ rs) :
    (rs.map fun v => (v.name,b v)).lookup r.name = some (b r) := by
  induction rs with
  | nil => cases hr
  | cons head tail ih =>
    have nd := List.nodup_cons.mp (show (head.name :: tail.map WorldIntegrals.name).Nodup from unique)
    rcases List.mem_cons.mp hr with eq | later
    · subst r; simp [List.lookup_cons]
    · have ne : r.name ≠ head.name := by
        intro h
        apply nd.1
        rw [← h]
        exact List.mem_map.mpr ⟨r,later,rfl⟩
      have unequal : (r.name == head.name) = false := by simp [ne]
      simpa only [List.map_cons, List.lookup_cons, unequal] using ih nd.2 later

private theorem original_sum (p : Prior) (z : String → ℝ) :
    weightedMass s.worlds (weight p) (fun r => z r.name) = s.trueMass p z := by
  simp only [CoupledPosteriorOriginals.Reconstruction.trueMass,CalibratedPosteriorStudy.Study.trueMass,
    CalibratedPosteriorStudy.Study.integralRows,CoupledPosteriorOriginals.Reconstruction.study,
    weightedMass,List.map_map,Function.comp_def] <;> rfl

private theorem hull_eligible {name : String} {p : Prior} {ws : WorldBands} (hp : (name,p) ∈ s.priors)
    (accepted : hull s (report s rows) = some ws) : (scenario s rows p).isSome = true := by
  have all : (report s rows).all (fun r => r.2.isSome) = true := by
    by_contra h
    simp [hull,guard,h] at accepted
  exact List.all_eq_true.mp all (name,scenario s rows p) (List.mem_map.mpr ⟨(name,p),hp,rfl⟩)

private theorem across {name : String} {p : Prior} {i : Fin s.worlds.length}
    (hp : (name,p) ∈ s.priors) {x : ℝ}
    (bound : ∀ b, worldProbability (label s i) (scenario s rows p) = some b → Contains b x)
    {ws : WorldBands} (accepted : hull s (report s rows) = some ws) :
    ∃ b, (label s i,b) ∈ ws ∧ Contains b x := by
  obtain ⟨_,_,mapped⟩ := Option.bind_eq_some_iff.mp accepted
  have key : label s i ∈ s.worlds.map WorldIntegrals.name :=
    List.mem_map.mpr ⟨s.worlds.get i,List.get_mem _ i,rfl⟩
  obtain ⟨item,member,run⟩ := CalibratedPosteriorStudy.map_some_member _ _ mapped key
  obtain ⟨b,range,eq⟩ := Option.bind_eq_some_iff.mp run
  have pair : (label s i,b) = item := Option.some.inj eq
  rw [← pair] at member
  obtain ⟨values,opened,computed⟩ := Option.bind_eq_some_iff.mp range
  have selected : (name,scenario s rows p) ∈ report s rows := List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  obtain ⟨v,inside,ok⟩ := CalibratedPosteriorStudy.map_some_member _ _ opened selected
  exact ⟨b,member,CalibratedPosteriorStudy.hull_contains computed inside x (bound v ok)⟩

structure ScenarioSound (f : Family s lookup qs widths) (rows : Rows) (name : String) (p : Prior) : Prop where
  reported : (name,scenario s rows p) ∈ report s rows
  eligible : (scenario s rows p).isSome = true ↔ 0 < (total s rows p).1
  normalized : 0 < (unnormalized f p).real univ →
    IsProbabilityMeasure (law f p) ∧ (∑ i : Fin s.worlds.length, (law f p).real (tag n s (label s i))) = 1
  original : ∀ i, 0 < (unnormalized f p).real univ → (law f p).real (tag n s (label s i)) =
    (weight p (s.worlds.get i) : ℝ) * evidence f i / (unnormalized f p).real univ
  zeroPrior : ∀ i, weight p (s.worlds.get i) = 0 → 0 < (unnormalized f p).real univ →
    (law f p).real (tag n s (label s i)) = 0
  worlds : ∀ i b, worldProbability (label s i) (scenario s rows p) = some b →
    0 < (unnormalized f p).real univ ∧ Contains b ((law f p).real (tag n s (label s i)))
  allPriors : ∀ (i : Fin s.worlds.length) ws, hull s (report s rows) = some ws →
    0 < (unnormalized f p).real univ ∧
      ∃ b, (label s i,b) ∈ ws ∧ Contains b ((law f p).real (tag n s (label s i)))

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (rows : Rows) : Prop where
  physical : CoupledCensoredPosteriorLaw.LawSound s lookup qs widths rows
  scenarios : ∀ f : Family s lookup qs widths, ∀ name p, (name,p) ∈ s.priors → ScenarioSound f rows name p

theorem reconstructed_worlds {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true)
    (posterior : CoupledCensoredPosterior.Sound s (requestWorld request recover) qs widths rows) :
    Sound s (requestWorld request recover) qs widths rows := by
  classical
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  have lawSound := CoupledCensoredPosteriorLaw.reconstructed_law parsed geometry weights posterior
  refine ⟨lawSound,?_⟩
  intro f name p hp
  let z := named s (evidence f)
  let den := (unnormalized f p).real univ
  have hw := CoupledCensoredPosteriorLaw.weights_nonnegative f weights hp
  have hi := CoupledCensoredPosteriorLaw.integrable f p dim roster geometry
  have source := lawSound.scenarios f name p hp _ rfl
  have same : weightedMass s.worlds (weight p) (fun r => z r.name) = den :=
    (original_sum p z).trans source.originalEvidence.symm
  have admitted (r : WorldIntegrals) (mem : r ∈ s.worlds) : 0 ≤ weight p r := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact_mod_cast (show 0 ≤ (weight p (s.worlds.get i) : ℝ) from hw i)
  have physical (r : WorldIntegrals) (mem : r ∈ s.worlds) : MassBound (rowMasses rows r).evidence (z r.name) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    rw [show z (s.worlds.get i).name = evidence f i from CoupledCensoredPosteriorLaw.named_at lawSound.worldNames _ i]
    exact (posterior.worldBounds _ (List.get_mem _ i) (f i).world (f i).recovered (f i).model (f i).coupling).1
  have ev : MassBound (total s rows p) den := same ▸ CalibratedPosteriorBounds.weighted_mass_enclosed
    s.worlds (weight p) (fun r => (rowMasses rows r).evidence) (fun r => z r.name) admitted physical
  have exactTag (i : Fin s.worlds.length) (positive : 0 < den) :=
    tag_probability f p i lawSound.worldNames hw hi positive
  have result (i : Fin s.worlds.length) (b : Band)
      (ok : worldProbability (label s i) (scenario s rows p) = some b) :
      0 < den ∧ Contains b ((law f p).real (tag n s (label s i))) := by
    by_cases openGate : 0 < (total s rows p).1
    · let r := s.worlds.get i
      have reported := lookup_world (worldBand rows p (total s rows p)) posterior.worldNames (List.get_mem s.worlds i)
      have eq : worldBand rows p (total s rows p) r = b := Option.some.inj (reported.symm.trans
        (by simpa only [worldProbability,scenario,if_pos openGate,Option.bind_some,label,r] using ok))
      have pos := ev.positive_of_lower openGate
      have incl := CalibratedPosteriorBounds.selected_probability_encloses s.worlds (weight p)
        (fun r => (rowMasses rows r).evidence) (fun r => z r.name) admitted physical
        (same.symm ▸ pos) r (List.get_mem _ i)
      change Contains (worldBand rows p (total s rows p) r)
        ((weight p r : ℝ) * z r.name / weightedMass s.worlds (weight p) (fun r => z r.name)) at incl
      rw [same,show z r.name = evidence f i from CoupledCensoredPosteriorLaw.named_at lawSound.worldNames _ i] at incl
      exact ⟨pos,by rw [← eq,exactTag i pos]; exact incl⟩
    · simp [worldProbability,scenario,openGate] at ok
  have eligible : (scenario s rows p).isSome = true ↔ 0 < (total s rows p).1 := by
    by_cases pos : 0 < (total s rows p).1 <;> simp [scenario,pos]
  refine ⟨List.mem_map.mpr ⟨(name,p),hp,rfl⟩,eligible,?_,exactTag,?_,result,?_⟩
  · intro positive
    refine ⟨(source.positive positive).1,?_⟩
    calc
      _ = ∑ i : Fin s.worlds.length, (weight p (s.worlds.get i) : ℝ) * evidence f i / den :=
        Finset.sum_congr rfl fun i _ => exactTag i positive
      _ = 1 := by rw [← Finset.sum_div,← CoupledCensoredPosteriorLaw.sum_named p lawSound.worldNames,
                        ← source.originalEvidence,div_self (ne_of_gt positive)]
  · intro i zero positive
    rw [exactTag i positive,zero]
    simp
  · intro i ws computed
    exact ⟨ev.positive_of_lower (eligible.mp (hull_eligible hp computed)),
      across hp (fun b chosen => (result i b chosen).2) computed⟩

#print axioms zero_weight_band
#print axioms tag_probability
#print axioms reconstructed_worlds

end
end SciCert.UQ.CoupledCensoredWorldWeights
