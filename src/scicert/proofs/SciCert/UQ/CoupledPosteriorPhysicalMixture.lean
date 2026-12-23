import SciCert.UQ.CoupledPosteriorMeasure

/-! Conditional event probabilities of the named mixture of coupled ODE worlds.
Each event and complement mass is an integral of the likelihood of the original
calibrated readings on that world's constrained physical prior. -/
namespace SciCert.UQ.CoupledPosteriorPhysicalMixture

open SciCert.Wire
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals setRequest? integrateWorld reconstruct)

/-- Resolve a named physical world using the set request derived from the
submitted posterior request. The caller supplies the original-document reader. -/
def requestWorld {n} (request : Value) (recover : Value → String → String → Option (World n))
    (name pin : String) : Option (World n) := do
  let selected ← setRequest? request
  recover selected name pin

def OriginalRoster {n} (s : Reconstruction) (lookup : String → String → Option (World n)) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    integrateWorld row.name row.lawPin w s.eventBand s.withheld s.order = some row

private theorem source_of_output {α β : Type} (f : α → Option β) (xs : List α) {ys : List β}
    (run : xs.mapM f = some ys) {y : β} (found : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    have eq : [] = ys := by simpa using run
    simp [← eq] at found
  | cons x tail ih =>
    rw [List.mapM_cons] at run
    cases hx : f x with
    | none => simp [hx] at run
    | some head =>
      cases ht : tail.mapM f with
      | none => simp [hx,ht] at run
      | some rest =>
        have eq : head :: rest = ys := by simpa [hx,ht] using run
        rw [← eq] at found
        rcases List.mem_cons.mp found with same | member
        · exact ⟨x,by simp,hx.trans (congrArg some same.symm)⟩
        · obtain ⟨a,ha,checked⟩ := ih ht member
          exact ⟨a,List.mem_cons_of_mem _ ha,checked⟩

private theorem integral_identity {n} {name pin event withheld order row} {w : World n}
    (run : integrateWorld name pin w event withheld order = some row) :
    row.name = name ∧ row.lawPin = pin := by
  unfold integrateWorld at run
  obtain ⟨base,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨integral,_,finish⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj finish
  exact ⟨rfl,rfl⟩

/-- Every stored integration used the registered source reader on this
request and this named law, including when several names use the same law. -/
theorem original_roster_of_reconstruct {n request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction}
    (accepted : reconstruct request physicalModel wrapperPin targetId recover = some s) :
    OriginalRoster s (requestWorld request recover) := by
  unfold reconstruct at accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨selected,selection,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨q,order⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  -- The two original names each require a field lookup and its literal match.
  iterate 4 obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨steps,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  -- Lower and upper endpoints come from the registered event object.
  iterate 2 obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨lo,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨hi,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨withheld,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨roster,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rows,mapped,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨priors,_,finish⟩ := Option.bind_eq_some_iff.mp rest
  have eq : (⟨rows,priors,withheld,(lo,hi),steps,order⟩ : Reconstruction) = s := Option.some.inj finish
  subst s
  intro row member
  obtain ⟨⟨name,pin⟩,_,picked⟩ := source_of_output _ roster mapped member
  obtain ⟨world,original,checked⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨_,_,integral⟩ := Option.bind_eq_some_iff.mp checked
  have ids := integral_identity integral
  refine ⟨world,?_,?_⟩
  · simp [requestWorld,selection,ids.1,ids.2,original]
  · simpa only [ids.1,ids.2] using integral

end SciCert.UQ.CoupledPosteriorPhysicalMixture

namespace SciCert.UQ.CoupledPosteriorOriginals

open AffinePolygonMoments (Band)
open CoupledHistoryOriginals (World)
open CoupledPosteriorPhysicalMixture (OriginalRoster)
open CoupledPosteriorMeasure (WorldModel)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedPosteriorMixture (Prior ScenarioView FlatConditional)

def Reconstruction.worldMassLowersOK (s : Reconstruction) : Bool :=
  s.worlds.all fun row => decide (0 ≤ row.integral.masses.evidence.1 ∧
    0 ≤ row.integral.masses.event.1 ∧ 0 ≤ row.integral.masses.complement.1)

/-- Numerical masses are identified with measure integrals of an admissible
physical model of each original source world, preserving its response errors,
calibration, fitted-channel inventory, uniform prior, and target event. -/
def Reconstruction.originalMasses {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (event other : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    ∃ model : WorldModel w s.withheld,
      event row.name = model.eventMass row.base row.eventBand ∧
      other row.name = model.complementMass row.base row.eventBand

theorem Reconstruction.physical_row_bounds {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup)
    (geometry : s.geometry = true) (lowers : s.worldMassLowersOK = true)
    (a b : String → ℝ) (physical : s.originalMasses lookup a b) :
    ∀ row ∈ s.worlds, MassBound row.integral.masses.evidence (a row.name+b row.name) ∧
      MassBound row.integral.masses.event (a row.name) ∧ MassBound row.integral.masses.complement (b row.name) := by
  intro row member
  obtain ⟨source,hSource,run⟩ := roster row member
  obtain ⟨w,hw,model,ha,hb⟩ := physical row member
  have same : source = w := Option.some.inj (hSource.symm.trans hw)
  subst source
  have g := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).2
  have nonnegative : 0 ≤ row.integral.masses.evidence.1 ∧
      0 ≤ row.integral.masses.event.1 ∧ 0 ≤ row.integral.masses.complement.1 :=
    of_decide_eq_true (List.all_eq_true.mp lowers row member)
  have enclosed := CoupledPosteriorMeasure.original_world_masses w dimension row.name row.lawPin s.eventBand
    s.withheld s.order model run g
  have partition := CoupledPosteriorMeasure.original_evidence_partition w dimension row.name row.lawPin
    s.eventBand s.withheld s.order model run g
  rw [ha,hb,← partition]
  exact ⟨⟨nonnegative.1,enclosed.1.1,enclosed.1.2⟩,⟨nonnegative.2.1,enclosed.2.1.1,enclosed.2.1.2⟩,
    ⟨nonnegative.2.2,enclosed.2.2.1,enclosed.2.2.2⟩⟩

theorem Reconstruction.physical_mass_bounds {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup)
    (geometry : s.geometry = true) (lowers : s.worldMassLowersOK = true)
    (a b : String → ℝ) (physical : s.originalMasses lookup a b) : s.massBounds a b :=
  fun row member => (s.physical_row_bounds lookup dimension roster geometry lowers a b physical row member).2

def Reconstruction.physicalPosteriorSound {n} (s : Reconstruction) (lookup : String → String → Option (World n)) : Prop :=
  (∀ row ∈ s.worlds, CalibratedPosteriorMeasure.uniformPrior row.base Set.univ = 1 ∧
    ∃ w, lookup row.name row.lawPin = some w ∧
      MeasureTheory.Measure.map (clocks (n := n)) (CalibratedPosteriorMeasure.uniformPrior row.base) =
        CoupledPosteriorPrior.originalPrior w) ∧
  ∀ (a b : String → ℝ), s.originalMasses lookup a b → s.massBounds a b ∧
    ∀ (name : String) (p : Prior), s.priors.lookup name = some p →
    let evidence := s.trueMass p a + s.trueMass p b
    let probability := s.trueMass p a / evidence
    (∀ (views : List (String × ScenarioView)) (v : ScenarioView),
      s.scenarioViews = some views → views.lookup name = some v →
      MassBound v.normalizer evidence ∧ (v.normalizer.2 = 0 → evidence = 0) ∧
      (∀ c : FlatConditional, v.conditional = some c → 0 < evidence ∧ Contains c.target probability)) ∧
    (∀ hull : Band, s.robust = some (some hull) → 0 < evidence ∧ Contains hull probability)

theorem Reconstruction.physical_posterior_sound {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup) (geometry : s.geometry = true)
    (weights : s.registeredWeightsOK = true) (lowers : s.worldMassLowersOK = true) :
    s.physicalPosteriorSound lookup := by
  constructor
  · intro row member
    obtain ⟨w,recovered,run⟩ := roster row member
    exact ⟨CoupledPosteriorMeasure.original_prior_probability w row.name row.lawPin s.eventBand s.withheld s.order run
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).2,w,recovered,
      CoupledPosteriorMeasure.original_prior_map w dimension row.name row.lawPin s.eventBand s.withheld s.order run⟩
  intro a b physical
  have rows := s.physical_row_bounds lookup dimension roster geometry lowers a b physical
  have bounds : s.massBounds a b := fun w hw => (rows w hw).2
  refine ⟨bounds,?_⟩
  intro name p selected
  constructor
  · intro views v reports chosen
    have enclosed := s.study.normalizer_encloses weights selected reports chosen (fun k => a k + b k)
      (fun w hw => (rows w hw).1)
    rw [s.study.trueMass_add p a b] at enclosed
    refine ⟨enclosed,fun zero => enclosed.zero_of_upper zero,?_⟩
    intro c published
    have positive := enclosed.positive_of_lower (s.study.normalizer_positive_of_conditional weights selected reports chosen published)
    exact ⟨positive,s.conditional_sound weights name p views v c selected reports chosen published a b bounds positive⟩
  · intro hull published
    have positive := s.study.trueMass_positive_of_robust weights selected published (fun k => a k + b k)
      (fun w hw => (rows w hw).1)
    rw [s.study.trueMass_add p a b] at positive
    exact ⟨positive,s.robust_sound weights hull published name p selected a b bounds positive⟩

end SciCert.UQ.CoupledPosteriorOriginals

namespace SciCert.UQ.CoupledPosteriorPhysicalMixture

open SciCert.Wire
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction reconstruct)

theorem reconstructed_physical_posterior {n request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction}
    (accepted : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true) (lowers : s.worldMassLowersOK = true) :
    s.physicalPosteriorSound (requestWorld request recover) := by
  have dimension : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at accepted
    rw [refused] at accepted
    contradiction
  exact s.physical_posterior_sound _ dimension (original_roster_of_reconstruct accepted) geometry weights lowers

#print axioms original_roster_of_reconstruct
#print axioms CoupledPosteriorOriginals.Reconstruction.physical_row_bounds
#print axioms CoupledPosteriorOriginals.Reconstruction.physical_mass_bounds
#print axioms CoupledPosteriorOriginals.Reconstruction.physical_posterior_sound
#print axioms reconstructed_physical_posterior
end SciCert.UQ.CoupledPosteriorPhysicalMixture
