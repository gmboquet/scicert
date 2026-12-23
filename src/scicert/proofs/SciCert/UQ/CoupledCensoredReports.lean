import SciCert.UQ.CoupledPosteriorPredictive

/-! Weight the jointly selected evidence and the two target masses before
conditioning, with the original registered weights for each named prior. -/
namespace SciCert.UQ.CoupledCensoredReports

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals)
open CalibratedPosteriorMixture (Prior probability)
open CalibratedPredictiveMeasure (Masses)

abbrev Rows := List (String × (Band × Band × Band))

def rowMasses (rows : Rows) (w : WorldIntegrals) : Masses :=
  let t := (rows.lookup w.name).getD ((0,0),(0,0),(0,0))
  ⟨t.1,t.2.1,t.2.2⟩

structure View where
  evidence : Band
  status : String
  probability : Option Band
  deriving DecidableEq

abbrev Reports := List (String × View)

private def weight (p : Prior) (w : WorldIntegrals) : ℚ := (p.lookup ("",w.name)).getD 0

def makeView (e a b : Band) : View :=
  if 0 < e.1 then ⟨e,"BOUNDED",some (probability a b)⟩
  else if e.2 = 0 then ⟨e,"ZERO_EVIDENCE",none⟩
  else ⟨e,"POSITIVE_NORMALIZER_UNRESOLVED",none⟩

def scenarioFor (s : Reconstruction) (masses : WorldIntegrals → Masses) (p : Prior) : View :=
  let total (field : Masses → Band) := weightedBand s.worlds (weight p) (fun r => field (masses r))
  makeView (total Masses.evidence) (total Masses.event) (total Masses.complement)

def reportFor (s : Reconstruction) (masses : WorldIntegrals → Masses) : Option Reports :=
  some (s.priors.map fun (name,p) => (name,scenarioFor s masses p))

abbrev scenario (s : Reconstruction) (rows : Rows) := scenarioFor s (rowMasses rows)
abbrev report (s : Reconstruction) (rows : Rows) := reportFor s (rowMasses rows)

def hull (rs : Reports) : Option Band :=
  CoupledPosteriorPredictive.hull (rs.map fun (name,v) => (name,v.probability))

def kind (rs : Reports) : String :=
  if rs.all (fun row => row.2.status == "ZERO_EVIDENCE") then "zero-evidence"
  else if rs.all (fun row => row.2.probability.isNone) then "unresolved"
  else if rs.any (fun row => row.2.probability.isNone) then "partially-defined-posterior"
  else if rs.all (fun row => match row.2.probability with
    | some b => b.1 == b.2 | none => false) then "exact-posterior-quantities"
  else "outer-enclosure"

def ViewSound (v : View) (z a : ℝ) : Prop :=
  MassBound v.evidence z ∧
    match v.probability with
    | some b => v.status = "BOUNDED" ∧ 0 < z ∧ Contains b (a/z)
    | none => (v.status = "ZERO_EVIDENCE" ∧ v.evidence.2 = 0 ∧ z = 0) ∨
        (v.status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧ v.evidence.1 = 0 ∧ 0 < v.evidence.2)

private theorem view_sound {e a b : Band} {z x y : ℝ}
    (evidence : MassBound e z) (event : MassBound a x) (other : MassBound b y) (partition : z = x+y) :
    ViewSound (makeView e a b) z x := by
  by_cases positive : 0 < e.1
  · have hz := evidence.positive_of_lower positive
    have ratio := CalibratedPosteriorBounds.probability_encloses event other (show 0 < x+y from partition ▸ hz)
    rw [← partition] at ratio
    rw [makeView,if_pos positive]
    exact ⟨evidence,rfl,hz,ratio⟩
  · by_cases zero : e.2 = 0
    · rw [makeView,if_neg positive,if_pos zero]
      exact ⟨evidence,Or.inl ⟨rfl,zero,evidence.zero_of_upper zero⟩⟩
    · have hi : (0:ℝ) ≤ (e.2:ℝ) :=
        (show (0:ℝ) ≤ (e.1:ℝ) by exact_mod_cast evidence.nonnegative).trans (evidence.lower.trans evidence.upper)
      rw [makeView,if_neg positive,if_neg zero]
      exact ⟨evidence,Or.inr ⟨rfl,le_antisymm (le_of_not_gt positive) evidence.nonnegative,
        lt_of_le_of_ne (by exact_mod_cast hi) (Ne.symm zero)⟩⟩

noncomputable section

private theorem original_sum (s : Reconstruction) (p : Prior) (f : String → ℝ) :
    s.trueMass p f = weightedMass s.worlds (weight p) (fun r => f r.name) := by
  simp only [CoupledPosteriorOriginals.Reconstruction.trueMass,CalibratedPosteriorStudy.Study.trueMass,
    CalibratedPosteriorStudy.Study.integralRows,CoupledPosteriorOriginals.Reconstruction.study,
    weightedMass,List.map_map,Function.comp_def] <;> rfl

def NamedBoundsFor (s : Reconstruction) (masses : WorldIntegrals → Masses) (z a b : String → ℝ) : Prop :=
  ∀ rs, reportFor s masses = some rs → ∀ name p, (name,p) ∈ s.priors →
    let v := scenarioFor s masses p
    (name,v) ∈ rs ∧ s.trueMass p z = s.trueMass p a + s.trueMass p b ∧
      ViewSound v (s.trueMass p z) (s.trueMass p a) ∧
      ∀ h, hull rs = some h → 0 < s.trueMass p z ∧ Contains h (s.trueMass p a / s.trueMass p z)

theorem named_bounds_for (s : Reconstruction) (masses : WorldIntegrals → Masses) (z a b : String → ℝ)
    (weights : s.registeredWeightsOK = true)
    (row : ∀ r ∈ s.worlds, let t := masses r
      MassBound t.evidence (z r.name) ∧ MassBound t.event (a r.name) ∧
        MassBound t.complement (b r.name) ∧ z r.name = a r.name + b r.name) :
    NamedBoundsFor s masses z a b := by
  intro rs published name p admitted
  have member : (name,scenarioFor s masses p) ∈ rs := by
    cases Option.some.inj published
    exact List.mem_map.mpr ⟨(name,p),admitted,rfl⟩
  have nonnegative (r : WorldIntegrals) (hr : r ∈ s.worlds) : 0 ≤ weight p r := by
    have allowed := List.all_eq_true.mp weights (name,p) admitted
    have inRows : (("",r.name),r.integral) ∈ s.integralRows := List.mem_map.mpr ⟨r,hr,rfl⟩
    have good := List.all_eq_true.mp allowed _ inRows
    cases h : p.lookup ("",r.name) with
    | none => simp [h] at good
    | some v => simpa [weight,h] using (show 0 ≤ v by simpa [h] using good)
  have total (field : Masses → Band) (f : String → ℝ)
      (bounds : ∀ r ∈ s.worlds, MassBound (field (masses r)) (f r.name)) :
      MassBound (weightedBand s.worlds (weight p) (fun r => field (masses r))) (s.trueMass p f) := by
    rw [original_sum]
    exact CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ nonnegative bounds
  have split : s.trueMass p z = s.trueMass p a + s.trueMass p b := by
    rw [original_sum s p z,original_sum s p a,original_sum s p b,← CalibratedPosteriorBounds.weightedMass_add]
    unfold weightedMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    dsimp only
    rw [(row r hr).2.2.2]
  have view : ViewSound (scenarioFor s masses p) (s.trueMass p z) (s.trueMass p a) :=
    view_sound (total _ z (fun r hr => (row r hr).1)) (total _ a (fun r hr => (row r hr).2.1))
      (total _ b (fun r hr => (row r hr).2.2.1)) split
  refine ⟨member,split,view,?_⟩
  intro h hh
  let rs' := rs.map fun (name,v) => (name,v.probability)
  have present : (name,(scenarioFor s masses p).probability) ∈ rs' := List.mem_map.mpr ⟨_,member,rfl⟩
  change CoupledPosteriorPredictive.hull rs' = some h at hh
  unfold CoupledPosteriorPredictive.hull at hh
  split at hh
  · rename_i defined
    have has := List.all_eq_true.mp defined _ present
    cases hv : (scenarioFor s masses p).probability with
    | none => simp [hv] at has
    | some v =>
      have contained := view.2
      rw [hv] at contained
      have entry : v ∈ rs'.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,present,hv⟩
      exact ⟨contained.2.1,CalibratedPosteriorStudy.hull_contains hh entry _ contained.2.2⟩
  · contradiction

abbrev NamedBounds (s : Reconstruction) (rows : Rows) := NamedBoundsFor s (rowMasses rows)

theorem named_bounds (s : Reconstruction) (rows : Rows) (z a b : String → ℝ)
    (weights : s.registeredWeightsOK = true)
    (row : ∀ r ∈ s.worlds, let t := rowMasses rows r
      MassBound t.evidence (z r.name) ∧ MassBound t.event (a r.name) ∧
        MassBound t.complement (b r.name) ∧ z r.name = a r.name + b r.name) :
    NamedBounds s rows z a b :=
  named_bounds_for s (rowMasses rows) z a b weights row

#print axioms named_bounds_for
#print axioms named_bounds
end
end SciCert.UQ.CoupledCensoredReports
