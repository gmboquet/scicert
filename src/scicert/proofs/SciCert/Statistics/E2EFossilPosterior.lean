import Mathlib.Algebra.BigOperators.Group.List.Basic
import SciCert.Statistics.E2EAffineLikelihood
import SciCert.UQ.CalibratedPosteriorBounds

namespace SciCert.Statistics.E2EFossilPosterior

open SciCert.Statistics.E2EFossilCounts
  (Term observationLikelihood zeroClassification zeroClassification_filter zeroClassification_sound)
open SciCert.Statistics.E2EAffineLikelihood (Line Mode)
open SciCert.UQ.AffinePolygonMoments (Band)
open SciCert.UQ.CalibratedPosteriorBounds
open SciCert.UQ.CalibratedPosteriorMixture (probability)

structure Observation where
  name : String
  history : String
  band : Band
  deriving DecidableEq, Repr

def Observation.key (row : Observation) : String × String := (row.name, row.history)

private def fitted (t : Term) : Bool :=
  t.observation.partition == "fit" || t.observation.partition == "calibration"

def fittedRows (rows : List Term) : List Term := rows.filter fitted

def fittedKeys (rows : List Term) : List (String × String) :=
  ((fittedRows rows).map fun t => (t.observation.name,t.history)).eraseDups

def histories (rows : List Term) : List String := (rows.map fun t => t.history).eraseDups

/-- The original fitted count factors for a history, before any numerical enclosure. -/
noncomputable def originalCountProduct (rows : List Term) (history : String) : ℝ :=
  (((fittedKeys rows).filter (fun key => key.2 == history)).map
    (observationLikelihood (fittedRows rows))).prod

theorem originalCountProduct_congr {left right : List Term}
    (same : fittedRows left = fittedRows right) (history : String) :
    originalCountProduct left history = originalCountProduct right history := by
  simp only [originalCountProduct, fittedKeys, same]

private theorem countProduct_zero_of_mem (factors : List ℝ) (zero : 0 ∈ factors) :
    factors.prod = 0 := by
  induction factors with
  | nil => simp at zero
  | cons head tail ih =>
    rcases List.mem_cons.mp zero with headZero | tailZero
    · simp [← headZero]
    · simp [ih tailZero]

theorem originalCountProduct_zero (rows : List Term) (key : String × String)
    (member : key ∈ fittedKeys rows) (checked : zeroClassification rows key = true) :
    originalCountProduct rows key.2 = 0 := by
  unfold originalCountProduct
  apply countProduct_zero_of_mem
  exact List.mem_map.mpr ⟨key, List.mem_filter.mpr ⟨member, by simp⟩,
    zeroClassification_sound (fittedRows rows) key (zeroClassification_filter rows key fitted checked)⟩

private def selected (rows : List Term) (observation : Observation) : List Term :=
  (fittedRows rows).filter (fun t => t.observation.name == observation.name && t.history == observation.history)

def Observation.exactBand (observation : Observation) (rows : List Term) : Band :=
  weightedBand (selected rows observation) (fun _ => 1) Term.band

noncomputable def Observation.likelihood (observation : Observation) (rows : List Term) : ℝ :=
  observationLikelihood (fittedRows rows) observation.key

def Observation.Valid (observation : Observation) (rows : List Term) : Prop :=
  0 ≤ observation.band.1 ∧ observation.band.1 ≤ (observation.exactBand rows).1 ∧
    (observation.exactBand rows).2 ≤ observation.band.2

instance (observation : Observation) (rows : List Term) : Decidable (observation.Valid rows) := by
  unfold Observation.Valid
  infer_instance

theorem observation_sound (rows : List Term) (observation : Observation)
    (sourceBounds : ∀ t ∈ rows, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : observation.Valid rows) : MassBound observation.band (observation.likelihood rows) := by
  have termBounds : ∀ t ∈ selected rows observation, MassBound t.band t.likelihood := by
    intro t present
    unfold selected at present
    have fittedMember := (List.mem_filter.mp present).1
    unfold fittedRows at fittedMember
    have sourceMember := (List.mem_filter.mp fittedMember).1
    obtain ⟨valid, sign⟩ := sourceBounds t sourceMember
    obtain ⟨lo, hi⟩ := t.sound valid
    exact ⟨sign,lo,hi⟩
  have actual : MassBound (observation.exactBand rows) (observation.likelihood rows) := by
    change MassBound (observation.exactBand rows) (((selected rows observation).map Term.likelihood).sum)
    simpa [weightedMass] using weighted_mass_enclosed (selected rows observation) (fun _ => 1)
      Term.band Term.likelihood (by intros; exact zero_le_one) termBounds
  have lower : (observation.band.1 : ℝ) ≤ ((observation.exactBand rows).1 : ℝ) := by
    exact_mod_cast published.2.1
  have upper : ((observation.exactBand rows).2 : ℝ) ≤ (observation.band.2 : ℝ) := by
    exact_mod_cast published.2.2
  exact ⟨published.1, lower.trans actual.lower, actual.upper.trans upper⟩

private def productBand (observations : List Observation) : Band :=
  ((observations.map fun r => r.band.1).prod, (observations.map fun r => r.band.2).prod)

private theorem product_sound (observations : List Observation) (actual : Observation → ℝ)
    (bounded : ∀ row ∈ observations, MassBound row.band (actual row)) :
    MassBound (productBand observations) ((observations.map actual).prod) := by
  induction observations with
  | nil => constructor <;> simp [productBand]
  | cons row rest ih =>
    have head := bounded row (by simp)
    have tail := ih (fun r h => bounded r (List.mem_cons_of_mem _ h))
    have hnonneg : (0 : ℝ) ≤ actual row :=
      (show (0 : ℝ) ≤ (row.band.1 : ℝ) by exact_mod_cast head.nonnegative).trans head.lower
    have tnonneg : (0 : ℝ) ≤ (rest.map actual).prod :=
      (show (0 : ℝ) ≤ ((productBand rest).1 : ℝ) by exact_mod_cast tail.nonnegative).trans tail.lower
    constructor
    · simpa [productBand] using mul_nonneg head.nonnegative tail.nonnegative
    · simpa [productBand] using mul_le_mul head.lower tail.lower
        (show (0 : ℝ) ≤ ((productBand rest).1 : ℝ) by exact_mod_cast tail.nonnegative) hnonneg
    · simpa [productBand] using mul_le_mul head.upper tail.upper tnonneg (hnonneg.trans head.upper)

def historyBand (observations : List Observation) (history : String) : Band :=
  productBand (observations.filter fun r => r.history == history)

noncomputable def historyLikelihood (terms : List Term) (observations : List Observation) (history : String) : ℝ :=
  ((observations.filter fun r => r.history == history).map fun r => r.likelihood terms).prod

theorem history_sound (terms : List Term) (observations : List Observation) (history : String)
    (sourceBounds : ∀ t ∈ terms, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : ∀ r ∈ observations, r.Valid terms) :
    MassBound (historyBand observations history) (historyLikelihood terms observations history) :=
  product_sound _ _ (fun r member => observation_sound terms r sourceBounds
    (published r (List.mem_filter.mp member).1))

/-- The published interval roster only supplies bounds. Its ordering cannot change
the actual product reconstructed from the fitted source keys. -/
theorem historyLikelihood_eq_original (rows : List Term) (observations : List Observation)
    (history : String) (roster : List.Perm (observations.map Observation.key) (fittedKeys rows)) :
    historyLikelihood rows observations history = originalCountProduct rows history := by
  have factors := (roster.filter (fun key => key.2 == history)).map
    (observationLikelihood (fittedRows rows))
  simpa only [historyLikelihood, originalCountProduct, List.filter_map, List.map_map,
    Function.comp_def, Observation.key, Observation.likelihood] using factors.prod_eq

/-- The likelihood used in the continuous integral uses exactly the original
count factors assigned to fitting and calibration. -/
theorem reconstructed_history_identity (original : Option (List Term)) (rows : List Term)
    (observations : List Observation) (history : String)
    (replayed : original.map fittedRows = some (fittedRows rows))
    (roster : List.Perm (observations.map Observation.key) (fittedKeys rows)) :
    historyLikelihood rows observations history =
      ((original.map (fun terms => originalCountProduct terms history)).getD 0) := by
  cases original with
  | none => simp at replayed
  | some terms =>
    have fittedSame : fittedRows terms = fittedRows rows := Option.some.inj replayed
    change historyLikelihood rows observations history = originalCountProduct terms history
    rw [originalCountProduct_congr fittedSame history]
    exact historyLikelihood_eq_original rows observations history roster

/-- Count bounds apply to the original fit even if unrelated confirmation terms
were dropped from the interval calculation. -/
theorem reconstructed_history_sound (original : Option (List Term)) (rows : List Term)
    (observations : List Observation) (history : String)
    (replayed : original.map fittedRows = some (fittedRows rows))
    (roster : List.Perm (observations.map Observation.key) (fittedKeys rows))
    (sourceBounds : ∀ t ∈ rows, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : ∀ r ∈ observations, r.Valid rows) :
    MassBound (historyBand observations history)
      ((original.map (fun terms => originalCountProduct terms history)).getD 0) := by
  rw [← reconstructed_history_identity original rows observations history replayed roster]
  exact history_sound rows observations history sourceBounds published

#print axioms historyLikelihood_eq_original
#print axioms reconstructed_history_identity
#print axioms reconstructed_history_sound

def baseMass (line : Line) (modes : List Mode) : ℚ :=
  (modes.map fun m => m.mass line).sum

def normalizerBand (line : Line) (modes : List Mode) (terms : List Term) (observations : List Observation) : Band :=
  weightedBand (histories terms) (fun _ => baseMass line modes) (historyBand observations)

noncomputable def normalizer (line : Line) (modes : List Mode) (terms : List Term)
    (observations : List Observation) : ℝ :=
  weightedMass (histories terms) (fun _ => baseMass line modes) (historyLikelihood terms observations)

theorem normalizer_sound (line : Line) (modes : List Mode) (terms : List Term)
    (observations : List Observation) (positive : 0 < baseMass line modes)
    (sourceBounds : ∀ t ∈ terms, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : ∀ r ∈ observations, r.Valid terms) :
    MassBound (normalizerBand line modes terms observations) (normalizer line modes terms observations) :=
  weighted_mass_enclosed _ _ _ _ (fun _ _ => positive.le)
    (fun history _ => history_sound terms observations history sourceBounds published)

def probabilityBand (line : Line) (modes : List Mode) (terms : List Term) (observations : List Observation)
    (history : String) : Band :=
  let part := scaleBand (baseMass line modes) (historyBand observations history)
  probability part (SciCert.UQ.CalibratedPosteriorMixture.subtractEndpoints
    (normalizerBand line modes terms observations) part)

theorem probability_sound (line : Line) (modes : List Mode) (terms : List Term)
    (observations : List Observation) (history : String) (member : history ∈ histories terms)
    (positive : 0 < baseMass line modes) (normalizerPositive : 0 < (normalizerBand line modes terms observations).1)
    (sourceBounds : ∀ t ∈ terms, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : ∀ r ∈ observations, r.Valid terms) :
    Contains (probabilityBand line modes terms observations history)
      ((baseMass line modes : ℝ) * historyLikelihood terms observations history /
        normalizer line modes terms observations) :=
  selected_probability_encloses _ _ _ _ (fun _ _ => positive.le)
    (fun h _ => history_sound terms observations h sourceBounds published)
    ((normalizer_sound line modes terms observations positive sourceBounds published).positive_of_lower
      normalizerPositive) history member

def modeBand (line : Line) (modes : List Mode) (terms : List Term) (observations : List Observation)
    (history : String) (mode : Mode) : Band :=
  scaleBand (mode.mass line / baseMass line modes) (probabilityBand line modes terms observations history)

theorem mode_sound (line : Line) (modes : List Mode) (terms : List Term)
    (observations : List Observation) (history : String) (member : history ∈ histories terms) (mode : Mode)
    (nonnegative : 0 ≤ mode.mass line)
    (positive : 0 < baseMass line modes) (normalizerPositive : 0 < (normalizerBand line modes terms observations).1)
    (sourceBounds : ∀ t ∈ terms, Term.Valid t ∧ 0 ≤ t.band.1)
    (published : ∀ r ∈ observations, r.Valid terms) :
    Contains (modeBand line modes terms observations history mode)
      ((mode.mass line : ℝ) * historyLikelihood terms observations history /
        normalizer line modes terms observations) := by
  obtain ⟨lo,hi⟩ := probability_sound line modes terms observations history member positive
    normalizerPositive sourceBounds published
  have scaleSign : 0 ≤ (mode.mass line : ℝ) / (baseMass line modes : ℝ) :=
    div_nonneg (by exact_mod_cast nonnegative) (by exact_mod_cast positive.le)
  have identity : ((mode.mass line : ℝ) / (baseMass line modes : ℝ)) *
      ((baseMass line modes : ℝ) * historyLikelihood terms observations history /
        normalizer line modes terms observations) =
      (mode.mass line : ℝ) * historyLikelihood terms observations history /
        normalizer line modes terms observations := by
    have nonzero : (baseMass line modes : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast positive)
    have denominator : normalizer line modes terms observations ≠ 0 := ne_of_gt
      ((normalizer_sound line modes terms observations positive sourceBounds published).positive_of_lower
        normalizerPositive)
    field_simp [nonzero, denominator] <;> ring
  simpa [Contains,modeBand,scaleBand,identity] using
    And.intro (mul_le_mul_of_nonneg_left lo scaleSign) (mul_le_mul_of_nonneg_left hi scaleSign)

#print axioms observation_sound
#print axioms history_sound
#print axioms normalizer_sound
#print axioms probability_sound
#print axioms mode_sound

end SciCert.Statistics.E2EFossilPosterior
