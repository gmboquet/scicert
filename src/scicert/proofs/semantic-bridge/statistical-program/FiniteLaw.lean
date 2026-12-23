import StatisticalCertificates
import ObjectScalars
import Mathlib.MeasureTheory.Measure.Dirac

namespace SciCert.Scientific.FiniteStatistics
open MeasureTheory SciCert.Scientific.Objects
open scoped BigOperators
scoped instance discreteFin (n : Nat) : MeasurableSpace (Fin n) := ⊤

structure LawData where
  outcomes : Nat
  probabilities : List (List RationalLiteral)
  deriving DecidableEq
abbrev LawData.parameters (p : LawData) := p.probabilities.length

def rationalAt (values : List RationalLiteral) (index : Nat) : Rat :=
  ((values[index]?).map RationalLiteral.value).getD 0

def LawData.weight (p : LawData) (θ : Fin p.parameters) (ω : Fin p.outcomes) : Rat :=
  rationalAt (p.probabilities.get θ) ω.val

def LawValid (p : LawData) : Prop :=
  0<p.parameters ∧ p.parameters≤64 ∧ 0<p.outcomes ∧ p.outcomes≤256 ∧
  (∀ row∈p.probabilities,row.length=p.outcomes) ∧
  ∀ θ : Fin p.parameters,(∀ ω : Fin p.outcomes,0≤p.weight θ ω) ∧ ∑ ω,p.weight θ ω=1
instance (p : LawData) : Decidable (LawValid p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

noncomputable def LawData.measure (p : LawData) (θ : Fin p.parameters) : Measure (Fin p.outcomes) :=
  ∑ ω : Fin p.outcomes,ENNReal.ofReal (p.weight θ ω : ℝ) • Measure.dirac ω

theorem LawData.measure_apply (p : LawData) (θ : Fin p.parameters) (s : Set (Fin p.outcomes)) [DecidablePred (·∈s)] :
    p.measure θ s=∑ ω : Fin p.outcomes,if ω∈s then ENNReal.ofReal (p.weight θ ω : ℝ) else 0 := by
  classical
  simp only [LawData.measure,Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases member : ω∈s
  · simp [Measure.smul_apply,Measure.dirac_apply',member]
  · simp [Measure.smul_apply,Measure.dirac_apply',member]

theorem LawData.probability {p : LawData} (valid : LawValid p) (θ : Fin p.parameters) :
    IsProbabilityMeasure (p.measure θ) := by
  classical
  constructor
  rw [p.measure_apply]
  simp only [Set.mem_univ,ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · have total : (∑ ω : Fin p.outcomes,(p.weight θ ω : ℝ))=1 := by exact_mod_cast (valid.2.2.2.2.2 θ).2
    rw [total];simp
  · intro ω _
    exact_mod_cast (valid.2.2.2.2.2 θ).1 ω

noncomputable def LawData.experiment (p : LawData) (valid : LawValid p) : General.LawFamily (Fin p.parameters) (Fin p.outcomes) :=
  ⟨Set.univ,p.measure,fun θ _ => p.probability valid θ⟩

theorem LawData.real_event (p : LawData) (θ : Fin p.parameters) (s : Set (Fin p.outcomes)) [DecidablePred (·∈s)]
    (nonnegative : ∀ ω,0≤p.weight θ ω) :
    (p.measure θ).real s=∑ ω : Fin p.outcomes,if ω∈s then (p.weight θ ω : ℝ) else 0 := by
  classical
  rw [measureReal_def,p.measure_apply,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    split_ifs
    · exact ENNReal.toReal_ofReal (by exact_mod_cast nonnegative ω)
    · simp
  · intro ω _
    split_ifs <;> simp

structure CoverageGoal where
  law : LawData
  selected : List Nat
  estimates : List RationalLiteral
  targets : List RationalLiteral
  radii : List RationalLiteral
  risk : RationalLiteral
  deriving DecidableEq

def CoverageGoal.estimate (p : CoverageGoal) (ω : Fin p.law.outcomes) : Rat := rationalAt p.estimates ω.val
def CoverageGoal.target (p : CoverageGoal) (θ : Fin p.law.parameters) : Rat := rationalAt p.targets θ.val
def CoverageGoal.radius (p : CoverageGoal) (ω : Fin p.law.outcomes) : Rat := rationalAt p.radii ω.val

def CoverageShape (p : CoverageGoal) : Prop :=
  LawValid p.law ∧ p.selected≠[] ∧ p.selected.Nodup ∧ (∀ θ∈p.selected,θ<p.law.parameters) ∧
  p.estimates.length=p.law.outcomes ∧ p.targets.length=p.law.parameters ∧ p.radii.length=p.law.outcomes ∧
  (∀ ω : Fin p.law.outcomes,0≤p.radius ω) ∧ 0≤p.risk.value ∧ p.risk.value≤1
instance (p : CoverageGoal) : Decidable (CoverageShape p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def readCoverageShape (p : CoverageGoal) : Option (PLift (CoverageShape p)) :=
  if valid : CoverageShape p then some ⟨valid⟩ else none

noncomputable def CoverageGoal.scope (p : CoverageGoal) (shape : CoverageShape p) : General.Scope (p.law.experiment shape.1) where
  selected := {θ | θ.val∈p.selected}
  admitted := fun _ _ => Set.mem_univ _
  nonempty := by
    cases selected : p.selected with
    | nil => exact False.elim (shape.2.1 selected)
    | cons head tail =>
      have member : head∈p.selected := by rw [selected];simp
      exact ⟨⟨head,shape.2.2.2.1 head member⟩,by simpa only [Set.mem_setOf_eq,selected] using member⟩

noncomputable def CoverageGoal.procedure (p : CoverageGoal) (shape : CoverageShape p) : General.Procedure (p.law.experiment shape.1) :=
  ⟨fun ω => (p.estimate ω : ℝ),fun θ => (p.target θ : ℝ),fun ω => (p.radius ω : ℝ),
    fun ω => by change (0 : ℝ)≤(p.radius ω : ℝ);exact_mod_cast shape.2.2.2.2.2.2.2.1 ω⟩

def CoverageGoal.tail (p : CoverageGoal) (θ : Fin p.law.parameters) : Rat :=
  ∑ ω : Fin p.law.outcomes,if p.radius ω< |p.estimate ω-p.target θ| then p.law.weight θ ω else 0

def CoverageBound (p : CoverageGoal) : Prop :=
  ∀ θ : Fin p.law.parameters,θ.val∈p.selected → p.tail θ≤p.risk.value
instance (p : CoverageGoal) : Decidable (CoverageBound p) := inferInstanceAs (Decidable (∀ θ : Fin p.law.parameters,θ.val∈p.selected → p.tail θ≤p.risk.value))

noncomputable def coverageMeaning (p : CoverageGoal) : Prop :=
  CoverageShape p ∧ ∀ θ : Fin p.law.parameters,θ.val∈p.selected →
    Statistical.Coverage (p.law.measure θ) (fun ω => (p.estimate ω : ℝ)) (p.target θ : ℝ) (fun ω => (p.radius ω : ℝ)) (p.risk.value : ℝ)

theorem CoverageGoal.real_tail (p : CoverageGoal) (shape : CoverageShape p) (θ : Fin p.law.parameters) :
    (p.law.measure θ).real {ω | (p.radius ω : ℝ)< |(p.estimate ω : ℝ)-(p.target θ : ℝ)|}=(p.tail θ : ℝ) := by
  classical
  rw [p.law.real_event θ _ (shape.1.2.2.2.2.2 θ).1]
  simp only [CoverageGoal.tail,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have comparison : ((p.radius ω : ℝ)< |(p.estimate ω : ℝ)-(p.target θ : ℝ)|) ↔ p.radius ω< |p.estimate ω-p.target θ| := by
    norm_cast
  simp only [Set.mem_setOf_eq,comparison]
  split_ifs <;> simp

structure CoverageCertificate (p : CoverageGoal) : Type where
  shape : CoverageShape p
  bound : CoverageBound p

def certifyCoverage (p : CoverageGoal) : Option (CoverageCertificate p) :=
  if shape : CoverageShape p then
    if bound : CoverageBound p then some ⟨shape,bound⟩ else none
  else none

theorem CoverageCertificate.meaning {p} (certificate : CoverageCertificate p) : coverageMeaning p := by
  refine ⟨certificate.shape,?_⟩
  intro θ selected
  unfold Statistical.Coverage
  rw [p.real_tail certificate.shape θ]
  exact_mod_cast certificate.bound θ selected

noncomputable def generalOfMeaning {p} (proof : coverageMeaning p) :
    General.StatisticalCertificate (p.law.experiment proof.1.1) (p.scope proof.1) (p.procedure proof.1) where
  risk := (p.risk.value : ℝ)
  risk_nonnegative := by exact_mod_cast proof.1.2.2.2.2.2.2.2.2.1
  risk_at_most_one := by exact_mod_cast proof.1.2.2.2.2.2.2.2.2.2
  coverage := proof.2

noncomputable def CoverageCertificate.general {p} (certificate : CoverageCertificate p) := generalOfMeaning certificate.meaning

#print axioms LawData.measure_apply
#print axioms LawData.probability
#print axioms LawData.real_event
#print axioms CoverageGoal.real_tail
#print axioms CoverageCertificate.meaning
#print axioms CoverageCertificate.general
#print axioms generalOfMeaning
end SciCert.Scientific.FiniteStatistics
