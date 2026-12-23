import ModelOutputValue
import BernoulliMeanClaims

namespace SciCert.Scientific.ModelTargets
open MeasureTheory SciCert.Scientific.Objects SciCert.Scientific.Shared
open SciCert.Scientific.General SciCert.Scientific.SymbolicStatistics

/- No exact ideal outputs appear in this scientific goal. The target is the
   uniquely determined output of each requested PDE, then its actual law mean. -/
structure ModelPair where
  zero : OutputGoal
  one : OutputGoal
  deriving DecidableEq

noncomputable def ModelPair.meaning (p : ModelPair) : Prop :=
  modelOutputMeaning p.zero ∧ modelOutputMeaning p.one

def ModelPair.error (p : ModelPair) : Rat :=
  max p.zero.outputUpper.value p.one.outputUpper.value

theorem ModelPair.zero_bound {p : ModelPair} (proof : p.meaning) :
    |(p.zero.reported.value : ℝ)-modelValue p.zero|≤(p.error : ℝ) :=
  proof.1.bound.trans (by exact_mod_cast (le_max_left p.zero.outputUpper.value p.one.outputUpper.value))

theorem ModelPair.one_bound {p : ModelPair} (proof : p.meaning) :
    |(p.one.reported.value : ℝ)-modelValue p.one|≤(p.error : ℝ) :=
  proof.2.bound.trans (by exact_mod_cast (le_max_right p.zero.outputUpper.value p.one.outputUpper.value))

theorem ModelPair.error_nonnegative {p : ModelPair} (proof : p.meaning) : (0 : ℝ)≤(p.error : ℝ) :=
  (abs_nonneg _).trans (p.zero_bound proof)

structure ModelMeanGoal where
  pair : ModelPair
  count : Nat
  radius : RationalLiteral
  risk : RationalLiteral
  deriving DecidableEq

def ModelMeanShape (g : ModelMeanGoal) : Prop :=
  0<g.count ∧ 0≤g.radius.value ∧ 0<g.risk.value ∧ g.risk.value≤1

def readModelMeanShape (g : ModelMeanGoal) : Option (PLift (ModelMeanShape g)) :=
  if shape : 0<g.count ∧ 0≤g.radius.value ∧ 0<g.risk.value ∧ g.risk.value≤1 then some ⟨shape⟩ else none

noncomputable def modelMeanCoverage (g : ModelMeanGoal) : Prop :=
  ∀ θ : SciCert.Bernoulli.Parameter,
    (SciCert.Bernoulli.law g.count θ).real
      {path | (g.radius.value : ℝ)<
        |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
          target (modelValue g.pair.zero) (modelValue g.pair.one) θ|}≤(g.risk.value : ℝ)

noncomputable def modelMeanMeaning (g : ModelMeanGoal) : Prop :=
  ModelMeanShape g ∧ g.pair.meaning ∧ modelMeanCoverage g

/- The owned range witness encloses the certified output intervals. Its
   conservatism affects acceptance, never the definition of the model target. -/
def ModelWitnessValid (g : ModelMeanGoal) (w : MeanWitness) : Prop :=
  w.degree≤128 ∧ w.lower.value<w.upper.value ∧ 0≤w.samplingRadius.value ∧
  w.lower.value≤g.pair.zero.reported.value-g.pair.zero.outputUpper.value ∧
  g.pair.zero.reported.value+g.pair.zero.outputUpper.value≤w.upper.value ∧
  w.lower.value≤g.pair.one.reported.value-g.pair.one.outputUpper.value ∧
  g.pair.one.reported.value+g.pair.one.outputUpper.value≤w.upper.value ∧
  w.samplingRadius.value+g.pair.error≤g.radius.value ∧
  2/g.risk.value≤Predicates.rationalExpLower
    (2*g.count*w.samplingRadius.value^2/(w.upper.value-w.lower.value)^2) w.degree

instance (g : ModelMeanGoal) (w : MeanWitness) : Decidable (ModelWitnessValid g w) := by
  unfold ModelWitnessValid
  infer_instance

structure ModelMeanCertificate (g : ModelMeanGoal) (w : MeanWitness) : Type where
  shape : ModelMeanShape g
  witness : ModelWitnessValid g w

def certifyModelMean (g : ModelMeanGoal) (w : MeanWitness) : Option (ModelMeanCertificate g w) :=
  if shape : 0<g.count ∧ 0≤g.radius.value ∧ 0<g.risk.value ∧ g.risk.value≤1 then
    if witness : ModelWitnessValid g w then some ⟨shape,witness⟩ else none
  else none

theorem ModelMeanCertificate.meaning {g w} (certificate : ModelMeanCertificate g w)
    (pair : g.pair.meaning) : modelMeanMeaning g := by
  obtain ⟨degree,width,radius,zeroLower,zeroUpper,oneLower,oneUpper,budget,lower⟩ := certificate.witness
  have widthR : (w.lower.value : ℝ)<(w.upper.value : ℝ) := by exact_mod_cast width
  have radiusR : (0 : ℝ)≤(w.samplingRadius.value : ℝ) := by exact_mod_cast radius
  have riskR : (0 : ℝ)<(g.risk.value : ℝ) := by exact_mod_cast certificate.shape.2.2.1
  have riskBound : (g.risk.value : ℝ)≤1 := by exact_mod_cast certificate.shape.2.2.2
  have zeroRange : modelValue g.pair.zero∈Set.Icc (w.lower.value : ℝ) (w.upper.value : ℝ) :=
    pair.1.range _ _ (by exact_mod_cast zeroLower) (by exact_mod_cast zeroUpper)
  have oneRange : modelValue g.pair.one∈Set.Icc (w.lower.value : ℝ) (w.upper.value : ℝ) :=
    pair.2.range _ _ (by exact_mod_cast oneLower) (by exact_mod_cast oneUpper)
  have exponential : 2/(g.risk.value : ℝ)≤Real.exp
      (2*g.count*(w.samplingRadius.value : ℝ)^2/((w.upper.value : ℝ)-(w.lower.value : ℝ))^2) := by
    let z : Rat := 2*g.count*w.samplingRadius.value^2/(w.upper.value-w.lower.value)^2
    have nonnegative : 0≤z := by unfold z; positivity
    have bound : (((2/g.risk.value : Rat) : ℝ))≤
        ((Predicates.rationalExpLower z w.degree : Rat) : ℝ) := by
      dsimp [z]
      exact_mod_cast lower
    have expBound := SciCert.Analysis.taylor_exp_lower (z : ℝ) (2/(g.risk.value : ℝ)) w.degree
      (by exact_mod_cast nonnegative)
      (by simpa only [Rat.cast_div,Rat.cast_ofNat,Predicates.rationalExpLower_cast] using bound)
    simpa only [z,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast] using expBound
  let approximation := numerical g.count certificate.shape.1 (modelValue g.pair.zero) (modelValue g.pair.one)
    (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ)
    (w.samplingRadius.value : ℝ) (g.pair.error : ℝ) radiusR (g.pair.error_nonnegative pair)
    (g.pair.zero_bound pair) (g.pair.one_bound pair)
  let ideal := idealCertificate g.count certificate.shape.1 (modelValue g.pair.zero) (modelValue g.pair.one)
    (w.lower.value : ℝ) (w.upper.value : ℝ) (w.samplingRadius.value : ℝ) (g.risk.value : ℝ)
    widthR zeroRange oneRange radiusR riskR riskBound exponential
  let statistical := ideal.transport approximation
  have sameRisk : statistical.risk=(g.risk.value : ℝ) := by
    change min 1 ((g.risk.value : ℝ)+0)=(g.risk.value : ℝ)
    rw [add_zero,min_eq_right riskBound]
  refine ⟨certificate.shape,pair,?_⟩
  intro θ
  letI := SciCert.Bernoulli.law_probability g.count θ
  have coverage := statistical.coverage θ (Set.mem_univ θ)
  rw [sameRisk] at coverage
  have widen : (w.samplingRadius.value : ℝ)+(g.pair.error : ℝ)≤(g.radius.value : ℝ) := by exact_mod_cast budget
  apply (measureReal_mono (show
    {path | (g.radius.value : ℝ)<
      |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
        target (modelValue g.pair.zero) (modelValue g.pair.one) θ|} ⊆
    {path | (w.samplingRadius.value : ℝ)+(g.pair.error : ℝ)<
      |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
        target (modelValue g.pair.zero) (modelValue g.pair.one) θ|} from ?_)).trans ?_
  · intro path failure
    exact lt_of_le_of_lt widen failure
  · exact coverage

/- Establish the target as an actual expectation, independently of its chosen
   numerical report and of the witness used to establish well-definedness. -/
theorem modelMean_target_expectation (g : ModelMeanGoal) (positive : 0<g.count)
    (θ : SciCert.Bernoulli.Parameter) :
    (∫ path,average g.count (modelValue g.pair.zero) (modelValue g.pair.one) path
      ∂SciCert.Bernoulli.law g.count θ)=target (modelValue g.pair.zero) (modelValue g.pair.one) θ :=
  average_expectation g.count positive _ _ θ

#print axioms ModelPair.zero_bound
#print axioms ModelPair.one_bound
#print axioms ModelPair.error_nonnegative
#print axioms ModelMeanCertificate.meaning
#print axioms modelMean_target_expectation
end SciCert.Scientific.ModelTargets
