import BernoulliOutputMean
import ScientificConcentration

namespace SciCert.Scientific.SymbolicStatistics
open MeasureTheory SciCert.Scientific.Objects SciCert.Scientific.FiniteStatistics
open SciCert.Scientific.General

/- The goal contains the actual PDE pair and the whole procedure. In particular,
   an outside request for this goal cannot silently substitute another PDE pair
   having the same numerical reports. Witness choices do not enter the goal. -/
structure MeanGoal where
  pair : PairGoal
  count : Nat
  radius : RationalLiteral
  risk : RationalLiteral
  deriving DecidableEq

def MeanShape (g : MeanGoal) : Prop :=
  0<g.count ∧ 0≤g.radius.value ∧ 0<g.risk.value ∧ g.risk.value≤1 ∧ FamilyShape g.pair.family

def readMeanShape (g : MeanGoal) : Option (PLift (MeanShape g)) := do
  if shape : 0<g.count ∧ 0≤g.radius.value ∧ 0<g.risk.value ∧ g.risk.value≤1 then
    let family ← readFamilyShape g.pair.family
    some ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2,family.down⟩
  else none

noncomputable def meanCoverage (g : MeanGoal) : Prop :=
  ∀ θ : SciCert.Bernoulli.Parameter,
    (SciCert.Bernoulli.law g.count θ).real
      {path | (g.radius.value : ℝ)<
        |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
          target (g.pair.idealZero.value : ℝ) (g.pair.idealOne.value : ℝ) θ|}≤(g.risk.value : ℝ)

noncomputable def meanMeaning (g : MeanGoal) : Prop :=
  MeanShape g ∧ familyMeaning g.pair.family ∧ meanCoverage g

structure MeanWitness where
  lower : RationalLiteral
  upper : RationalLiteral
  samplingRadius : RationalLiteral
  degree : Nat
  deriving DecidableEq

def exponent (g : MeanGoal) (w : MeanWitness) : Rat :=
  2*g.count*w.samplingRadius.value^2/(w.upper.value-w.lower.value)^2

def WitnessValid (g : MeanGoal) (w : MeanWitness) : Prop :=
  w.degree≤128 ∧ w.lower.value<w.upper.value ∧ 0≤w.samplingRadius.value ∧
  w.lower.value≤g.pair.idealZero.value ∧ g.pair.idealZero.value≤w.upper.value ∧
  w.lower.value≤g.pair.idealOne.value ∧ g.pair.idealOne.value≤w.upper.value ∧
  w.samplingRadius.value+g.pair.error≤g.radius.value ∧
  2/g.risk.value≤Predicates.rationalExpLower (exponent g w) w.degree

instance (g : MeanGoal) (w : MeanWitness) : Decidable (WitnessValid g w) := by
  unfold WitnessValid
  infer_instance

structure MeanCertificate (g : MeanGoal) (w : MeanWitness) : Type where
  shape : MeanShape g
  witness : WitnessValid g w

def certifyMean (g : MeanGoal) (w : MeanWitness) : Option (MeanCertificate g w) := do
  let shape ← readMeanShape g
  if valid : WitnessValid g w then some ⟨shape.down,valid⟩ else none

theorem exponent_cast (g : MeanGoal) (w : MeanWitness) :
    ((exponent g w : Rat) : ℝ)=
      2*g.count*(w.samplingRadius.value : ℝ)^2/((w.upper.value : ℝ)-(w.lower.value : ℝ))^2 := by
  simp only [exponent,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]

theorem MeanCertificate.exponential {g w} (certificate : MeanCertificate g w) :
    2/(g.risk.value : ℝ)≤Real.exp
      (2*g.count*(w.samplingRadius.value : ℝ)^2/((w.upper.value : ℝ)-(w.lower.value : ℝ))^2) := by
  rw [← exponent_cast]
  apply SciCert.Analysis.taylor_exp_lower _ _ w.degree
  · have nonnegative : 0≤exponent g w := by
      unfold exponent
      positivity
    exact_mod_cast nonnegative
  · have lower := certificate.witness.2.2.2.2.2.2.2.2
    have lifted : (((2/g.risk.value : Rat) : ℝ))≤
        ((Predicates.rationalExpLower (exponent g w) w.degree : Rat) : ℝ) := by exact_mod_cast lower
    simpa only [Rat.cast_div,Rat.cast_ofNat,Predicates.rationalExpLower_cast] using lifted

theorem MeanCertificate.meaning {g w} (certificate : MeanCertificate g w)
    (family : familyMeaning g.pair.family) : meanMeaning g := by
  obtain ⟨degree,width,radius,zeroLower,zeroUpper,oneLower,oneUpper,budget,lower⟩ := certificate.witness
  have widthR : (w.lower.value : ℝ)<(w.upper.value : ℝ) := by exact_mod_cast width
  have radiusR : (0 : ℝ)≤(w.samplingRadius.value : ℝ) := by exact_mod_cast radius
  have riskR : (0 : ℝ)<(g.risk.value : ℝ) := by exact_mod_cast certificate.shape.2.2.1
  have riskBound : (g.risk.value : ℝ)≤1 := by exact_mod_cast certificate.shape.2.2.2.1
  have zeroRange : (g.pair.idealZero.value : ℝ)∈Set.Icc (w.lower.value : ℝ) (w.upper.value : ℝ) := by
    constructor <;> assumption_mod_cast
  have oneRange : (g.pair.idealOne.value : ℝ)∈Set.Icc (w.lower.value : ℝ) (w.upper.value : ℝ) := by
    constructor <;> assumption_mod_cast
  let statistical := g.pair.statistical family g.count certificate.shape.1
    (w.lower.value : ℝ) (w.upper.value : ℝ) (w.samplingRadius.value : ℝ) (g.risk.value : ℝ)
    widthR zeroRange oneRange radiusR riskR riskBound certificate.exponential
  have sameRisk : statistical.risk=(g.risk.value : ℝ) :=
    g.pair.risk_preserved family g.count certificate.shape.1 _ _ _ _
      widthR zeroRange oneRange radiusR riskR riskBound certificate.exponential
  refine ⟨certificate.shape,family,?_⟩
  intro θ
  letI := SciCert.Bernoulli.law_probability g.count θ
  have coverage := statistical.coverage θ (Set.mem_univ θ)
  rw [sameRisk] at coverage
  have widen : (w.samplingRadius.value : ℝ)+(g.pair.error : ℝ)≤(g.radius.value : ℝ) := by exact_mod_cast budget
  apply (measureReal_mono (show
    {path | (g.radius.value : ℝ)<
      |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
        target (g.pair.idealZero.value : ℝ) (g.pair.idealOne.value : ℝ) θ|} ⊆
    {path | (w.samplingRadius.value : ℝ)+(g.pair.error : ℝ)<
      |average g.count (g.pair.zero.reported.value : ℝ) (g.pair.one.reported.value : ℝ) path-
        target (g.pair.idealZero.value : ℝ) (g.pair.idealOne.value : ℝ) θ|} from ?_)).trans ?_
  · intro path failure
    exact lt_of_le_of_lt widen failure
  · exact coverage

#print axioms exponent_cast
#print axioms MeanCertificate.exponential
#print axioms MeanCertificate.meaning
end SciCert.Scientific.SymbolicStatistics
