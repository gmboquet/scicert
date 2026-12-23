import BernoulliStatistics
import StatisticalTransport

namespace SciCert.Scientific.SymbolicStatistics
open MeasureTheory SciCert.Scientific.General SciCert.Scientific.FiniteStatistics SciCert.Scientific.Shared SciCert.Scientific.Objects
open scoped BigOperators

/- A universal arithmetic error theorem. Every draw's numerical error may be
   correlated with its bit; no statistical/numerical independence is used. -/
theorem average_error (n : Nat) (positive : 0<n) (zero one reportedZero reportedOne error : ℝ)
    (zeroBound : |reportedZero-zero|≤error) (oneBound : |reportedOne-one|≤error) (path : Fin n → Bool) :
    |average n reportedZero reportedOne path-average n zero one path|≤error := by
  have hn : (0 : ℝ)<n := by exact_mod_cast positive
  calc
    |average n reportedZero reportedOne path-average n zero one path| =
        |∑ i,(bitValue reportedZero reportedOne (path i)-bitValue zero one (path i))|/(n : ℝ) := by
      simp only [average,← sub_div,Finset.sum_sub_distrib,abs_div,abs_of_pos hn]
    _ ≤ (∑ i,|bitValue reportedZero reportedOne (path i)-bitValue zero one (path i)|)/(n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le
    _ ≤ (∑ _ : Fin n,error)/(n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply Finset.sum_le_sum
      intro i _
      cases h : path i with
      | false => simpa only [bitValue,h,Bool.false_eq_true,reduceIte] using zeroBound
      | true => simpa only [bitValue,h,reduceIte] using oneBound
    _ = error := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

noncomputable def numerical (n : Nat) (positive : 0<n) (zero one reportedZero reportedOne radius error : ℝ)
    (radiusNonnegative : 0≤radius) (errorNonnegative : 0≤error)
    (zeroBound : |reportedZero-zero|≤error) (oneBound : |reportedOne-one|≤error) :
    NumericalApproximation (experiment n) (wholeScope n) (idealProcedure n zero one radius radiusNonnegative) :=
  NumericalApproximation.deterministic (average n reportedZero reportedOne) (fun _ => error) (fun _ => errorNonnegative)
    (average_error n positive zero one reportedZero reportedOne error zeroBound oneBound)

structure PairGoal where
  zero : OutputGoal
  one : OutputGoal
  idealZero : RationalLiteral
  idealOne : RationalLiteral
  deriving DecidableEq

def PairGoal.family (p : PairGoal) : FamilyGoal := ⟨[p.zero,p.one],[p.idealZero,p.idealOne]⟩
def PairGoal.error (p : PairGoal) : Rat := max p.zero.outputUpper.value p.one.outputUpper.value

theorem PairGoal.error_nonnegative (p : PairGoal) (proof : familyMeaning p.family) : 0≤p.error := by
  have h := proof.error_nonnegative ⟨0,by simp [PairGoal.family,FamilyGoal.count]⟩
  apply (show (0 : Rat)≤p.zero.outputUpper.value by simpa [FamilyGoal.errorAt,FamilyGoal.errors,PairGoal.family,rationalAt] using h).trans
  exact le_max_left _ _

theorem PairGoal.zero_bound (p : PairGoal) (proof : familyMeaning p.family) :
    |(p.zero.reported.value : ℝ)-(p.idealZero.value : ℝ)|≤(p.error : ℝ) := by
  have h := proof.pointwise ⟨0,by simp [PairGoal.family,FamilyGoal.count]⟩
  have exactBound : |(p.zero.reported.value : ℝ)-(p.idealZero.value : ℝ)|≤(p.zero.outputUpper.value : ℝ) := by
    simpa [PairGoal.family,rationalAt] using h
  exact exactBound.trans (by exact_mod_cast (le_max_left p.zero.outputUpper.value p.one.outputUpper.value))

theorem PairGoal.one_bound (p : PairGoal) (proof : familyMeaning p.family) :
    |(p.one.reported.value : ℝ)-(p.idealOne.value : ℝ)|≤(p.error : ℝ) := by
  have h := proof.pointwise ⟨1,by simp [PairGoal.family,FamilyGoal.count]⟩
  have exactBound : |(p.one.reported.value : ℝ)-(p.idealOne.value : ℝ)|≤(p.one.outputUpper.value : ℝ) := by
    simpa [PairGoal.family,rationalAt] using h
  exact exactBound.trans (by exact_mod_cast (le_max_right p.zero.outputUpper.value p.one.outputUpper.value))

noncomputable def PairGoal.numerical (p : PairGoal) (proof : familyMeaning p.family)
    (n : Nat) (positive : 0<n) (radius : ℝ) (radiusNonnegative : 0≤radius) :
    NumericalApproximation (experiment n) (wholeScope n)
      (idealProcedure n (p.idealZero.value : ℝ) (p.idealOne.value : ℝ) radius radiusNonnegative) :=
  SciCert.Scientific.SymbolicStatistics.numerical n positive _ _ (p.zero.reported.value : ℝ) (p.one.reported.value : ℝ) radius (p.error : ℝ) radiusNonnegative
    (by exact_mod_cast p.error_nonnegative proof) (p.zero_bound proof) (p.one_bound proof)

noncomputable def PairGoal.statistical (p : PairGoal) (proof : familyMeaning p.family) (n : Nat) (positive : 0<n)
    (lower upper radius risk : ℝ) (width : lower<upper)
    (zeroRange : (p.idealZero.value : ℝ)∈Set.Icc lower upper) (oneRange : (p.idealOne.value : ℝ)∈Set.Icc lower upper)
    (nonnegative : 0≤radius) (riskPositive : 0<risk) (riskBound : risk≤1)
    (exponential : 2/risk≤Real.exp (2*n*radius^2/(upper-lower)^2)) :
    StatisticalCertificate (experiment n) (wholeScope n) (p.numerical proof n positive radius nonnegative).procedure :=
  (idealCertificate n positive _ _ lower upper radius risk width zeroRange oneRange nonnegative riskPositive riskBound exponential).transport
    (p.numerical proof n positive radius nonnegative)

theorem PairGoal.risk_preserved (p : PairGoal) (proof : familyMeaning p.family) (n : Nat) (positive : 0<n)
    (lower upper radius risk : ℝ) (width : lower<upper)
    (zeroRange : (p.idealZero.value : ℝ)∈Set.Icc lower upper) (oneRange : (p.idealOne.value : ℝ)∈Set.Icc lower upper)
    (nonnegative : 0≤radius) (riskPositive : 0<risk) (riskBound : risk≤1)
    (exponential : 2/risk≤Real.exp (2*n*radius^2/(upper-lower)^2)) :
    (p.statistical proof n positive lower upper radius risk width zeroRange oneRange nonnegative riskPositive riskBound exponential).risk=risk := by
  change min 1 (risk+0)=risk
  rw [add_zero,min_eq_right riskBound]

#print axioms average_error
#print axioms numerical
#print axioms PairGoal.error_nonnegative
#print axioms PairGoal.zero_bound
#print axioms PairGoal.one_bound
#print axioms PairGoal.numerical
#print axioms PairGoal.statistical
#print axioms PairGoal.risk_preserved
end SciCert.Scientific.SymbolicStatistics
