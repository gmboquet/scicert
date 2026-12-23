import ScientificProcedureMeaning

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open scoped BigOperators

def rationalExponent {entries reference} (p : ProcedureView entries reference) : Rat :=
  2 * (p.experiment.object.payload.value.count.val : Rat) * p.object.payload.value.radius.value ^ 2 /
    (p.experiment.model.object.payload.value.outputRange.upper.value -
     p.experiment.model.object.payload.value.outputRange.lower.value)^2

def rationalExpLower (argument : Rat) (degree : Nat) : Rat :=
  ∑ k ∈ Finset.range (degree+1),argument^k / (k.factorial : Rat)

structure ConcentrationCertificate {entries reference} (p : ProcedureView entries reference) where
  degree : Nat
  degreeBound : degree ≤ 128
  width : p.experiment.model.object.payload.value.outputRange.lower.value <
    p.experiment.model.object.payload.value.outputRange.upper.value
  argumentNonnegative : 0 ≤ rationalExponent p
  lower : 2 / p.object.payload.value.failure.value ≤ rationalExpLower (rationalExponent p) degree

/- The degree bound is an explicit conservative execution profile. Passing is
   exact rational evidence, never a library exp approximation or tolerance. -/
def certifyConcentration {entries reference} (p : ProcedureView entries reference)
    (degree : Nat) : Option (ConcentrationCertificate p) :=
  if hd : degree ≤ 128 then
    if hw : p.experiment.model.object.payload.value.outputRange.lower.value <
        p.experiment.model.object.payload.value.outputRange.upper.value then
      if hz : 0 ≤ rationalExponent p then
        if hl : 2 / p.object.payload.value.failure.value ≤ rationalExpLower (rationalExponent p) degree then
          some ⟨degree,hd,hw,hz,hl⟩
        else none
      else none
    else none
  else none

theorem rationalExponent_cast {entries reference} (p : ProcedureView entries reference) :
    ((rationalExponent p : Rat) : ℝ) =
      2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2 := by
  simp only [rationalExponent,procedureRadius,procedureUpper,procedureLower,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]

theorem rationalExpLower_cast (argument : Rat) (degree : Nat) :
    ((rationalExpLower argument degree : Rat) : ℝ) =
      ∑ k ∈ Finset.range (degree+1),(argument : ℝ)^k / (k.factorial : ℝ) := by
  simp only [rationalExpLower,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]

theorem concentrationCertificate_sound {entries reference} (p : ProcedureView entries reference)
    (cert : ConcentrationCertificate p) :
    procedureLower p < procedureUpper p ∧
    2 / procedureFailure p ≤ Real.exp
      (2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2) := by
  have width : procedureLower p < procedureUpper p := by
    unfold procedureLower procedureUpper
    exact_mod_cast cert.width
  refine ⟨width,?_⟩
  rw [← rationalExponent_cast]
  apply SciCert.Analysis.taylor_exp_lower _ _ cert.degree
  · exact_mod_cast cert.argumentNonnegative
  · have lifted : (((2 / p.object.payload.value.failure.value : Rat) : ℝ)) ≤
        ((rationalExpLower (rationalExponent p) cert.degree : Rat) : ℝ) := by exact_mod_cast cert.lower
    simpa only [Rat.cast_div,Rat.cast_ofNat,rationalExpLower_cast,procedureFailure] using lifted

#print axioms rationalExponent_cast
#print axioms rationalExpLower_cast
#print axioms concentrationCertificate_sound
end SciCert.Scientific.Predicates
