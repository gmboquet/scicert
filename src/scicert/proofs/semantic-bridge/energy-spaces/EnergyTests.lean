import OutputStatistics
import FluxTests

namespace SciCert.Scientific.IntervalOutput
open SciCert.Scientific SciCert.Scientific.Objects SciCert.Scientific.General SciCert.Scientific.IntervalEnergy
noncomputable section
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

private def lit (s : String) (q : Rat) (meaning : rational? s=some q) : RationalLiteral := ⟨s,q,rational_sound meaning⟩
private def z := lit "0/1" 0 (by decide +kernel)
private def one := lit "1/1" 1 (by decide +kernel)
private def half := lit "1/2" (1/2) (by decide +kernel)
private def nhalf := lit "-1/2" (-1/2) (by decide +kernel)
private def quarter := lit "1/4" (1/4) (by decide +kernel)
private def sixth := lit "1/6" (1/6) (by decide +kernel)
private def tenth := lit "1/10" (1/10) (by decide +kernel)
private def twelfth := lit "1/12" (1/12) (by decide +kernel)

def exampleData (ω : Bool) : Data where
  dual := [z,quarter,z]
  dualUpper := half
  evaluationUpper := z
  outputUpper := if ω then twelfth else z
  primal := {
    candidate := [z,if ω then tenth else z,z]
    coefficient := [one,one]
    energyUpper := if ω then sixth else z
    flux := if ω then [half,z,nhalf] else [z,z,z]
    load := if ω then [one,one] else [z,z]
    mesh := [z,half,one]}
  reported := if ω then tenth else z
  weights := [z,one,z]

def exampleCertificate (ω : Bool) : Certificate (exampleData ω) :=
  (certify (exampleData ω)).get (by cases ω <;> decide +kernel)

theorem example_ideal_false : (exampleCertificate false).idealRational=0 := by decide +kernel
theorem example_ideal_true : (exampleCertificate true).idealRational=1/8 := by decide +kernel

def exampleProcedure : Procedure Flux.coinExperiment :=
  ⟨fun ω => if ω then 1/8 else 0,fun _ => 0,fun _ => 0,fun _ => le_rfl⟩

def exampleStatistical : StatisticalCertificate Flux.coinExperiment Flux.coinScope exampleProcedure where
  risk := 1/2
  risk_nonnegative := by norm_num
  risk_at_most_one := by norm_num
  coverage := by
    intro θ selected
    have event : {ω | exampleProcedure.radius ω < |exampleProcedure.estimate ω-exampleProcedure.target θ|} = 
        {ω | Flux.coinProcedure.radius ω < |Flux.coinProcedure.estimate ω-Flux.coinProcedure.target θ|} := by
      ext ω;cases ω <;> norm_num [exampleProcedure,Flux.coinProcedure,Flux.idealValue]
    change Flux.coinLaw.real _≤(1/2 : ℝ)
    rw [event]
    exact Flux.coinStatistical.coverage θ selected

theorem example_ideal_identity (ω : Bool) : exampleProcedure.estimate ω=
    nodalOutput (exampleCertificate ω).sized.weights (exampleCertificate ω).primal.existence.field := by
  rw [(exampleCertificate ω).ideal_output]
  cases ω
  · rw [example_ideal_false];norm_num [exampleProcedure]
  · rw [example_ideal_true];norm_num [exampleProcedure]

def exampleComposed := statisticalCertificate exampleStatistical exampleData exampleCertificate example_ideal_identity

theorem example_composed_risk : exampleComposed.risk=1/2 :=
  statistical_risk_preserved _ _ _ _

theorem example_composed_coverage : ∀ θ ∈ Flux.coinScope.selected,
    Statistical.Coverage (Flux.coinExperiment.law θ) (fun ω => if ω then 1/10 else 0)
      0 (fun ω => if ω then 1/12 else 0) (1/2) := by
  intro θ selected
  have h := exampleComposed.coverage θ selected
  simp only [exampleComposed,statisticalCertificate,StatisticalCertificate.transport,
    numericalApproximation,NumericalApproximation.procedure,NumericalApproximation.deterministic,exampleProcedure] at h
  simp only [zero_add] at h
  change Statistical.Coverage (Flux.coinExperiment.law θ)
    (fun ω => ((exampleData ω).reported.value : ℝ)) 0
    (fun ω => ((exampleData ω).outputUpper.value : ℝ)) (min 1 ((1/2 : ℝ)+0)) at h
  have reported (ω : Bool) : ((exampleData ω).reported.value : ℝ)=(if ω then (1/10 : ℝ) else 0) := by
    cases ω <;> norm_num [exampleData,tenth,z,lit]
  have radius (ω : Bool) : ((exampleData ω).outputUpper.value : ℝ)=(if ω then (1/12 : ℝ) else 0) := by
    cases ω <;> norm_num [exampleData,twelfth,z,lit]
  simp_rw [reported,radius] at h
  norm_num at h
  exact h

#print axioms exampleCertificate
#print axioms example_ideal_false
#print axioms example_ideal_true
#print axioms exampleStatistical
#print axioms example_ideal_identity
#print axioms example_composed_risk
#print axioms example_composed_coverage
end
end SciCert.Scientific.IntervalOutput
