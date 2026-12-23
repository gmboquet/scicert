import BernoulliMeanRegistry
import StatisticalTests

namespace SciCert.Scientific.SymbolicStatistics
open SciCert.Scientific.Objects SciCert.Scientific.Shared SciCert.Scientific.FiniteStatistics
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

private def lit (s : String) (q : Rat) (spelling : rational? s=some q) : RationalLiteral :=
  ⟨s,q,rational_sound spelling⟩
private def z := lit "0/1" 0 (by decide +kernel)
private def eighth := lit "1/8" (1/8) (by decide +kernel)
private def sixtyFourth := lit "1/64" (1/64) (by decide +kernel)
private def total := lit "19/192" (19/192) (by decide +kernel)
private def hundredth := lit "1/100" (1/100) (by decide +kernel)

def symbolicPair : PairGoal :=
  ⟨OutputGoal.ofData (IntervalOutput.exampleData false),OutputGoal.ofData (IntervalOutput.exampleData true),z,eighth⟩
def symbolicGoal : MeanGoal := ⟨symbolicPair,4096,total,hundredth⟩
def symbolicWitness : MeanWitness := ⟨z,eighth,sixtyFourth,2⟩
def symbolicCertificate : MeanCertificate symbolicGoal symbolicWitness :=
  (certifyMean symbolicGoal symbolicWitness).get (by decide +kernel)

theorem pair_matches_actual_family : symbolicPair.family=familyExample := by decide +kernel

theorem actual_symbolic_pde_coverage : meanMeaning symbolicGoal :=
  symbolicCertificate.meaning (pair_matches_actual_family.symm ▸ familyCertificate.meaning)

def actual_symbolic_common_proof (context : StatisticalProgram.Context) :
    Logic.ProofDAG (SymbolicProgram.registry context) (.atom (.mean symbolicGoal)) [] :=
  SymbolicProgram.transportProof symbolicCertificate
    (pair_matches_actual_family.symm ▸ StatisticalProgram.register (.family familyCertificate))

theorem actual_symbolic_common_conclusion (context : StatisticalProgram.Context) (world : Claims.World) :
    Logic.meaning (SymbolicProgram.atomMeaning context) (.atom (.mean symbolicGoal)) world :=
  (actual_symbolic_common_proof context).closed world

theorem empty_sample_rejected : (certifyMean {symbolicGoal with count:=0} symbolicWitness).isNone=true := by decide +kernel
theorem zero_risk_rejected : (certifyMean {symbolicGoal with risk:=z} symbolicWitness).isNone=true := by decide +kernel
theorem numerical_budget_cannot_be_omitted :
    (certifyMean {symbolicGoal with radius:=sixtyFourth} symbolicWitness).isNone=true := by decide +kernel
theorem empty_range_rejected : (certifyMean symbolicGoal {symbolicWitness with upper:=z}).isNone=true := by decide +kernel
theorem excluded_ideal_rejected :
    (certifyMean symbolicGoal {symbolicWitness with upper:=sixtyFourth}).isNone=true := by decide +kernel
theorem insufficient_exponential_witness_rejected :
    (certifyMean symbolicGoal {symbolicWitness with degree:=0}).isNone=true := by decide +kernel
theorem excessive_witness_degree_rejected :
    (certifyMean symbolicGoal {symbolicWitness with degree:=129}).isNone=true := by decide +kernel
theorem billion_samples_without_enumeration :
    (certifyMean {symbolicGoal with count:=1000000000} symbolicWitness).isSome=true := by decide +kernel

#print axioms symbolicCertificate
#print axioms pair_matches_actual_family
#print axioms actual_symbolic_pde_coverage
#print axioms actual_symbolic_common_proof
#print axioms actual_symbolic_common_conclusion
#print axioms empty_sample_rejected
#print axioms zero_risk_rejected
#print axioms numerical_budget_cannot_be_omitted
#print axioms empty_range_rejected
#print axioms excluded_ideal_rejected
#print axioms insufficient_exponential_witness_rejected
#print axioms excessive_witness_degree_rejected
#print axioms billion_samples_without_enumeration
end SciCert.Scientific.SymbolicStatistics
