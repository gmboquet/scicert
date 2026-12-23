import ExtendedProgram
import EnergyTests

namespace SciCert.Scientific.FiniteStatistics
open SciCert.Scientific.Objects SciCert.Scientific.Shared
open scoped SciCert.Scientific.FiniteStatistics
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

private def lit (s : String) (q : Rat) (spelling : rational? s=some q) : RationalLiteral := ⟨s,q,rational_sound spelling⟩
private def z := lit "0/1" 0 (by decide +kernel)
private def half := lit "1/2" (1/2) (by decide +kernel)
private def third := lit "1/3" (1/3) (by decide +kernel)
private def twoThirds := lit "2/3" (2/3) (by decide +kernel)
private def eighth := lit "1/8" (1/8) (by decide +kernel)
private def seventh := lit "1/7" (1/7) (by decide +kernel)
private def twelfth := lit "1/12" (1/12) (by decide +kernel)

def initialExample : CoverageGoal := ⟨⟨2,[[half,half]]⟩,[0],[z,eighth],[z],[z,z],half⟩
def familyExample : FamilyGoal := ⟨[OutputGoal.ofData (IntervalOutput.exampleData false),OutputGoal.ofData (IntervalOutput.exampleData true)],[z,eighth]⟩
def dataExample := [IntervalOutput.exampleData false,IntervalOutput.exampleData true]
def targetExample := transportTarget initialExample familyExample [z,twelfth] half

def initialCertificate : CoverageCertificate initialExample :=
  (certifyCoverage initialExample).get (by decide +kernel)
def familyCertificate : FamilyCertificate familyExample dataExample :=
  (certifyFamily familyExample dataExample).get (by decide +kernel)
def transportCertificate : TransportCertificate initialExample familyExample targetExample :=
  (certifyTransport initialExample familyExample targetExample).get (by decide +kernel)

theorem actual_pde_coverage : coverageMeaning targetExample :=
  transportCertificate.meaning initialCertificate.meaning familyCertificate.meaning

def actual_common_proof (context : StatisticalProgram.Context) :
    Shared.Logic.ProofDAG (StatisticalProgram.registry context) (.atom (.coverage targetExample)) [] :=
  StatisticalProgram.transportProof transportCertificate
    (StatisticalProgram.register (.coverage initialCertificate)) (StatisticalProgram.register (.family familyCertificate))

theorem actual_common_conclusion (context : StatisticalProgram.Context) (world : Claims.World) :
    Shared.Logic.meaning (StatisticalProgram.atomMeaning context) (.atom (.coverage targetExample)) world :=
  (actual_common_proof context).closed world

theorem actual_risk_is_preserved : targetExample.risk.value=1/2 := by decide +kernel

def differentLaw := {targetExample with law:=⟨2,[[third,twoThirds]]⟩}
theorem cannot_change_joint_law : (certifyTransport initialExample familyExample differentLaw).isNone=true := by decide +kernel

theorem observed_execution_is_insufficient : (certifyFamily familyExample [IntervalOutput.exampleData true]).isNone=true := by decide +kernel

def wrongIdeal := {familyExample with ideal:=[z,seventh]}
theorem cannot_change_continuum_ideal : (certifyFamily wrongIdeal dataExample).isNone=true := by decide +kernel

#print axioms initialCertificate
#print axioms familyCertificate
#print axioms transportCertificate
#print axioms actual_pde_coverage
#print axioms actual_common_proof
#print axioms actual_common_conclusion
#print axioms actual_risk_is_preserved
#print axioms cannot_change_joint_law
#print axioms observed_execution_is_insufficient
#print axioms cannot_change_continuum_ideal
end SciCert.Scientific.FiniteStatistics
