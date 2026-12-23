import BernoulliMeanRegistry
import ExtendedProgram

namespace SciCert.Scientific.SymbolicProgram
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific
open SciCert.Scientific.SymbolicStatistics

/- A conservative one-rule source profile: its base is an ACTUAL checked 0.4
   program, and its selected base root must prove the exact requested PDE pair.
   The conclusion is a new common-calculus proof with unchanged assumption IDs.
   It does not add this new rule to the frozen 0.4 source grammar. -/
structure ProgramData where
  base : StatisticalProgram.ProgramData
  baseRequest : StatisticalProgram.Request
  goal : MeanGoal
  witness : MeanWitness
  deriving DecidableEq

def programValue (p : ProgramData) : Json := .object [
  ("base",StatisticalProgram.programValue p.base),
  ("base_request",StatisticalProgram.requestValue p.baseRequest),
  ("format",.string "scicert-symbolic-mean/0.1"),
  ("goal",meanValue p.goal),("witness",meanWitnessValue p.witness)]

def extractProgram (fuel : Nat) : Json → Option ProgramData
  | .object [("base",base),("base_request",baseRequest),("format",.string "scicert-symbolic-mean/0.1"),
      ("goal",goal),("witness",witness)] => do
      some ⟨← StatisticalProgram.decodeProgram fuel base,← StatisticalProgram.decodeRequest fuel baseRequest,
        ← decodeMean goal,← decodeMeanWitness witness⟩
  | _ => none
def decodeProgram (fuel : Nat) := Graph.checkedDecode (extractProgram fuel) programValue (fun _ => True)
theorem decodeProgram_source {fuel input program} (accepted : decodeProgram fuel input=some program) :
    input=programValue program := (Graph.checkedDecode_sound accepted).1

structure ProgramCertificate (p : ProgramData) (requested : MeanGoal) (approval : Option Roots.EnvironmentApproval) where
  base : StatisticalProgram.ProgramCertificate p.base p.baseRequest approval
  family : p.baseRequest.claim=.atom (.family p.goal.pair.family)
  goal : p.goal=requested
  numericalStatistical : MeanCertificate p.goal p.witness

def certifyProgram (p : ProgramData) (requested : MeanGoal) (approval : Option Roots.EnvironmentApproval) :
    Option (ProgramCertificate p requested approval) := do
  if goal : p.goal=requested then
    if family : p.baseRequest.claim=.atom (.family p.goal.pair.family) then
      let base ← StatisticalProgram.certifyProgram p.base p.baseRequest approval
      let certificate ← certifyMean p.goal p.witness
      some ⟨base,family,goal,certificate⟩
    else none
  else none

def ProgramCertificate.proof {p requested approval} (certificate : ProgramCertificate p requested approval) :
    Shared.Logic.ProofDAG (registry certificate.base.context) (.atom (.mean requested)) certificate.base.selected.assumptions := by
  have family : Shared.Logic.ProofDAG (StatisticalProgram.registry certificate.base.context)
      (.atom (.family p.goal.pair.family)) certificate.base.selected.assumptions := by
    simpa only [certificate.base.conclusion,certificate.family] using certificate.base.selected.proof
  have proof := transportProof certificate.numericalStatistical family
  exact Eq.mp (congrArg (fun goal => Shared.Logic.ProofDAG (registry certificate.base.context)
    (.atom (.mean goal)) certificate.base.selected.assumptions) certificate.goal) proof

theorem ProgramCertificate.sound {p requested approval} (certificate : ProgramCertificate p requested approval) (world : Claims.World)
    (assumptions : Shared.Logic.holds (atomMeaning certificate.base.context) (assumption certificate.base.context)
      certificate.base.selected.assumptions world) : meanMeaning requested :=
  certificate.proof.sound world assumptions

structure OriginalProgram (bytes : List UInt8) (limits : Limits) (requested : MeanGoal)
    (approval : Option Roots.EnvironmentApproval) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  data : ProgramData
  source : normalizeFast parsed=programValue data
  certificate : ProgramCertificate data requested approval

def certifyOriginalProgram (bytes : List UInt8) (limits : Limits) (fuel : Nat) (requested : MeanGoal)
    (approval : Option Roots.EnvironmentApproval) : Option (OriginalProgram bytes limits requested approval) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok input =>
    match decoded : decodeProgram fuel (normalizeFast input) with
    | none => none
    | some data =>
      let certificate ← certifyProgram data requested approval
      some ⟨input,parsed,data,decodeProgram_source decoded,certificate⟩

theorem OriginalProgram.source_binding {bytes limits requested approval}
    (certificate : OriginalProgram bytes limits requested approval) :
    ∃ input,parseBytes bytes limits=.ok input ∧ normalizeFast input=programValue certificate.data :=
  ⟨certificate.parsed,certificate.parsing,certificate.source⟩

theorem ProgramCertificate.hashes_bind_objects {p requested approval}
    (certificate : ProgramCertificate p requested approval) (hash : List UInt8 → String)
    (confirmed : Graph.HashesConfirmed hash (Graph.hashRequests (StatisticalProgram.programEntries p.base))) :
    Graph.ObjectsHashBound hash (StatisticalProgram.programEntries p.base) :=
  certificate.base.hashes_bind_objects hash confirmed

#print axioms decodeProgram_source
#print axioms ProgramCertificate.proof
#print axioms ProgramCertificate.sound
#print axioms OriginalProgram.source_binding
#print axioms ProgramCertificate.hashes_bind_objects
end SciCert.Scientific.SymbolicProgram
