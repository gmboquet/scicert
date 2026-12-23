import ModelTargetSyntax
import ModelTargetRegistry

namespace SciCert.Scientific.ModelMeanSource
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects SciCert.Scientific.Shared
open SciCert.Scientific.ModelTargets

/- A closed owned source generator. Its two numerical witnesses establish
   model-defined outputs; no ideal-output literals or callback proofs occur. -/
structure Program where
  goal : ModelMeanGoal
  zero : IntervalOutput.Data
  one : IntervalOutput.Data
  witness : SymbolicStatistics.MeanWitness

def programValue (p : Program) : Json := .object [
  ("format",.string "scicert-model-mean/0.1"),("goal",modelMeanValue p.goal),
  ("one",IntervalOutput.value p.one),("witness",SymbolicStatistics.meanWitnessValue p.witness),
  ("zero",IntervalOutput.value p.zero)]
def extractProgram : Json → Option Program
  | .object [("format",.string "scicert-model-mean/0.1"),("goal",goal),("one",one),("witness",witness),("zero",zero)] => do
      some ⟨← decodeModelMean goal,← IntervalOutput.decode zero,← IntervalOutput.decode one,← SymbolicStatistics.decodeMeanWitness witness⟩
  | _ => none
def decodeProgram := Graph.checkedDecode extractProgram programValue (fun _ => True)
theorem decodeProgram_source {input p} (accepted : decodeProgram input=some p) : input=programValue p :=
  (Graph.checkedDecode_sound accepted).1

theorem meanWitness_complete (w : SymbolicStatistics.MeanWitness) :
    SymbolicStatistics.decodeMeanWitness (SymbolicStatistics.meanWitnessValue w)=some w := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp only [SymbolicStatistics.meanWitnessValue,SymbolicStatistics.extractMeanWitness]
  change (do
    let lower ← decodeLiteral (literalValue w.lower)
    let upper ← decodeLiteral (literalValue w.upper)
    let radius ← decodeLiteral (literalValue w.samplingRadius)
    some (SymbolicStatistics.MeanWitness.mk lower upper radius w.degree))=some w
  simp only [decodeLiteral_complete]
  rfl

theorem decodeProgram_complete (p : Program) : decodeProgram (programValue p)=some p := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp only [programValue,extractProgram,decodeModelMean_complete,IntervalOutput.decode_complete,meanWitness_complete]
  rfl

structure ProgramCertificate (p : Program) where
  zero : IntervalOutput.Certificate p.zero
  one : IntervalOutput.Certificate p.one
  zeroGoal : OutputGoal.ofData p.zero=p.goal.pair.zero
  oneGoal : OutputGoal.ofData p.one=p.goal.pair.one
  statistical : ModelMeanCertificate p.goal p.witness

def certifyProgram (p : Program) : Option (ProgramCertificate p) := do
  if zeroGoal : OutputGoal.ofData p.zero=p.goal.pair.zero then
    if oneGoal : OutputGoal.ofData p.one=p.goal.pair.one then
      some ⟨← IntervalOutput.certify p.zero,← IntervalOutput.certify p.one,zeroGoal,oneGoal,
        ← certifyModelMean p.goal p.witness⟩
    else none
  else none

theorem ProgramCertificate.meaning {p} (certificate : ProgramCertificate p) : modelMeanMeaning p.goal :=
  certificate.statistical.meaning ⟨certificate.zeroGoal ▸ certificate_meaning certificate.zero,
    certificate.oneGoal ▸ certificate_meaning certificate.one⟩

def ProgramCertificate.proof {p} (certificate : ProgramCertificate p) (context : StatisticalProgram.Context) :
    Logic.ProofDAG (ModelProgram.registry context) (.atom (.modelMean p.goal)) [] := by
  let zero : Logic.ProofDAG (ModelProgram.registry context)
      (.atom (.modelOutput (OutputGoal.ofData p.zero))) [] := .registered (.output certificate.zero)
  let one : Logic.ProofDAG (ModelProgram.registry context)
      (.atom (.modelOutput (OutputGoal.ofData p.one))) [] := .registered (.output certificate.one)
  exact ModelProgram.transportProof certificate.statistical
    (Eq.mp (congrArg (fun goal => Logic.ProofDAG (ModelProgram.registry context) (.atom (.modelOutput goal)) []) certificate.zeroGoal) zero)
    (Eq.mp (congrArg (fun goal => Logic.ProofDAG (ModelProgram.registry context) (.atom (.modelOutput goal)) []) certificate.oneGoal) one)

theorem ProgramCertificate.common_conclusion {p} (certificate : ProgramCertificate p)
    (context : StatisticalProgram.Context) (world : Claims.World) :
    Logic.meaning (ModelProgram.atomMeaning context) (.atom (.modelMean p.goal)) world :=
  (certificate.proof context).closed world

structure OriginalProgram (bytes : List UInt8) (limits : Limits) (requestedGoal : ModelMeanGoal) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  data : Program
  original : normalizeFast parsed=programValue data
  requested : data.goal=requestedGoal
  certificate : ProgramCertificate data

def certifyOriginalProgram (bytes : List UInt8) (limits : Limits) (requestedGoal : ModelMeanGoal) :
    Option (OriginalProgram bytes limits requestedGoal) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok input =>
    match decoded : decodeProgram (normalizeFast input) with
    | none => none
    | some data =>
      if requested : data.goal=requestedGoal then
        some ⟨input,parsed,data,decodeProgram_source decoded,requested,← certifyProgram data⟩
      else none

theorem OriginalProgram.source_binding {bytes limits goal} (certificate : OriginalProgram bytes limits goal) :
    ∃ input,parseBytes bytes limits=.ok input ∧ normalizeFast input=programValue certificate.data :=
  ⟨certificate.parsed,certificate.parsing,certificate.original⟩

theorem OriginalProgram.meaning {bytes limits goal} (certificate : OriginalProgram bytes limits goal) :
    modelMeanMeaning goal := certificate.requested ▸ certificate.certificate.meaning

#print axioms decodeProgram_source
#print axioms meanWitness_complete
#print axioms decodeProgram_complete
#print axioms ProgramCertificate.meaning
#print axioms ProgramCertificate.proof
#print axioms ProgramCertificate.common_conclusion
#print axioms OriginalProgram.source_binding
#print axioms OriginalProgram.meaning
end SciCert.Scientific.ModelMeanSource
