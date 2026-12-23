import NodalOutputs
import FluxProfile

namespace SciCert.Scientific.IntervalOutput
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific SciCert.Scientific.Objects
open SciCert.Scientific.General SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalEnergy
open scoped BigOperators

structure Data where
  dual : List RationalLiteral
  dualUpper : RationalLiteral
  evaluationUpper : RationalLiteral
  outputUpper : RationalLiteral
  primal : FluxProfile.Data
  reported : RationalLiteral
  weights : List RationalLiteral
  deriving DecidableEq

def value (p : Data) : Json := .object [
  ("dual",literalListValue p.dual),("dual_upper",literalValue p.dualUpper),
  ("evaluation_upper",literalValue p.evaluationUpper),("format",.string "scicert-interval-output/0.1"),
  ("output_upper",literalValue p.outputUpper),("primal",FluxProfile.value p.primal),
  ("reported",literalValue p.reported),("weights",literalListValue p.weights)]

def goalValue (p : Data) : Json := .object [
  ("output_upper",literalValue p.outputUpper),("primal",FluxProfile.goalValue p.primal),
  ("reported",literalValue p.reported),("weights",literalListValue p.weights)]

def extract : Json → Option Data
  | .object [("dual",dual),("dual_upper",dualUpper),("evaluation_upper",evaluationUpper),
      ("format",.string "scicert-interval-output/0.1"),("output_upper",outputUpper),("primal",primal),
      ("reported",reported),("weights",weights)] => do
    let dual ← decodeLiteralList dual
    let dualUpper ← decodeLiteral dualUpper
    let evaluationUpper ← decodeLiteral evaluationUpper
    let outputUpper ← decodeLiteral outputUpper
    let primal ← FluxProfile.decode primal
    let reported ← decodeLiteral reported
    let weights ← decodeLiteralList weights
    some ⟨dual,dualUpper,evaluationUpper,outputUpper,primal,reported,weights⟩
  | _ => none

def decode := Graph.checkedDecode extract value (fun _ => True)
theorem decode_source {input p} (accepted : decode input=some p) : input=value p :=
  (Graph.checkedDecode_sound accepted).1
theorem decode_complete (p : Data) : decode (value p)=some p := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [value,extract,literalList_complete,decodeLiteral_complete,FluxProfile.decode_complete]

structure Sized (p : Data) where
  weights_length : p.weights.length=p.primal.cells+1
  dual_length : p.dual.length=p.primal.cells+1
def Sized.weights {p} (s : Sized p) : Vector Rat (p.primal.cells+1) := sourceVector p.weights _ s.weights_length
def Sized.dual {p} (s : Sized p) : Vector Rat (p.primal.cells+1) := sourceVector p.dual _ s.dual_length

structure Certificate (p : Data) where
  sized : Sized p
  primal : FluxProfile.Certificate p.primal
  dual : HomogeneousNodalField primal.geometry
  dual_source : dual.values=sized.dual
  output : DualCertificate primal.material sized.weights dual p.dualUpper.value
  evaluation_nonnegative : 0≤p.evaluationUpper.value
  evaluated : |rationalOutput sized.weights primal.candidate.values-p.reported.value|≤p.evaluationUpper.value
  nonnegative : 0≤p.outputUpper.value
  budget : p.dualUpper.value*p.primal.energyUpper.value+p.evaluationUpper.value≤p.outputUpper.value

def certify (p : Data) : Option (Certificate p) := do
  let primal ← FluxProfile.certify p.primal
  if weightsLength : p.weights.length=p.primal.cells+1 then
    if dualLength : p.dual.length=p.primal.cells+1 then
      let sized : Sized p := ⟨weightsLength,dualLength⟩
      match source : certifyHomogeneousField primal.geometry sized.dual with
      | none => none
      | some dual => do
        let output ← certifyDual primal.material sized.weights dual p.dualUpper.value
        if evaluationNonnegative : 0≤p.evaluationUpper.value then
          if evaluated : |rationalOutput sized.weights primal.candidate.values-p.reported.value|≤p.evaluationUpper.value then
            if nonnegative : 0≤p.outputUpper.value then
              if budget : p.dualUpper.value*p.primal.energyUpper.value+p.evaluationUpper.value≤p.outputUpper.value then
                some ⟨sized,primal,dual,certifyHomogeneousField_source source,output,evaluationNonnegative,evaluated,nonnegative,budget⟩
              else none
            else none
          else none
        else none
    else none
  else none

theorem Certificate.output_sound {p} (certificate : Certificate p) (u : DirichletField certificate.primal.geometry)
    (weak : WeakSolution certificate.primal.material certificate.primal.sized.load u) :
    |nodalOutput certificate.sized.weights u-(p.reported.value : ℝ)|≤(p.outputUpper.value : ℝ) :=
  (certificate.output.output_sound certificate.primal.energy (p.reported.value : ℝ) (p.evaluationUpper.value : ℝ) (by exact_mod_cast certificate.evaluated) u weak).trans
    (by exact_mod_cast certificate.budget)

def Certificate.idealRational {p} (certificate : Certificate p) : Rat :=
  ∑ c,certificate.primal.sized.load.get c*certificate.primal.geometry.length c/2*
    (certificate.dual.values.get c.castSucc+certificate.dual.values.get c.succ)

theorem Certificate.ideal_output {p} (certificate : Certificate p) :
    nodalOutput certificate.sized.weights certificate.primal.existence.field=(certificate.idealRational : ℝ) := by
  rw [← certificate.output.represents,energyPair_symmetric,certificate.primal.existence.weak_solution,
    p1_load_assembly]
  rfl

structure OriginalCertificate (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  source : Data
  original : normalizeFast parsed=value source
  requested : requestedGoal=goalValue source
  certificate : Certificate source

def certifyOriginal (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) :
    Option (OriginalCertificate bytes limits requestedGoal) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok input =>
    match decoded : decode (normalizeFast input) with
    | none => none
    | some source =>
      if requested : requestedGoal=goalValue source then
        let certificate ← certify source
        some ⟨input,parsed,source,decode_source decoded,requested,certificate⟩
      else none

theorem OriginalCertificate.source_binding {bytes limits goal} (root : OriginalCertificate bytes limits goal) :
    parseBytes bytes limits=.ok root.parsed ∧ normalizeFast root.parsed=value root.source ∧ goal=goalValue root.source :=
  ⟨root.parsing,root.original,root.requested⟩

theorem OriginalCertificate.solution_and_output {bytes limits goal} (root : OriginalCertificate bytes limits goal) :
    (∃ u : DirichletField root.certificate.primal.geometry,
      WeakSolution root.certificate.primal.material root.certificate.primal.sized.load u) ∧
    ∀ u : DirichletField root.certificate.primal.geometry,
      WeakSolution root.certificate.primal.material root.certificate.primal.sized.load u →
      |nodalOutput root.certificate.sized.weights u-(root.source.reported.value : ℝ)|≤(root.source.outputUpper.value : ℝ) :=
  ⟨⟨root.certificate.primal.existence.field,root.certificate.primal.existence.weak_solution⟩,
    fun u weak => root.certificate.output_sound u weak⟩

#print axioms decode_source
#print axioms decode_complete
#print axioms Certificate.output_sound
#print axioms Certificate.ideal_output
#print axioms OriginalCertificate.source_binding
#print axioms OriginalCertificate.solution_and_output
end SciCert.Scientific.IntervalOutput
