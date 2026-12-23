import SciCert.Proof.Logic
import SciCert.FEM.SourceWire
import SciCert.FEM.SourceFamilyWire
import SciCert.FEM.SourceIntegralWire
import SciCert.General.SolverSource
import SciCert.Statistics.BoundedIIDSource
import SciCert.Statistics.FEMMeanSource
import SciCert.Statistics.AffineMean
import SciCert.Statistics.UnitMean
import SciCert.Scientific.MeasureCalculation
import SciCert.Statistics.SequentialFamily
import SciCert.Statistics.SequentialPredictable
import SciCert.Statistics.ConformalReport
import SciCert.Statistics.UniformBox
import SciCert.Statistics.MeanReport
import SciCert.Statistics.InputBridge
import SciCert.Statistics.FailureBudget
import SciCert.Statistics.ImportanceEvent
import SciCert.Scientific.TypedFEM
import SciCert.Scientific.UnitFEMMean

namespace SciCert.Proof.Program
open SciCert.Wire
open SciCert.Scientific.Shared

inductive Atom where
  | unitScale (claim : SciCert.Scientific.UnitScale.Claim)
  | unitFEMMean (d : Nat) (claim : SciCert.Scientific.UnitFEMMean.Claim)
  | femTypedIntegral (d : Nat) (claim : SciCert.Scientific.TypedFEM.IntegralClaim)
  | femTypedMean (d : Nat) (claim : SciCert.Scientific.TypedFEM.MeanClaim)
  | femMean (d : Nat) (claim : SciCert.Statistics.FEMMean.Claim)
  | femBoxMean (d : Nat) (claim : SciCert.Statistics.FEMMean.BoxClaim)
  | femIntegral (d : Nat) (claim : SciCert.FEM.Source.Integral.Claim)
  | femFamily (d : Nat) (claim : SciCert.FEM.Source.Family.Claim)
  | femEnergy (d : Nat) (claim : SciCert.FEM.Source.Claim)
  | solver (claim : SciCert.General.LinearSystem.Claim)
  | mean (claim : SciCert.Statistics.BoundedIIDSource.Claim)
  | family (claim : SciCert.General.AffineFamily.Claim)
  | familyMean (claim : SciCert.Statistics.AffineMean.Claim)
  | measure (claim : SciCert.Scientific.MeasureCalculation.Claim)
  | unitMean (claim : SciCert.Statistics.UnitMean.Claim)
  | sequential (claim : SciCert.Statistics.Sequential.Claim)
  | sequentialPredictable (claim : SciCert.Statistics.SequentialPredictable.Claim)
  | sequentialFamily (claim : SciCert.Statistics.SequentialFamily.Claim)
  | conformal (claim : SciCert.Statistics.Conformal.Claim)
  | conformalFamily (claim : SciCert.Statistics.ConformalFamily.Claim)
  | conformalCutoff (claim : SciCert.Statistics.ConformalCutoff.Claim)
  | conformalReport (claim : SciCert.Statistics.ConformalReport.Claim)
  | uniformBoxMean (claim : SciCert.Statistics.UniformBox.Claim)
  | meanReport (claim : SciCert.Statistics.MeanReport.Claim)
  | inputBridge (claim : SciCert.Statistics.InputBridge.Claim)
  | failureBudget (claim : SciCert.Statistics.FailureBudget.Claim)
  | importanceEvent (claim : SciCert.Statistics.ImportanceEvent.Claim)
  deriving DecidableEq

abbrev Formula := Logic.Formula Atom

def atomMeaning : Atom → Unit → Prop
  | .unitScale claim, _ => claim.denotation
  | .unitFEMMean d claim, _ => claim.denotation d
  | .femTypedIntegral d claim, _ => claim.denotation d
  | .femTypedMean d claim, _ => claim.denotation d
  | .femMean d claim, _ => claim.Conditional d
  | .femBoxMean d claim, _ => claim.denotation d
  | .femIntegral d claim, _ => claim.Holds d
  | .femFamily d claim, _ => claim.Holds d
  | .femEnergy d claim, _ => claim.Holds d
  | .solver claim, _ => claim.denotation
  | .mean claim, _ => claim.coverage
  | .family claim, _ => claim.denotation
  | .familyMean claim, _ => claim.denotation
  | .measure claim, _ => claim.denotation
  | .unitMean claim, _ => claim.denotation
  | .sequential claim, _ => claim.Coverage
  | .sequentialPredictable claim, _ => claim.Coverage
  | .sequentialFamily claim, _ => claim.denotation
  | .conformal claim, _ => claim.Coverage
  | .conformalFamily claim, _ => claim.denotation
  | .conformalCutoff claim, _ => claim.denotation
  | .conformalReport claim, _ => claim.denotation
  | .uniformBoxMean claim, _ => claim.denotation
  | .meanReport claim, _ => claim.denotation
  | .inputBridge claim, _ => claim.denotation
  | .failureBudget claim, _ => claim.denotation
  | .importanceEvent claim, _ => claim.denotation

def solverConjunction : List SciCert.General.LinearSystem.Claim → Formula
  | [] => .truth
  | claim::rest => .conjunction (.atom (.solver claim)) (solverConjunction rest)

theorem solverConjunction_get (claims : List SciCert.General.LinearSystem.Claim)
    (proof : Logic.meaning atomMeaning (solverConjunction claims) ()) (k : Fin claims.length) :
    (SciCert.General.AffineFamily.coefficientClaim claims k.val).denotation := by
  induction claims with
  | nil => exact Fin.elim0 k
  | cons first rest ih =>
    rcases k with ⟨n,less⟩
    cases n with
    | zero => exact proof.1
    | succ n => exact ih proof.2 ⟨n,Nat.lt_of_succ_lt_succ less⟩

def femConjunction (d : Nat) : List SciCert.FEM.Source.Claim → Formula
  | [] => .truth
  | claim::rest => .conjunction (.atom (.femEnergy d claim)) (femConjunction d rest)

theorem femConjunction_get (d : Nat) (claims : List SciCert.FEM.Source.Claim)
    (proof : Logic.meaning atomMeaning (femConjunction d claims) ()) (k : Fin claims.length) :
    (SciCert.FEM.Source.Family.coefficientClaim claims k.val).Holds d := by
  induction claims with
  | nil => exact Fin.elim0 k
  | cons first rest ih =>
    rcases k with ⟨n,less⟩
    cases n with
    | zero => exact proof.1
    | succ n => exact ih proof.2 ⟨n,Nat.lt_of_succ_lt_succ less⟩

structure BlobRef where
  digest : String
  bytes : Nat
  media : String
  deriving DecidableEq

structure Blob where
  reference : BlobRef
  content : List UInt8

def blob (inputs : List Blob) (reference : BlobRef) : Option (List UInt8) :=
  ((inputs.find? (fun b => b.reference = reference)).map Blob.content)

structure SolverLeaf (inputs : List Blob) where
  reference : String
  source : BlobRef
  request : BlobRef
  packetBytes : List UInt8
  requestBytes : List UInt8
  limits : Limits
  bits : Nat
  claim : SciCert.General.LinearSystem.Claim
  source_exact : blob inputs source = some packetBytes
  request_exact : blob inputs request = some requestBytes
  certificate : SciCert.General.SolverSource.OriginalCertificate packetBytes requestBytes limits bits claim

structure MeanLeaf (inputs : List Blob) where
  reference : String
  source : BlobRef
  request : BlobRef
  packetBytes : List UInt8
  requestBytes : List UInt8
  limits : Limits
  claim : SciCert.Statistics.BoundedIIDSource.Claim
  source_exact : blob inputs source = some packetBytes
  request_exact : blob inputs request = some requestBytes
  certificate : SciCert.Statistics.BoundedIIDSource.OriginalCertificate packetBytes requestBytes limits claim

structure FEMLeaf (inputs : List Blob) where
  reference : String
  source : BlobRef
  request : BlobRef
  packetBytes : List UInt8
  requestBytes : List UInt8
  limits : Limits
  bits : Nat
  d : Nat
  claim : SciCert.FEM.Source.Claim
  source_exact : blob inputs source = some packetBytes
  request_exact : blob inputs request = some requestBytes
  certificate : SciCert.FEM.Source.Wire.OriginalCertificate packetBytes requestBytes limits bits d claim

inductive Leaf (inputs : List Blob) where
  | femEnergy (view : FEMLeaf inputs)
  | solver (view : SolverLeaf inputs)
  | mean (view : MeanLeaf inputs)

def Leaf.reference {inputs} : Leaf inputs → String
  | .femEnergy v => v.reference
  | .solver v => v.reference | .mean v => v.reference
def Leaf.source {inputs} : Leaf inputs → BlobRef
  | .femEnergy v => v.source
  | .solver v => v.source | .mean v => v.source
def Leaf.request {inputs} : Leaf inputs → BlobRef
  | .femEnergy v => v.request
  | .solver v => v.request | .mean v => v.request
def Leaf.atom {inputs} : Leaf inputs → Atom
  | .femEnergy v => .femEnergy v.d v.claim
  | .solver v => .solver v.claim | .mean v => .mean v.claim

def Leaf.isSolver {inputs} : Leaf inputs → Bool
  | .solver _ => true | .mean _ | .femEnergy _ => false

/-- Exact method discrimination, including all non-solver leaf variants. -/
inductive LeafKind where
  | solver | mean | femEnergy
  deriving DecidableEq

def Leaf.kind {inputs} : Leaf inputs → LeafKind
  | .solver _ => .solver | .mean _ => .mean | .femEnergy _ => .femEnergy

theorem Leaf.sound {inputs} (leaf : Leaf inputs) : atomMeaning leaf.atom () := by
  cases leaf with
  | femEnergy v => exact v.certificate.sound.2
  | solver v => exact v.certificate.sound.2
  | mean v => exact v.certificate.sound.2

inductive Evidence (inputs : List Blob) : Formula → List String → Type where
  | unitScale (claim : SciCert.Scientific.UnitScale.Claim) (witness : SciCert.Scientific.UnitScale.Witness)
      (valid : claim.Valid witness) : Evidence inputs (.atom (.unitScale claim)) []
  | unitFEMMean (d : Nat) (claim : SciCert.Scientific.UnitFEMMean.Claim)
      (energy output : SciCert.Scientific.UnitScale.Witness) (valid : claim.Valid)
      (energyValid : claim.energy.Valid energy) (outputValid : claim.output.Valid output) :
      Evidence inputs (.implication
        (.conjunction (.atom (.femTypedIntegral d claim.base.output)) (.atom (.femBoxMean d claim.base.procedure)))
        (.atom (.unitFEMMean d claim))) []
  | femTypedIntegral (d : Nat) (claim : SciCert.Scientific.TypedFEM.IntegralClaim)
      (valid : claim.Compatible d) :
      Evidence inputs (.implication
        (.conjunction (.atom (.femFamily d claim.base.family)) (.atom (.femIntegral d claim.base)))
        (.atom (.femTypedIntegral d claim))) []
  | femTypedMean (d : Nat) (claim : SciCert.Scientific.TypedFEM.MeanClaim) :
      Evidence inputs (.implication
        (.conjunction (.atom (.femTypedIntegral d claim.output)) (.atom (.femBoxMean d claim.procedure)))
        (.atom (.femTypedMean d claim))) []
  | femMean (d : Nat) (claim : SciCert.Statistics.FEMMean.Claim) (valid : claim.Compatible d) :
      Evidence inputs (.implication (.conjunction (.atom (.femIntegral d claim.output)) (.atom (.mean claim.statistics)))
        (.atom (.femMean d claim))) []
  | femBoxMean (d : Nat) (claim : SciCert.Statistics.FEMMean.BoxClaim) :
      Evidence inputs (.implication (.atom (.femMean d claim.base)) (.atom (.femBoxMean d claim))) []
  | femIntegral (d : Nat) (claim : SciCert.FEM.Source.Integral.Claim)
      (witness : SciCert.FEM.Source.Integral.Witness) (valid : claim.Valid d witness) :
      Evidence inputs (.implication (.atom (.femFamily d claim.family)) (.atom (.femIntegral d claim))) []
  | femFamily (d : Nat) (claim : SciCert.FEM.Source.Family.Claim) (coefficients : List SciCert.FEM.Source.Claim)
      (valid : claim.Compatible coefficients) :
      Evidence inputs (.implication (femConjunction d coefficients) (.atom (.femFamily d claim))) []
  | leaf (certificate : Leaf inputs) : Evidence inputs (.atom certificate.atom) []
  | truth : Evidence inputs .truth []
  | family (claim : SciCert.General.AffineFamily.Claim)
      (claims : List SciCert.General.LinearSystem.Claim)
      (compatible : SciCert.General.AffineFamily.Compatible claim claims) :
      Evidence inputs (.implication (solverConjunction claims) (.atom (.family claim))) []
  | familyMean (claim : SciCert.Statistics.AffineMean.Claim)
      (compatible : SciCert.Statistics.AffineMean.Compatible claim) :
      Evidence inputs (.implication (.conjunction (.atom (.family claim.family)) (.atom (.mean claim.statistics)))
        (.atom (.familyMean claim))) []
  | measure (claim : SciCert.Scientific.MeasureCalculation.Claim)
      (certificate : SciCert.Scientific.MeasureCalculation.Certificate claim) :
      Evidence inputs (.atom (.measure claim)) []
  | unitMean (claim : SciCert.Statistics.UnitMean.Claim)
      (compatible : SciCert.Statistics.UnitMean.Compatible claim) :
      Evidence inputs (.implication (.atom (.familyMean claim.base)) (.atom (.unitMean claim))) []
  | sequential (claim : SciCert.Statistics.Sequential.Claim) (witness : SciCert.Statistics.Sequential.Witness)
      (valid : SciCert.Statistics.Sequential.Valid claim witness) :
      Evidence inputs (.atom (.sequential claim)) []
  | sequentialPredictable (claim : SciCert.Statistics.SequentialPredictable.Claim)
      (valid : SciCert.Statistics.SequentialPredictable.Valid claim) :
      Evidence inputs (.atom (.sequentialPredictable claim)) []
  | sequentialFamily (claim : SciCert.Statistics.SequentialFamily.Claim)
      (compatible : SciCert.Statistics.SequentialFamily.Compatible claim) :
      Evidence inputs (.implication (.conjunction (.atom (.family claim.family)) (.atom (.sequential claim.procedure)))
        (.atom (.sequentialFamily claim))) []

  | conformal (claim : SciCert.Statistics.Conformal.Claim) (valid : SciCert.Statistics.Conformal.Valid claim) :
      Evidence inputs (.atom (.conformal claim)) []
  | conformalCutoff (claim : SciCert.Statistics.ConformalCutoff.Claim)
      (valid : SciCert.Statistics.ConformalCutoff.Valid claim) :
      Evidence inputs (.atom (.conformalCutoff claim)) []
  | conformalFamily (claim : SciCert.Statistics.ConformalFamily.Claim)
      (compatible : SciCert.Statistics.ConformalFamily.Compatible claim) :
      Evidence inputs (.implication (.conjunction (.atom (.family claim.family)) (.atom (.conformal claim.procedure)))
        (.atom (.conformalFamily claim))) []
  | conformalReport (claim : SciCert.Statistics.ConformalReport.Claim)
      (compatible : SciCert.Statistics.ConformalReport.Compatible claim) :
      Evidence inputs (.implication (.conjunction (.atom (.conformalFamily claim.prediction)) (.atom (.conformalCutoff claim.cutoff)))
        (.atom (.conformalReport claim))) []
  | uniformBoxMean (claim : SciCert.Statistics.UniformBox.Claim)
      (valid : claim.base.family.model.Valid) :
      Evidence inputs (.implication (.atom (.familyMean claim.base)) (.atom (.uniformBoxMean claim))) []
  | meanReport (claim : SciCert.Statistics.MeanReport.Claim)
      (valid : SciCert.Statistics.MeanReport.Valid claim) :
      Evidence inputs (.implication (.atom (.uniformBoxMean claim.procedure)) (.atom (.meanReport claim))) []
  | inputBridge (claim : SciCert.Statistics.InputBridge.Claim)
      (valid : SciCert.Statistics.InputBridge.Valid claim) :
      Evidence inputs (.implication (.atom (.meanReport claim.report)) (.atom (.inputBridge claim))) []

  | failureBudget (claim : SciCert.Statistics.FailureBudget.Claim)
      (valid : SciCert.Statistics.FailureBudget.Valid claim) :
      Evidence inputs (.implication (.atom (.inputBridge claim.bridge)) (.atom (.failureBudget claim))) []
  | importanceEvent (claim : SciCert.Statistics.ImportanceEvent.Claim) (degree : Nat)
      (valid : SciCert.Statistics.ImportanceEvent.Valid claim degree) :
      Evidence inputs (.implication (.atom (.family claim.family)) (.atom (.importanceEvent claim))) []

structure Declaration where
  reference : String
  claim : Formula
  deriving DecidableEq

def assumption (declarations : List Declaration) (id : String) : Formula :=
  ((declarations.find? (fun d => d.reference = id)).map Declaration.claim).getD .falsity

def registry (declarations : List Declaration) (inputs : List Blob) : Logic.Registry Atom Unit String where
  atomMeaning := atomMeaning
  assumption := assumption declarations
  Evidence := Evidence inputs
  evidence_sound := by
    intro claim ids evidence world _
    cases evidence with
    | unitScale claim witness valid => cases world;exact claim.sound witness valid
    | unitFEMMean d claim energy output valid energyValid outputValid =>
      cases world
      intro antecedent
      exact claim.compose valid (claim.energy.sound energy energyValid) (claim.output.sound output outputValid)
        (claim.base.compose antecedent.1 antecedent.2)
    | femTypedIntegral d claim valid =>
      cases world
      intro antecedent
      exact claim.compose valid antecedent.1 antecedent.2
    | femTypedMean d claim =>
      cases world
      intro antecedent
      exact claim.compose antecedent.1 antecedent.2
    | femMean d claim valid =>
      cases world
      intro antecedent
      exact claim.conditional valid antecedent.1 antecedent.2
    | femBoxMean d claim =>
      cases world
      intro antecedent
      exact claim.compose antecedent
    | femIntegral d claim witness valid =>
      cases world
      intro antecedent
      exact claim.compose witness valid antecedent
    | femFamily d claim coefficients valid =>
      cases world
      intro antecedent
      exact SciCert.FEM.Source.Family.Claim.from_coefficients claim coefficients valid
        (femConjunction_get d coefficients antecedent)
    | leaf certificate => cases world; exact certificate.sound
    | truth => trivial
    | family claim claims compatible =>
      cases world
      intro antecedent
      exact SciCert.General.AffineFamily.compatible_sound claim claims compatible
        (solverConjunction_get claims antecedent)
    | familyMean claim compatible =>
      cases world
      intro antecedent
      exact SciCert.Statistics.AffineMean.compose claim compatible antecedent.1 antecedent.2
    | measure claim certificate => cases world; exact certificate.sound
    | unitMean claim compatible =>
      cases world
      intro antecedent
      exact SciCert.Statistics.UnitMean.compose claim compatible antecedent
    | sequential claim witness valid => cases world; exact SciCert.Statistics.Sequential.coverage claim witness valid
    | sequentialPredictable claim valid =>
      cases world; exact SciCert.Statistics.SequentialPredictable.coverage claim valid
    | sequentialFamily claim compatible =>
      cases world
      intro antecedent
      exact SciCert.Statistics.SequentialFamily.compose claim compatible antecedent.1 antecedent.2

    | conformal claim valid => cases world; exact SciCert.Statistics.Conformal.coverage claim valid
    | conformalCutoff claim valid => cases world; exact SciCert.Statistics.ConformalCutoff.sound claim valid
    | conformalFamily claim compatible =>
      cases world
      intro antecedent
      exact SciCert.Statistics.ConformalFamily.compose claim compatible antecedent.1 antecedent.2
    | conformalReport claim compatible =>
      cases world
      intro antecedent
      exact SciCert.Statistics.ConformalReport.compose claim compatible antecedent.1 antecedent.2
    | uniformBoxMean claim valid =>
      cases world
      intro antecedent
      exact SciCert.Statistics.UniformBox.compose claim valid antecedent
    | meanReport claim valid =>
      cases world
      intro antecedent
      exact SciCert.Statistics.MeanReport.compose claim valid antecedent
    | inputBridge claim valid =>
      cases world
      intro antecedent
      exact SciCert.Statistics.InputBridge.compose claim valid antecedent

    | failureBudget claim valid =>
      cases world
      intro antecedent
      exact SciCert.Statistics.FailureBudget.compose claim valid antecedent
    | importanceEvent claim degree valid =>
      cases world
      intro antecedent
      exact SciCert.Statistics.ImportanceEvent.compose claim degree valid antecedent

inductive Rule where
  | unitScale (witness : SciCert.Scientific.UnitScale.Witness)
  | unitFEMMean (output procedure : String) (energyWitness outputWitness : SciCert.Scientific.UnitScale.Witness)
  | femTypedIntegral (family output : String)
  | femTypedMean (output procedure : String)
  | femMean (output statistics : String)
  | femBoxMean (source : String)
  | femIntegral (family : String) (witness : SciCert.FEM.Source.Integral.Witness)
  | femFamily (coefficients : List String)
  | femEnergy (source request : BlobRef)
  | solver (source request : BlobRef)
  | mean (source request : BlobRef)
  | assume (id : String)
  | conjunction (first second : String)
  | left (source : String)
  | right (source : String)
  | apply (implication argument : String)
  | introduce (id source : String)
  | cut (id source replacement : String)
  | validate (source check : String)
  | falseElim (source : String)
  | truth
  | family (coefficients : List String)
  | familyMean (family mean : String)
  | measure
  | unitMean (source : String)
  | sequential (witness : SciCert.Statistics.Sequential.Witness)
  | sequentialPredictable
  | sequentialFamily (family procedure : String)
  | conformal
  | conformalCutoff
  | conformalFamily (family procedure : String)
  | conformalReport (prediction cutoff : String)
  | uniformBoxMean (source : String)
  | meanReport (source : String)
  | inputBridge (source : String)
  | failureBudget (source : String)
  | importanceEvent (family : String) (degree : Nat)
  deriving DecidableEq

def Rule.premises : Rule → List String
  | .unitFEMMean a b _ _ => [a,b]
  | .femTypedIntegral a b | .femTypedMean a b => [a,b]
  | .conjunction a b | .apply a b | .validate a b | .familyMean a b | .sequentialFamily a b | .conformalFamily a b | .conformalReport a b | .femMean a b => [a,b]
  | .family coefficients | .femFamily coefficients => coefficients
  | .importanceEvent source _ | .femIntegral source _ => [source]
  | .left a | .right a | .introduce _ a | .falseElim a | .unitMean a | .uniformBoxMean a | .meanReport a | .inputBridge a | .failureBudget a | .femBoxMean a => [a]
  | .cut _ a b => [a,b]
  | _ => []

def Rule.declarations : Rule → List String
  | .assume a | .introduce a _ | .cut a _ _ => [a]
  | _ => []

structure Node where
  reference : String
  claim : Formula
  rule : Rule
  deriving DecidableEq

structure Selected where
  declarations : List Declaration
  nodes : List Node
  root : String
  deriving DecidableEq

structure Request where
  source : String
  index : Nat
  reference : String
  claim : Formula
  assumptions : List String
  deriving DecidableEq

structure BuiltNode (declarations : List Declaration) (inputs : List Blob) where
  reference : String
  claim : Formula
  assumptions : List String
  proof : Logic.ProofDAG (registry declarations inputs) claim assumptions

def findNode {declarations inputs} (nodes : List (BuiltNode declarations inputs)) (reference : String) :=
  nodes.find? (fun n => n.reference = reference)

structure SolverNode (declarations : List Declaration) (inputs : List Blob) where
  claim : SciCert.General.LinearSystem.Claim
  assumptions : List String
  proof : Logic.ProofDAG (registry declarations inputs) (.atom (.solver claim)) assumptions

def solverNodes {declarations inputs} (previous : List (BuiltNode declarations inputs)) :
    List String → Option (List (SolverNode declarations inputs))
  | [] => some []
  | reference::rest => do
    let node ← findNode previous reference
    match shape : node.claim with
    | .atom (.solver claim) => some (⟨claim,node.assumptions,shape ▸ node.proof⟩ :: (← solverNodes previous rest))
    | _ => none

def solverProof {declarations inputs} : (nodes : List (SolverNode declarations inputs)) →
    (ids : List String) × Logic.ProofDAG (registry declarations inputs)
      (solverConjunction (nodes.map SolverNode.claim)) ids
  | [] => ⟨[],Logic.ProofDAG.registered .truth⟩
  | node::rest =>
    let tail := solverProof rest
    ⟨_,Logic.ProofDAG.conjunction node.proof tail.2⟩

structure FEMNode (d : Nat) (declarations : List Declaration) (inputs : List Blob) where
  claim : SciCert.FEM.Source.Claim
  assumptions : List String
  proof : Logic.ProofDAG (registry declarations inputs) (.atom (.femEnergy d claim)) assumptions

def femNodes (d : Nat) {declarations inputs} (previous : List (BuiltNode declarations inputs)) :
    List String → Option (List (FEMNode d declarations inputs))
  | [] => some []
  | reference::rest => do
    let node ← findNode previous reference
    match shape : node.claim with
    | .atom (.femEnergy dimension claim) =>
      if same : dimension=d then
        some (⟨claim,node.assumptions,by
          have actual : Logic.ProofDAG (registry declarations inputs)
              (.atom (.femEnergy dimension claim)) node.assumptions := shape ▸ node.proof
          simpa only [same] using actual⟩ :: (← femNodes d previous rest))
      else none
    | _ => none

def femProof (d : Nat) {declarations inputs} : (nodes : List (FEMNode d declarations inputs)) →
    (ids : List String) × Logic.ProofDAG (registry declarations inputs)
      (femConjunction d (nodes.map FEMNode.claim)) ids
  | [] => ⟨[],Logic.ProofDAG.registered .truth⟩
  | node::rest =>
    let tail := femProof d rest
    ⟨_,Logic.ProofDAG.conjunction node.proof tail.2⟩

def buildRule (declarations : List Declaration) (inputs : List Blob) (leaves : List (Leaf inputs))
    (previous : List (BuiltNode declarations inputs)) (node : Node) :
    Option ((ids : List String) × Logic.ProofDAG (registry declarations inputs) node.claim ids) := do
  match node.rule with
  | .unitScale witness =>
    match node.claim with
    | .atom (.unitScale claim) =>
      if valid : claim.Valid witness then
        some ⟨[],Logic.ProofDAG.registered (Evidence.unitScale claim witness valid)⟩
      else none
    | _ => none
  | .unitFEMMean output procedure energyWitness outputWitness =>
    let first ← findNode previous output
    let second ← findNode previous procedure
    match node.claim with
    | .atom (.unitFEMMean d claim) =>
      if a : first.claim=.atom (.femTypedIntegral d claim.base.output) then
        if b : second.claim=.atom (.femBoxMean d claim.base.procedure) then
          if valid : claim.Valid then
            if energyValid : claim.energy.Valid energyWitness then
              if outputValid : claim.output.Valid outputWitness then
                let transfer : Logic.ProofDAG (registry declarations inputs)
                    (.implication
                      (.conjunction (.atom (.femTypedIntegral d claim.base.output)) (.atom (.femBoxMean d claim.base.procedure)))
                      (.atom (.unitFEMMean d claim))) [] :=
                  Logic.ProofDAG.registered (Evidence.unitFEMMean d claim energyWitness outputWitness valid energyValid outputValid)
                some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
              else none
            else none
          else none
        else none
      else none
    | _ => none
  | .femTypedIntegral family output =>
    let first ← findNode previous family
    let second ← findNode previous output
    match node.claim with
    | .atom (.femTypedIntegral d claim) =>
      if a : first.claim=.atom (.femFamily d claim.base.family) then
        if b : second.claim=.atom (.femIntegral d claim.base) then
          if valid : claim.Compatible d then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication
                  (.conjunction (.atom (.femFamily d claim.base.family)) (.atom (.femIntegral d claim.base)))
                  (.atom (.femTypedIntegral d claim))) [] :=
              Logic.ProofDAG.registered (Evidence.femTypedIntegral d claim valid)
            some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .femTypedMean output procedure =>
    let first ← findNode previous output
    let second ← findNode previous procedure
    match node.claim with
    | .atom (.femTypedMean d claim) =>
      if a : first.claim=.atom (.femTypedIntegral d claim.output) then
        if b : second.claim=.atom (.femBoxMean d claim.procedure) then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication
                (.conjunction (.atom (.femTypedIntegral d claim.output)) (.atom (.femBoxMean d claim.procedure)))
                (.atom (.femTypedMean d claim))) [] :=
            Logic.ProofDAG.registered (Evidence.femTypedMean d claim)
          some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
        else none
      else none
    | _ => none
  | .importanceEvent source degree =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.importanceEvent claim) =>
      if same : premise.claim = .atom (.family claim.family) then
        if valid : SciCert.Statistics.ImportanceEvent.Valid claim degree then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.family claim.family)) (.atom (.importanceEvent claim))) [] :=
            Logic.ProofDAG.registered (Evidence.importanceEvent claim degree valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .failureBudget source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.failureBudget claim) =>
      if same : premise.claim = .atom (.inputBridge claim.bridge) then
        if valid : SciCert.Statistics.FailureBudget.Valid claim then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.inputBridge claim.bridge)) (.atom (.failureBudget claim))) [] :=
            Logic.ProofDAG.registered (Evidence.failureBudget claim valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .inputBridge source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.inputBridge claim) =>
      if same : premise.claim = .atom (.meanReport claim.report) then
        if valid : SciCert.Statistics.InputBridge.Valid claim then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.meanReport claim.report)) (.atom (.inputBridge claim))) [] :=
            Logic.ProofDAG.registered (Evidence.inputBridge claim valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .meanReport source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.meanReport claim) =>
      if same : premise.claim = .atom (.uniformBoxMean claim.procedure) then
        if valid : SciCert.Statistics.MeanReport.Valid claim then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.uniformBoxMean claim.procedure)) (.atom (.meanReport claim))) [] :=
            Logic.ProofDAG.registered (Evidence.meanReport claim valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .uniformBoxMean source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.uniformBoxMean claim) =>
      if same : premise.claim = .atom (.familyMean claim.base) then
        if valid : claim.base.family.model.Valid then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.familyMean claim.base)) (.atom (.uniformBoxMean claim))) [] :=
            Logic.ProofDAG.registered (Evidence.uniformBoxMean claim valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .conformal =>
    match node.claim with
    | .atom (.conformal claim) =>
      if valid : SciCert.Statistics.Conformal.Valid claim then
        some ⟨[],Logic.ProofDAG.registered (Evidence.conformal claim valid)⟩
      else none
    | _ => none
  | .conformalCutoff =>
    match node.claim with
    | .atom (.conformalCutoff claim) =>
      if valid : SciCert.Statistics.ConformalCutoff.Valid claim then
        some ⟨[],Logic.ProofDAG.registered (Evidence.conformalCutoff claim valid)⟩
      else none
    | _ => none
  | .conformalFamily firstRef secondRef =>
    let first ← findNode previous firstRef
    let second ← findNode previous secondRef
    match node.claim with
    | .atom (.conformalFamily claim) =>
      if a : first.claim = .atom (.family claim.family) then
        if b : second.claim = .atom (.conformal claim.procedure) then
          if compatible : SciCert.Statistics.ConformalFamily.Compatible claim then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication (.conjunction (.atom (.family claim.family)) (.atom (.conformal claim.procedure)))
                  (.atom (.conformalFamily claim))) [] := Logic.ProofDAG.registered (Evidence.conformalFamily claim compatible)
            some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .conformalReport firstRef secondRef =>
    let first ← findNode previous firstRef
    let second ← findNode previous secondRef
    match node.claim with
    | .atom (.conformalReport claim) =>
      if a : first.claim = .atom (.conformalFamily claim.prediction) then
        if b : second.claim = .atom (.conformalCutoff claim.cutoff) then
          if compatible : SciCert.Statistics.ConformalReport.Compatible claim then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication (.conjunction (.atom (.conformalFamily claim.prediction)) (.atom (.conformalCutoff claim.cutoff)))
                  (.atom (.conformalReport claim))) [] := Logic.ProofDAG.registered (Evidence.conformalReport claim compatible)
            some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .sequential witness =>
    match node.claim with
    | .atom (.sequential claim) =>
      if valid : SciCert.Statistics.Sequential.Valid claim witness then
        some ⟨[],Logic.ProofDAG.registered (Evidence.sequential claim witness valid)⟩
      else none
    | _ => none
  | .sequentialPredictable =>
    match node.claim with
    | .atom (.sequentialPredictable claim) =>
      if valid : SciCert.Statistics.SequentialPredictable.Valid claim then
        some ⟨[],Logic.ProofDAG.registered (Evidence.sequentialPredictable claim valid)⟩
      else none
    | _ => none
  | .sequentialFamily family procedure =>
    let first ← findNode previous family
    let second ← findNode previous procedure
    match node.claim with
    | .atom (.sequentialFamily claim) =>
      if a : first.claim = .atom (.family claim.family) then
        if b : second.claim = .atom (.sequential claim.procedure) then
          if compatible : SciCert.Statistics.SequentialFamily.Compatible claim then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication (.conjunction (.atom (.family claim.family)) (.atom (.sequential claim.procedure)))
                  (.atom (.sequentialFamily claim))) [] :=
              Logic.ProofDAG.registered (Evidence.sequentialFamily claim compatible)
            some ⟨_,Logic.ProofDAG.apply transfer
              (Logic.ProofDAG.conjunction (a ▸ first.proof) (b ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .measure =>
    match node.claim with
    | .atom (.measure claim) =>
      let certificate ← SciCert.Scientific.MeasureCalculation.check claim
      some ⟨[],Logic.ProofDAG.registered (Evidence.measure claim certificate)⟩
    | _ => none
  | .unitMean source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.unitMean claim) =>
      if same : premise.claim = .atom (.familyMean claim.base) then
        if compatible : SciCert.Statistics.UnitMean.Compatible claim then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.familyMean claim.base)) (.atom (.unitMean claim))) [] :=
            Logic.ProofDAG.registered (Evidence.unitMean claim compatible)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .femMean output statistics =>
    let first ← findNode previous output
    let second ← findNode previous statistics
    match node.claim with
    | .atom (.femMean d claim) =>
      if outputExact : first.claim = .atom (.femIntegral d claim.output) then
        if statisticsExact : second.claim = .atom (.mean claim.statistics) then
          if valid : claim.Compatible d then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication (.conjunction (.atom (.femIntegral d claim.output)) (.atom (.mean claim.statistics)))
                  (.atom (.femMean d claim))) [] := Logic.ProofDAG.registered (Evidence.femMean d claim valid)
            some ⟨_,Logic.ProofDAG.apply transfer (Logic.ProofDAG.conjunction
              (outputExact ▸ first.proof) (statisticsExact ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .femBoxMean source =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.femBoxMean d claim) =>
      if same : premise.claim = .atom (.femMean d claim.base) then
        let transfer : Logic.ProofDAG (registry declarations inputs)
            (.implication (.atom (.femMean d claim.base)) (.atom (.femBoxMean d claim))) [] :=
          Logic.ProofDAG.registered (Evidence.femBoxMean d claim)
        some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
      else none
    | _ => none
  | .femIntegral source witness =>
    let premise ← findNode previous source
    match node.claim with
    | .atom (.femIntegral d claim) =>
      if same : premise.claim = .atom (.femFamily d claim.family) then
        if valid : claim.Valid d witness then
          let transfer : Logic.ProofDAG (registry declarations inputs)
              (.implication (.atom (.femFamily d claim.family)) (.atom (.femIntegral d claim))) [] :=
            Logic.ProofDAG.registered (Evidence.femIntegral d claim witness valid)
          some ⟨_,Logic.ProofDAG.apply transfer (same ▸ premise.proof)⟩
        else none
      else none
    | _ => none
  | .femFamily coefficients =>
    match node.claim with
    | .atom (.femFamily d claim) =>
      let nodes ← femNodes d previous coefficients
      if compatible : claim.Compatible (nodes.map FEMNode.claim) then
        let transfer : Logic.ProofDAG (registry declarations inputs)
            (.implication (femConjunction d (nodes.map FEMNode.claim)) (.atom (.femFamily d claim))) [] :=
          Logic.ProofDAG.registered (Evidence.femFamily d claim _ compatible)
        some ⟨_,Logic.ProofDAG.apply transfer (femProof d nodes).2⟩
      else none
    | _ => none
  | .family coefficients =>
    let nodes ← solverNodes previous coefficients
    match shape : node.claim with
    | .atom (.family claim) =>
      if compatible : SciCert.General.AffineFamily.Compatible claim (nodes.map SolverNode.claim) then
        let transfer : Logic.ProofDAG (registry declarations inputs)
            (.implication (solverConjunction (nodes.map SolverNode.claim)) (.atom (.family claim))) [] :=
          Logic.ProofDAG.registered (Evidence.family claim _ compatible)
        some ⟨_,Logic.ProofDAG.apply
          transfer (solverProof nodes).2⟩
      else none
    | _ => none
  | .familyMean family mean =>
    let first ← findNode previous family
    let second ← findNode previous mean
    match shape : node.claim with
    | .atom (.familyMean claim) =>
      if firstExact : first.claim = .atom (.family claim.family) then
        if secondExact : second.claim = .atom (.mean claim.statistics) then
          if compatible : SciCert.Statistics.AffineMean.Compatible claim then
            let transfer : Logic.ProofDAG (registry declarations inputs)
                (.implication (.conjunction (.atom (.family claim.family)) (.atom (.mean claim.statistics)))
                  (.atom (.familyMean claim))) [] :=
              Logic.ProofDAG.registered (Evidence.familyMean claim compatible)
            some ⟨_,Logic.ProofDAG.apply
              transfer
              (Logic.ProofDAG.conjunction (firstExact ▸ first.proof) (secondExact ▸ second.proof))⟩
          else none
        else none
      else none
    | _ => none
  | .solver source request | .mean source request | .femEnergy source request =>
    let leaf ← leaves.find? (fun l => l.reference = node.reference)
    if same_source : leaf.source = source ∧ leaf.request = request then
      if same : node.claim = .atom leaf.atom then
        let kind : LeafKind := match node.rule with
          | .solver _ _ => .solver | .mean _ _ => .mean | _ => .femEnergy
        if leaf.kind = kind then
          some ⟨[], same.symm ▸ Logic.ProofDAG.registered (.leaf leaf)⟩
        else none
      else none
    else none
  | .assume id =>
    let _ ← declarations.find? (fun d => d.reference = id)
    if same : node.claim = assumption declarations id then
      some ⟨[id],same.symm ▸ Logic.ProofDAG.assumption id⟩ else none
  | .truth => if same : node.claim = .truth then
      some ⟨[],same.symm ▸ Logic.ProofDAG.registered .truth⟩ else none
  | .conjunction first second =>
    let a ← findNode previous first
    let b ← findNode previous second
    if same : node.claim = .conjunction a.claim b.claim then
      some ⟨_,same.symm ▸ Logic.ProofDAG.conjunction a.proof b.proof⟩ else none
  | .left source =>
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction p _ => if same : node.claim = p then
        some ⟨_,same.symm ▸ Logic.ProofDAG.left (shape ▸ a.proof)⟩ else none
    | _ => none
  | .right source =>
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction _ q => if same : node.claim = q then
        some ⟨_,same.symm ▸ Logic.ProofDAG.right (shape ▸ a.proof)⟩ else none
    | _ => none
  | .apply implication argument =>
    let a ← findNode previous implication
    let b ← findNode previous argument
    if same : a.claim = .implication b.claim node.claim then
      some ⟨_,Logic.ProofDAG.apply (same ▸ a.proof) b.proof⟩ else none
  | .introduce id source =>
    let _ ← declarations.find? (fun d => d.reference = id)
    let a ← findNode previous source
    if same : node.claim = .implication (assumption declarations id) a.claim then
      some ⟨_,same.symm ▸ Logic.ProofDAG.introduce id a.proof⟩ else none
  | .cut id source replacement =>
    let _ ← declarations.find? (fun d => d.reference = id)
    let a ← findNode previous source
    let b ← findNode previous replacement
    if same : node.claim = a.claim then
      if exact : b.claim = assumption declarations id then
        some ⟨_,same.symm ▸ Logic.ProofDAG.cut id a.proof (exact ▸ b.proof)⟩ else none
    else none
  | .validate source check =>
    let a ← findNode previous source
    let b ← findNode previous check
    if same : node.claim = a.claim then
      some ⟨_,same.symm ▸ Logic.ProofDAG.validate a.proof b.proof⟩ else none
  | .falseElim source =>
    let a ← findNode previous source
    if same : a.claim = .falsity then
      some ⟨_,Logic.ProofDAG.falseElim (same ▸ a.proof)⟩ else none

def buildNodes (declarations : List Declaration) (inputs : List Blob) (leaves : List (Leaf inputs)) :
    List Node → List (BuiltNode declarations inputs) → Option (List (BuiltNode declarations inputs))
  | [],previous => some previous
  | node::rest,previous => do
    let proof ← buildRule declarations inputs leaves previous node
    buildNodes declarations inputs leaves rest (previous ++ [⟨node.reference,node.claim,proof.1,proof.2⟩])

structure Checked (selected : Selected) (request : Request) (inputs : List Blob) where
  node : BuiltNode selected.declarations inputs
  exact_reference : node.reference = request.reference
  exact_claim : node.claim = request.claim
  effects : ∀ id, id ∈ node.assumptions ↔ id ∈ request.assumptions

def certify (selected : Selected) (request : Request) (inputs : List Blob) (leaves : List (Leaf inputs)) :
    Option (Checked selected request inputs) := do
  let nodes ← buildNodes selected.declarations inputs leaves selected.nodes []
  let node ← findNode nodes selected.root
  if reference : node.reference = request.reference then
    if claim : node.claim = request.claim then
      if effects : List.Perm node.assumptions request.assumptions then
        some ⟨node,reference,claim,fun id => effects.mem_iff⟩
      else none
    else none
  else none

theorem Checked.sound {selected request inputs} (checked : Checked selected request inputs) :
    Logic.holds atomMeaning (assumption selected.declarations) request.assumptions () →
      Logic.meaning atomMeaning request.claim () := by
  intro holds
  have actual := checked.node.proof.sound () (fun id member => holds id ((checked.effects id).mp member))
  exact checked.exact_claim ▸ actual

#print axioms femConjunction_get
#print axioms Leaf.sound
#print axioms Checked.sound
end SciCert.Proof.Program
