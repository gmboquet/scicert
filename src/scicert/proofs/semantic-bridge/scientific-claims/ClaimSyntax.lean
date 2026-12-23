import ObjectPackets

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects

inductive Symbol where
  | matrixStable | vectorError | qoiError | pointwiseEnclosure | expLower
  | meanCoverage | physicalMeanCoverage | meanDiscrepancy | falseAcceptance
  | parameterNonempty | parameterInClass | coverageMembership
  | eventFailure | jointFailure | eventInclusion
  deriving DecidableEq, Repr

def Symbol.name : Symbol → String
  | .matrixStable => "matrix_stable/v1"
  | .vectorError => "vector_error/v1"
  | .qoiError => "qoi_error/v1"
  | .pointwiseEnclosure => "pointwise_enclosure/v1"
  | .expLower => "exp_lower/v1"
  | .meanCoverage => "mean_coverage/v1"
  | .physicalMeanCoverage => "physical_mean_coverage/v1"
  | .meanDiscrepancy => "mean_discrepancy/v1"
  | .falseAcceptance => "false_acceptance_upper/v1"
  | .parameterNonempty => "parameter_class_nonempty/v1"
  | .parameterInClass => "parameter_in_class/v1"
  | .coverageMembership => "coverage_membership/v1"
  | .eventFailure => "event_failure_upper/v1"
  | .jointFailure => "joint_event_failure_upper/v1"
  | .eventInclusion => "event_inclusion/v1"

def symbols : List Symbol := [.matrixStable,.vectorError,.qoiError,.pointwiseEnclosure,.expLower,
  .meanCoverage,.physicalMeanCoverage,.meanDiscrepancy,.falseAcceptance,.parameterNonempty,
  .parameterInClass,.coverageMembership,.eventFailure,.jointFailure,.eventInclusion]

def decodeSymbol (name : String) : Option Symbol := symbols.find? (fun s => s.name == name)

inductive Argument where
  | object (reference : Graph.Ref)
  | term (input : Json)
  deriving DecidableEq

def argumentValue : Argument → Json
  | .object ref => .object [("tag",.string "object"),("value",Graph.refValue ref)]
  | .term input => .object [("tag",.string "term"),("value",input)]

def ArgumentValid : Argument → Prop
  | .object ref => Graph.RefValid ref
  | .term _ => True
instance (arg : Argument) : Decidable (ArgumentValid arg) := by cases arg <;> simp only [ArgumentValid] <;> infer_instance

def extractArgument : Json → Option Argument
  | .object [("tag",.string "object"),("value",value)] => Argument.object <$> Graph.decodeRef value
  | .object [("tag",.string "term"),("value",value)] => some (.term value)
  | _ => none
def decodeArgument := Graph.checkedDecode extractArgument argumentValue ArgumentValid

inductive Expected where
  | object (kind : String)
  | quantity | natural | vector
  deriving DecidableEq

def signature : Symbol → Nat → List Expected
  | .matrixStable,_ => [.object "matrix",.quantity]
  | .vectorError,_ => [.object "model",.object "vector",.object "vector",.quantity]
  | .qoiError,_ => [.object "model",.object "vector",.object "vector",.natural,.quantity]
  | .pointwiseEnclosure,_ => [.object "model",.object "vector",.quantity]
  | .expLower,_ => [.quantity,.quantity]
  | .meanCoverage,_ => [.object "experiment",.object "procedure"]
  | .physicalMeanCoverage,_ => [.object "procedure",.object "physical-target",.quantity]
  | .meanDiscrepancy,_ => [.object "model",.object "physical-target",.quantity]
  | .falseAcceptance,_ => [.object "certificate",.quantity,.quantity]
  | .parameterNonempty,_ => [.object "experiment"]
  | .parameterInClass,_ => [.object "experiment",.quantity]
  | .coverageMembership,_ => [.object "experiment",.object "procedure",.quantity,.vector]
  | .eventFailure,_ => [.object "event",.quantity]
  | .jointFailure,n => List.replicate (n-1) (.object "event") ++ [.quantity]
  | .eventInclusion,_ => [.object "event",.object "event"]

def argumentShape : Expected → Argument → Bool
  | .object kind,.object ref => ref.kind == kind
  | .quantity,.term _ | .natural,.term _ | .vector,.term _ => true
  | _,_ => false

def SignatureValid (symbol : Symbol) (args : List Argument) : Prop :=
  (symbol = .jointFailure → 2 ≤ args.length) ∧
  args.length = (signature symbol args.length).length ∧
  ((signature symbol args.length).zip args).all (fun p => argumentShape p.1 p.2) = true ∧
  ∀ arg ∈ args,ArgumentValid arg
instance (symbol : Symbol) (args : List Argument) : Decidable (SignatureValid symbol args) := by
  unfold SignatureValid; infer_instance

/- This is syntax only. Term typing, payload contexts, refinement and actual
   mathematical meaning are separate; a recognized symbol is not evidence. -/
inductive RawProposition where
  | truth | falsity
  | atom (symbol : Symbol) (args : List Argument)
  | conjunction (items : List RawProposition)
  | disjunction (items : List RawProposition)
  | implication (premise conclusion : RawProposition)
  | universal (binder : Binder) (body : RawProposition)
  | existential (binder : Binder) (body : RawProposition)
def propositionValue : RawProposition → Json
  | .truth => .object [("tag",.string "true")]
  | .falsity => .object [("tag",.string "false")]
  | .atom s args => .object [("args",.array (args.map argumentValue)),("symbol",.string s.name),("tag",.string "predicate")]
  | .conjunction items => .object [("items",.array (items.map propositionValue)),("tag",.string "and")]
  | .disjunction items => .object [("items",.array (items.map propositionValue)),("tag",.string "or")]
  | .implication a b => .object [("conclusion",propositionValue b),("premise",propositionValue a),("tag",.string "implies")]
  | .universal b p => .object [("binder",binderValue b),("body",propositionValue p),("tag",.string "forall")]
  | .existential b p => .object [("binder",binderValue b),("body",propositionValue p),("tag",.string "exists")]

def rawValid : RawProposition → Bool
  | .truth | .falsity => true
  | .atom s args => decide (SignatureValid s args)
  | .conjunction items | .disjunction items => decide (2 ≤ items.length) && items.attach.all (fun p => rawValid p.val)
  | .implication a b => rawValid a && rawValid b
  | .universal b p | .existential b p => decide (BinderValid b) && rawValid p
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem p.property; omega)

def extractProposition : Nat → Json → Option RawProposition
  | 0,_ => none
  | _+1,.object [("tag",.string "true")] => some .truth
  | _+1,.object [("tag",.string "false")] => some .falsity
  | _+1,.object [("args",.array args),("symbol",.string s),("tag",.string "predicate")] => do
    let symbol ← decodeSymbol s
    let args ← args.mapM decodeArgument
    if SignatureValid symbol args then some (.atom symbol args) else none
  | fuel+1,.object [("items",.array items),("tag",.string "and")] =>
    RawProposition.conjunction <$> items.mapM (extractProposition fuel)
  | fuel+1,.object [("items",.array items),("tag",.string "or")] =>
    RawProposition.disjunction <$> items.mapM (extractProposition fuel)
  | fuel+1,.object [("conclusion",b),("premise",a),("tag",.string "implies")] => do
    let a ← extractProposition fuel a
    let b ← extractProposition fuel b
    some (.implication a b)
  | fuel+1,.object [("binder",b),("body",body),("tag",.string "forall")] => do
    let b ← decodeBinder b
    let body ← extractProposition fuel body
    some (.universal b body)
  | fuel+1,.object [("binder",b),("body",body),("tag",.string "exists")] => do
    let b ← decodeBinder b
    let body ← extractProposition fuel body
    some (.existential b body)
  | _+1,_ => none

def decodeProposition (fuel : Nat) :=
  Graph.checkedDecode (extractProposition fuel) propositionValue (fun p => rawValid p = true)

theorem decodeProposition_source {fuel input p} (h : decodeProposition fuel input = some p) :
    input = propositionValue p ∧ rawValid p = true := Graph.checkedDecode_sound h

structure StatementData where
  context : Context
  proposition : RawProposition
def statementValue (s : StatementData) : Json :=
  .object [("context",contextValue s.context),("proposition",propositionValue s.proposition)]
def StatementValid (s : StatementData) : Prop := ContextValid s.context ∧ rawValid s.proposition = true
instance (s : StatementData) : Decidable (StatementValid s) := by unfold StatementValid; infer_instance
def extractStatement (fuel : Nat) : Json → Option StatementData
  | .object [("context",ctx),("proposition",p)] => do
    let context ← decodeContext ctx
    let proposition ← decodeProposition fuel p
    some ⟨context,proposition⟩
  | _ => none
def decodeStatement (fuel : Nat) := Graph.checkedDecode (extractStatement fuel) statementValue StatementValid
theorem decodeStatement_source {fuel input s} (h : decodeStatement fuel input = some s) :
    input = statementValue s ∧ StatementValid s := Graph.checkedDecode_sound h

#print axioms decodeProposition_source
#print axioms decodeStatement_source
end SciCert.Scientific.Claims
