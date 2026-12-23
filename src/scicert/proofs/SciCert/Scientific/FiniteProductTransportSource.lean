import SciCert.Scientific.FiniteProductSource
import SciCert.General.ScientificTypeSource
import Mathlib.Data.Fintype.Fin

/-! Original finite trace transport with a symbolic identity for every rational parameter. -/
namespace SciCert.Scientific.FiniteProductTransportSource

open SciCert.Wire SciCert.Scientific.FiniteProductSource
open SciCert.General.ScientificTypeSource

structure Pairing where
  source : List Nat
  destination : List Nat
  deriving DecidableEq

def parameterMap (complement : Bool) (parameter : Rat) : Rat :=
  if complement then 1 - parameter else parameter

private def successes (trace : List Nat) : Nat :=
  SciCert.Statistics.SyntheticBernoulli.successes (trace.map (· == 1))

private def failures (trace : List Nat) : Nat :=
  SciCert.Statistics.SyntheticBernoulli.failures (trace.map (· == 1))

def CountMatch (complement : Bool) (pair : Pairing) : Prop :=
  if complement then successes pair.source = failures pair.destination ∧
    failures pair.source = successes pair.destination
  else successes pair.source = successes pair.destination ∧ failures pair.source = failures pair.destination

instance (complement : Bool) (pair : Pairing) : Decidable (CountMatch complement pair) := by
  cases complement <;> unfold CountMatch <;> infer_instance

theorem family_mass (complement : Bool) (pair : Pairing) (matches : CountMatch complement pair) (p : Rat) :
    productMass p pair.source = productMass (parameterMap complement p) pair.destination := by
  rw [productMass_formula, productMass_formula]
  cases complement with
  | false =>
    change successes pair.source = successes pair.destination ∧ failures pair.source = failures pair.destination at matches
    change p ^ successes pair.source * (1 - p) ^ failures pair.source =
      p ^ successes pair.destination * (1 - p) ^ failures pair.destination
    rw [matches.1, matches.2]
  | true =>
    change successes pair.source = failures pair.destination ∧ failures pair.source = successes pair.destination at matches
    change p ^ successes pair.source * (1 - p) ^ failures pair.source =
      (1 - p) ^ successes pair.destination * (1 - (1 - p)) ^ failures pair.destination
    rw [matches.1, matches.2, show (1 : Rat) - (1 - p) = p by ring, mul_comm]

private structure Witness where
  permutation : List Nat
  complement : Bool

private def witness? (law sourceRequest destinationRequest : String) (draws : Nat) (value : Value) : Option Witness := do
  let names := ["format", "law_witness", "source_request", "destination_request", "permutation", "complement"]
  let fields ← Fields.object? names value
  let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-finite-product-transport-witness/1"
  let _ ← Fields.field? fields "law_witness" >>= Fields.literal? law
  let _ ← Fields.field? fields "source_request" >>= Fields.literal? sourceRequest
  let _ ← Fields.field? fields "destination_request" >>= Fields.literal? destinationRequest
  let order ← Fields.field? fields "permutation" >>= Fields.array? (Fields.natural? draws)
  guard (order.length = draws ∧ order.Nodup ∧ order.all (fun index => index < draws) = true)
  let .bool complement ← Fields.field? fields "complement" | none
  return ⟨order, complement⟩

private def Witness.mapTrace (witness : Witness) (trace : List Nat) : Option (List Nat) :=
  witness.permutation.mapM fun index => do
    let bit ← trace[index]?
    return if witness.complement then 1 - bit else bit

structure Checked where
  complement : Bool
  pairings : List Pairing
  deriving DecidableEq

def evaluateOriginal (transportBytes sourceBytes destinationBytes witnessBytes : List UInt8)
    (scope : String × String) (requests : String × String) (limits : Limits)
    (draws sourceComponents destinationComponents : Nat) (checkImages : Bool) : Option Checked := do
  let transport ← Fields.decodeBytes transportDeclaration? transportBytes limits
  guard (transport.source = scope.1 ∧ transport.destination = scope.2)
  let law ← transport.witness.lookup "law"
  let witness ← Fields.decodeBytes (witness? law requests.1 requests.2 draws) witnessBytes limits
  let (parameter, incoming) ← readMap sourceBytes limits draws sourceComponents
  let (target, outgoing) ← readMap destinationBytes limits draws destinationComponents
  guard (target = parameterMap witness.complement parameter)
  let pairs ← incoming.mapM fun row => do
    let mapped ← witness.mapTrace row.trace
    let destination ← outgoing.find? (fun targetRow => targetRow.trace == mapped)
    let pair : Pairing := ⟨row.trace, destination.trace⟩
    guard (CountMatch witness.complement pair)
    guard (!checkImages || row.value == destination.value)
    return pair
  guard ((pairs.map Pairing.destination).Nodup)
  return ⟨witness.complement, pairs⟩

#print axioms family_mass
end SciCert.Scientific.FiniteProductTransportSource
