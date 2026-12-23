import SciCert.Wire.Fields
import SciCert.Statistics.SyntheticBernoulli

/-! Exact finite Boolean product law and the pushforward of a total vector map. -/
namespace SciCert.Scientific.FiniteProductSource

open SciCert.Wire

structure Assignment where
  trace : List Nat
  value : List Rat

structure Atom where
  value : List Rat
  mass : Rat
  deriving DecidableEq

structure Result where
  masses : List Rat
  pushforward : List Atom
  expectation : List Rat
  deriving DecidableEq

private def traces : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let rest := traces n
    rest.map (0 :: ·) ++ rest.map (1 :: ·)

private def assignments? (value : Value) : Option Assignment := do
  let fields ← Fields.object? ["trace", "value"] value
  let trace ← Fields.field? fields "trace" >>= Fields.array? (Fields.natural? 1)
  let image ← Fields.field? fields "value" >>= Fields.array? (Fields.rational? 96)
  return ⟨trace, image⟩

def productMass (parameter : Rat) (trace : List Nat) : Rat :=
  SciCert.Statistics.SyntheticBernoulli.ordered parameter (trace.map (· == 1))

theorem productMass_formula (parameter : Rat) (trace : List Nat) :
    productMass parameter trace =
      SciCert.Statistics.SyntheticBernoulli.sufficient parameter (trace.map (· == 1)) :=
  SciCert.Statistics.SyntheticBernoulli.sequential_eq_sufficient parameter _

private def assignmentMap? (draws components : Nat) (value : Value) : Option (Rat × List Assignment) := do
  guard (0 < draws ∧ draws ≤ 6 ∧ 0 < components ∧ components ≤ 8)
  let fields ← Fields.object? ["format", "parameter", "assignments"] value
  let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-finite-product-map/1"
  let parameter ← Fields.field? fields "parameter" >>= Fields.rational? 96
  guard (0 ≤ parameter ∧ parameter ≤ 1)
  let rows ← Fields.field? fields "assignments" >>= Fields.array? assignments?
  guard (rows.map Assignment.trace = traces draws)
  guard (rows.all (fun row => row.value.length == components))
  return (parameter, rows)

def readMap (bytes : List UInt8) (limits : Limits) (draws components : Nat) : Option (Rat × List Assignment) :=
  Fields.decodeBytes (assignmentMap? draws components) bytes limits

private def evaluate? (draws components : Nat) (value : Value) : Option Result := do
  let (parameter, rows) ← assignmentMap? draws components value
  let images := rows.map Assignment.value
  let masses := rows.map (fun row => productMass parameter row.trace)
  guard (masses.all (fun mass => decide (0 ≤ mass)) && masses.sum == 1)
  let weighted := images.zip masses
  let values := images.foldl (fun seen image => if seen.contains image then seen else seen ++ [image]) []
  let pushforward : List Atom := values.map fun image =>
    ⟨image, (weighted.map fun (output, mass) => if output == image then mass else 0).sum⟩
  let expectation := (List.range components).map fun index =>
    (weighted.map fun (output, mass) => mass * (output[index]?).getD 0).sum
  return ⟨masses, pushforward, expectation⟩

def evaluateOriginal (bytes : List UInt8) (limits : Limits) (draws components : Nat) : Option Result :=
  Fields.decodeBytes (evaluate? draws components) bytes limits

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def originalPair? (value : Value) : Option (String × String) := do
  let fields ← Fields.object? ["source", "request"] value
  let source ← Fields.field? fields "source" >>= text?
  let request ← Fields.field? fields "request" >>= text?
  return (source, request)

def decodeRequest (bytes : List UInt8) (limits : Limits) : Option (List String) :=
  Fields.decodeBytes (fun value => do
    let fields ← Fields.object? ["format", "source", "context", "law", "variable"] value
    let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-finite-product-request/1"
    let source ← Fields.field? fields "source" >>= text?
    let context ← Fields.field? fields "context" >>= text?
    let law ← Fields.field? fields "law" >>= originalPair?
    let output ← Fields.field? fields "variable" >>= originalPair?
    return [source, context, law.1, law.2, output.1, output.2]) bytes limits

private def atom? (value : Value) : Option Atom := do
  let fields ← Fields.object? ["value", "mass"] value
  let image ← Fields.field? fields "value" >>= Fields.array? (Fields.rational? 8192)
  let mass ← Fields.field? fields "mass" >>= Fields.rational? 8192
  return ⟨image, mass⟩

def decodeResult (bytes : List UInt8) (limits : Limits) : Option Result :=
  Fields.decodeBytes (fun value => do
    let fields ← Fields.object? ["masses", "pushforward", "expectation"] value
    let masses ← Fields.field? fields "masses" >>= Fields.array? (Fields.rational? 8192)
    let pushforward ← Fields.field? fields "pushforward" >>= Fields.array? atom?
    let expectation ← Fields.field? fields "expectation" >>= Fields.array? (Fields.rational? 8192)
    return ⟨masses, pushforward, expectation⟩) bytes limits

#print axioms productMass_formula
end SciCert.Scientific.FiniteProductSource
