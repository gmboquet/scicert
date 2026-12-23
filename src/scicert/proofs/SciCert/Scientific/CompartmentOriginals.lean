import SciCert.Scientific.CompartmentTrajectory
import SciCert.Language.V1.Parser

/-! Original byte interpretation for a discrete compartment-domain certificate.
The host supplies its externally authenticated model/forcing content addresses.
The kernel relates all the source arguments, wire documents, and model equations
to the same selected originals. -/
namespace SciCert.CompartmentOriginals
open SciCert.Wire SciCert.CompartmentTrajectory
private abbrev K := SciCert.Language.V1.Parser.TokenKind
private abbrev Fields := List (String × Value)

private def fields? (keys : List String) : Value → Option Fields
  | .object fields =>
    if fields.length == keys.length && keys.all (fields.map Prod.fst).contains then some fields else none
  | _ => none
private def str? : Value → Option String | .string s => some s | _ => none
private def int? : Value → Option Int | .integer n => some n | _ => none
private def arr? {α : Type} (f : Value → Option α) : Value → Option (List α)
  | .array xs => xs.mapM f | _ => none
private def rat? (v : Value) : Option Rat := do NumericText.rational? 4096 (← str? v)
private def pair? : Value → Option (Rat × Rat)
  | .array [a,b] => do return (← rat? a, ← rat? b)
  | _ => none
private def get (f : Fields) (k : String) := f.lookup k
private def text (f : Fields) (k : String) := (get f k).bind str?
private def integer (f : Fields) (k : String) := (get f k).bind int?
private def rational (f : Fields) (k : String) := (get f k).bind rat?
private def strings (f : Fields) (k : String) := (get f k).bind (arr? str?)
private def unit (f : Fields) (k : String) := (get f k).bind (arr? int?)
private def atom : Value → Option (List K)
  | .string v => some [.text v]
  | .integer v => if v < 0 then some [.symbol "-", .number (toString v.natAbs)] else some [.number (toString v.toNat)]
  | _ => none
private def literal : Value → Option (List K)
  | .array vs => do
    let toks ← vs.mapM atom
    return [.symbol "["] ++ (toks.intersperse [.symbol ","]).flatten ++ [.symbol "]"]
  | v => atom v

private def arguments := ["model_digest","forcing_digest","retained","memory_steps","target","unit","window","maximum_absolute_error"]

private def matchesArgs (fields : Fields) : Nat → List String → List K → Bool
  | 0, _, _ => false
  | fuel+1, remaining, .word name :: .symbol "=" :: tail => Id.run do
    if !remaining.contains name then return false
    let some expected := (get fields name).bind literal | return false
    if tail.take expected.length != expected then return false
    let rest := tail.drop expected.length
    let left := remaining.erase name
    if left.isEmpty then return rest == [.symbol ")", .symbol ";", .symbol "}", .eof]
    match rest with
    | .symbol "," :: more => return matchesArgs fields fuel left more
    | _ => return false
  | _, _, _ => false

private def moduleTail : List K → Option (List K)
  | .word name :: .symbol "." :: tail =>
    if SciCert.Language.V1.Parser.keyword name then none else moduleTail tail
  | .word name :: .word "version" :: .text version :: .symbol ";" :: tail =>
    if SciCert.Language.V1.Parser.keyword name || version.isEmpty then none else some tail
  | _ => none

private def matchesSource (source : List UInt8) (binding : String) (req : Fields) : Bool := Id.run do
  let some tokens := SciCert.Language.V1.Parser.lex {} source | return false
  let kinds : List K := tokens.map (·.kind)
  let .word "language" :: .text "1.0" :: .symbol ";" :: .word "module" :: tail := kinds | return false
  let some body := moduleTail tail | return false
  let body := match body with
    | .word "let" :: .word "result" :: .symbol "=" :: .number "0" :: .symbol ";" :: tail => tail
    | _ => body
  let .word "inference" :: .word selected :: .symbol "{" :: .word "definition" :: .symbol "=" ::
      .word "compartment_memory_reduction" :: .symbol "(" :: args := body | return false
  return selected == binding && !SciCert.Language.V1.Parser.keyword selected &&
    matchesArgs req (arguments.length + 1) arguments args

private def unitFor : String → Option (List Int)
  | "mass" => some [0,1,0,0,0,0,0]
  | "amount-of-substance" => some [0,0,0,0,0,1,0]
  | "volume" => some [3,0,0,0,0,0,0]
  | "energy" => some [2,1,-2,0,0,0,0]
  | "expected-count" => some [0,0,0,0,0,0,0]
  | _ => none

private def stage? (size : Nat) (v : Value) : Option Stage := do
  let f ← fields? ["steps","lower","upper"] v
  let count ← integer f "steps"
  let lo ← (get f "lower").bind (arr? rat?)
  let hi ← (get f "upper").bind (arr? rat?)
  guard (count > 0 && lo.length == size && hi.length == size)
  return ⟨count.toNat, lo.zip hi⟩

private def document (bytes : List UInt8) := (parseBytes bytes).toOption

structure Selection where
  domain : Domain
  retained : List Nat
  target : Nat
  memory : Nat
  tolerance : Rat

def decodeSelected (source request model forcing : List UInt8) (binding modelPin forcingPin : String) : Option Selection := do
  let q ← fields? ("format" :: arguments) (← document request)
  guard ((← text q "format") == "scicert-compartment-memory-request/1" && matchesSource source binding q)
  guard ((← text q "model_digest") == modelPin && (← text q "forcing_digest") == forcingPin)
  let memory ← integer q "memory_steps"
  let tolerance ← rational q "maximum_absolute_error"
  guard (memory ≥ 0 && tolerance ≥ 0)
  let m ← fields? ["format","dynamics","compartments","matrix","coefficient_unit","balance","quantity","unit",
    "step_seconds","initial_time","initial","maximum_total","frame","time_datum","input_support"] (← document model)
  guard ((← text m "format") == "scicert-compartment-memory-model/1" && (← text m "dynamics") == "discrete-transfer"
    && (← text m "input_support") == "cartesian-box")
  let _frame ← text m "frame"
  let _clock ← text m "time_datum"
  let names ← strings m "compartments"
  let retained ← strings q "retained"
  let target ← text q "target"
  guard (names.all (!·.isEmpty) && names.Nodup && retained.Nodup && !retained.isEmpty &&
    retained.length < names.length && retained.all names.contains && retained.contains target)
  let dim ← unitFor (← text m "quantity")
  guard ((← unit m "unit") == dim && (← unit q "unit") == dim && (← unit m "coefficient_unit") == List.replicate 7 0)
  let (start, finish) ← (get q "window").bind pair?
  guard ((← rational m "initial_time") == start)
  let initial ← (get m "initial").bind (arr? pair?)
  let mat ← (get m "matrix").bind (arr? (arr? rat?))
  let n := names.length
  guard (initial.length == n && mat.length == n && mat.all (fun row => row.length == n && row.all (0 ≤ ·)))
  let balance ← text m "balance"
  guard (balance == "closed-exchange" || balance == "loss-allowed")
  guard ((List.range n).all fun j =>
    let sum := (mat.map fun row => row[j]?.getD 0).sum
    if balance == "closed-exchange" then sum == 1 else decide (sum ≤ 1))
  let cap ← rational m "maximum_total"
  guard ((initial.map Prod.snd).sum ≤ cap)
  let f ← fields? ["format","model_digest","compartments","rate_unit","time_unit","window","stages"] (← document forcing)
  guard ((← text f "format") == "scicert-compartment-inflow/1" && (← text f "model_digest") == modelPin &&
    (← strings f "compartments") == names && (← text f "time_unit") == "s" &&
    (← (get f "window").bind pair?) == (start, finish) && (← unit f "rate_unit") == dim.zipWith (· - ·) [0,0,1,0,0,0,0])
  let stages ← (get f "stages").bind (arr? (stage? n))
  let domain := ⟨mat, initial, stages, ← rational m "step_seconds", start, finish, cap⟩
  return ⟨domain, retained.map names.idxOf, names.idxOf target, memory.toNat, tolerance⟩

def decodeDomain (source request model forcing : List UInt8) (binding modelPin forcingPin : String) : Option Domain :=
  (decodeSelected source request model forcing binding modelPin forcingPin).map Selection.domain

/-- The supplied originals decode to a domain having a complete admissible
trajectory that ends at the specified rational inventory. -/
def InhabitedAt (source request model forcing : List UInt8) (binding m f : String) (finalState : List Rat) : Prop :=
  ∃ d, decodeDomain source request model forcing binding m f = some d ∧ d.InhabitedAt finalState

def accepted (source request model forcing : List UInt8) (binding m f : String) (finalState : List Rat) : Bool :=
  match decodeDomain source request model forcing binding m f with
  | none => false
  | some d => check d && endpoint d == finalState

theorem original_trajectory {source request model forcing binding m f finalState}
    (h : accepted source request model forcing binding m f finalState = true) :
    InhabitedAt source request model forcing binding m f finalState := by
  unfold accepted at h
  split at h
  · contradiction
  · rename_i d eq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, eq, checked_inhabited_at d finalState h.1 h.2⟩

#print axioms original_trajectory
end SciCert.CompartmentOriginals
