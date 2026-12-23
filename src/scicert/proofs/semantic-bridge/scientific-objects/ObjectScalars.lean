import ObjectBinding

namespace SciCert.Scientific.Objects
open SciCert.Wire

/- Original canonical spelling is retained as identity data. Its numeric meaning
   is separately proved; no reprinting changes the signed/hashed object payload. -/
structure RationalLiteral where
  spelling : String
  value : Rat
  meaning : RationalSpells spelling value
  deriving DecidableEq

def literalValue (q : RationalLiteral) : Json := .string q.spelling

def decodeLiteral : Json → Option RationalLiteral
  | .string s => match h : rational? s with
    | none => none
    | some q => some ⟨s,q,rational_sound h⟩
  | _ => none

theorem decodeLiteral_sound {input q} (h : decodeLiteral input = some q) : input = literalValue q := by
  unfold decodeLiteral at h
  split at h
  · split at h
    · contradiction
    · cases h; rfl
  · contradiction

theorem decodeLiteral_complete (q : RationalLiteral) : decodeLiteral (literalValue q) = some q := by
  simp only [literalValue,decodeLiteral]
  split
  · rename_i bad
    rw [rational_complete q.meaning] at bad
    contradiction
  · rename_i value parsed
    have same : q.value = value := by
      rw [rational_complete q.meaning] at parsed
      exact Option.some.inj parsed
    subst value
    rfl

structure RationalInterval where
  lower : RationalLiteral
  upper : RationalLiteral
  ordered : lower.value ≤ upper.value
  deriving DecidableEq

def intervalValue (i : RationalInterval) : Json := .object [("lower",literalValue i.lower),("upper",literalValue i.upper)]

def extractInterval : Json → Option RationalInterval
  | .object [("lower",lo),("upper",hi)] => do
    let lo ← decodeLiteral lo
    let hi ← decodeLiteral hi
    if h : lo.value ≤ hi.value then some ⟨lo,hi,h⟩ else none
  | _ => none

def decodeInterval := Graph.checkedDecode extractInterval intervalValue (fun _ => True)

theorem decodeInterval_sound {input i} (h : decodeInterval input = some i) : input = intervalValue i :=
  (Graph.checkedDecode_sound h).1

theorem decodeInterval_complete (i : RationalInterval) : decodeInterval (intervalValue i) = some i := by
  apply Graph.checkedDecode_complete _ rfl trivial
  change ((decodeLiteral (literalValue i.lower)).bind (fun lower =>
    (decodeLiteral (literalValue i.upper)).bind (fun upper =>
    if h : lower.value ≤ upper.value then some ⟨lower,upper,h⟩ else none))) = some i
  rw [decodeLiteral_complete]
  change ((decodeLiteral (literalValue i.upper)).bind _) = some i
  rw [decodeLiteral_complete]
  exact dif_pos i.ordered

def literalListValue (qs : List RationalLiteral) : Json := .array (qs.map literalValue)
def decodeLiteralList : Json → Option (List RationalLiteral)
  | .array qs => qs.mapM decodeLiteral
  | _ => none

theorem literalList_complete (qs : List RationalLiteral) : decodeLiteralList (literalListValue qs) = some qs := by
  change (qs.map literalValue).mapM decodeLiteral = some qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.mapM_cons,decodeLiteral_complete,ih]
    rfl

def unsignedValue (n : Nat) : Json := .integer (Int.ofNat n)
def decodeUnsigned : Json → Option Nat
  | .integer (.ofNat n) => if n ≤ 9223372036854775807 then some n else none
  | _ => none

theorem decodeUnsigned_sound {input n} (h : decodeUnsigned input = some n) :
    input = unsignedValue n ∧ n ≤ 9223372036854775807 := by
  unfold decodeUnsigned at h
  split at h
  · split at h
    · cases h; exact ⟨rfl,by assumption⟩
    · contradiction
  · contradiction

theorem decodeUnsigned_complete (n : Nat) (bound : n ≤ 9223372036854775807) :
    decodeUnsigned (unsignedValue n) = some n := by
  change (if n ≤ 9223372036854775807 then some n else none) = _
  exact if_pos bound

#print axioms decodeLiteral_sound
#print axioms decodeLiteral_complete
#print axioms decodeInterval_sound
#print axioms decodeInterval_complete
#print axioms literalList_complete
#print axioms decodeUnsigned_sound
#print axioms decodeUnsigned_complete
end SciCert.Scientific.Objects
