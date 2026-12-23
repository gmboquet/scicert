import ScientificInterpretation

namespace SciCert.Scientific
open SciCert.Wire

def ContextValid (Γ : Context) : Prop := ∀ b ∈ Γ, BinderValid b
instance (Γ : Context) : Decidable (ContextValid Γ) := by unfold ContextValid; infer_instance
def contextValue (Γ : Context) : Json := .array (Γ.map binderValue)
def extractContext : Json → Option Context
  | .array bs => bs.mapM decodeBinder
  | _ => none
def decodeContext := Graph.checkedDecode extractContext contextValue ContextValid

theorem decodeContext_sound {v : Json} {Γ : Context} (h : decodeContext v = some Γ) :
    v = contextValue Γ ∧ ContextValid Γ := Graph.checkedDecode_sound h

private theorem context_roundtrip (Γ : Context) (valid : ContextValid Γ) :
    (Γ.map binderValue).mapM decodeBinder = some Γ := by
  induction Γ with
  | nil => rfl
  | cons b Γ ih =>
    have head := decodeBinder_complete b (valid b (by simp))
    have tail := ih (fun b hb => valid b (by simp [hb]))
    simp only [List.map_cons,List.mapM_cons,head,tail]
    rfl

theorem decodeContext_complete (Γ : Context) (valid : ContextValid Γ) :
    decodeContext (contextValue Γ) = some Γ :=
  Graph.checkedDecode_complete (context_roundtrip Γ valid) rfl valid

/- This standalone experimental request is not a bundle root, certificate,
   procedure approval or production capability. The externally supplied context
   is part of the SAME byte request as the term; it cannot be silently replaced. -/
structure TypedRequest (input : Json) where
  context : Context
  rawTerm : Json
  contextValid : ContextValid context
  source : input = .object [("context",contextValue context),("term",rawTerm)]
  result : TypedWire context rawTerm

def decodeRequest (fuel : Nat) : (input : Json) → Option (TypedRequest input)
  | .object [("context",ctx),("term",term)] =>
    match h : decodeContext ctx with
    | none => none
    | some Γ => do
      let result ← decodeTerm fuel Γ term
      some ⟨Γ,term,(decodeContext_sound h).2,by rw [(decodeContext_sound h).1],result⟩
  | _ => none

structure TypedBytes (bytes : List UInt8) (limits : Limits) where
  parsed : Json
  original : parseBytes bytes limits = .ok parsed
  request : TypedRequest (Canonical.normalizeFast parsed)

def decodeTypedBytes (bytes : List UInt8) (limits : Limits) (fuel : Nat) : Option (TypedBytes bytes limits) :=
  match h : parseBytes bytes limits with
  | .error _ => none
  | .ok parsed => do
    let request ← decodeRequest fuel (Canonical.normalizeFast parsed)
    some ⟨parsed,h,request⟩

theorem typedBytes_binding {bytes limits} (result : TypedBytes bytes limits) :
    parseBytes bytes limits = .ok result.parsed ∧
    Canonical.normalizeFast result.parsed =
      .object [("context",contextValue result.request.context),("term",result.request.rawTerm)] ∧
    WireTerm result.request.rawTerm (erase result.request.result.term) :=
  ⟨result.original,result.request.source,result.request.result.source⟩

#print axioms decodeContext_sound
#print axioms decodeContext_complete
#print axioms typedBytes_binding
end SciCert.Scientific
