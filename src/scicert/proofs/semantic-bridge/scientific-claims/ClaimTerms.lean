import ClaimObjects
import GuardDischarge
import ScientificCertificate

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

structure CheckedTerm (Γ : Context) (τ : Ty) where
  input : Json
  term : Term Γ τ
  source : WireTerm input (erase term)
  safe : Guards.GuardCertificate term

def termArgument {Γ τ} (t : CheckedTerm Γ τ) : Argument := .term t.input
noncomputable def quantityDenote {Γ u} (ρ : Env realModel Γ) (t : CheckedTerm Γ (.quantity u)) : ℝ :=
  denote ρ t.term

def readTerm (fuel : Nat) (Γ : Context) (τ : Ty) : Argument → Option (CheckedTerm Γ τ)
  | .term input => do
    let result ← decodeTerm fuel Γ input
    if same : result.type = τ then
      let safe ← Guards.discharge result.term
      some (same ▸ (⟨input,result.term,result.source,safe.down⟩ : CheckedTerm Γ result.type))
    else none
  | _ => none

def readObject (kind : String) : Argument → Option (TypedRef kind)
  | .object reference => if valid : Graph.RefValid reference then
    if same : reference.kind = kind then some ⟨reference,valid,same⟩ else none
    else none
  | _ => none

def objectArgument {kind} (r : TypedRef kind) : Argument := .object r.raw

def readCandidate {entries reference} (m : ModelView entries reference) (arg : Argument) : Option (AlignedCandidate m) := do
  let reference ← readObject "vector" arg
  let vector ← resolveVector entries reference
  if same : vector.object.payload.value.space = m.matrix.object.payload.value.space then some ⟨reference,vector,same⟩
  else none

structure MeanModel (entries : List Graph.Entry) (reference : TypedRef "model") where
  model : ModelView entries reference
  stable : MatrixStability model.matrix
def readMeanModel (entries : List Graph.Entry) (reference : TypedRef "model") : Option (MeanModel entries reference) := do
  let model ← resolveModel entries reference
  let stable ← certifyMatrix model.matrix
  some ⟨model,stable⟩

structure MeanProcedure (entries : List Graph.Entry) (reference : TypedRef "procedure") where
  procedure : ProcedureView entries reference
  stable : MatrixStability procedure.experiment.model.matrix
def readMeanProcedure (entries : List Graph.Entry) (reference : TypedRef "procedure") : Option (MeanProcedure entries reference) := do
  let procedure ← resolveProcedure entries reference
  let stable ← certifyMatrix procedure.experiment.model.matrix
  some ⟨procedure,stable⟩

inductive CoordinateTerm (Γ : Context) (extent : Extent) where
  | natural (value : Nat) (bound : value < extent.val) (wireBound : value ≤ 9223372036854775807)
  | finite (term : CheckedTerm Γ (.index extent))
def coordinateArgument {Γ extent} : CoordinateTerm Γ extent → Argument
  | .natural n _ _ => .term (.object [("tag",.string "nat"),("value",.integer (Int.ofNat n))])
  | .finite t => termArgument t
noncomputable def coordinateDenote {Γ extent} (ρ : Env realModel Γ) : CoordinateTerm Γ extent → Fin extent.val
  | .natural n h _ => ⟨n,h⟩
  | .finite t => denote ρ t.term
def readCoordinate (fuel : Nat) (Γ : Context) (extent : Extent) (arg : Argument) : Option (CoordinateTerm Γ extent) :=
  match arg with
  | .term (.object [("tag",.string "nat"),("value",.integer (Int.ofNat n))]) =>
    if bound : n < extent.val then
      if wireBound : n ≤ 9223372036854775807 then some (.natural n bound wireBound) else none
    else none
  | _ => CoordinateTerm.finite <$> readTerm fuel Γ (.index extent) arg

structure StatementView (entries : List Graph.Entry) (reference : TypedRef "statement") where
  entry : Graph.Entry
  member : entry ∈ entries
  identity : Graph.entryRef entry = reference.raw
  data : StatementData
  source : entry.object.payload = statementValue data
  valid : StatementValid data
def readStatement (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "statement") :
    Option (StatementView entries reference) := do
  match found : Graph.resolve entries reference.raw with
  | none => none
  | some entry =>
    match parsed : decodeStatement fuel entry.object.payload with
    | none => none
    | some data => some ⟨entry,(Graph.resolve_sound found).1,(Graph.resolve_sound found).2,
      data,(decodeStatement_source parsed).1,(decodeStatement_source parsed).2⟩

theorem checkedTerm_original_type_and_guard {Γ τ} (t : CheckedTerm Γ τ) :
    WireTerm t.input (erase t.term) ∧ ∀ ρ : Env realModel Γ, Safe ρ t.term := ⟨t.source,t.safe⟩
theorem statementView_original_source {entries reference} (s : StatementView entries reference) :
    s.entry ∈ entries ∧ Graph.entryRef s.entry = reference.raw ∧ s.entry.object.payload = statementValue s.data :=
  ⟨s.member,s.identity,s.source⟩

#print axioms checkedTerm_original_type_and_guard
#print axioms statementView_original_source
end SciCert.Scientific.Claims
