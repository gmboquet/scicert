import ScientificTypeWire

namespace SciCert.Scientific

inductive Binary where
  | add | sub | mul | div | le
  deriving DecidableEq

def Binary.symbol : Binary → String
  | .add => "q.add/v1"
  | .sub => "q.sub/v1"
  | .mul => "q.mul/v1"
  | .div => "q.div/v1"
  | .le => "q.le/v1"

def Binary.raw : Binary → RawTerm → RawTerm → RawTerm
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .le => .le

def binary? : (s : String) → Option {op : Binary // op.symbol = s}
  | "q.add/v1" => some ⟨.add,rfl⟩
  | "q.sub/v1" => some ⟨.sub,rfl⟩
  | "q.mul/v1" => some ⟨.mul,rfl⟩
  | "q.div/v1" => some ⟨.div,rfl⟩
  | "q.le/v1" => some ⟨.le,rfl⟩
  | _ => none

theorem binary_complete (op : Binary) : binary? op.symbol = some ⟨op,rfl⟩ := by cases op <;> rfl

def RawTerm.height : RawTerm → Nat
  | .var _ | .literal _ _ | .boolean _ | .natural _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .le a b => max a.height b.height + 1
  | .ite c a b => max c.height (max a.height b.height) + 1

def callValue (symbol : String) (args : List Json) : Json :=
  .object [("args",.array args),("symbol",.string symbol),("tag",.string "call")]

/- Independent exact constructor/field relation on normalized JSON. It does not
   call term extraction, elaboration, or the Python checker. -/
inductive WireTerm : Json → RawTerm → Prop where
  | literal (s : String) (q : Rat) (u : Dimension) (spells : RationalSpells s q) :
      WireTerm (.object [("tag",.string "literal"),("unit",dimensionValue u),("value",.string s)]) (.literal q u)
  | boolean (b : Bool) : WireTerm (.object [("tag",.string "bool"),("value",.bool b)]) (.boolean b)
  | natural (n : Nat) (bound : n ≤ 9223372036854775807) :
      WireTerm (.object [("tag",.string "nat"),("value",.integer (Int.ofNat n))]) (.natural n)
  | var (i : Nat) (bound : i ≤ 9223372036854775807) :
      WireTerm (.object [("index",.integer (Int.ofNat i)),("tag",.string "var")]) (.var i)
  | binary (op : Binary) {a b : Json} {ra rb : RawTerm} (ha : WireTerm a ra) (hb : WireTerm b rb) :
      WireTerm (callValue op.symbol [a,b]) (op.raw ra rb)
  | ite {c a b : Json} {rc ra rb : RawTerm}
      (hc : WireTerm c rc) (ha : WireTerm a ra) (hb : WireTerm b rb) :
      WireTerm (callValue "if/v1" [c,a,b]) (.ite rc ra rb)

/- Proof-producing data decoder. Fuel bounds recursion only, not CPU/memory.
   Unknown/extra fields and unknown names have no accepting constructor. -/
def decodeRaw : Nat → (v : Json) → Option {raw : RawTerm // WireTerm v raw}
  | 0, _ => none
  | fuel+1, .object [("tag",.string "literal"),("unit",unit),("value",.string s)] =>
    match hu : decodeDimension unit, hq : rational? s with
    | some u, some q => some ⟨.literal q u,by
        rw [decodeDimension_sound hu]
        exact .literal s q u (rational_sound hq)⟩
    | _, _ => none
  | _+1, .object [("tag",.string "bool"),("value",.bool b)] => some ⟨.boolean b,.boolean b⟩
  | _+1, .object [("tag",.string "nat"),("value",.integer (.ofNat n))] =>
    if h : n ≤ 9223372036854775807 then some ⟨.natural n,.natural n h⟩ else none
  | _+1, .object [("index",.integer (.ofNat i)),("tag",.string "var")] =>
    if h : i ≤ 9223372036854775807 then some ⟨.var i,.var i h⟩ else none
  | fuel+1, .object [("args",.array [a,b]),("symbol",.string symbol),("tag",.string "call")] => do
    let op ← binary? symbol
    let a ← decodeRaw fuel a
    let b ← decodeRaw fuel b
    some ⟨op.val.raw a.val b.val,by
      have result := WireTerm.binary op.val a.property b.property
      rw [op.property] at result
      exact result⟩
  | fuel+1, .object [("args",.array [c,a,b]),("symbol",.string "if/v1"),("tag",.string "call")] => do
    let c ← decodeRaw fuel c
    let a ← decodeRaw fuel a
    let b ← decodeRaw fuel b
    some ⟨.ite c.val a.val b.val,.ite c.property a.property b.property⟩
  | _+1, _ => none

structure TypedWire (Γ : Context) (input : Json) where
  type : Ty
  term : Term Γ type
  source : WireTerm input (erase term)

def decodeTerm (fuel : Nat) (Γ : Context) (input : Json) : Option (TypedWire Γ input) := do
  let raw ← decodeRaw fuel input
  match h : elaborate Γ raw.val with
  | none => none
  | some ⟨τ,t⟩ => some ⟨τ,t,by rw [(elaborate_sound h).1]; exact raw.property⟩

theorem decodeRaw_complete {input raw} (wire : WireTerm input raw) (fuel : Nat)
    (enough : raw.height < fuel) :
    ∃ result, decodeRaw fuel input = some result ∧ result.val = raw := by
  induction wire generalizing fuel with
  | literal s q u spells =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨⟨.literal q u,.literal s q u spells⟩,?_,rfl⟩
      simp only [decodeRaw]
      split <;> simp_all [decodeDimension_complete,rational_complete spells]
      rename_i u' q' du dq
      rw [decodeDimension_complete] at du
      rw [rational_complete spells] at dq
      exact ⟨(Option.some.inj dq).symm,(Option.some.inj du).symm⟩
  | boolean b =>
    cases fuel with
    | zero => omega
    | succ fuel => exact ⟨_,rfl,rfl⟩
  | natural n bound =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨⟨.natural n,.natural n bound⟩,?_,rfl⟩
      simp only [decodeRaw,dif_pos bound]
  | var i bound =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨⟨.var i,.var i bound⟩,?_,rfl⟩
      simp only [decodeRaw,dif_pos bound]
  | @binary op a b ra rb ha hb ia ib =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ea : ra.height < fuel := by cases op <;> simp only [Binary.raw,RawTerm.height] at enough <;> omega
      have eb : rb.height < fuel := by cases op <;> simp only [Binary.raw,RawTerm.height] at enough <;> omega
      obtain ⟨a',da,va⟩ := ia fuel ea
      obtain ⟨b',db,vb⟩ := ib fuel eb
      cases op <;> simp [decodeRaw,callValue,Binary.symbol,binary?,da,db,Binary.raw,va,vb]
  | @ite c a b rc ra rb hc ha hb ic ia ib =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [RawTerm.height] at enough
      obtain ⟨c',dc,vc⟩ := ic fuel (by omega)
      obtain ⟨a',da,va⟩ := ia fuel (by omega)
      obtain ⟨b',db,vb⟩ := ib fuel (by omega)
      simp [decodeRaw,callValue,dc,da,db,vc,va,vb]

theorem decodeTerm_complete {Γ τ input} (t : Term Γ τ) (wire : WireTerm input (erase t))
    (fuel : Nat) (enough : (erase t).height < fuel) :
    (decodeTerm fuel Γ input).map (fun result => (result.type,erase result.term)) = some (τ,erase t) := by
  obtain ⟨raw,decoded,same⟩ := decodeRaw_complete wire fuel enough
  rcases raw with ⟨raw,source⟩
  change raw = erase t at same
  subst raw
  simp [decodeTerm,decoded]
  split
  · rename_i bad
    rw [elaborate_complete] at bad
    contradiction
  · rename_i κ term good
    have same : (⟨τ,t⟩ : (κ : Ty) × Term Γ κ) = ⟨κ,term⟩ := by
      rw [elaborate_complete] at good
      exact Option.some.inj good
    cases same
    exact ⟨_,rfl,rfl,rfl⟩

theorem decodeRaw_sound {fuel input} {raw : {r // WireTerm input r}}
    (_ : decodeRaw fuel input = some raw) : WireTerm input raw.val := raw.property

theorem decodeTerm_sound {fuel Γ input} {result : TypedWire Γ input}
    (_ : decodeTerm fuel Γ input = some result) :
    WireTerm input (erase result.term) ∧ HasType Γ (erase result.term) result.type :=
  ⟨result.source,⟨result.term,rfl⟩⟩

/- Successful source-bound terms can be interpreted only with their exact Γ/τ.
   Safe is still an explicit obligation; decoding does not discharge division. -/
theorem decoded_evaluation {Γ input} (result : TypedWire Γ input) {K}
    (ρ : Env K Γ) (v : Value K result.type) :
    evaluate ρ result.term = some v ↔ Safe ρ result.term ∧ denote ρ result.term = v :=
  evaluate_exact ρ result.term v

#print axioms decodeRaw_sound
#print axioms binary_complete
#print axioms decodeRaw_complete
#print axioms decodeTerm_sound
#print axioms decodeTerm_complete
#print axioms decoded_evaluation
end SciCert.Scientific
