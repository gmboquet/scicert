import ScientificLogic
import EnvelopeCodec

namespace SciCert.Scientific
open SciCert.Wire

instance (cs : List Char) : Decidable (Grammar.Digits cs) := by
  unfold Grammar.Digits; infer_instance

def unsigned? (cs : List Char) : Option Nat :=
  if Grammar.Digits cs then some (Grammar.DecimalValue cs) else none

def UnsignedSpells (cs : List Char) (n : Nat) : Prop :=
  Grammar.Digits cs ∧ Grammar.DecimalValue cs = n

theorem unsigned_exact (cs : List Char) (n : Nat) :
    unsigned? cs = some n ↔ UnsignedSpells cs n := by
  unfold unsigned? UnsignedSpells; split <;> simp_all

inductive SignedSpells : List Char → Int → Prop where
  | positive (cs : List Char) (h : Grammar.Digits cs) : SignedSpells cs (Grammar.DecimalValue cs)
  | negative (cs : List Char) (h : Grammar.Digits cs) (nz : 0 < Grammar.DecimalValue cs) :
      SignedSpells ('-'::cs) (-(Grammar.DecimalValue cs : Int))

def signed? : List Char → Option Int
  | '-'::cs => do
    let n ← unsigned? cs
    if 0 < n then some (-(n : Int)) else none
  | cs => do
    let n ← unsigned? cs
    some (n : Int)

private theorem minus_not_digits (cs : List Char) : ¬ Grammar.Digits ('-'::cs) := by
  intro h
  have := h.2.1 '-' (by simp)
  exact (by decide : ¬ ('0' ≤ '-')) this.1

theorem signed_sound {cs : List Char} {n : Int} (h : signed? cs = some n) : SignedSpells cs n := by
  cases cs with
  | nil => simp [signed?,unsigned?,Grammar.Digits] at h
  | cons c cs =>
    by_cases minus : c = '-'
    · subst c
      simp only [signed?] at h
      cases un : unsigned? cs with
      | none => simp [un] at h
      | some value =>
        rw [un] at h
        change (if 0 < value then some (-(value : Int)) else none) = some n at h
        split at h
        · cases h
          obtain ⟨digits,rfl⟩ := (unsigned_exact cs value).mp un
          exact .negative cs digits (by assumption)
        · contradiction
    · have base : signed? (c::cs) = (unsigned? (c::cs)).map Int.ofNat := by
        cases h : unsigned? (c::cs) <;> simp [signed?,minus,h]
      rw [base] at h
      cases un : unsigned? (c::cs) with
      | none => simp [un] at h
      | some value =>
        simp only [un,Option.map_some,Option.some.injEq] at h
        obtain ⟨digits,rfl⟩ := (unsigned_exact _ _).mp un
        subst n; exact .positive _ digits

theorem signed_complete {cs : List Char} {n : Int} (h : SignedSpells cs n) : signed? cs = some n := by
  cases h with
  | positive cs digits =>
    cases cs with
    | nil => exact False.elim (digits.1 rfl)
    | cons c cs =>
      have notMinus : c ≠ '-' := by intro h; subst c; exact minus_not_digits cs digits
      simp [signed?,notMinus,unsigned?,digits]
  | negative cs digits nz => simp [signed?,unsigned?,digits,nz]

def RationalBounds (n : Int) (d : Nat) : Prop :=
  0 < d ∧ n.natAbs < 2^4096 ∧ d < 2^4096 ∧ n.natAbs.gcd d = 1

instance (n : Int) (d : Nat) : Decidable (RationalBounds n d) := by
  unfold RationalBounds; infer_instance

def splitSlashLoop : List Char → List Char → List (List Char) → List (List Char)
  | [], current, parts => (current.reverse::parts).reverse
  | '/'::cs, current, parts => splitSlashLoop cs [] (current.reverse::parts)
  | c::cs, current, parts => splitSlashLoop cs (c::current) parts

def slashParts (s : String) : List (List Char) := splitSlashLoop s.toList [] []

/- A declarative numeric meaning for the complete original literal spelling.
   Segmentation is exact (one slash); signs, zeros, reduction and bit bounds are
   checked before Rat normalization. No floating point conversion or printer. -/
def RationalSpells (s : String) (q : Rat) : Prop :=
  ∃ ns ds n d, slashParts s = [ns,ds] ∧ SignedSpells ns n ∧
    UnsignedSpells ds d ∧ RationalBounds n d ∧ q = mkRat n d

def rational? (s : String) : Option Rat :=
  match slashParts s with
  | [ns,ds] => do
    let n ← signed? ns
    let d ← unsigned? ds
    if RationalBounds n d then some (mkRat n d) else none
  | _ => none

theorem rational_sound {s : String} {q : Rat} (h : rational? s = some q) : RationalSpells s q := by
  unfold rational? at h
  split at h
  · rename_i ns ds split
    cases sn : signed? ns with
    | none => rw [sn] at h; contradiction
    | some n =>
      cases ud : unsigned? ds with
      | none => rw [sn] at h; change ((unsigned? ds).bind _) = some q at h; rw [ud] at h; contradiction
      | some d =>
        rw [sn] at h
        change (do let d ← unsigned? ds; if RationalBounds n d then some (mkRat n d) else none) = some q at h
        rw [ud] at h
        change (if RationalBounds n d then some (mkRat n d) else none) = some q at h
        split at h
        · cases h
          exact ⟨ns,ds,n,d,split,signed_sound sn,(unsigned_exact _ _).mp ud,by assumption,rfl⟩
        · contradiction
  · contradiction

theorem rational_complete {s : String} {q : Rat} (h : RationalSpells s q) : rational? s = some q := by
  obtain ⟨ns,ds,n,d,split,sn,ud,bounds,rfl⟩ := h
  unfold rational?
  rw [split]
  dsimp only
  rw [signed_complete sn]
  change ((unsigned? ds).bind _) = some (mkRat n d)
  rw [(unsigned_exact _ _).mpr ud]
  exact if_pos bounds

def dimensionValue (u : Dimension) : SciCert.Wire.Value := .array (u.val.map SciCert.Wire.Value.integer)

def integer? : SciCert.Wire.Value → Option Int
  | .integer n => some n
  | _ => none

def extractDimension : SciCert.Wire.Value → Option Dimension
  | .array values => do
    let es ← values.mapM integer?
    dimension? es
  | _ => none

def decodeDimension := Graph.checkedDecode extractDimension dimensionValue (fun _ => True)

theorem decodeDimension_sound {v : SciCert.Wire.Value} {u : Dimension} (h : decodeDimension v = some u) :
    v = dimensionValue u := (Graph.checkedDecode_sound h).1

private theorem integers_roundtrip (es : List Int) : (es.map SciCert.Wire.Value.integer).mapM integer? = some es := by
  induction es <;> simp [integer?, *]

theorem decodeDimension_complete (u : Dimension) : decodeDimension (dimensionValue u) = some u := by
  apply Graph.checkedDecode_complete _ rfl trivial
  change ((u.val.map SciCert.Wire.Value.integer).mapM integer?).bind dimension? = some u
  rw [integers_roundtrip]
  exact dimension_complete u

#print axioms unsigned_exact
#print axioms signed_sound
#print axioms signed_complete
#print axioms rational_sound
#print axioms rational_complete
#print axioms decodeDimension_sound
#print axioms decodeDimension_complete
end SciCert.Scientific
