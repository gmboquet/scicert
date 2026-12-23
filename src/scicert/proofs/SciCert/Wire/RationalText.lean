import SciCert.Wire.FormalGrammar
import Mathlib.Data.Rat.Cast.Defs

namespace SciCert.Wire.NumericText
open SciCert.Wire

instance (cs : List Char) : Decidable (Grammar.Digits cs) := by
  unfold Grammar.Digits; infer_instance

def unsigned? (cs : List Char) : Option Nat :=
  if Grammar.Digits cs then some (Grammar.DecimalValue cs) else none

/-- Kernel-reducible decimal text for CSV fields and explicit decimal strings.
Unlike canonical JSON numbers, these fields may contain leading zeros. -/
def decimalNatural? (s : String) : Option Nat :=
  let digits := s.toList
  if !digits.isEmpty && digits.all Char.isDigit then
    some (Grammar.DecimalValue digits)
  else none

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

def RationalBounds (bits : Nat) (n : Int) (d : Nat) : Prop :=
  0 < d ∧ n.natAbs < 2^bits ∧ d < 2^bits ∧ n.natAbs.gcd d = 1

private theorem fitsBits_iff (bits value : Nat) :
    (value = 0 ∨ value.log2 < bits) ↔ value < 2 ^ bits := by
  by_cases zero : value = 0
  · subst value
    simp [Nat.two_pow_pos]
  · simpa only [zero, false_or] using (Nat.log2_lt (k := bits) zero)

/-- Compare the literal's bit length without constructing a potentially huge power of two. -/
instance (bits : Nat) (n : Int) (d : Nat) : Decidable (RationalBounds bits n d) :=
  decidable_of_iff
    (0 < d ∧ (n.natAbs = 0 ∨ n.natAbs.log2 < bits) ∧
      (d = 0 ∨ d.log2 < bits) ∧ n.natAbs.gcd d = 1) (by
    simp only [RationalBounds, fitsBits_iff])

def splitSlashLoop : List Char → List Char → List (List Char) → List (List Char)
  | [], current, parts => (current.reverse::parts).reverse
  | '/'::cs, current, parts => splitSlashLoop cs [] (current.reverse::parts)
  | c::cs, current, parts => splitSlashLoop cs (c::current) parts

def slashParts (s : String) : List (List Char) := splitSlashLoop s.toList [] []

/- A declarative numeric meaning for the complete original literal spelling.
   Segmentation is exact (one slash); signs, zeros, reduction and bit bounds are
   checked before Rat normalization. No floating point conversion or printer. -/
def RationalSpells (bits : Nat) (s : String) (q : Rat) : Prop :=
  ∃ ns ds n d, slashParts s = [ns,ds] ∧ SignedSpells ns n ∧
    UnsignedSpells ds d ∧ RationalBounds bits n d ∧ q = mkRat n d

def rational? (bits : Nat) (s : String) : Option Rat :=
  match slashParts s with
  | [ns,ds] => do
    let n ← signed? ns
    let d ← unsigned? ds
    if RationalBounds bits n d then some (mkRat n d) else none
  | _ => none

theorem rational_sound {bits : Nat} {s : String} {q : Rat} (h : rational? bits s = some q) : RationalSpells bits s q := by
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
        change (do let d ← unsigned? ds; if RationalBounds bits n d then some (mkRat n d) else none) = some q at h
        rw [ud] at h
        change (if RationalBounds bits n d then some (mkRat n d) else none) = some q at h
        split at h
        · cases h
          exact ⟨ns,ds,n,d,split,signed_sound sn,(unsigned_exact _ _).mp ud,by assumption,rfl⟩
        · contradiction
  · contradiction

theorem rational_complete {bits : Nat} {s : String} {q : Rat} (h : RationalSpells bits s q) : rational? bits s = some q := by
  obtain ⟨ns,ds,n,d,split,sn,ud,bounds,rfl⟩ := h
  unfold rational?
  rw [split]
  dsimp only
  rw [signed_complete sn]
  change ((unsigned? ds).bind _) = some (mkRat n d)
  rw [(unsigned_exact _ _).mpr ud]
  exact if_pos bounds

/- Character reconstruction and the numeric grammar below do NOT call the
   slash splitter. Their connection to the executable splitter is proved. -/
def joinParts : List (List Char) → List Char
  | [] => []
  | [part] => part
  | part::next::rest => part ++ '/'::joinParts (next::rest)

theorem joinParts_last_suffix (front : List (List Char)) (last extra : List Char) :
    joinParts (front++[last++extra]) = joinParts (front++[last])++extra := by
  induction front with
  | nil => rfl
  | cons part front ih =>
    cases front with
    | nil => simp [joinParts,List.append_assoc]
    | cons next front =>
      simp only [List.cons_append,joinParts] at *
      rw [ih]
      simp [List.append_assoc]

theorem joinParts_snoc (front : List (List Char)) (a b : List Char) :
    joinParts (front++[a,b]) = joinParts (front++[a]) ++ '/'::b := by
  induction front with
  | nil => rfl
  | cons part front ih =>
    cases front with
    | nil => simp [joinParts,List.append_assoc]
    | cons next front =>
      simp only [List.cons_append,joinParts] at *
      rw [ih]
      simp [List.append_assoc]

theorem splitSlashLoop_reconstruct (rest current : List Char) (parts : List (List Char)) :
    joinParts (splitSlashLoop rest current parts) =
      joinParts (parts.reverse++[current.reverse])++rest := by
  induction rest generalizing current parts with
  | nil => simp [splitSlashLoop,List.reverse_cons]
  | cons c rest ih =>
    by_cases slash : c = '/'
    · subst c
      simp only [splitSlashLoop,ih,List.reverse_cons,List.reverse_nil,List.append_assoc]
      simp only [List.cons_append,List.nil_append]
      rw [joinParts_snoc]
      simp [List.append_assoc]
    · simp only [splitSlashLoop,slash,ih,List.reverse_cons]
      rw [joinParts_last_suffix]
      simp [List.append_assoc]

theorem slashParts_reconstruct (s : String) : joinParts (slashParts s) = s.toList := by
  simpa only [slashParts,List.reverse_nil,List.nil_append,joinParts,List.nil_append] using
    splitSlashLoop_reconstruct s.toList [] []

theorem scan_without_slash (front rest current : List Char) (parts : List (List Char))
    (clean : ∀ c ∈ front,c ≠ '/') :
    splitSlashLoop (front++rest) current parts = splitSlashLoop rest (front.reverse++current) parts := by
  induction front generalizing current with
  | nil => rfl
  | cons c front ih =>
    have head := clean c (by simp)
    have tail := ih (c::current) (fun d hd => clean d (by simp [hd]))
    simp only [List.cons_append,splitSlashLoop,head]
    rw [tail]
    simp [List.reverse_cons,List.append_assoc]

theorem splitSlashLoop_two_parts (ns ds : List Char)
    (numClean : ∀ c ∈ ns,c ≠ '/') (denClean : ∀ c ∈ ds,c ≠ '/') :
    splitSlashLoop (ns++'/'::ds) [] [] = [ns,ds] := by
  rw [scan_without_slash ns _ [] [] numClean]
  simp only [List.append_nil,splitSlashLoop]
  have den := scan_without_slash ds [] [] [ns] denClean
  simp only [List.append_nil,List.reverse_reverse,splitSlashLoop,List.reverse_cons,List.reverse_nil,List.nil_append] at den ⊢
  exact den

theorem digits_no_slash {cs : List Char} (h : Grammar.Digits cs) : ∀ c ∈ cs,c ≠ '/' := by
  intro c hc same
  subst c
  exact (by decide : ¬ ('0' ≤ '/')) (h.2.1 '/' hc).1

theorem signed_no_slash {cs : List Char} {n : Int} (h : SignedSpells cs n) : ∀ c ∈ cs,c ≠ '/' := by
  cases h with
  | positive cs digits => exact digits_no_slash digits
  | negative cs digits _ =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · decide
    · exact digits_no_slash digits c hc

def RationalText (bits : Nat) (s : String) (q : Rat) : Prop :=
  ∃ ns ds n d, s.toList = ns++'/'::ds ∧ SignedSpells ns n ∧
    UnsignedSpells ds d ∧ RationalBounds bits n d ∧ q = mkRat n d

theorem rationalSpells_iff_text (bits : Nat) (s : String) (q : Rat) : RationalSpells bits s q ↔ RationalText bits s q := by
  constructor
  · rintro ⟨ns,ds,n,d,split,signed,unsigned,bounds,value⟩
    have reconstruction := slashParts_reconstruct s
    rw [split] at reconstruction
    exact ⟨ns,ds,n,d,by simpa only [joinParts] using reconstruction.symm,signed,unsigned,bounds,value⟩
  · rintro ⟨ns,ds,n,d,source,signed,unsigned,bounds,value⟩
    refine ⟨ns,ds,n,d,?_,signed,unsigned,bounds,value⟩
    unfold slashParts
    rw [source]
    exact splitSlashLoop_two_parts ns ds (signed_no_slash signed) (digits_no_slash unsigned.1)

theorem rational_iff_independent_text (bits : Nat) (s : String) (q : Rat) :
    rational? bits s = some q ↔ RationalText bits s q :=
  ⟨fun h => (rationalSpells_iff_text bits s q).mp (rational_sound h),
   fun h => rational_complete ((rationalSpells_iff_text bits s q).mpr h)⟩


end SciCert.Wire.NumericText
