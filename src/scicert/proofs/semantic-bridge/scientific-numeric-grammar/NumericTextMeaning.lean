import ScientificScalars

namespace SciCert.Scientific.NumericText
open SciCert.Wire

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

def RationalText (s : String) (q : Rat) : Prop :=
  ∃ ns ds n d, s.toList = ns++'/'::ds ∧ SignedSpells ns n ∧
    UnsignedSpells ds d ∧ RationalBounds n d ∧ q = mkRat n d

theorem rationalSpells_iff_text (s : String) (q : Rat) : RationalSpells s q ↔ RationalText s q := by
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

theorem rational_iff_independent_text (s : String) (q : Rat) :
    rational? s = some q ↔ RationalText s q :=
  ⟨fun h => (rationalSpells_iff_text s q).mp (rational_sound h),
   fun h => rational_complete ((rationalSpells_iff_text s q).mpr h)⟩

def bogusNumericParser (_ : String) : Option Rat := some 1

theorem shared_helper_acceptance_is_not_numeric_meaning :
    bogusNumericParser "x1/1" = some 1 ∧ ¬ RationalText "x1/1" 1 := by
  refine ⟨rfl,?_⟩
  intro h
  have accepted := (rational_iff_independent_text _ _).mpr h
  have rejected : rational? "x1/1" = none := by decide
  rw [rejected] at accepted
  contradiction

#print axioms joinParts_last_suffix
#print axioms joinParts_snoc
#print axioms splitSlashLoop_reconstruct
#print axioms slashParts_reconstruct
#print axioms scan_without_slash
#print axioms splitSlashLoop_two_parts
#print axioms digits_no_slash
#print axioms signed_no_slash
#print axioms rationalSpells_iff_text
#print axioms rational_iff_independent_text
#print axioms shared_helper_acceptance_is_not_numeric_meaning
end SciCert.Scientific.NumericText
