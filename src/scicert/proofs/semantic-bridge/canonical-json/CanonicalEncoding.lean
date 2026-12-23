import CanonicalValue
import ValueEquality
import DecimalGeneration

namespace SciCert.Wire.Canonical

def encodeCharacter (c : Char) : List Char :=
  if c = '"' then ['\\','"'] else if c = '\\' then ['\\','\\'] else [c]
def encodeBody (chars : List Char) : List Char := chars.flatMap encodeCharacter
def quote (value : String) : List Char := '"' :: (encodeBody value.toList ++ ['"'])

theorem encodeCharacter_grammar {c : Char} (h : Grammar.AsciiPrintable c) :
    Grammar.Character (encodeCharacter c) c := by
  unfold encodeCharacter
  split
  · subst c; exact Grammar.Character.quote
  · split
    · subst c; exact Grammar.Character.backslash
    · exact Grammar.Character.direct c h (by assumption) (by assumption)

theorem encodeBody_grammar {chars : List Char} (h : ∀ c ∈ chars, Grammar.AsciiPrintable c) :
    Grammar.Characters (encodeBody chars) chars := by
  induction chars with
  | nil => exact Grammar.Characters.nil
  | cons c cs ih =>
    exact Grammar.Characters.cons _ _ c cs (encodeCharacter_grammar (h c (by simp)))
      (ih (fun c hc => h c (by simp [hc])))

theorem quote_grammar {value : String} (h : ∀ c ∈ value.toList, Grammar.AsciiPrintable c) :
    Grammar.StringToken (quote value) value :=
  ⟨encodeBody value.toList,value.toList,encodeBody_grammar h,rfl,by simp⟩

theorem quote_injective {a b : String}
    (ha : ∀ c ∈ a.toList, Grammar.AsciiPrintable c)
    (hb : ∀ c ∈ b.toList, Grammar.AsciiPrintable c) (same : quote a = quote b) : a = b :=
  Grammar.string_token_deterministic (quote_grammar ha) (same ▸ quote_grammar hb)

/- Candidate rendering is total. DecimalGeneration/RenderingGrammar and the
   CanonicalCompleteness module prove generation and same-limit acceptance for
   every admitted decoded packet. The explicit parse/equality guard is retained;
   neither the candidate printer nor its completeness is installed as an axiom. -/
mutual
  def render : Value → List Char
    | .null => ['n','u','l','l']
    | .bool true => ['t','r','u','e']
    | .bool false => ['f','a','l','s','e']
    | .integer (.ofNat n) => decimal n
    | .integer (.negSucc n) => '-' :: decimal (n+1)
    | .string s => quote s
    | .array values => '[' :: (renderValues values ++ [']'])
    | .object fields => '{' :: (renderFields fields ++ ['}'])
  def renderValues : List Value → List Char
    | [] => []
    | [v] => render v
    | v::w::tail => render v ++ [','] ++ renderValues (w::tail)
  def renderFields : List (String × Value) → List Char
    | [] => []
    | [(key,value)] => quote key ++ [':'] ++ render value
    | (key,value)::next::tail => quote key ++ [':'] ++ render value ++ [','] ++ renderFields (next::tail)
end

def candidate (value : Value) : List UInt8 :=
  (render (normalize value)).map (fun c => UInt8.ofNat c.toNat)

inductive EncodingError where
  | decoding (cause : Error)
  | roundTripMismatch
  deriving Repr, DecidableEq

def canonicalEncode (value : Value) (limits : Limits := {}) : Except EncodingError (List UInt8) :=
  let bytes := candidate value
  match parseBytes bytes limits with
  | .error cause => .error (.decoding cause)
  | .ok decoded =>
    if valueEq decoded (normalize value) then .ok bytes else .error .roundTripMismatch

def canonicalizeBytes (bytes : List UInt8) (limits : Limits := {}) : Except EncodingError (List UInt8) :=
  match parseBytes bytes limits with
  | .error cause => .error (.decoding cause)
  | .ok value => canonicalEncode value limits

theorem canonicalEncode_sound {value : Value} {limits : Limits} {bytes : List UInt8}
    (h : canonicalEncode value limits = .ok bytes) :
    bytes = candidate value ∧ parseBytes bytes limits = .ok (normalize value) := by
  unfold canonicalEncode at h
  cases parsed : parseBytes (candidate value) limits with
  | error cause => simp [parsed] at h
  | ok decoded =>
    by_cases same : valueEq decoded (normalize value) = true
    · have bytesEq : candidate value = bytes := by simpa [parsed,same] using h
      have decodedEq := (valueEq_iff decoded (normalize value)).mp same
      subst bytes
      exact ⟨rfl,by simpa only [decodedEq] using parsed⟩
    · simp [parsed,same] at h

theorem canonicalEncode_same {a b : Value} (h : Same a b) (limits : Limits) :
    canonicalEncode a limits = canonicalEncode b limits := by
  have same := normalize_same h
  simp only [canonicalEncode,candidate,same]

theorem canonicalEncode_meaning_iff {a b : Value} {bytesA bytesB : List UInt8} {la lb : Limits}
    (wa : WellKeyed a) (wb : WellKeyed b)
    (ha : canonicalEncode a la = .ok bytesA) (hb : canonicalEncode b lb = .ok bytesB) :
    bytesA = bytesB ↔ Same a b := by
  constructor
  · intro same
    have p1 := (canonicalEncode_sound ha).2
    have p2 := (canonicalEncode_sound hb).2
    rw [← same] at p2
    have eq := Grammar.byte_document_value_deterministic
      (Grammar.decoder_sound _ _ _ p1).1 (Grammar.decoder_sound _ _ _ p2).1
    exact (normal_forms_characterize_meaning wa wb).mp eq
  · intro same
    have eq := normalize_same same
    exact (canonicalEncode_sound ha).1.trans (by simpa only [candidate,eq] using (canonicalEncode_sound hb).1.symm)

theorem canonicalizeBytes_sound {input output : List UInt8} {limits : Limits}
    (h : canonicalizeBytes input limits = .ok output) :
    ∃ value, parseBytes input limits = .ok value ∧
      canonicalEncode value limits = .ok output ∧
      parseBytes output limits = .ok (normalize value) ∧ Same value (normalize value) := by
  unfold canonicalizeBytes at h
  cases parsed : parseBytes input limits with
  | error cause => simp [parsed] at h
  | ok value =>
    have encoded : canonicalEncode value limits = .ok output := by simpa [parsed] using h
    exact ⟨value,rfl,encoded,(canonicalEncode_sound encoded).2,accepted_normalization_preserves parsed⟩

theorem canonicalizeBytes_idempotent {input output : List UInt8} {limits : Limits}
    (h : canonicalizeBytes input limits = .ok output) : canonicalizeBytes output limits = .ok output := by
  obtain ⟨value,parsed,encoded,outputParsed,meaning⟩ := canonicalizeBytes_sound h
  unfold canonicalizeBytes
  rw [outputParsed]
  exact (canonicalEncode_same meaning limits).symm.trans encoded

/- Only exact preimage binding is established. SHA256 itself remains a named
   cryptographic boundary: equality of digests is not proved to imply equal
   preimages, and no hash is allowed to replace the observed input-byte check. -/
def domain : List UInt8 :=
  "scicert-core/0.2".toList.map (fun c => UInt8.ofNat c.toNat) ++ [0]
def hashPreimage (canonicalBytes : List UInt8) : List UInt8 := domain ++ canonicalBytes

theorem hashPreimage_injective {a b : List UInt8} (h : hashPreimage a = hashPreimage b) : a = b :=
  List.append_cancel_left h

theorem hashPreimage_meaning_iff {a b : Value} {ba bb : List UInt8} {la lb : Limits}
    (wa : WellKeyed a) (wb : WellKeyed b)
    (ha : canonicalEncode a la = .ok ba) (hb : canonicalEncode b lb = .ok bb) :
    hashPreimage ba = hashPreimage bb ↔ Same a b :=
  ⟨fun h => (canonicalEncode_meaning_iff wa wb ha hb).mp (hashPreimage_injective h),
   fun h => congrArg hashPreimage ((canonicalEncode_meaning_iff wa wb ha hb).mpr h)⟩

#print axioms quote_grammar
#print axioms quote_injective
#print axioms canonicalEncode_sound
#print axioms canonicalEncode_same
#print axioms canonicalEncode_meaning_iff
#print axioms canonicalizeBytes_sound
#print axioms canonicalizeBytes_idempotent
#print axioms hashPreimage_injective
#print axioms hashPreimage_meaning_iff
end SciCert.Wire.Canonical
