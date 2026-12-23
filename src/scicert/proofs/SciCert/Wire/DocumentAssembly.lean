import SciCert.Wire.ParserSoundness
import SciCert.Wire.GrammarAscii

/-! Compositional witnesses of exact JSON syntax. Each token and each container
has a derivation before its parent is assembled. The length witnesses combine
fragment counts without reducing the full byte stream. -/
namespace SciCert.Wire.DocumentAssembly
open Grammar

structure Token where
  chars : List Char
  value : String
  sound : StringToken chars value
  charCount : Nat
  charCount_eq : chars.length = charCount

def token (body value : String)
    (h : stringLoop value.length (body.length+2) (body.toList ++ ['"']) [] 0 = .ok (value,[])) : Token := by
  refine ⟨'"' :: (body.toList ++ ['"']), value, ?_, body.toList.length + 2, by simp <;> omega⟩
  obtain ⟨t, e, ht, _⟩ := string_token_sound h
  have same : body.toList = t := List.append_cancel_right e
  exact same.symm ▸ ht

/-- Independently checked string pieces can be joined without rescanning the prefix. -/
structure Piece where
  body : List Char
  decoded : List Char
  sound : Characters body decoded
  charCount : Nat
  charCount_eq : body.length = charCount

def unescaped (c : Char) : Bool :=
  decide (32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\')

private theorem unescapedCharacters (chars : List Char) (ok : chars.all unescaped = true) :
    Characters chars chars := by
  induction chars with
  | nil => exact .nil
  | cons c rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have character : 32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\' :=
      of_decide_eq_true ok.1
    obtain ⟨lower, upper, noQuote, noBackslash⟩ := character
    exact .cons [c] rest c rest (.direct c ⟨lower, upper⟩ noQuote noBackslash) (ih ok.2)

/-- Check an unescaped lexical fragment without running the escape parser. -/
def plainPiece (spelling : String) (ok : spelling.toList.all unescaped = true) : Piece :=
  ⟨spelling.toList, spelling.toList, unescapedCharacters spelling.toList ok, spelling.toList.length, rfl⟩

def piece (body value : String)
    (h : stringLoop value.length (body.length+2) (body.toList ++ ['"']) [] 0 = .ok (value,[])) : Piece := by
  refine ⟨body.toList, value.toList, ?_, body.toList.length, rfl⟩
  obtain ⟨t,cs,original,ok,e,_⟩ := stringLoop_sound (Nat.zero_le _) h
  have he : body.toList = t := List.append_cancel_right original
  have ev : value = String.mk cs := by simpa using e
  rw [he,ev]
  exact ok

private theorem append_characters {a b c d : List Char} (left : Characters a b) (right : Characters c d) :
    Characters (a ++ c) (b ++ d) := by
  induction left with
  | nil => simpa using right
  | cons head tail ch chars h _ ih =>
    simpa [List.append_assoc] using Characters.cons head (tail ++ c) ch (chars ++ d) h ih

def joinPieces (p q : Piece) : Piece :=
  ⟨p.body ++ q.body, p.decoded ++ q.decoded, append_characters p.sound q.sound,
    p.charCount + q.charCount, by simp [p.charCount_eq, q.charCount_eq]⟩

def finishToken (p : Piece) : Token :=
  ⟨'"' :: (p.body ++ ['"']), String.mk p.decoded, ⟨p.body,p.decoded,p.sound,rfl,rfl⟩,
    p.charCount + 2, by simp [p.charCount_eq] <;> omega⟩

structure Space where
  chars : List Char
  sound : White chars
  charCount : Nat
  charCount_eq : chars.length = charCount

def space (s : String) (ok : s.toList.takeWhile whitespace = s.toList) : Space :=
  ⟨s.toList, ok ▸ white_takeWhile s.toList, s.toList.length, rfl⟩

structure Node where
  chars : List Char
  value : Value
  sound : Core chars value
  charCount : Nat
  charCount_eq : chars.length = charCount

structure Doc where
  chars : List Char
  value : Value
  sound : Document chars value
  charCount : Nat
  charCount_eq : chars.length = charCount

/-- Derive the exact ASCII bytes from the original lexical fragments. -/
def Doc.bytes (d : Doc) : List UInt8 := Canonical.toBytes d.chars

/-- The byte projection maps each checked ASCII character to one byte. -/
theorem Doc.bytes_length (d : Doc) : d.bytes.length = d.charCount := by
  simp [Doc.bytes, Canonical.toBytes, d.charCount_eq]

theorem Doc.bytes_sound (d : Doc) : ByteDocument d.bytes d.value :=
  Canonical.document_toBytes d.sound

/-- Bind an independent original byte capture with a single exact equality.
The grammar derivation already establishes that its character stream is ASCII. -/
theorem Doc.exact_bytes_sound (d : Doc) (bs : List UInt8) (same : d.bytes = bs) :
    ByteDocument bs d.value :=
  same ▸ d.bytes_sound

def quoted (t : Token) : Node := ⟨t.chars, .string t.value, .string _ _ t.sound, t.charCount, t.charCount_eq⟩

def intNode (s : String) (v : Int) (h : integer s.toList = .ok (v,[])) : Node := by
  refine ⟨s.toList, .integer v, .integer _ _ ?_, s.toList.length, rfl⟩
  obtain ⟨t,e,ht⟩ := integer_sound h
  simp only [List.append_nil] at e
  exact e.symm ▸ ht

def framed (l : Space) (n : Node) (r : Space) : Doc :=
  ⟨l.chars ++ n.chars ++ r.chars, n.value, .framed _ _ _ _ l.sound n.sound r.sound,
    l.charCount + n.charCount + r.charCount, by simp [l.charCount_eq, n.charCount_eq, r.charCount_eq, Nat.add_assoc]⟩

structure Items where
  chars : List Char
  head : Value
  tail : List Value
  sound : Elements chars (head::tail)
  charCount : Nat
  charCount_eq : chars.length = charCount

def one (d : Doc) : Items := ⟨d.chars, d.value, [], .one _ _ d.sound, d.charCount, d.charCount_eq⟩
def prepend (d : Doc) (t : Items) : Items :=
  ⟨d.chars ++ [','] ++ t.chars, d.value, t.head :: t.tail, .more _ _ _ _ _ d.sound t.sound,
    d.charCount + 1 + t.charCount, by simp [d.charCount_eq, t.charCount_eq] <;> omega⟩
def array (xs : Items) : Node :=
  ⟨'[' :: (xs.chars ++ [']']), .array (xs.head::xs.tail), .array _ _ xs.sound,
    xs.charCount + 2, by simp [xs.charCount_eq] <;> omega⟩
def emptyArray (s : Space) : Node :=
  ⟨'[' :: (s.chars ++ [']']), .array [], .array _ _ (.empty _ s.sound),
    s.charCount + 2, by simp [s.charCount_eq] <;> omega⟩

structure Member where
  chars : List Char
  field : String × Value
  sound : Field chars field
  charCount : Nat
  charCount_eq : chars.length = charCount

def member (l : Space) (k : Token) (m : Space) (d : Doc) : Member :=
  ⟨l.chars ++ k.chars ++ m.chars ++ [':'] ++ d.chars, (k.value,d.value), .entry _ _ _ _ _ _ l.sound k.sound m.sound d.sound,
    l.charCount + k.charCount + m.charCount + 1 + d.charCount,
    by simp [l.charCount_eq, k.charCount_eq, m.charCount_eq, d.charCount_eq] <;> omega⟩

structure Entries where
  chars : List Char
  head : String × Value
  tail : List (String × Value)
  sound : Members chars (head::tail)
  charCount : Nat
  charCount_eq : chars.length = charCount

def lastEntry (e : Member) : Entries := ⟨e.chars, e.field, [], .one _ _ e.sound, e.charCount, e.charCount_eq⟩
def prependEntry (e : Member) (t : Entries) (fresh : e.field.1 ∉ (t.head::t.tail).map Prod.fst) : Entries :=
  ⟨e.chars ++ [','] ++ t.chars, e.field, t.head::t.tail,
   .more _ _ _ _ _ e.sound t.sound (fun _ mem eq => fresh (eq ▸ List.mem_map_of_mem mem)),
   e.charCount + 1 + t.charCount, by simp [e.charCount_eq, t.charCount_eq] <;> omega⟩
def object (xs : Entries) : Node :=
  ⟨'{' :: (xs.chars ++ ['}']), .object (xs.head::xs.tail), .object _ _ xs.sound,
    xs.charCount + 2, by simp [xs.charCount_eq] <;> omega⟩
def emptyObject (s : Space) : Node :=
  ⟨'{' :: (s.chars ++ ['}']), .object [], .object _ _ (.empty _ s.sound),
    s.charCount + 2, by simp [s.charCount_eq] <;> omega⟩

def nullNode : Node := ⟨['n','u','l','l'], .null, .null, 4, rfl⟩
def trueNode : Node := ⟨['t','r','u','e'], .bool true, .true, 4, rfl⟩
def falseNode : Node := ⟨['f','a','l','s','e'], .bool false, .false, 5, rfl⟩

theorem byte_document (d : Doc) (bs : List UInt8)
    (ascii : bs.all (fun b => b.toNat ≤ 127) = true)
    (same : bs.map (fun b => Char.ofNat b.toNat) = d.chars) : ByteDocument bs d.value := by
  refine ⟨?_,same ▸ d.sound⟩
  simpa using ascii

#print axioms byte_document
#print axioms Doc.bytes_sound
#print axioms Doc.exact_bytes_sound
end SciCert.Wire.DocumentAssembly
