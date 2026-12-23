import SciCert.Wire.StrictJson

/- Independent declarative syntax and structural metrics; these relations do not
   call the executable decoder. DecoderSound is a proposition proved separately
   by ResourceSoundness.decoder_sound; GrammarCompleteness.decoder_complete
   separately proves DecoderComplete. Scientific typing/denotation is later. -/
namespace SciCert.Wire.Grammar

inductive White : List Char → Prop
  | nil : White []
  | cons (c : Char) (rest : List Char)
      (allowed : c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')
      (tail : White rest) : White (c :: rest)

def AsciiPrintable (c : Char) : Prop := 32 ≤ c.toNat ∧ c.toNat ≤ 126

inductive HexDigit : Char → Nat → Prop
  | decimal (c : Char) (lower : '0' ≤ c) (upper : c ≤ '9') :
      HexDigit c (c.toNat - '0'.toNat)
  | lower (c : Char) (lo : 'a' ≤ c) (hi : c ≤ 'f') :
      HexDigit c (c.toNat - 'a'.toNat + 10)
  | upper (c : Char) (lo : 'A' ≤ c) (hi : c ≤ 'F') :
      HexDigit c (c.toNat - 'A'.toNat + 10)

inductive Character : List Char → Char → Prop
  | direct (c : Char) (printable : AsciiPrintable c)
      (notQuote : c ≠ '"') (notSlash : c ≠ '\\') : Character [c] c
  | quote : Character ['\\','"'] '"'
  | backslash : Character ['\\','\\'] '\\'
  | slash : Character ['\\','/'] '/'
  | unicode (a b c d : Char) (na nb nc nd : Nat)
      (ha : HexDigit a na) (hb : HexDigit b nb) (hc : HexDigit c nc) (hd : HexDigit d nd)
      (printable : 32 ≤ ((na*16+nb)*16+nc)*16+nd ∧ ((na*16+nb)*16+nc)*16+nd ≤ 126) :
      Character ['\\','u',a,b,c,d] (Char.ofNat (((na*16+nb)*16+nc)*16+nd))

inductive Characters : List Char → List Char → Prop
  | nil : Characters [] []
  | cons (head tail : List Char) (c : Char) (cs : List Char)
      (h : Character head c) (t : Characters tail cs) : Characters (head ++ tail) (c :: cs)

def StringToken (input : List Char) (value : String) : Prop :=
  ∃ body chars, Characters body chars ∧ input = '"' :: (body ++ ['"']) ∧ value = String.mk chars

def DecimalValue (digits : List Char) : Nat :=
  digits.foldl (fun n c => n*10 + (c.toNat - '0'.toNat)) 0

def Digits (digits : List Char) : Prop :=
  digits ≠ [] ∧ (∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') ∧
    (digits.length = 1 ∨ digits.head? ≠ some '0')

inductive IntegerToken : List Char → Int → Prop
  | nonnegative (digits : List Char) (hd : Digits digits)
      (width : digits.length ≤ 20) (bound : DecimalValue digits < 2^63) :
      IntegerToken digits (Int.ofNat (DecimalValue digits))
  | negative (digits : List Char) (hd : Digits digits)
      (width : digits.length + 1 ≤ 20)
      (nonzero : 0 < DecimalValue digits) (bound : DecimalValue digits ≤ 2^63) :
      IntegerToken ('-' :: digits) (-(Int.ofNat (DecimalValue digits)))

mutual
  inductive Document : List Char → Value → Prop
    | framed (left body right : List Char) (v : Value)
        (l : White left) (b : Core body v) (r : White right) :
        Document (left ++ body ++ right) v
  inductive Core : List Char → Value → Prop
    | null : Core ['n','u','l','l'] .null
    | true : Core ['t','r','u','e'] (.bool true)
    | false : Core ['f','a','l','s','e'] (.bool false)
    | integer (input : List Char) (v : Int) (token : IntegerToken input v) : Core input (.integer v)
    | string (input : List Char) (v : String) (token : StringToken input v) : Core input (.string v)
    | array (input : List Char) (vs : List Value) (items : Elements input vs) :
        Core ('[' :: (input ++ [']'])) (.array vs)
    | object (input : List Char) (fields : List (String × Value)) (items : Members input fields) :
        Core ('{' :: (input ++ ['}'])) (.object fields)
  inductive Elements : List Char → List Value → Prop
    | empty (input : List Char) (white : White input) : Elements input []
    | one (input : List Char) (v : Value) (item : Document input v) : Elements input [v]
    | more (head tail : List Char) (v w : Value) (vs : List Value)
        (h : Document head v) (t : Elements tail (w :: vs)) :
        Elements (head ++ [','] ++ tail) (v :: w :: vs)
  inductive Field : List Char → (String × Value) → Prop
    | entry (left key middle value : List Char) (k : String) (v : Value)
        (l : White left) (kt : StringToken key k) (m : White middle) (vt : Document value v) :
        Field (left ++ key ++ middle ++ [':'] ++ value) (k,v)
  inductive Members : List Char → List (String × Value) → Prop
    | empty (input : List Char) (white : White input) : Members input []
    | one (input : List Char) (field : String × Value) (item : Field input field) : Members input [field]
    | more (head tail : List Char) (field next : String × Value) (fields : List (String × Value))
        (h : Field head field) (t : Members tail (next :: fields))
        (fresh : ∀ kv ∈ next :: fields, kv.1 ≠ field.1) :
        Members (head ++ [','] ++ tail) (field :: next :: fields)
end

/- Semantic structural metrics. A key is a node one level below its object.
    Empty containers consume a lexical nesting level even without children.
    Both metrics matter: this intentionally does not identify empty-array height
    with the maximum depth of a nonexistent element. -/
mutual
  inductive Shape : Value → Nat → Nat → Nat → Prop
    | null : Shape .null 1 0 0
    | bool (b : Bool) : Shape (.bool b) 1 0 0
    | integer (n : Int) : Shape (.integer n) 1 0 0
    | string (s : String) : Shape (.string s) 1 0 s.length
    | array (vs : List Value) (nodes depth chars : Nat) (s : Shapes vs nodes depth chars) :
        Shape (.array vs) (nodes+1) (depth+1) chars
    | object (fields : List (String × Value)) (nodes depth chars : Nat)
        (s : FieldShapes fields nodes depth chars) :
        Shape (.object fields) (nodes+1) (depth+1) chars
  inductive Shapes : List Value → Nat → Nat → Nat → Prop
    | nil : Shapes [] 0 0 0
    | cons (v : Value) (vs : List Value) (n d c ns ds cs : Nat)
        (h : Shape v n d c) (t : Shapes vs ns ds cs) :
        Shapes (v :: vs) (n+ns) (max d ds) (max c cs)
  inductive FieldShapes : List (String × Value) → Nat → Nat → Nat → Prop
    | nil : FieldShapes [] 0 0 0
    | cons (k : String) (v : Value) (fields : List (String × Value)) (n d c ns ds cs : Nat)
        (h : Shape v n d c) (t : FieldShapes fields ns ds cs) :
        FieldShapes ((k,v) :: fields) (n+1+ns) (max d ds) (max k.length (max c cs))
end

def Admissible (limits : Limits) (bytes : List UInt8) (v : Value) : Prop :=
  0 < limits.bytes ∧ 0 < limits.depth ∧ 0 < limits.nodes ∧ 0 < limits.stringChars ∧
  bytes.length ≤ limits.bytes ∧ ∃ nodes depth chars, Shape v nodes depth chars ∧
    nodes ≤ limits.nodes ∧ depth ≤ limits.depth ∧ chars ≤ limits.stringChars

def ByteDocument (bytes : List UInt8) (v : Value) : Prop :=
  (∀ b ∈ bytes, b.toNat ≤ 127) ∧ Document (bytes.map fun b => Char.ofNat b.toNat) v

/-- Universal soundness proposition, proved by ResourceSoundness.decoder_sound. -/
def DecoderSound : Prop := ∀ bytes limits v,
  parseBytes bytes limits = .ok v → ByteDocument bytes v ∧ Admissible limits bytes v

/-- Completeness proposition, proved by GrammarCompleteness.decoder_complete. -/
def DecoderComplete : Prop := ∀ bytes limits v,
  ByteDocument bytes v → Admissible limits bytes v → parseBytes bytes limits = .ok v

end SciCert.Wire.Grammar
