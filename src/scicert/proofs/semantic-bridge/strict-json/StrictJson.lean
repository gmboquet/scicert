import Std

/- A total reference decoder for the strict JSON wire grammar. This is research
   toward B12, not yet a replacement for schema/typing/statement correspondence. -/
namespace SciCert.Wire

inductive Value where
  | null
  | bool (value : Bool)
  | integer (value : Int)
  | string (value : String)
  | array (values : List Value)
  | object (fields : List (String × Value))
  deriving Repr

inductive Error where
  | syntax | integerLimit | noncanonicalInteger | floatToken
  | duplicateKey | nonAscii | stringLimit | nodeLimit | depthLimit
  | byteLimit | fuelLimit | invalidLimits | bom
  deriving Repr, BEq, DecidableEq

structure Limits where
  bytes : Nat := 64 * 1024 * 1024
  depth : Nat := 128
  nodes : Nat := 2000000
  stringChars : Nat := 8192
  deriving Repr

structure Parsed where
  value : Value
  rest : List Char
  nodesLeft : Nat
  deriving Repr

def whitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def ws (input : List Char) : List Char := input.dropWhile whitespace

def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def printable (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126

/-- The backslash has already been consumed. This small total decoder is kept
    separate so its exact consumed prefix can be proved against the grammar. -/
def escape : List Char → Except Error (Char × List Char)
  | '"' :: tail => .ok ('"', tail)
  | '\\' :: tail => .ok ('\\', tail)
  | '/' :: tail => .ok ('/', tail)
  | 'u' :: a :: b :: c :: d :: tail =>
    match hex a, hex b, hex c, hex d with
    | some a, some b, some c, some d =>
      let code := ((a * 16 + b) * 16 + c) * 16 + d
      if 32 ≤ code ∧ code ≤ 126 then .ok (Char.ofNat code, tail)
      else .error .nonAscii
    | _, _, _, _ => .error .syntax
  | 'b' :: _ | 'f' :: _ | 'n' :: _ | 'r' :: _ | 't' :: _ => .error .nonAscii
  | _ => .error .syntax

/-- The opening quote has already been consumed. Escapes are decoded before
    checking printable ASCII and the decoded-character bound. -/
def stringLoop (limit : Nat) : Nat → List Char → List Char → Nat → Except Error (String × List Char)
  | 0, _, _, _ => .error .fuelLimit
  | fuel + 1, input, acc, count => do
    match input with
    | [] => .error .syntax
    | '"' :: rest => .ok (String.mk acc.reverse, rest)
    | '\\' :: rest =>
      let (c, tail) ← escape rest
      if count ≥ limit then .error .stringLimit
      else stringLoop limit fuel tail (c :: acc) (count + 1)
    | c :: rest =>
      if !printable c then .error .nonAscii
      else if count ≥ limit then .error .stringLimit
      else stringLoop limit fuel rest (c :: acc) (count + 1)

def consumeWord : List Char → List Char → Option (List Char)
  | [], input => some input
  | expected :: tail, found :: rest => if expected == found then consumeWord tail rest else none
  | _, _ => none

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def integer (input : List Char) : Except Error (Int × List Char) := do
  let (negative, body) := match input with
    | '-' :: rest => (true, rest)
    | _ => (false, input)
  let digits := body.takeWhile digit
  let rest := body.dropWhile digit
  if digits.isEmpty then .error .syntax
  else if digits.length + (if negative then 1 else 0) > 20 then .error .integerLimit
  else if digits.length > 1 && digits.head? == some '0' then .error .noncanonicalInteger
  else if rest.head? == some '.' || rest.head? == some 'e' || rest.head? == some 'E' then
    .error .floatToken
  else
    let magnitude := digits.foldl (fun total c => total * 10 + (c.toNat - '0'.toNat)) 0
    if negative && magnitude == 0 then .error .noncanonicalInteger
    else if (negative && magnitude > 2^63) || (!negative && magnitude ≥ 2^63) then
      .error .integerLimit
    else .ok ((if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude), rest)

mutual
  def parseValue (limits : Limits) : Nat → Nat → Nat → List Char → Except Error Parsed
    | 0, _, _, _ => .error .fuelLimit
    | fuel + 1, depth, nodes, input => do
      if depth > limits.depth then .error .depthLimit
      else if nodes == 0 then .error .nodeLimit
      else
        let input := ws input
        let nodes := nodes - 1
        match input with
        | [] => .error .syntax
        | '"' :: rest =>
          let (value, rest) ← stringLoop limits.stringChars (fuel + 1) rest [] 0
          .ok ⟨.string value, rest, nodes⟩
        | '[' :: rest =>
          if depth ≥ limits.depth then .error .depthLimit
          else match ws rest with
            | ']' :: tail => .ok ⟨.array [], tail, nodes⟩
            | tail => parseArray limits fuel (depth + 1) nodes tail []
        | '{' :: rest =>
          if depth ≥ limits.depth then .error .depthLimit
          else match ws rest with
            | '}' :: tail => .ok ⟨.object [], tail, nodes⟩
            | tail => parseObject limits fuel (depth + 1) nodes tail []
        | 't' :: rest =>
          match consumeWord ['r','u','e'] rest with
          | some tail => .ok ⟨.bool true, tail, nodes⟩
          | none => .error .syntax
        | 'f' :: rest =>
          match consumeWord ['a','l','s','e'] rest with
          | some tail => .ok ⟨.bool false, tail, nodes⟩
          | none => .error .syntax
        | 'n' :: rest =>
          match consumeWord ['u','l','l'] rest with
          | some tail => .ok ⟨.null, tail, nodes⟩
          | none => .error .syntax
        | c :: _ =>
          if digit c || c == '-' then
            let (value, tail) ← integer input
            .ok ⟨.integer value, tail, nodes⟩
          else .error .syntax

  termination_by structural fuel _ _ _ => fuel

  def parseArray (limits : Limits) : Nat → Nat → Nat → List Char → List Value → Except Error Parsed
    | 0, _, _, _, _ => .error .fuelLimit
    | fuel + 1, depth, nodes, input, acc => do
      let next ← parseValue limits fuel depth nodes input
      match ws next.rest with
      | ']' :: tail => .ok ⟨.array (next.value :: acc).reverse, tail, next.nodesLeft⟩
      | ',' :: tail => parseArray limits fuel depth next.nodesLeft tail (next.value :: acc)
      | _ => .error .syntax

  termination_by structural fuel _ _ _ _ => fuel

  def parseObject (limits : Limits) : Nat → Nat → Nat → List Char → List (String × Value) → Except Error Parsed
    | 0, _, _, _, _ => .error .fuelLimit
    | fuel + 1, depth, nodes, input, acc => do
      if depth > limits.depth then .error .depthLimit
      else if nodes == 0 then .error .nodeLimit
      else match ws input with
        | '"' :: rest =>
          let (key, tail) ← stringLoop limits.stringChars (fuel + 1) rest [] 0
          if acc.any (fun entry => entry.1 == key) then .error .duplicateKey
          else match ws tail with
            | ':' :: tail =>
              let next ← parseValue limits fuel depth (nodes - 1) tail
              match ws next.rest with
              | '}' :: tail => .ok ⟨.object ((key,next.value) :: acc).reverse, tail, next.nodesLeft⟩
              | ',' :: tail => parseObject limits fuel depth next.nodesLeft tail ((key,next.value) :: acc)
              | _ => .error .syntax
            | _ => .error .syntax
        | _ => .error .syntax
  termination_by structural fuel _ _ _ _ => fuel
end

/-- Byte entry point: all accepted wire values have ASCII semantic strings, so
    literal non-ASCII UTF-8 cannot occur in an accepted JSON packet. Unicode
    escapes for printable ASCII are handled by stringLoop. -/
def parseBytes (bytes : List UInt8) (limits : Limits := {}) : Except Error Value := do
  if limits.bytes == 0 || limits.depth == 0 || limits.nodes == 0 || limits.stringChars == 0 then
    .error .invalidLimits
  else if bytes.length > limits.bytes then .error .byteLimit
  else if bytes.take 3 == [239,187,191] then .error .bom
  else if !bytes.all (fun byte => byte.toNat ≤ 127) then .error .nonAscii
  else
    let input := bytes.map (fun byte => Char.ofNat byte.toNat)
    let result ← parseValue limits (2 * bytes.length + 4) 0 limits.nodes input
    if (ws result.rest).isEmpty then .ok result.value else .error .syntax

/-- Text convenience entry. Original packet identity must use parseBytes. The
    ASCII guard makes character-to-byte conversion exact; unlike String.toUTF8,
    this path also normalizes on string literals in the Lean kernel. No claim
    about an external byte buffer follows from calling this convenience entry. -/
def parse (source : String) (limits : Limits := {}) : Except Error Value :=
  let chars := source.toList
  if chars.all (fun c => c.toNat ≤ 127) then
    parseBytes (chars.map (fun c => UInt8.ofNat c.toNat)) limits
  else .error .nonAscii

end SciCert.Wire
