import SciCert.Wire.RationalText

/-! Executable parser for the explicitly bounded language/v1 native fragment.
The entry point in `ParserSoundness` additionally requires an independent
source/grammar/span/resource relation. This file alone is not an admission
authority, a complete Draft 6 parser, or a verified compiler. -/
namespace SciCert.Language.V1.Parser

structure Span where
  start : Nat
  finish : Nat
  line : Nat
  column : Nat
  deriving DecidableEq

structure Limits where
  maxSourceBytes : Nat := 1000000
  maxTokens : Nat := 100000
  maxDepth : Nat := 64
  maxNumericDigits : Nat := 128
  maxDecimalExponent : Nat := 4096
  maxStringBytes : Nat := 65536
  maxDeclarations : Nat := 4096
  deriving DecidableEq

def defaultLimits : Limits := {}

inductive TokenKind where
  | word (value : String)
  | number (text : String)
  | text (value : String)
  | symbol (value : String)
  | eof
  deriving DecidableEq

structure Token where
  kind : TokenKind
  location : Span
  deriving DecidableEq

instance : Inhabited Token := ⟨⟨.eof, ⟨0, 0, 1, 1⟩⟩⟩

inductive TypeAnnotation where
  | primitive (location : Span) (name : String)
  deriving DecidableEq

inductive Expr where
    | number (location : Span) (text : String)
    | string (location : Span) (value : String)
    | boolean (location : Span) (value : Bool)
    | name (location : Span) (name : String)
    | array (location : Span) (items : List Expr)
    | record (location : Span) (memberSpans : List Span) (memberNames : List String) (members : List Expr)
    | unary (location : Span) (operator : String) (operand : Expr)
    | binary (location : Span) (operator : String) (left right : Expr)
    | conditional (location : Span) (condition thenBranch elseBranch : Expr)
    | call (location : Span) (callee : Expr) (argumentSpans : List Span)
      (argumentNames : List (Option String)) (arguments : List Expr)
    | field (location : Span) (value : Expr) (name : String)
    | index (location : Span) (value : Expr) (indices : List Expr)
    | group (location : Span) (value : Expr)

/- Structural equality is explicit because the deriving handler does not
support recursive occurrences below `List`. -/
mutual
  def exprDecEq (a b : Expr) : Decidable (a = b) :=
    match a, b with
    | .number s text, .number t other => decidable_of_iff (s = t ∧ text = other) (by simp)
    | .string s value, .string t other => decidable_of_iff (s = t ∧ value = other) (by simp)
    | .boolean s value, .boolean t other => decidable_of_iff (s = t ∧ value = other) (by simp)
    | .name s name, .name t other => decidable_of_iff (s = t ∧ name = other) (by simp)
    | .array s items, .array t other =>
        letI := exprListDecEq items other
        decidable_of_iff (s = t ∧ items = other) (by simp)
    | .record s spans names members, .record t otherSpans otherNames otherMembers =>
        letI := exprListDecEq members otherMembers
        decidable_of_iff (s = t ∧ spans = otherSpans ∧ names = otherNames ∧ members = otherMembers) (by simp)
    | .unary s operator operand, .unary t otherOperator otherOperand =>
        letI := exprDecEq operand otherOperand
        decidable_of_iff (s = t ∧ operator = otherOperator ∧ operand = otherOperand) (by simp)
    | .binary s operator left right, .binary t otherOperator otherLeft otherRight =>
        letI := exprDecEq left otherLeft
        letI := exprDecEq right otherRight
        decidable_of_iff (s = t ∧ operator = otherOperator ∧ left = otherLeft ∧ right = otherRight) (by simp)
    | .conditional s condition thenBranch elseBranch,
        .conditional t otherCondition otherThen otherElse =>
        letI := exprDecEq condition otherCondition
        letI := exprDecEq thenBranch otherThen
        letI := exprDecEq elseBranch otherElse
        decidable_of_iff (s = t ∧ condition = otherCondition ∧ thenBranch = otherThen ∧ elseBranch = otherElse) (by simp)
    | .call s callee spans names arguments,
        .call t otherCallee otherSpans otherNames otherArguments =>
        letI := exprDecEq callee otherCallee
        letI := exprListDecEq arguments otherArguments
        decidable_of_iff (s = t ∧ callee = otherCallee ∧ spans = otherSpans ∧ names = otherNames ∧ arguments = otherArguments) (by simp)
    | .field s value name, .field t otherValue otherName =>
        letI := exprDecEq value otherValue
        decidable_of_iff (s = t ∧ value = otherValue ∧ name = otherName) (by simp)
    | .index s value indices, .index t otherValue otherIndices =>
        letI := exprDecEq value otherValue
        letI := exprListDecEq indices otherIndices
        decidable_of_iff (s = t ∧ value = otherValue ∧ indices = otherIndices) (by simp)
    | .group s value, .group t otherValue =>
        letI := exprDecEq value otherValue
        decidable_of_iff (s = t ∧ value = otherValue) (by simp)
    | .number _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .number _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .string _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .boolean _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .record _ _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .call _ _ _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .field _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _ _, .group _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .number _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .string _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .boolean _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .name _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .array _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .record _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .unary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .binary _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .conditional _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .call _ _ _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .field _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .group _ _, .index _ _ _ => isFalse (fun h => Expr.noConfusion h)
  termination_by structural a

  def exprListDecEq (values others : List Expr) : Decidable (values = others) :=
    match values, others with
    | [], [] => isTrue rfl
    | value :: rest, other :: otherRest =>
        letI := exprDecEq value other
        letI := exprListDecEq rest otherRest
        decidable_of_iff (value = other ∧ rest = otherRest) (by simp)
    | [], _ :: _ => isFalse (fun h => List.noConfusion h)
    | _ :: _, [] => isFalse (fun h => List.noConfusion h)
  termination_by structural values
end

instance : DecidableEq Expr := exprDecEq

structure Parameter where
  location : Span
  name : String
  annotation : TypeAnnotation
  deriving DecidableEq

structure ReturnStatement where
  location : Span
  value : Expr
  deriving DecidableEq

structure InputDeclaration where
  location : Span
  name : String
  annotation : TypeAnnotation
  deriving DecidableEq

structure LetDeclaration where
  location : Span
  name : String
  annotation : Option TypeAnnotation
  value : Expr
  deriving DecidableEq

structure FunctionDeclaration where
  location : Span
  name : String
  parameters : List Parameter
  result : TypeAnnotation
  body : ReturnStatement
  deriving DecidableEq

inductive Declaration where
  | input (value : InputDeclaration)
  | letBinding (value : LetDeclaration)
  | function (value : FunctionDeclaration)
  deriving DecidableEq

structure Module where
  language : String
  languageSpan : Span
  name : String
  nameSpan : Span
  version : String
  versionSpan : Span
  declarations : List Declaration
  deriving DecidableEq

/-- Public host-shaped module: private header spans and grouping nodes disappear. -/
structure HostModule where
  language : String
  name : String
  version : String
  declarations : List Declaration
  deriving DecidableEq

def Expr.span : Expr → Span
  | .number s _ | .string s _ | .boolean s _ | .name s _ | .array s _
  | .record s _ _ _ | .unary s _ _ | .binary s _ _ _ | .conditional s _ _ _
  | .call s _ _ _ _ | .field s _ _ | .index s _ _ | .group s _ => s

def Expr.withSpan (span : Span) : Expr → Expr
  | .number _ text => .number span text
  | .string _ value => .string span value
  | .boolean _ value => .boolean span value
  | .name _ identifier => .name span identifier
  | .array _ items => .array span items
  | .record _ spans names members => .record span spans names members
  | .unary _ operator operand => .unary span operator operand
  | .binary _ operator left right => .binary span operator left right
  | .conditional _ condition thenBranch elseBranch =>
      .conditional span condition thenBranch elseBranch
  | .call _ callee spans names arguments => .call span callee spans names arguments
  | .field _ value identifier => .field span value identifier
  | .index _ value indices => .index span value indices
  | .group _ value => .group span value

mutual
  def eraseGroups : Expr → Expr
    | .number s text => .number s text
    | .string s value => .string s value
    | .boolean s value => .boolean s value
    | .name s name => .name s name
    | .array s items => .array s (eraseExpressions items)
    | .record s spans names members => .record s spans names (eraseExpressions members)
    | .unary s operator operand => .unary s operator (eraseGroups operand)
    | .binary s operator left right =>
        .binary s operator (eraseGroups left) (eraseGroups right)
    | .conditional s condition thenBranch elseBranch =>
        .conditional s (eraseGroups condition) (eraseGroups thenBranch) (eraseGroups elseBranch)
    | .call s callee spans names arguments =>
        .call s (eraseGroups callee) spans names (eraseExpressions arguments)
    | .field s value name => .field s (eraseGroups value) name
    | .index s value indices => .index s (eraseGroups value) (eraseExpressions indices)
    | .group s value => (eraseGroups value).withSpan s

  def eraseExpressions : List Expr → List Expr
    | [] => []
    | value :: rest => eraseGroups value :: eraseExpressions rest
end

def eraseDeclaration : Declaration → Declaration
  | .input value => .input value
  | .letBinding value => .letBinding { value with value := eraseGroups value.value }
  | .function value => .function { value with body :=
      { value.body with value := eraseGroups value.body.value } }

def hostView (module : Module) : HostModule :=
  ⟨module.language, module.name, module.version, module.declarations.map eraseDeclaration⟩

def asciiByte (value : Nat) : UInt8 := UInt8.ofNat value

def isDigit (byte : UInt8) : Bool := 48 ≤ byte.toNat && byte.toNat ≤ 57

def isLetter (byte : UInt8) : Bool :=
  (65 ≤ byte.toNat && byte.toNat ≤ 90) || (97 ≤ byte.toNat && byte.toNat ≤ 122)

def isIdentifierStart (byte : UInt8) : Bool := isLetter byte || byte.toNat == 95

def isIdentifierTail (byte : UInt8) : Bool := isIdentifierStart byte || isDigit byte

def isContinuation (byte : UInt8) : Bool := 128 ≤ byte.toNat && byte.toNat ≤ 191

def scalarCount (bytes : List UInt8) : Nat := bytes.countP (fun byte => !isContinuation byte)

/-- Pure UTF-8 decoding is required here: the standard `String.fromUTF8?`
is opaque to kernel reduction in closed per-input certificates. -/
def decodeUtf8 : List UInt8 → Option (List Char)
  | [] => some []
  | first :: rest =>
      if first.toNat < 128 then
        match decodeUtf8 rest with
        | some chars => some (Char.ofNat first.toNat :: chars)
        | none => none
      else if 194 ≤ first.toNat && first.toNat ≤ 223 then
        match rest with
        | second :: tail =>
            if isContinuation second then
              match decodeUtf8 tail with
              | some chars =>
                  some (Char.ofNat ((first.toNat - 192) * 64 + second.toNat - 128) :: chars)
              | none => none
            else none
        | [] => none
      else if 224 ≤ first.toNat && first.toNat ≤ 239 then
        match rest with
        | second :: third :: tail =>
            let secondValid := isContinuation second &&
              (first.toNat != 224 || second.toNat ≥ 160) &&
              (first.toNat != 237 || second.toNat ≤ 159)
            if secondValid && isContinuation third then
              match decodeUtf8 tail with
              | some chars =>
                  some (Char.ofNat ((first.toNat - 224) * 4096 +
                    (second.toNat - 128) * 64 + third.toNat - 128) :: chars)
              | none => none
            else none
        | _ => none
      else if 240 ≤ first.toNat && first.toNat ≤ 244 then
        match rest with
        | second :: third :: fourth :: tail =>
            let secondValid := isContinuation second &&
              (first.toNat != 240 || second.toNat ≥ 144) &&
              (first.toNat != 244 || second.toNat ≤ 143)
            if secondValid && isContinuation third && isContinuation fourth then
              match decodeUtf8 tail with
              | some chars =>
                  some (Char.ofNat ((first.toNat - 240) * 262144 +
                    (second.toNat - 128) * 4096 + (third.toNat - 128) * 64 +
                    fourth.toNat - 128) :: chars)
              | none => none
            else none
        | _ => none
      else none

def bytesString (bytes : List UInt8) : Option String :=
  match decodeUtf8 bytes with
  | some chars => some (String.mk chars)
  | none => none

def encodeUtf8Char (char : Char) : List UInt8 :=
  let value := char.toNat
  if value < 128 then [asciiByte value]
  else if value < 2048 then
    [asciiByte (192 + value / 64), asciiByte (128 + value % 64)]
  else if value < 65536 then
    [asciiByte (224 + value / 4096), asciiByte (128 + (value / 64) % 64),
      asciiByte (128 + value % 64)]
  else
    [asciiByte (240 + value / 262144), asciiByte (128 + (value / 4096) % 64),
      asciiByte (128 + (value / 64) % 64), asciiByte (128 + value % 64)]

def utf8Bytes (value : String) : List UInt8 := value.toList.flatMap encodeUtf8Char

def asciiString (bytes : List UInt8) : String :=
  String.mk (bytes.map fun byte => Char.ofNat byte.toNat)

def keyword : String → Bool
  | "language" | "module" | "version" | "import" | "as" | "input" | "type"
  | "record" | "enum" | "fn" | "foreign" | "with" | "let" | "var" | "return"
  | "if" | "then" | "else" | "for" | "in" | "while" | "parallel"
  | "collect" | "emit" | "break" | "continue" | "match" | "true" | "false"
  | "and" | "or" | "not" | "parameter" | "output" | "equation"
  | "constraint" | "dataset" | "distribution"
  | "experiment" | "inference" | "validation" | "claim" | "assurance" | "submission"
  | "study" => true
  | _ => false

def primitiveType : String → Bool
  | "Type" | "Integer" | "Rational" | "Real" | "Bool" | "String" => true
  | _ => false

/-- Canonical unsigned integer bytes: `0` or a nonzero digit followed by digits. -/
def validUnsigned (digits : List UInt8) : Bool :=
  match digits with
  | [] => false
  | [digit] => isDigit digit
  | first :: rest => 49 ≤ first.toNat && first.toNat ≤ 57 && rest.all isDigit

def decimalValue (digits : List UInt8) : Nat :=
  digits.foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0

structure Scan (α : Type) where
  value : α
  rest : List UInt8
  finish : Nat

def scanIdentifier (offset : Nat) : List UInt8 → Scan (List UInt8)
  | byte :: rest =>
      if isIdentifierTail byte then
        let next := scanIdentifier (offset + 1) rest
        ⟨byte :: next.value, next.rest, next.finish⟩
      else ⟨[], byte :: rest, offset⟩
  | [] => ⟨[], [], offset⟩

def scanDigits (offset : Nat) : List UInt8 → Scan (List UInt8)
  | byte :: rest =>
      if isDigit byte then
        let next := scanDigits (offset + 1) rest
        ⟨byte :: next.value, next.rest, next.finish⟩
      else ⟨[], byte :: rest, offset⟩
  | [] => ⟨[], [], offset⟩

def scanComment (offset column : Nat) : List UInt8 → Scan Nat
  | [] => ⟨column, [], offset⟩
  | byte :: rest =>
      if byte.toNat == 10 || byte.toNat == 13 then ⟨column, byte :: rest, offset⟩
      else scanComment (offset + 1) (if isContinuation byte then column else column + 1) rest

def scanString (offset : Nat) : List UInt8 → List UInt8 → Option (Scan String)
  | [], _ => none
  | byte :: rest, reversed =>
      if byte.toNat == 34 then
        match bytesString reversed.reverse with
        | some value => some ⟨value, rest, offset + 1⟩
        | none => none
      else if byte.toNat < 32 || byte.toNat == 127 || byte.toNat == 92 then none
      else scanString (offset + 1) rest (byte :: reversed)

structure NumberScan where
  text : String
  rest : List UInt8
  finish : Nat

/-- Decimal and exponent spellings are retained, never converted to floats. -/
def scanNumber (offset : Nat) (first : UInt8) (rest : List UInt8) : Option NumberScan := do
  let tail := scanDigits (offset + 1) rest
  let integers := first :: tail.value
  if !validUnsigned integers then none
  let mantissa : Option (List UInt8 × List UInt8 × Nat) :=
    match tail.rest with
    | dot :: more =>
        if dot.toNat == 46 then
          match more with
          | next :: remaining =>
              if isDigit next then
                let fraction := scanDigits (tail.finish + 2) remaining
                some (next :: fraction.value, fraction.rest, fraction.finish)
              else none
          | [] => none
        else some ([], tail.rest, tail.finish)
    | [] => some ([], [], tail.finish)
  let (fraction, afterMantissa, mantissaFinish) ← mantissa
  let exponent : Option (List UInt8 × List UInt8 × Nat) :=
    match afterMantissa with
    | marker :: more =>
        if marker.toNat == 101 || marker.toNat == 69 then
          let signed :=
            match more with
            | sign :: tail =>
                if sign.toNat == 43 || sign.toNat == 45 then ([sign], tail) else ([], more)
            | [] => ([], more)
          match signed.2 with
          | next :: remaining =>
              if isDigit next then
                let digits := scanDigits (mantissaFinish + signed.1.length + 2) remaining
                if validUnsigned (next :: digits.value) then
                  some ([marker] ++ signed.1 ++ next :: digits.value, digits.rest, digits.finish)
                else none
              else none
          | [] => none
        else some ([], afterMantissa, mantissaFinish)
    | [] => some ([], [], mantissaFinish)
  let (exponentPart, afterNumber, finish) ← exponent
  match afterNumber with
  | next :: _ => if isIdentifierTail next then none else some ()
  | [] => some ()
  let fractionPart := if fraction.isEmpty then [] else [asciiByte 46] ++ fraction
  let raw := integers ++ fractionPart ++ exponentPart
  some ⟨asciiString raw, afterNumber, finish⟩

def byteString (byte : UInt8) : String := String.mk [Char.ofNat byte.toNat]

def punctuation (byte : UInt8) (rest : List UInt8) : Option (String × List UInt8 × Nat) :=
  let pair : Option (String × List UInt8) :=
    match byte.toNat, rest with
    | 58, next :: tail => if next.toNat == 61 then some (":=", tail) else none
    | 45, next :: tail => if next.toNat == 62 then some ("->", tail) else none
    | 61, next :: tail => if next.toNat == 61 then some ("==", tail) else none
    | 33, next :: tail => if next.toNat == 61 then some ("!=", tail) else none
    | 60, next :: tail => if next.toNat == 61 then some ("<=", tail) else none
    | 62, next :: tail => if next.toNat == 61 then some (">=", tail) else none
    | _, _ => none
  match pair with
  | some (text, tail) => some (text, tail, 2)
  | none =>
      if [123,125,91,93,40,41,59,58,44,46,61,43,45,42,47,94,60,62].elem byte.toNat then
        some (byteString byte, rest, 1)
      else none

def lexLoop (limits : Limits) : Nat → Nat → Nat → Nat → List UInt8 → List Token → Option (List Token)
  | 0, _, _, _, _, _ => none
  | fuel + 1, offset, line, column, [], reversed =>
      some ((Token.mk .eof ⟨offset, offset, line, column⟩ :: reversed).reverse)
  | fuel + 1, offset, line, column, byte :: rest, reversed =>
      if byte.toNat == 32 || byte.toNat == 9 then
        lexLoop limits fuel (offset + 1) line (column + 1) rest reversed
      else if byte.toNat == 10 then
        lexLoop limits fuel (offset + 1) (line + 1) 1 rest reversed
      else if byte.toNat == 13 then
        match rest with
        | next :: tail =>
            if next.toNat == 10 then lexLoop limits fuel (offset + 2) (line + 1) 1 tail reversed
            else none
        | [] => none
      else if byte.toNat == 35 then
        let scanned := scanComment (offset + 1) (column + 1) rest
        lexLoop limits fuel scanned.finish line scanned.value scanned.rest reversed
      else if byte.toNat == 34 then
        match scanString (offset + 1) rest [] with
        | none => none
        | some scanned =>
            let width := scanned.finish - offset
            if width > limits.maxStringBytes || reversed.length ≥ limits.maxTokens then none
            else
              let location := Span.mk offset scanned.finish line column
              let token := Token.mk (.text scanned.value) location
              lexLoop limits fuel scanned.finish line (column + scalarCount (rest.take (width - 2)) + 2)
                scanned.rest (token :: reversed)
      else if 127 < byte.toNat then none
      else if isIdentifierStart byte then
        let scanned := scanIdentifier (offset + 1) rest
        if reversed.length ≥ limits.maxTokens then none
        else
          let raw := byte :: scanned.value
          match bytesString raw with
          | none => none
          | some value =>
              let token := Token.mk (.word value) ⟨offset, scanned.finish, line, column⟩
              lexLoop limits fuel scanned.finish line (column + raw.length) scanned.rest (token :: reversed)
      else if isDigit byte then
        match scanNumber offset byte rest with
        | none => none
        | some scanned =>
            let raw := scanned.text.toList.map (fun character => UInt8.ofNat character.toNat)
            let digits := raw.countP isDigit
            let exponentMarker := raw.findIdx? (fun byte => byte.toNat == 101 || byte.toNat == 69)
            let exponentWithin :=
              match exponentMarker with
              | none => true
              | some index =>
                  let signed := raw.drop (index + 1)
                  let negative := signed.head? == some (asciiByte 45)
                  let unsigned := if signed.head? == some (asciiByte 43) || negative then signed.tail else signed
                  decimalValue unsigned ≤ limits.maxDecimalExponent
            if digits > limits.maxNumericDigits || !exponentWithin || reversed.length ≥ limits.maxTokens then none
            else
              let token := Token.mk (.number scanned.text) ⟨offset, scanned.finish, line, column⟩
              lexLoop limits fuel scanned.finish line (column + raw.length) scanned.rest (token :: reversed)
      else
        match punctuation byte rest with
        | none => none
        | some (text, tail, width) =>
            if reversed.length ≥ limits.maxTokens then none
            else
              let token := Token.mk (.symbol text) ⟨offset, offset + width, line, column⟩
              lexLoop limits fuel (offset + width) line (column + width) tail (token :: reversed)

def lex (limits : Limits) (bytes : List UInt8) : Option (List Token) :=
  if bytes.take 3 == [239,187,191] then none
  else match decodeUtf8 bytes with
    | none => none
    | some _ => lexLoop limits (bytes.length + 1) 0 1 1 bytes []

abbrev PResult (α : Type) := Option α

def tokenSpan : List Token → Span
  | token :: _ => token.location
  | [] => ⟨0,0,1,1⟩

def tokenText (token : Token) : String :=
  match token.kind with
  | .word value | .number value | .text value | .symbol value => value
  | .eof => ""

def atText (text : String) : List Token → Bool
  | token :: _ => tokenText token == text
  | [] => false

def take (text : String) : List Token → PResult (Token × List Token)
  | token :: rest => if tokenText token == text && token.kind != .eof then some (token, rest) else none
  | [] => none

def takeIdentifier : List Token → PResult (Token × List Token)
  | token :: rest =>
      match token.kind with
      | .word value => if !keyword value then some (token, rest) else none
      | _ => none
  | [] => none

def takeField : List Token → PResult (Token × List Token)
  | token :: rest => match token.kind with | .word _ => some (token, rest) | _ => none
  | [] => none

def takeString : List Token → PResult (Token × List Token)
  | token :: rest => match token.kind with | .text _ => some (token, rest) | _ => none
  | [] => none

def takeNumber : List Token → PResult (Token × List Token)
  | token :: rest => match token.kind with | .number _ => some (token, rest) | _ => none
  | [] => none

def stringValue (token : Token) : String := match token.kind with | .text value => value | _ => ""
def wordValue (token : Token) : String := match token.kind with | .word value => value | _ => ""
def numberValue (token : Token) : String := match token.kind with | .number value => value | _ => ""

def parserFuel (tokens : List Token) : Nat := 24 * tokens.length + 64

def comparisonOperator : String → Bool
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => true | _ => false

mutual
  def parseExpression (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens =>
        if depth ≥ limits.maxDepth then none
        else if atText "if" tokens then do
          let opening ← take "if" tokens
          let condition ← parseExpression limits fuel (depth + 1) opening.snd
          let thenToken ← take "then" condition.snd
          let thenBranch ← parseExpression limits fuel (depth + 1) thenToken.snd
          let elseToken ← take "else" thenBranch.snd
          let elseBranch ← parseExpression limits fuel (depth + 1) elseToken.snd
          some (.conditional ⟨opening.fst.location.start, elseBranch.fst.span.finish,
            opening.fst.location.line, opening.fst.location.column⟩ condition.fst thenBranch.fst elseBranch.fst,
            elseBranch.snd)
        else parseDisjunction limits fuel (depth + 1) tokens
    termination_by structural fuel _ _ => fuel

  def parseDisjunction (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parseConjunction limits fuel depth tokens
        parseDisjunctionRest limits fuel depth left.fst left.snd
    termination_by structural fuel _ _ => fuel

  def parseDisjunctionRest (limits : Limits) : Nat → Nat → Expr → List Token → PResult (Expr × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, left, tokens =>
        if atText "or" tokens then do
          let operator ← take "or" tokens
          let right ← parseConjunction limits fuel depth operator.snd
          let merged := Expr.binary ⟨left.span.start, right.fst.span.finish, left.span.line, left.span.column⟩
            "or" left right.fst
          parseDisjunctionRest limits fuel depth merged right.snd
        else some (left, tokens)
    termination_by structural fuel _ _ _ => fuel

  def parseConjunction (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parseNegation limits fuel depth tokens
        parseConjunctionRest limits fuel depth left.fst left.snd
    termination_by structural fuel _ _ => fuel

  def parseConjunctionRest (limits : Limits) : Nat → Nat → Expr → List Token → PResult (Expr × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, left, tokens =>
        if atText "and" tokens then do
          let operator ← take "and" tokens
          let right ← parseNegation limits fuel depth operator.snd
          let merged := Expr.binary ⟨left.span.start, right.fst.span.finish, left.span.line, left.span.column⟩
            "and" left right.fst
          parseConjunctionRest limits fuel depth merged right.snd
        else some (left, tokens)
    termination_by structural fuel _ _ _ => fuel

  def parseNegation (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens =>
        if atText "not" tokens then
          if depth ≥ limits.maxDepth then none else do
            let operator ← take "not" tokens
            let operand ← parseNegation limits fuel (depth + 1) operator.snd
            some (.unary ⟨operator.fst.location.start, operand.fst.span.finish,
              operator.fst.location.line, operator.fst.location.column⟩ "not" operand.fst, operand.snd)
        else parseComparison limits fuel depth tokens
    termination_by structural fuel _ _ => fuel

  def parseComparison (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parseSum limits fuel depth tokens
        match left.snd with
        | operator :: rest =>
            if comparisonOperator (tokenText operator) then do
              let right ← parseSum limits fuel depth rest
              some (.binary ⟨left.fst.span.start, right.fst.span.finish,
                left.fst.span.line, left.fst.span.column⟩ (tokenText operator) left.fst right.fst, right.snd)
            else some left
        | [] => some left
    termination_by structural fuel _ _ => fuel

  def parseSum (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parseProduct limits fuel depth tokens
        parseSumRest limits fuel depth left.fst left.snd
    termination_by structural fuel _ _ => fuel

  def parseSumRest (limits : Limits) : Nat → Nat → Expr → List Token → PResult (Expr × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, left, tokens =>
        if atText "+" tokens || atText "-" tokens then do
          let operator ← take (tokenText (tokens.head!)) tokens
          let right ← parseProduct limits fuel depth operator.snd
          let merged := Expr.binary ⟨left.span.start, right.fst.span.finish, left.span.line, left.span.column⟩
            (tokenText operator.fst) left right.fst
          parseSumRest limits fuel depth merged right.snd
        else some (left, tokens)
    termination_by structural fuel _ _ _ => fuel

  def parseProduct (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parseUnary limits fuel depth tokens
        parseProductRest limits fuel depth left.fst left.snd
    termination_by structural fuel _ _ => fuel

  def parseProductRest (limits : Limits) : Nat → Nat → Expr → List Token → PResult (Expr × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, left, tokens =>
        if atText "*" tokens || atText "/" tokens then do
          let operator ← take (tokenText (tokens.head!)) tokens
          let right ← parseUnary limits fuel depth operator.snd
          let merged := Expr.binary ⟨left.span.start, right.fst.span.finish, left.span.line, left.span.column⟩
            (tokenText operator.fst) left right.fst
          parseProductRest limits fuel depth merged right.snd
        else some (left, tokens)
    termination_by structural fuel _ _ _ => fuel

  def parseUnary (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens =>
        if atText "+" tokens || atText "-" tokens then
          if depth ≥ limits.maxDepth then none else do
            let operator ← take (tokenText (tokens.head!)) tokens
            let operand ← parseUnary limits fuel (depth + 1) operator.snd
            some (.unary ⟨operator.fst.location.start, operand.fst.span.finish,
              operator.fst.location.line, operator.fst.location.column⟩ (tokenText operator.fst) operand.fst,
              operand.snd)
        else parsePower limits fuel depth tokens
    termination_by structural fuel _ _ => fuel

  def parsePower (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let left ← parsePostfix limits fuel depth tokens
        if atText "^" left.snd then
          if depth ≥ limits.maxDepth then none else do
            let operator ← take "^" left.snd
            let right ← parseUnary limits fuel (depth + 1) operator.snd
            some (.binary ⟨left.fst.span.start, right.fst.span.finish,
              left.fst.span.line, left.fst.span.column⟩ "^" left.fst right.fst, right.snd)
        else some left
    termination_by structural fuel _ _ => fuel

  def parsePostfix (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, tokens => do
        let value ← parsePrimary limits fuel depth tokens
        parsePostfixRest limits fuel depth value.fst value.snd
    termination_by structural fuel _ _ => fuel

  def parsePostfixRest (limits : Limits) : Nat → Nat → Expr → List Token → PResult (Expr × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, value, tokens =>
        if atText "(" tokens then do
          let opening ← take "(" tokens
          let arguments ← parseArguments limits fuel depth [] opening.snd
          let closing ← take ")" arguments.snd
          let merged := Expr.call ⟨value.span.start, closing.fst.location.finish,
            value.span.line, value.span.column⟩ value
            (arguments.fst.map fun entry => entry.1)
            (arguments.fst.map fun entry => entry.2.1)
            (arguments.fst.map fun entry => entry.2.2)
          parsePostfixRest limits fuel depth merged closing.snd
        else if atText "." tokens then do
          let dot ← take "." tokens
          let name ← takeField dot.snd
          let merged := Expr.field ⟨value.span.start, name.fst.location.finish,
            value.span.line, value.span.column⟩ value (wordValue name.fst)
          parsePostfixRest limits fuel depth merged name.snd
        else if atText "[" tokens then do
          let opening ← take "[" tokens
          let indices ← parseIndices limits fuel depth [] opening.snd
          let closing ← take "]" indices.snd
          let merged := Expr.index ⟨value.span.start, closing.fst.location.finish,
            value.span.line, value.span.column⟩ value indices.fst
          parsePostfixRest limits fuel depth merged closing.snd
        else some (value, tokens)
    termination_by structural fuel _ _ _ => fuel

  def parseArguments (limits : Limits) : Nat → Nat → List (Span × Option String × Expr) → List Token → PResult ((List (Span × Option String × Expr)) × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, reversed, tokens =>
        if atText ")" tokens then some (reversed.reverse, tokens) else do
          let start := tokenSpan tokens
          let named : Option (Option String × List Token) :=
            match tokens with
            | name :: equals :: rest =>
                match name.kind with
                | .word value => if tokenText equals == "=" then some (some value, rest) else none
                | _ => none
            | _ => none
          let (name, remaining) ←
            match named with
            | some pair => some pair
            | none => some (none, tokens)
          let value ← parseExpression limits fuel depth remaining
          let argument := (⟨start.start, value.fst.span.finish, start.line, start.column⟩, name, value.fst)
          if atText "," value.snd then do
            let comma ← take "," value.snd
            parseArguments limits fuel depth (argument :: reversed) comma.snd
          else if atText ")" value.snd then some ((argument :: reversed).reverse, value.snd)
          else none
    termination_by structural fuel _ _ _ => fuel

  def parseIndices (limits : Limits) : Nat → Nat → List Expr → List Token → PResult ((List Expr) × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, reversed, tokens => do
        let value ← parseExpression limits fuel depth tokens
        if atText "," value.snd then do
          let comma ← take "," value.snd
          parseIndices limits fuel depth (value.fst :: reversed) comma.snd
        else some ((value.fst :: reversed).reverse, value.snd)
    termination_by structural fuel _ _ _ => fuel

  def parseArrayItems (limits : Limits) : Nat → Nat → List Expr → List Token → PResult ((List Expr) × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, reversed, tokens =>
        if atText "]" tokens then some (reversed.reverse, tokens) else do
          let value ← parseExpression limits fuel depth tokens
          if atText "," value.snd then do
            let comma ← take "," value.snd
            parseArrayItems limits fuel depth (value.fst :: reversed) comma.snd
          else if atText "]" value.snd then some ((value.fst :: reversed).reverse, value.snd)
          else none
    termination_by structural fuel _ _ _ => fuel

  def parseRecordMembers (limits : Limits) : Nat → Nat → List (Span × String × Expr) → List Token → PResult ((List (Span × String × Expr)) × List Token)
    | 0, _, _, _ => none
    | fuel + 1, depth, reversed, tokens =>
        if atText "}" tokens then some (reversed.reverse, tokens) else do
          let name ← takeField tokens
          let colon ← take ":" name.snd
          let value ← parseExpression limits fuel depth colon.snd
          let member := (⟨name.fst.location.start, value.fst.span.finish,
            name.fst.location.line, name.fst.location.column⟩, wordValue name.fst, value.fst)
          if atText "," value.snd then do
            let comma ← take "," value.snd
            parseRecordMembers limits fuel depth (member :: reversed) comma.snd
          else if atText "}" value.snd then some ((member :: reversed).reverse, value.snd)
          else none
    termination_by structural fuel _ _ _ => fuel

  def parsePrimary (limits : Limits) : Nat → Nat → List Token → PResult (Expr × List Token)
    | 0, _, _ => none
    | fuel + 1, depth, token :: rest =>
        match token.kind with
        | .number text => some (.number token.location text, rest)
        | .text value => some (.string token.location value, rest)
        | .word "true" => some (.boolean token.location true, rest)
        | .word "false" => some (.boolean token.location false, rest)
        | .word name =>
            if keyword name then none else some (.name token.location name, rest)
        | .symbol "[" => do
            let items ← parseArrayItems limits fuel depth [] rest
            let closing ← take "]" items.snd
            some (.array ⟨token.location.start, closing.fst.location.finish,
              token.location.line, token.location.column⟩ items.fst, closing.snd)
        | .symbol "{" => do
            let members ← parseRecordMembers limits fuel depth [] rest
            let closing ← take "}" members.snd
            some (.record ⟨token.location.start, closing.fst.location.finish,
              token.location.line, token.location.column⟩
              (members.fst.map fun entry => entry.1)
              (members.fst.map fun entry => entry.2.1)
              (members.fst.map fun entry => entry.2.2), closing.snd)
        | .symbol "(" => do
            let value ← parseExpression limits fuel depth rest
            let closing ← take ")" value.snd
            some (.group ⟨token.location.start, closing.fst.location.finish,
              token.location.line, token.location.column⟩ value.fst, closing.snd)
        | _ => none
    | _ + 1, _, [] => none
    termination_by structural fuel _ _ => fuel
end

def TypeAnnotation.span (annotation : TypeAnnotation) : Span :=
  match annotation with | .primitive location _ => location

def parseType (limits : Limits) (depth : Nat) : List Token → PResult (TypeAnnotation × List Token)
  | tokens =>
      if depth ≥ limits.maxDepth then none else do
        let name ← takeIdentifier tokens
        if primitiveType (wordValue name.fst) then
          some (.primitive name.fst.location (wordValue name.fst), name.snd)
        else none

def parseParameters (limits : Limits) : Nat → List Parameter → List Token → PResult ((List Parameter) × List Token)
  | 0, _, _ => none
  | fuel + 1, reversed, tokens =>
      if atText ")" tokens then some (reversed.reverse, tokens) else do
        let name ← takeIdentifier tokens
        let colon ← take ":" name.snd
        let annotation ← parseType limits 1 colon.snd
        let parameter := Parameter.mk ⟨name.fst.location.start, annotation.fst.span.finish,
          name.fst.location.line, name.fst.location.column⟩ (wordValue name.fst) annotation.fst
        if atText "," annotation.snd then do
          let comma ← take "," annotation.snd
          parseParameters limits fuel (parameter :: reversed) comma.snd
        else some ((parameter :: reversed).reverse, annotation.snd)
  termination_by structural fuel _ _ => fuel

def parseInput (limits : Limits) (tokens : List Token) : PResult (Declaration × List Token) := do
  let opening ← take "input" tokens
  let name ← takeIdentifier opening.snd
  let colon ← take ":" name.snd
  let annotation ← parseType limits 1 colon.snd
  let semicolon ← take ";" annotation.snd
  let declaration := InputDeclaration.mk
    ⟨opening.fst.location.start, semicolon.fst.location.finish,
      opening.fst.location.line, opening.fst.location.column⟩
    (wordValue name.fst) annotation.fst
  some (.input declaration, semicolon.snd)

def parseLet (limits : Limits) (tokens : List Token) : PResult (Declaration × List Token) := do
  let opening ← take "let" tokens
  let name ← takeIdentifier opening.snd
  let annotated : Option (Option TypeAnnotation × List Token) :=
    if atText ":" name.snd then
      match take ":" name.snd with
      | none => none
      | some colon =>
          match parseType limits 1 colon.snd with
          | none => none
          | some annotation => some (some annotation.fst, annotation.snd)
    else some (none, name.snd)
  let (annotation, remaining) ← annotated
  let equals ← take "=" remaining
  let value ← parseExpression limits (parserFuel equals.snd) 0 equals.snd
  let semicolon ← take ";" value.snd
  let declaration := LetDeclaration.mk
    ⟨opening.fst.location.start, semicolon.fst.location.finish,
      opening.fst.location.line, opening.fst.location.column⟩
    (wordValue name.fst) annotation value.fst
  some (.letBinding declaration, semicolon.snd)

def parseFunction (limits : Limits) (tokens : List Token) : PResult (Declaration × List Token) := do
  let opening ← take "fn" tokens
  let name ← takeIdentifier opening.snd
  let parentheses ← take "(" name.snd
  let parameters ← parseParameters limits (parserFuel parentheses.snd) [] parentheses.snd
  let closeParameters ← take ")" parameters.snd
  let arrow ← take "->" closeParameters.snd
  let result ← parseType limits 1 arrow.snd
  let bodyOpen ← take "{" result.snd
  if 1 ≥ limits.maxDepth then none
  let returnToken ← take "return" bodyOpen.snd
  let value ← parseExpression limits (parserFuel returnToken.snd) 1 returnToken.snd
  let semicolon ← take ";" value.snd
  let bodyClose ← take "}" semicolon.snd
  let statement := ReturnStatement.mk ⟨returnToken.fst.location.start, semicolon.fst.location.finish,
    returnToken.fst.location.line, returnToken.fst.location.column⟩ value.fst
  let declaration := FunctionDeclaration.mk
    ⟨opening.fst.location.start, bodyClose.fst.location.finish,
      opening.fst.location.line, opening.fst.location.column⟩
    (wordValue name.fst) parameters.fst result.fst statement
  some (.function declaration, bodyClose.snd)

def parseDeclaration (limits : Limits) (tokens : List Token) : PResult (Declaration × List Token) :=
  if atText "input" tokens then parseInput limits tokens
  else if atText "let" tokens then parseLet limits tokens
  else if atText "fn" tokens then parseFunction limits tokens
  else none

def parseDeclarations (limits : Limits) : Nat → List Declaration → List Token → PResult ((List Declaration) × List Token)
  | 0, _, _ => none
  | fuel + 1, reversed, tokens =>
      match tokens with
      | [] => none
      | token :: rest =>
          if token.kind == .eof then some (reversed.reverse, tokens)
          else if reversed.length ≥ limits.maxDeclarations then none
          else do
            let declaration ← parseDeclaration limits tokens
            parseDeclarations limits fuel (declaration.fst :: reversed) declaration.snd
  termination_by structural fuel _ _ => fuel

private def takeModuleComponent (first : Bool) (tokens : List Token) : PResult (Token × List Token) := do
  let (token, rest) ← takeField tokens
  let name := wordValue token
  if !keyword name || (!first && (name == "study" || name == "submission")) then
    some (token, rest)
  else none

def parseModuleName : Nat → List String → Span → List Token → PResult ((String × Span) × List Token)
  | 0, _, _, _ => none
  | fuel + 1, reversed, start, tokens => do
      let component ← takeModuleComponent reversed.isEmpty tokens
      let accumulated := wordValue component.fst :: reversed
      if atText "." component.snd then do
        let dot ← take "." component.snd
        parseModuleName fuel accumulated start dot.snd
      else
        some (((String.intercalate "." accumulated.reverse),
          ⟨start.start, component.fst.location.finish, start.line, start.column⟩), component.snd)
  termination_by structural fuel _ _ _ => fuel

def parseTokens (limits : Limits) (tokens : List Token) : Option Module := do
  let language ← take "language" tokens
  let languageVersion ← takeString language.snd
  let languageEnd ← take ";" languageVersion.snd
  let moduleKeyword ← take "module" languageEnd.snd
  let firstName ← takeModuleComponent true moduleKeyword.snd
  let name ← parseModuleName (tokens.length + 1) [] firstName.fst.location moduleKeyword.snd
  let versionKeyword ← take "version" name.snd
  let version ← takeString versionKeyword.snd
  let versionEnd ← take ";" version.snd
  let declarations ← parseDeclarations limits (tokens.length + 1) [] versionEnd.snd
  match declarations.snd with
  | eof :: rest =>
      if eof.kind != .eof || !rest.isEmpty then none
      else some ⟨stringValue languageVersion.fst, languageVersion.fst.location,
        name.fst.fst, name.fst.snd, stringValue version.fst, version.fst.location, declarations.fst⟩
  | [] => none

/-- Candidate recognizer. `ParserSoundness.parseBytes` adds the independent relation. -/
def parseCandidate (limits : Limits) (bytes : List UInt8) : Option Module :=
  if limits.maxSourceBytes == 0 || limits.maxTokens == 0 || limits.maxDepth == 0 ||
      limits.maxNumericDigits == 0 || limits.maxDecimalExponent == 0 ||
      limits.maxStringBytes == 0 || limits.maxDeclarations == 0 then none
  else if bytes.length > limits.maxSourceBytes then none
  else match lex limits bytes with
    | none => none
    | some tokens => parseTokens limits tokens

end SciCert.Language.V1.Parser
