import SciCert.Language.Types

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! # Bounded native syntax for the scientific source language

This is an executable, ASCII-only subset of `scicert/language/syntax.py`, not a
disconnected term-level calculus.  Baseline declarations mirror the owned
grammar JSON; path/version imports are the separate bounded W40 extension.
The entry point consumes original bytes, lexes source headers/imports/
declarations/expressions, checks lexical names and returns located AST.  Every
recursive lexer/parser function is fuelled; no producer code is executed.

The closed theorems are exact positive, negative and resource controls for this
implementation.  `parseModule_byte_limit` is a universal fail-closed theorem.
This module does not prove Unicode coverage, Python equivalence, grammar
completeness, type/effect safety, execution, lowering or verified compilation.
The source string inside reused `TypedIR.SourceSpan` is only a namespace for
spans; original-byte identity remains the native harness's exact byte fixture.
-/

namespace SciCert.Language.Syntax

abbrev Span := SciCert.Language.TypedIR.SourceSpan

def span (start finish : Nat) : Span :=
  ⟨"memory:scientific-syntax", start, finish⟩

def emptySpan : Span := span 0 0

inductive ErrorCode where
  | encoding | token | syntax | unsupportedVersion | unsupportedConstruct
  | duplicateDeclaration | unknownDeclaration | unknownEffect | invalidEffect
  | invalidLiteral | invalidString | unterminatedString | invalidUnit
  | byteLimit | resourceLimit | depthLimit | integerLimit | stringLimit
  deriving DecidableEq

structure Diagnostic where
  code : ErrorCode
  location : Span
  deriving DecidableEq

structure Limits where
  maxBytes : Nat := 1000000
  maxTokens : Nat := 100000
  maxDepth : Nat := 128
  maxIntegerDigits : Nat := 128
  maxStringBytes : Nat := 4096
  maxDeclarations : Nat := 1024
  maxParameters : Nat := 128
  maxArguments : Nat := 256
  maxEffects : Nat := 16
  deriving DecidableEq

def defaultLimits : Limits := {}

inductive TokenKind where
  | word (value : String)
  | integer (value : Nat)
  | rational (numerator denominator : Nat)
  | text (value : String)
  | symbol (value : String)
  | eof
  deriving DecidableEq

structure Token where
  kind : TokenKind
  location : Span
  deriving DecidableEq

mutual
  inductive Expr where
    | integer (value : Int)
    | rational (value : ℚ)
    | string (value : String)
    | boolean (value : Bool)
    | name (value : String)
    | group (value : LocatedExpr)
    | unary (operator : String) (operand : LocatedExpr)
    | binary (operator : String) (left right : LocatedExpr)
    | call (callee : String) (calleeSpan : Span) (arguments : List LocatedExpr)
    | iterate (function : String) (count : Nat) (initial : String)
      (functionSpan countSpan initialSpan calleeSpan : Span)
    | conditional (condition thenBranch elseBranch : LocatedExpr)

  inductive LocatedExpr where
    | mk (location : Span) (node : Expr)
end

inductive Annotation where
  | real (location : Span)
  | bool (location : Span)
  | quantity (location unitSpan : Span) (unit : String)
  | interval (location : Span) (element : Annotation)
  | array (location : Span) (element : Annotation)
  deriving DecidableEq

structure Effect where
  name : String
  location : Span
  deriving DecidableEq

structure LetDeclaration where
  name : String
  nameSpan : Span
  annotation : Annotation
  value : LocatedExpr
  effects : List Effect
  location : Span

structure Parameter where
  name : String
  nameSpan : Span
  annotation : Annotation
  location : Span
  deriving DecidableEq

structure FunctionBody where
  statements : List LetDeclaration
  result : LocatedExpr
  location : Span

structure FunctionDeclaration where
  name : String
  nameSpan : Span
  parameters : List Parameter
  returnAnnotation : Annotation
  effects : List Effect
  body : FunctionBody
  location : Span

inductive ScientificKind where | model | observation | distribution | claim
  deriving DecidableEq

structure ScientificDeclaration where
  kind : ScientificKind
  name : String
  nameSpan : Span
  annotation : Annotation
  value : LocatedExpr
  effects : List Effect
  location : Span

inductive Declaration where
  | letBinding (value : LetDeclaration)
  | function (value : FunctionDeclaration)
  | scientific (value : ScientificDeclaration)

structure ModuleHeader where
  path : List String
  pathSpan : Span
  version : String
  versionSpan : Span
  location : Span

structure ImportDeclaration where
  path : List String
  pathSpan : Span
  version : String
  versionSpan : Span
  location : Span

structure Module where
  languageVersion : String
  header : ModuleHeader
  imports : List ImportDeclaration
  declarations : List Declaration
  location : Span

def Declaration.name : Declaration → String
  | .letBinding value => value.name
  | .function value => value.name
  | .scientific value => value.name

def Declaration.nameSpan : Declaration → Span
  | .letBinding value => value.nameSpan
  | .function value => value.nameSpan
  | .scientific value => value.nameSpan

structure Scan (α : Type) where
  value : α
  rest : List UInt8
  finish : Nat

abbrev LexResult (α : Type) := Except Diagnostic α
abbrev ParseResult (α : Type) := Except Diagnostic α

def asciiByte (value : Nat) : UInt8 := UInt8.ofNat value

def isDigit (byte : UInt8) : Bool :=
  48 ≤ byte.toNat && byte.toNat ≤ 57

def isLetter (byte : UInt8) : Bool :=
  (65 ≤ byte.toNat && byte.toNat ≤ 90) ||
    (97 ≤ byte.toNat && byte.toNat ≤ 122)

def isIdentifierStart (byte : UInt8) : Bool :=
  isLetter byte || byte.toNat == 95

def isIdentifierTail (byte : UInt8) : Bool :=
  isIdentifierStart byte || isDigit byte

def isSingleSymbol (byte : UInt8) : Bool :=
  [123, 125, 40, 41, 91, 93, 60, 62, 58, 59, 44, 43, 45, 42, 47, 94, 61, 46, 33].elem byte.toNat

def byteString (byte : UInt8) : String :=
  String.mk [Char.ofNat byte.toNat]

def bytesString (bytes : List UInt8) : String :=
  String.mk (bytes.map fun byte => Char.ofNat byte.toNat)

def keyword : String → Bool
  | "language" | "module" | "version" | "import" | "let" | "fn" | "model"
  | "observation" | "distribution" | "claim" | "with" | "if" | "then"
  | "else" | "true" | "false" | "Real" | "Bool" | "Quantity"
  | "Interval" | "Array" => true
  | _ => false

def unsupportedWord : String → Bool
  | "for" | "while" | "loop" | "match" | "record" | "tensor"
  | "ode" | "pde" | "workflow" | "experiment" | "return" | "async"
  | "await" | "python" => true
  | _ => false

def intrinsic : String → Bool
  | "array" | "interval" | "normal" | "uniform" => true
  | _ => false

def effectName : String → Bool
  | "pure" | "random" | "io" | "solver" => true
  | _ => false

def comparisonOperator : String → Bool
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => true
  | _ => false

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

def decimalValue (digits : List UInt8) : Nat :=
  digits.foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0

def validDigits (digits : List UInt8) : Bool :=
  !digits.isEmpty && (digits.length == 1 || digits.head? != some 48)

def hexValue (byte : UInt8) : Option Nat :=
  if 48 ≤ byte.toNat && byte.toNat ≤ 57 then some (byte.toNat - 48)
  else if 65 ≤ byte.toNat && byte.toNat ≤ 70 then some (byte.toNat - 65 + 10)
  else if 97 ≤ byte.toNat && byte.toNat ≤ 102 then some (byte.toNat - 97 + 10)
  else none

/-- Strings in the native subset decode to ASCII, including `\u00XX` escapes. -/
def scanString (start : Nat) : Nat → Nat → List UInt8 → List Char → LexResult (Scan String)
  | 0, offset, _, _ => .error ⟨.resourceLimit, span start offset⟩
  | _ + 1, _, [], _ => .error ⟨.unterminatedString, span start start⟩
  | fuel + 1, offset, byte :: rest, reversed =>
      if byte.toNat == 34 then
        .ok ⟨String.mk reversed.reverse, rest, offset + 1⟩
      else if byte.toNat == 10 || byte.toNat == 13 then
        .error ⟨.unterminatedString, span start offset⟩
      else if byte.toNat < 32 || byte.toNat == 127 || 127 < byte.toNat then
        .error ⟨.invalidString, span offset (offset + 1)⟩
      else if byte.toNat == 92 then
        match rest with
        | [] => .error ⟨.unterminatedString, span start offset⟩
        | escaped :: tail =>
            let simple : Option Char :=
              match escaped.toNat with
              | 34 => some '"'
              | 92 => some '\\'
              | 47 => some '/'
              | 98 => some '\x08'
              | 102 => some '\x0c'
              | 110 => some '\n'
              | 114 => some '\r'
              | 116 => some '\t'
              | _ => none
            match simple with
            | some value => scanString start fuel (offset + 2) tail (value :: reversed)
            | none =>
                if escaped.toNat == 117 then
                  match tail with
                  | a :: b :: c :: d :: remaining =>
                      match hexValue a, hexValue b, hexValue c, hexValue d with
                      | some na, some nb, some nc, some nd =>
                          let code := ((na * 16 + nb) * 16 + nc) * 16 + nd
                          if code ≤ 127 then
                            scanString start fuel (offset + 6) remaining (Char.ofNat code :: reversed)
                          else .error ⟨.invalidString, span start (offset + 6)⟩
                      | _, _, _, _ => .error ⟨.invalidString, span start (offset + 6)⟩
                  | _ => .error ⟨.invalidString, span start offset⟩
                else .error ⟨.invalidString, span (offset + 1) (offset + 2)⟩
      else scanString start fuel (offset + 1) rest (Char.ofNat byte.toNat :: reversed)

def emitToken (limits : Limits) (count : Nat) (location : Span) : LexResult Unit :=
  if count < limits.maxTokens then .ok () else .error ⟨.resourceLimit, location⟩

def scanComment (offset : Nat) : List UInt8 → Scan Unit
  | [] => ⟨(), [], offset⟩
  | byte :: rest =>
      if byte.toNat == 10 || byte.toNat == 13 then ⟨(), byte :: rest, offset⟩
      else scanComment (offset + 1) rest

def lexLoop (limits : Limits) (startPosition : Nat) :
    Nat → Nat → List UInt8 → List Token → LexResult (List Token)
  | 0, offset, _, _ => .error ⟨.resourceLimit, span offset offset⟩
  | fuel + 1, offset, [], reversed => do
      let location := span offset offset
      emitToken limits reversed.length location
      return (Token.mk .eof location :: reversed).reverse
  | fuel + 1, offset, byte :: rest, reversed =>
      if byte.toNat == 32 || byte.toNat == 9 || byte.toNat == 10 then
        lexLoop limits startPosition fuel (offset + 1) rest reversed
      else if byte.toNat == 13 then
        match rest with
        | next :: tail =>
            if next.toNat == 10 then lexLoop limits startPosition fuel (offset + 2) tail reversed
            else .error ⟨.encoding, span offset (offset + 1)⟩
        | [] => .error ⟨.encoding, span offset (offset + 1)⟩
      else if 127 < byte.toNat then
        .error ⟨.encoding, span offset (offset + 1)⟩
      else if byte.toNat == 35 then
        let scanned := scanComment (offset + 1) rest
        lexLoop limits startPosition fuel scanned.finish scanned.rest reversed
      else if byte.toNat == 34 then do
        let scanned ← scanString offset (rest.length + 1) (offset + 1) rest []
        if scanned.value.toList.length > limits.maxStringBytes then
          .error ⟨.stringLimit, span offset scanned.finish⟩
        else
          let location := span offset scanned.finish
          emitToken limits reversed.length location
          lexLoop limits startPosition fuel scanned.finish scanned.rest
            (Token.mk (.text scanned.value) location :: reversed)
      else if isIdentifierStart byte then do
        let scanned := scanIdentifier (offset + 1) rest
        let value := bytesString (byte :: scanned.value)
        let location := span offset scanned.finish
        emitToken limits reversed.length location
        lexLoop limits startPosition fuel scanned.finish scanned.rest
          (Token.mk (.word value) location :: reversed)
      else if isDigit byte then do
        let numerator := scanDigits (offset + 1) rest
        let numeratorDigits := byte :: numerator.value
        if !validDigits numeratorDigits then
          .error ⟨.invalidLiteral, span offset numerator.finish⟩
        else if numeratorDigits.length > limits.maxIntegerDigits then
          .error ⟨.integerLimit, span offset numerator.finish⟩
        else
          match numerator.rest with
          | slash :: afterSlash =>
              if slash.toNat == 47 then
                match afterSlash with
                | first :: more =>
                    if isDigit first then
                      let denominator := scanDigits (numerator.finish + 1) more
                      let denominatorDigits := first :: denominator.value
                      if !validDigits denominatorDigits || decimalValue denominatorDigits == 0 then
                        .error ⟨.invalidLiteral, span offset denominator.finish⟩
                      else if denominatorDigits.length > limits.maxIntegerDigits then
                        .error ⟨.integerLimit, span offset denominator.finish⟩
                      else do
                        let location := span offset denominator.finish
                        emitToken limits reversed.length location
                        lexLoop limits startPosition fuel denominator.finish denominator.rest
                          (Token.mk (.rational (decimalValue numeratorDigits)
                            (decimalValue denominatorDigits)) location :: reversed)
                    else do
                      let location := span offset numerator.finish
                      emitToken limits reversed.length location
                      lexLoop limits startPosition fuel numerator.finish numerator.rest
                        (Token.mk (.integer (decimalValue numeratorDigits)) location :: reversed)
                | [] => do
                    let location := span offset numerator.finish
                    emitToken limits reversed.length location
                    lexLoop limits startPosition fuel numerator.finish numerator.rest
                      (Token.mk (.integer (decimalValue numeratorDigits)) location :: reversed)
              else do
                let location := span offset numerator.finish
                emitToken limits reversed.length location
                lexLoop limits startPosition fuel numerator.finish numerator.rest
                  (Token.mk (.integer (decimalValue numeratorDigits)) location :: reversed)
          | [] => do
              let location := span offset numerator.finish
              emitToken limits reversed.length location
              lexLoop limits startPosition fuel numerator.finish numerator.rest
                (Token.mk (.integer (decimalValue numeratorDigits)) location :: reversed)
      else
        let pair : Option (String × List UInt8) :=
          match byte.toNat, rest with
          | 61, next :: tail => if next.toNat == 61 then some ("==", tail) else none
          | 33, next :: tail => if next.toNat == 61 then some ("!=", tail) else none
          | 60, next :: tail => if next.toNat == 60 then none else if next.toNat == 61 then some ("<=", tail) else none
          | 62, next :: tail => if next.toNat == 61 then some (">=", tail) else none
          | 45, next :: tail => if next.toNat == 62 then some ("->", tail) else none
          | _, _ => none
        match pair with
        | some (value, tail) => do
            let location := span offset (offset + 2)
            emitToken limits reversed.length location
            lexLoop limits startPosition fuel (offset + 2) tail
              (Token.mk (.symbol value) location :: reversed)
        | none =>
            if isSingleSymbol byte then do
              let location := span offset (offset + 1)
              emitToken limits reversed.length location
              lexLoop limits startPosition fuel (offset + 1) rest
                (Token.mk (.symbol (byteString byte)) location :: reversed)
            else .error ⟨.token, span offset (offset + 1)⟩

def lex (limits : Limits) (bytes : List UInt8) : LexResult (List Token) :=
  lexLoop limits 0 (bytes.length + 1) 0 bytes []

def tokenSpan : List Token → Span
  | token :: _ => token.location
  | [] => emptySpan

def atWord (word : String) : List Token → Bool
  | { kind := .word actual, .. } :: _ => actual == word
  | _ => false

def atSymbol (symbol : String) : List Token → Bool
  | { kind := .symbol actual, .. } :: _ => actual == symbol
  | _ => false

def takeWord (word : String) : List Token → ParseResult (Token × List Token)
  | token :: rest =>
      if token.kind == .word word then .ok (token, rest)
      else .error ⟨.syntax, token.location⟩
  | [] => .error ⟨.syntax, emptySpan⟩

def takeSymbol (symbol : String) : List Token → ParseResult (Token × List Token)
  | token :: rest =>
      if token.kind == .symbol symbol then .ok (token, rest)
      else .error ⟨.syntax, token.location⟩
  | [] => .error ⟨.syntax, emptySpan⟩

def takeName : List Token → ParseResult (Token × List Token)
  | token :: rest =>
      match token.kind with
      | .word value =>
          if !keyword value then .ok (token, rest) else .error ⟨.syntax, token.location⟩
      | _ => .error ⟨.syntax, token.location⟩
  | [] => .error ⟨.syntax, emptySpan⟩

def takeString : List Token → ParseResult (Token × List Token)
  | token :: rest =>
      match token.kind with
      | .text _ => .ok (token, rest)
      | _ => .error ⟨.syntax, token.location⟩
  | [] => .error ⟨.syntax, emptySpan⟩

def takeInteger : List Token → ParseResult (Token × List Token)
  | token :: rest =>
      match token.kind with
      | .integer _ => .ok (token, rest)
      | _ => .error ⟨.syntax, token.location⟩
  | [] => .error ⟨.syntax, emptySpan⟩

def stringValue (token : Token) : String :=
  match token.kind with | .text value => value | _ => ""

def wordValue (token : Token) : String :=
  match token.kind with | .word value => value | _ => ""

def integerValue (token : Token) : Nat :=
  match token.kind with | .integer value => value | _ => 0

def LocatedExpr.span (expression : LocatedExpr) : Span :=
  match expression with | .mk location _ => location

def LocatedExpr.node (expression : LocatedExpr) : Expr :=
  match expression with | .mk _ node => node

def Annotation.span : Annotation → Span
  | .real location | .bool location => location
  | .quantity location _ _ => location
  | .interval location _ | .array location _ => location

mutual
  def parseExpression (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens =>
        if depth ≥ limits.maxDepth then .error ⟨.depthLimit, tokenSpan tokens⟩
        else parseIf limits fuel (depth + 1) tokens

  termination_by structural fuel _ _ => fuel

  def parseIf (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens =>
        if atWord "if" tokens then do
          let opening ← takeWord "if" tokens
          let condition ← parseExpression limits fuel depth opening.snd
          let thenToken ← takeWord "then" condition.snd
          let thenBranch ← parseExpression limits fuel depth thenToken.snd
          let elseToken ← takeWord "else" thenBranch.snd
          let elseBranch ← parseExpression limits fuel depth elseToken.snd
          let location := span opening.fst.location.start elseBranch.fst.span.finish
          return (.mk location (.conditional condition.fst thenBranch.fst elseBranch.fst), elseBranch.snd)
        else parseComparison limits fuel depth tokens

  termination_by structural fuel _ _ => fuel

  def parseComparison (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens => do
        let left ← parseAdditive limits fuel depth tokens
        match left.snd with
        | operator :: rest =>
            match operator.kind with
            | .symbol symbol =>
                if comparisonOperator symbol then
                  let right ← parseAdditive limits fuel depth rest
                  match right.snd with
                  | next :: _ =>
                      if next.kind == .symbol symbol && comparisonOperator symbol then
                        .error ⟨.syntax, next.location⟩
                      else
                        match next.kind with
                        | .symbol other =>
                            if comparisonOperator other then .error ⟨.syntax, next.location⟩
                            else
                              let location := span left.fst.span.start right.fst.span.finish
                              return (.mk location (.binary symbol left.fst right.fst), right.snd)
                        | _ =>
                            let location := span left.fst.span.start right.fst.span.finish
                            return (.mk location (.binary symbol left.fst right.fst), right.snd)
                  | [] =>
                      let location := span left.fst.span.start right.fst.span.finish
                      return (.mk location (.binary symbol left.fst right.fst), right.snd)
                else return (left.fst, left.snd)
            | _ => return (left.fst, left.snd)
        | [] => return (left.fst, left.snd)

  termination_by structural fuel _ _ => fuel

  def parseAdditive (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens => do
        let left ← parseMultiplicative limits fuel depth tokens
        parseAdditiveRest limits fuel depth left.fst left.snd

  termination_by structural fuel _ _ => fuel

  def parseAdditiveRest (limits : Limits) : Nat → Nat → LocatedExpr → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, left, tokens =>
        match tokens with
        | operator :: rest =>
            match operator.kind with
            | .symbol "+" | .symbol "-" =>
                let actual := match operator.kind with | .symbol value => value | _ => ""
                do
                  let right ← parseMultiplicative limits fuel depth rest
                  let location := span left.span.start right.fst.span.finish
                  parseAdditiveRest limits fuel depth (.mk location (.binary actual left right.fst)) right.snd
            | _ => .ok (left, tokens)
        | [] => .ok (left, tokens)

  termination_by structural fuel _ _ _ => fuel

  def parseMultiplicative (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens => do
        let left ← parseUnary limits fuel depth tokens
        parseMultiplicativeRest limits fuel depth left.fst left.snd

  termination_by structural fuel _ _ => fuel

  def parseMultiplicativeRest (limits : Limits) : Nat → Nat → LocatedExpr → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, left, tokens =>
        match tokens with
        | operator :: rest =>
            match operator.kind with
            | .symbol "*" | .symbol "/" =>
                let actual := match operator.kind with | .symbol value => value | _ => ""
                do
                  let right ← parseUnary limits fuel depth rest
                  let location := span left.span.start right.fst.span.finish
                  parseMultiplicativeRest limits fuel depth (.mk location (.binary actual left right.fst)) right.snd
            | _ => .ok (left, tokens)
        | [] => .ok (left, tokens)

  termination_by structural fuel _ _ _ => fuel

  def parseUnary (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens =>
        match tokens with
        | operator :: rest =>
            match operator.kind with
            | .symbol "+" | .symbol "-" =>
                if depth ≥ limits.maxDepth then .error ⟨.depthLimit, operator.location⟩
                else
                  let actual := match operator.kind with | .symbol value => value | _ => ""
                  do
                    let operand ← parseUnary limits fuel (depth + 1) rest
                    let location := span operator.location.start operand.fst.span.finish
                    return (.mk location (.unary actual operand.fst), operand.snd)
            | _ => parsePower limits fuel depth tokens
        | [] => parsePower limits fuel depth tokens

  termination_by structural fuel _ _ => fuel

  def parsePower (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens => do
        let left ← parsePrimary limits fuel depth tokens
        if atSymbol "^" left.snd then
          if depth ≥ limits.maxDepth then .error ⟨.depthLimit, tokenSpan left.snd⟩
          else
            let caret ← takeSymbol "^" left.snd
            let right ← parseUnary limits fuel (depth + 1) caret.snd
            let location := span left.fst.span.start right.fst.span.finish
            return (.mk location (.binary "^" left.fst right.fst), right.snd)
        else return (left.fst, left.snd)

  termination_by structural fuel _ _ => fuel

  def parseArguments (limits : Limits) : Nat → Nat → List LocatedExpr → List Token → ParseResult ((List LocatedExpr) × List Token)
    | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, reversed, tokens =>
        if atSymbol ")" tokens then .ok (reversed.reverse, tokens)
        else if reversed.length ≥ limits.maxArguments then .error ⟨.resourceLimit, tokenSpan tokens⟩
        else do
          let argument ← parseExpression limits fuel depth tokens
          if atSymbol "," argument.snd then
            let comma ← takeSymbol "," argument.snd
            parseArguments limits fuel depth (argument.fst :: reversed) comma.snd
          else if atSymbol ")" argument.snd then .ok ((argument.fst :: reversed).reverse, argument.snd)
          else .error ⟨.syntax, tokenSpan argument.snd⟩

  termination_by structural fuel _ _ _ => fuel

  def parsePrimary (limits : Limits) : Nat → Nat → List Token → ParseResult (LocatedExpr × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, token :: rest =>
        match token.kind with
        | .integer value => .ok (.mk token.location (.integer (Int.ofNat value)), rest)
        | .rational numerator denominator =>
            .ok (.mk token.location (.rational ((numerator : ℚ) / (denominator : ℚ))), rest)
        | .text value => .ok (.mk token.location (.string value), rest)
        | .word "true" => .ok (.mk token.location (.boolean true), rest)
        | .word "false" => .ok (.mk token.location (.boolean false), rest)
        | .word name =>
            if keyword name then .error ⟨.syntax, token.location⟩
            else if name == "iterate" && atSymbol "(" rest then do
              let opening ← takeSymbol "(" rest
              let function ← takeName opening.snd
              let firstComma ← takeSymbol "," function.snd
              let count ← takeInteger firstComma.snd
              let secondComma ← takeSymbol "," count.snd
              let initial ← takeName secondComma.snd
              let closing ← takeSymbol ")" initial.snd
              let location := span token.location.start closing.fst.location.finish
              return (.mk location (.iterate (wordValue function.fst) (integerValue count.fst)
                (wordValue initial.fst) function.fst.location count.fst.location initial.fst.location
                token.location), closing.snd)
            else if atSymbol "(" rest then do
              let opening ← takeSymbol "(" rest
              let arguments ← parseArguments limits fuel depth [] opening.snd
              let closing ← takeSymbol ")" arguments.snd
              let location := span token.location.start closing.fst.location.finish
              return (.mk location (.call name token.location arguments.fst), closing.snd)
            else .ok (.mk token.location (.name name), rest)
        | .symbol "(" => do
            let value ← parseExpression limits fuel depth rest
            let closing ← takeSymbol ")" value.snd
            let location := span token.location.start closing.fst.location.finish
            return (.mk location (.group value.fst), closing.snd)
        | _ => .error ⟨.syntax, token.location⟩
    | _ + 1, _, [] => .error ⟨.syntax, emptySpan⟩

  termination_by structural fuel _ _ => fuel

  def parseAnnotation (limits : Limits) : Nat → Nat → List Token → ParseResult (Annotation × List Token)
    | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
    | fuel + 1, depth, tokens =>
        if depth ≥ limits.maxDepth then .error ⟨.depthLimit, tokenSpan tokens⟩
        else
          match tokens with
          | token :: rest =>
              match token.kind with
              | .word "Real" => .ok (.real token.location, rest)
              | .word "Bool" => .ok (.bool token.location, rest)
              | .word "Quantity" => do
                  let opening ← takeSymbol "<" rest
                  let unit ← takeString opening.snd
                  let value := stringValue unit.fst
                  if value.isEmpty || value.toList.any (fun c => c.toNat < 32 || 126 < c.toNat) then
                    .error ⟨.invalidUnit, unit.fst.location⟩
                  else
                    let closing ← takeSymbol ">" unit.snd
                    let location := span token.location.start closing.fst.location.finish
                    return (.quantity location unit.fst.location value, closing.snd)
              | .word "Interval" => do
                  let opening ← takeSymbol "<" rest
                  let element ← parseAnnotation limits fuel (depth + 1) opening.snd
                  let closing ← takeSymbol ">" element.snd
                  let location := span token.location.start closing.fst.location.finish
                  return (.interval location element.fst, closing.snd)
              | .word "Array" => do
                  let opening ← takeSymbol "<" rest
                  let element ← parseAnnotation limits fuel (depth + 1) opening.snd
                  let closing ← takeSymbol ">" element.snd
                  let location := span token.location.start closing.fst.location.finish
                  return (.array location element.fst, closing.snd)
              | _ => .error ⟨.syntax, token.location⟩
          | [] => .error ⟨.syntax, emptySpan⟩
  termination_by structural fuel _ _ => fuel
end


def parserFuel (tokens : List Token) : Nat := 16 * tokens.length + 32

def parseEffects (limits : Limits) : Nat → List Effect → List Token → ParseResult ((List Effect) × List Token)
  | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, tokens => do
      let opening ← takeWord "with" tokens
      let brace ← takeSymbol "{" opening.snd
      if atSymbol "}" brace.snd then .error ⟨.syntax, tokenSpan brace.snd⟩
      else
        let rec loop (fuel : Nat) (reversed : List Effect) (tokens : List Token) : ParseResult ((List Effect) × List Token) :=
          match fuel with
          | 0 => .error ⟨.resourceLimit, tokenSpan tokens⟩
          | fuel + 1 =>
              if reversed.length ≥ limits.maxEffects then .error ⟨.resourceLimit, tokenSpan tokens⟩
              else do
                let effect ← takeName tokens
                let name := wordValue effect.fst
                if !effectName name then .error ⟨.unknownEffect, effect.fst.location⟩
                else if reversed.any (fun prior => prior.name == name) then
                  .error ⟨.duplicateDeclaration, effect.fst.location⟩
                else if name == "pure" && (!reversed.isEmpty || !atSymbol "}" effect.snd) then
                  .error ⟨.invalidEffect, effect.fst.location⟩
                else if reversed.any (fun prior => prior.name == "pure") then
                  .error ⟨.invalidEffect, effect.fst.location⟩
                else
                  let accumulated := Effect.mk name effect.fst.location :: reversed
                  if atSymbol "," effect.snd then
                    let comma ← takeSymbol "," effect.snd
                    loop fuel accumulated comma.snd
                  else
                    let closing ← takeSymbol "}" effect.snd
                    return (accumulated.reverse, closing.snd)
        termination_by structural fuel
        loop fuel reversed brace.snd

def parseLet (limits : Limits) (tokens : List Token) : ParseResult (LetDeclaration × List Token) := do
  let opening ← takeWord "let" tokens
  let name ← takeName opening.snd
  let colon ← takeSymbol ":" name.snd
  let annotation ← parseAnnotation limits (parserFuel colon.snd) 0 colon.snd
  let equals ← takeSymbol "=" annotation.snd
  let value ← parseExpression limits (parserFuel equals.snd) 0 equals.snd
  let effects ← parseEffects limits (parserFuel value.snd) [] value.snd
  let location := span opening.fst.location.start (tokenSpan effects.snd).start
  return (⟨wordValue name.fst, name.fst.location, annotation.fst, value.fst, effects.fst, location⟩, effects.snd)

def finishLetSemicolon (declaration : LetDeclaration) (tokens : List Token) : ParseResult (LetDeclaration × List Token) := do
  let semicolon ← takeSymbol ";" tokens
  return ({ declaration with location := span declaration.location.start semicolon.fst.location.finish }, semicolon.snd)

def parseParameters (limits : Limits) : Nat → List Parameter → List String → List Token → ParseResult ((List Parameter) × List Token)
  | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, names, tokens =>
      if atSymbol ")" tokens then .ok (reversed.reverse, tokens)
      else if reversed.length ≥ limits.maxParameters then .error ⟨.resourceLimit, tokenSpan tokens⟩
      else do
        let name ← takeName tokens
        if names.elem (wordValue name.fst) then .error ⟨.duplicateDeclaration, name.fst.location⟩
        else
          let colon ← takeSymbol ":" name.snd
          let annotation ← parseAnnotation limits fuel 0 colon.snd
          let location := span name.fst.location.start annotation.fst.span.finish
          let parameter := Parameter.mk (wordValue name.fst) name.fst.location annotation.fst location
          if atSymbol "," annotation.snd then
            let comma ← takeSymbol "," annotation.snd
            parseParameters limits fuel (parameter :: reversed) (wordValue name.fst :: names) comma.snd
          else .ok ((parameter :: reversed).reverse, annotation.snd)

def parseFunctionLocals (limits : Limits) : Nat → List LetDeclaration → List String → List Token →
    ParseResult ((List LetDeclaration) × List Token)
  | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, names, tokens =>
      if !atWord "let" tokens then .ok (reversed.reverse, tokens)
      else do
        let parsed ← parseLet limits tokens
        let statement ← finishLetSemicolon parsed.fst parsed.snd
        if names.elem statement.fst.name then .error ⟨.duplicateDeclaration, statement.fst.nameSpan⟩
        else
          parseFunctionLocals limits fuel (statement.fst :: reversed) (statement.fst.name :: names) statement.snd

def parseFunction (limits : Limits) (tokens : List Token) : ParseResult (FunctionDeclaration × List Token) := do
  let opening ← takeWord "fn" tokens
  let name ← takeName opening.snd
  let parentheses ← takeSymbol "(" name.snd
  let parameters ← parseParameters limits (parserFuel parentheses.snd) [] [] parentheses.snd
  let closeParameters ← takeSymbol ")" parameters.snd
  let arrow ← takeSymbol "->" closeParameters.snd
  let returnAnnotation ← parseAnnotation limits (parserFuel arrow.snd) 0 arrow.snd
  let effects ← parseEffects limits (parserFuel returnAnnotation.snd) [] returnAnnotation.snd
  let bodyOpen ← takeSymbol "{" effects.snd
  let locals ← parseFunctionLocals limits (parserFuel bodyOpen.snd) []
    (parameters.fst.map Parameter.name) bodyOpen.snd
  if atSymbol "}" locals.snd then .error ⟨.syntax, tokenSpan locals.snd⟩
  else
    let result ← parseExpression limits (parserFuel locals.snd) 0 locals.snd
    let bodyClose ← takeSymbol "}" result.snd
    let body := FunctionBody.mk locals.fst result.fst
      (span bodyOpen.fst.location.start bodyClose.fst.location.finish)
    let location := span opening.fst.location.start bodyClose.fst.location.finish
    return (⟨wordValue name.fst, name.fst.location, parameters.fst, returnAnnotation.fst,
      effects.fst, body, location⟩, bodyClose.snd)

def scientificKind : String → Option ScientificKind
  | "model" => some .model
  | "observation" => some .observation
  | "distribution" => some .distribution
  | "claim" => some .claim
  | _ => none

def parseScientific (limits : Limits) (kind : ScientificKind) (tokens : List Token) :
    ParseResult (ScientificDeclaration × List Token) := do
  let keywordToken ←
    match kind with
    | .model => takeWord "model" tokens
    | .observation => takeWord "observation" tokens
    | .distribution => takeWord "distribution" tokens
    | .claim => takeWord "claim" tokens
  let name ← takeName keywordToken.snd
  let colon ← takeSymbol ":" name.snd
  let annotation ← parseAnnotation limits (parserFuel colon.snd) 0 colon.snd
  let equals ← takeSymbol "=" annotation.snd
  let value ← parseExpression limits (parserFuel equals.snd) 0 equals.snd
  let effects ← parseEffects limits (parserFuel value.snd) [] value.snd
  let semicolon ← takeSymbol ";" effects.snd
  let location := span keywordToken.fst.location.start semicolon.fst.location.finish
  return (⟨kind, wordValue name.fst, name.fst.location, annotation.fst, value.fst, effects.fst, location⟩,
    semicolon.snd)

def parseDeclaration (limits : Limits) (tokens : List Token) : ParseResult (Declaration × List Token) :=
  if atWord "let" tokens then do
    let declaration ← parseLet limits tokens
    let finished ← finishLetSemicolon declaration.fst declaration.snd
    return (.letBinding finished.fst, finished.snd)
  else if atWord "fn" tokens then do
    let declaration ← parseFunction limits tokens
    return (.function declaration.fst, declaration.snd)
  else
    match tokens with
    | token :: _ =>
        match token.kind with
        | .word word =>
            match scientificKind word with
            | some kind => do
                let declaration ← parseScientific limits kind tokens
                return (.scientific declaration.fst, declaration.snd)
            | none =>
                if unsupportedWord word then .error ⟨.unsupportedConstruct, token.location⟩
                else .error ⟨.syntax, token.location⟩
        | _ => .error ⟨.syntax, token.location⟩
    | [] => .error ⟨.syntax, emptySpan⟩

def parseModulePath : Nat → List String → List Token → ParseResult ((List String) × List Token)
  | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, tokens => do
      let component ← takeName tokens
      let accumulated := wordValue component.fst :: reversed
      if atSymbol "." component.snd then
        let dot ← takeSymbol "." component.snd
        parseModulePath fuel accumulated dot.snd
      else return (accumulated.reverse, component.snd)

def parseHeader (tokens : List Token) : ParseResult (ModuleHeader × List Token) := do
  let opening ← takeWord "module" tokens
  let path ← parseModulePath (tokens.length + 1) [] opening.snd
  let versionWord ← takeWord "version" path.snd
  let version ← takeString versionWord.snd
  if (stringValue version.fst).isEmpty then .error ⟨.syntax, version.fst.location⟩
  else
    let semicolon ← takeSymbol ";" version.snd
    let pathSpan :=
      match path.fst.head?, path.fst.getLast? with
      | some _, some _ => span opening.fst.location.finish versionWord.fst.location.start
      | _, _ => opening.fst.location
    let location := span opening.fst.location.start semicolon.fst.location.finish
    return (⟨path.fst, pathSpan, stringValue version.fst, version.fst.location, location⟩, semicolon.snd)

def parseImport (tokens : List Token) : ParseResult (ImportDeclaration × List Token) := do
  let opening ← takeWord "import" tokens
  let path ← parseModulePath (tokens.length + 1) [] opening.snd
  let versionWord ← takeWord "version" path.snd
  let version ← takeString versionWord.snd
  if (stringValue version.fst).isEmpty then .error ⟨.syntax, version.fst.location⟩
  else
    let semicolon ← takeSymbol ";" version.snd
    let pathSpan :=
      match path.fst.head?, path.fst.getLast? with
      | some _, some _ => span opening.fst.location.finish versionWord.fst.location.start
      | _, _ => opening.fst.location
    let location := span opening.fst.location.start semicolon.fst.location.finish
    return (⟨path.fst, pathSpan, stringValue version.fst, version.fst.location, location⟩, semicolon.snd)

def parseImports (limits : Limits) : Nat → List ImportDeclaration → List Token →
    ParseResult ((List ImportDeclaration) × List Token)
  | 0, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, tokens =>
      if !atWord "import" tokens then .ok (reversed.reverse, tokens)
      else if reversed.length ≥ limits.maxDeclarations then .error ⟨.resourceLimit, tokenSpan tokens⟩
      else do
        let declaration ← parseImport tokens
        parseImports limits fuel (declaration.fst :: reversed) declaration.snd

def parseDeclarations (limits : Limits) : Nat → List Declaration → List String → List Token →
    ParseResult ((List Declaration) × List Token)
  | 0, _, _, tokens => .error ⟨.resourceLimit, tokenSpan tokens⟩
  | fuel + 1, reversed, names, tokens =>
      match tokens with
      | [] => .error ⟨.syntax, emptySpan⟩
      | token :: rest =>
          if token.kind == .eof then .ok (reversed.reverse, tokens)
          else if atWord "module" tokens || atWord "language" tokens then
            .error ⟨.duplicateDeclaration, token.location⟩
          else if reversed.length ≥ limits.maxDeclarations then
            .error ⟨.resourceLimit, token.location⟩
          else do
            let declaration ← parseDeclaration limits tokens
            if names.elem declaration.fst.name then .error ⟨.duplicateDeclaration, declaration.fst.nameSpan⟩
            else
              parseDeclarations limits fuel (declaration.fst :: reversed)
                (declaration.fst.name :: names) declaration.snd

mutual
  def resolveExpressionBounded : Nat → List String → List String → LocatedExpr → Option Diagnostic
    | 0, _, _, expression => some ⟨.resourceLimit, expression.span⟩
    | fuel + 1, globals, locals, expression =>
        match expression with
        | .mk _ (.integer _) | .mk _ (.rational _) | .mk _ (.string _) | .mk _ (.boolean _) => none
        | .mk location (.name name) =>
            if locals.elem name || globals.elem name then none
            else some ⟨.unknownDeclaration, location⟩
        | .mk _ (.group value) => resolveExpressionBounded fuel globals locals value
        | .mk _ (.unary _ operand) => resolveExpressionBounded fuel globals locals operand
        | .mk _ (.binary _ left right) =>
            match resolveExpressionBounded fuel globals locals left with
            | some error => some error
            | none => resolveExpressionBounded fuel globals locals right
        | .mk _ (.call callee calleeSpan arguments) =>
            if !locals.elem callee && !globals.elem callee && !intrinsic callee then
              some ⟨.unknownDeclaration, calleeSpan⟩
            else resolveArgumentsBounded fuel globals locals arguments
        | .mk _ (.iterate function _ initial functionSpan _ initialSpan _) =>
            if !locals.elem function && !globals.elem function then
              some ⟨.unknownDeclaration, functionSpan⟩
            else if !locals.elem initial && !globals.elem initial then
              some ⟨.unknownDeclaration, initialSpan⟩
            else none
        | .mk _ (.conditional condition thenBranch elseBranch) =>
            match resolveExpressionBounded fuel globals locals condition with
            | some error => some error
            | none =>
                match resolveExpressionBounded fuel globals locals thenBranch with
                | some error => some error
                | none => resolveExpressionBounded fuel globals locals elseBranch
  termination_by structural fuel _ _ _ => fuel

  def resolveArgumentsBounded : Nat → List String → List String → List LocatedExpr → Option Diagnostic
    | 0, _, _, _ => some ⟨.resourceLimit, emptySpan⟩
    | fuel + 1, globals, locals, arguments =>
        match arguments with
        | [] => none
        | value :: rest =>
            match resolveExpressionBounded fuel globals locals value with
            | some error => some error
            | none => resolveArgumentsBounded fuel globals locals rest
  termination_by structural fuel _ _ _ => fuel
end

def resolveExpression (fuel : Nat) (globals locals : List String) (expression : LocatedExpr) : Option Diagnostic :=
  resolveExpressionBounded fuel globals locals expression

def resolveStatements (fuel : Nat) (globals : List String) : List String → List LetDeclaration → Option Diagnostic
  | _, [] => none
  | locals, statement :: rest =>
      match resolveExpression fuel globals locals statement.value with
      | some error => some error
      | none => resolveStatements fuel globals (statement.name :: locals) rest

def resolveDeclaration (fuel : Nat) (globals : List String) (declaration : Declaration) : Option Diagnostic :=
  match declaration with
  | .letBinding value => resolveExpression fuel globals [] value.value
  | .scientific value => resolveExpression fuel globals [] value.value
  | .function value =>
      let parameters := value.parameters.map Parameter.name
      match resolveStatements fuel globals parameters value.body.statements with
      | some error => some error
      | none =>
          let locals := (value.body.statements.map LetDeclaration.name).reverse ++ parameters
          resolveExpression fuel globals locals value.body.result

def resolveDeclarations (fuel : Nat) (globals : List String) : List Declaration → Option Diagnostic
  | [] => none
  | declaration :: rest =>
      match resolveDeclaration fuel globals declaration with
      | some error => some error
      | none => resolveDeclarations fuel globals rest

def parseTokens (limits : Limits) (tokens : List Token) : LexResult Module := do
  let language ← takeWord "language" tokens
  let version ← takeString language.snd
  if stringValue version.fst != "0.1" then .error ⟨.unsupportedVersion, version.fst.location⟩
  else
    let languageEnd ← takeSymbol ";" version.snd
    let header ← parseHeader languageEnd.snd
    let imports ← parseImports limits (tokens.length + 1) [] header.snd
    let declarations ← parseDeclarations limits (tokens.length + 1) [] [] imports.snd
    match declarations.snd with
    | eof :: rest =>
        if eof.kind != .eof then .error ⟨.syntax, eof.location⟩
        else if !rest.isEmpty then .error ⟨.syntax, tokenSpan rest⟩
        else
          match resolveDeclarations (tokens.length * 4 + 16) (declarations.fst.map Declaration.name) declarations.fst with
          | some error => .error error
          | none =>
              let location := span language.fst.location.start eof.location.finish
              return ⟨"0.1", header.fst, imports.fst, declarations.fst, location⟩
    | [] => .error ⟨.syntax, emptySpan⟩

def parseModuleWith (limits : Limits) (bytes : List UInt8) : LexResult Module :=
  if bytes.length > limits.maxBytes then .error ⟨.byteLimit, emptySpan⟩
  else
    match lex limits bytes with
    | .error error => .error error
    | .ok tokens => parseTokens limits tokens

def parseModule (bytes : List UInt8) : LexResult Module :=
  parseModuleWith defaultLimits bytes

def accepted : LexResult α → Bool
  | .ok _ => true
  | .error _ => false

def rejectionCode : LexResult α → Option ErrorCode
  | .ok _ => none
  | .error error => some error.code

/-- ASCII fixture bytes without non-reducible runtime UTF-8 conversion. -/
def asciiBytes (source : String) : List UInt8 :=
  source.toList.map (fun character => UInt8.ofNat character.toNat)

/-- A native module value can expose its first expression for independent AST controls. -/
def firstExpression : LexResult Module → Option LocatedExpr
  | .ok module =>
      match module.declarations with
      | .letBinding declaration :: _ => some declaration.value
      | .scientific declaration :: _ => some declaration.value
      | _ => none
  | .error _ => none

/-- Expose the iterate declaration in the closed three-declaration fixture. -/
def thirdExpression : LexResult Module → Option LocatedExpr
  | .ok module =>
      match module.declarations with
      | _ :: _ :: .letBinding declaration :: _ => some declaration.value
      | _ => none
  | .error _ => none

/-- Expose path/version only; admission pins are deliberately outside source syntax. -/
def firstImport : LexResult Module → Option ((List String) × String)
  | .ok module =>
      match module.imports with
      | declaration :: _ => some (declaration.path, declaration.version)
      | [] => none
  | .error _ => none

/-- The general resource theorem covers every input, including malformed UTF-8. -/
theorem parseModule_byte_limit (limits : Limits) (bytes : List UInt8)
    (exceeded : limits.maxBytes < bytes.length) :
    parseModuleWith limits bytes = .error ⟨.byteLimit, emptySpan⟩ := by
  simp [parseModuleWith, Nat.not_le.mpr exceeded]

/-! Closed source controls use the same grammar and limits as the native tests. -/
def precedenceSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet result: Real = 1 + 2 * 3 ^ 2 with { pure };\n"

def rightPowerSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet result: Real = 2 ^ 3 ^ 2 with { pure };\n"

def scientificSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule lab.native version \"1\";\nlet g: Quantity<\"m/s^2\"> = 981/100 with { pure };\nfn twice(x: Real) -> Real with { pure } { let y: Real = x + x with { pure }; y }\nmodel motion: Real = twice(g) with { solver };\nobservation gauge: Real = normal(0, 1/10) with { random, io };\ndistribution prior: Real = uniform(0, 1) with { random };\nclaim safe: Bool = if g > 0 then true else false with { pure };\n"

def unknownSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet x: Real = missing with { pure };\n"

def duplicateSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet x: Real = 1 with { pure };\nmodel x: Real = 2 with { pure };\n"

def chainedComparisonSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet x: Bool = 1 < 2 < 3 with { pure };\n"

def unsupportedSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfor x in y;\n"

def importSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule app version \"1.0.0\";\nimport acme.units version \"1.2.3\";\nlet value: Real = 1 with { pure };\n"

def twoImportSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule app version \"1.0.0\";\nimport acme.units version \"1.2.3\";\nimport acme.other version \"2.0.0\";\n"

def nonAsciiSource : List UInt8 :=
  asciiBytes "language \"0.1\";\nmodule m version \"1\";\nlet " ++
    [UInt8.ofNat 207, UInt8.ofNat 128] ++ asciiBytes ": Real = 1 with { pure };\n"

def deepSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nlet result: Real = (((1))) with { pure };\n"

def iterateSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfn step(x: Real) -> Real with { pure } { x + 1 }\nlet initial: Real = 2 with { pure };\nlet result: Real = iterate(step, 3, initial) with { pure };\n"

def iterateUnknownFunctionSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfn step(x: Real) -> Real with { pure } { x + 1 }\nlet initial: Real = 2 with { pure };\nlet result: Real = iterate(missing, 3, initial) with { pure };\n"

def iterateUnknownInitialSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfn step(x: Real) -> Real with { pure } { x + 1 }\nlet initial: Real = 2 with { pure };\nlet result: Real = iterate(step, 3, missing) with { pure };\n"

def iterateDynamicCountSource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfn step(x: Real) -> Real with { pure } { x + 1 }\nlet initial: Real = 2 with { pure };\nlet result: Real = iterate(step, initial, initial) with { pure };\n"

def iterateWrongAritySource : List UInt8 := asciiBytes
  "language \"0.1\";\nmodule m version \"1\";\nfn step(x: Real) -> Real with { pure } { x + 1 }\nlet initial: Real = 2 with { pure };\nlet result: Real = iterate(step, 3) with { pure };\n"

theorem positive_scientific_declarations : accepted (parseModule scientificSource) = true := by
  decide +kernel

theorem positive_versioned_imports :
    firstImport (parseModule importSource) = some (["acme", "units"], "1.2.3") := by
  decide +kernel

theorem positive_precedence :
    (firstExpression (parseModule precedenceSource)).map (fun expression => expression.node) =
      some (.binary "+" (.mk (span 57 58) (.integer 1))
        (.mk (span 61 70) (.binary "*"
          (.mk (span 61 62) (.integer 2))
          (.mk (span 65 70) (.binary "^"
            (.mk (span 65 66) (.integer 3)) (.mk (span 69 70) (.integer 2))))))) := by
  rfl

theorem positive_power_is_right_associative :
    (firstExpression (parseModule rightPowerSource)).map (fun expression => expression.node) =
      some (.binary "^" (.mk (span 57 58) (.integer 2))
        (.mk (span 61 66) (.binary "^"
          (.mk (span 61 62) (.integer 3)) (.mk (span 65 66) (.integer 2))))) := by
  rfl

theorem negative_unknown_declaration :
    rejectionCode (parseModule unknownSource) = some .unknownDeclaration := by decide +kernel

theorem negative_duplicate_declaration :
    rejectionCode (parseModule duplicateSource) = some .duplicateDeclaration := by decide +kernel

theorem negative_comparison_is_non_associative :
    rejectionCode (parseModule chainedComparisonSource) = some .syntax := by rfl

theorem negative_unsupported_construct :
    rejectionCode (parseModule unsupportedSource) = some .unsupportedConstruct := by decide +kernel

theorem negative_native_ascii_boundary :
    rejectionCode (parseModule nonAsciiSource) = some .encoding := by decide +kernel

theorem negative_token_budget :
    rejectionCode (parseModuleWith { defaultLimits with maxTokens := 5 } scientificSource) =
      some .resourceLimit := by decide +kernel

theorem negative_import_budget :
    rejectionCode (parseModuleWith { defaultLimits with maxDeclarations := 1 } twoImportSource) =
      some .resourceLimit := by decide +kernel

theorem negative_integer_budget :
    rejectionCode (parseModuleWith { defaultLimits with maxIntegerDigits := 2 } scientificSource) =
      some .integerLimit := by decide +kernel

theorem negative_depth_budget :
    rejectionCode (parseModuleWith { defaultLimits with maxDepth := 2 } deepSource) =
      some .depthLimit := by rfl

theorem positive_original_byte_spans :
    (firstExpression (parseModule precedenceSource)).map (fun expression => expression.span) =
      some (span 57 70) := by decide +kernel

theorem positive_iterate : accepted (parseModule iterateSource) = true := by
  decide +kernel

theorem positive_iterate_ast_and_spans :
    (thirdExpression (parseModule iterateSource)).map
      (fun expression => (expression.node, expression.span)) =
      some ((.iterate "step" 3 "initial" (span 151 155) (span 157 158)
        (span 160 167) (span 143 150)), span 143 168) := by
  rfl

theorem negative_iterate_unknown_function :
    rejectionCode (parseModule iterateUnknownFunctionSource) = some .unknownDeclaration := by
  decide +kernel

theorem negative_iterate_unknown_initial :
    rejectionCode (parseModule iterateUnknownInitialSource) = some .unknownDeclaration := by
  decide +kernel

theorem negative_iterate_dynamic_count :
    rejectionCode (parseModule iterateDynamicCountSource) = some .syntax := by
  decide +kernel

theorem negative_iterate_wrong_arity :
    rejectionCode (parseModule iterateWrongAritySource) = some .syntax := by
  decide +kernel

#print axioms parseModule_byte_limit
#print axioms positive_scientific_declarations
#print axioms positive_versioned_imports
#print axioms positive_precedence
#print axioms positive_power_is_right_associative
#print axioms negative_unknown_declaration
#print axioms negative_duplicate_declaration
#print axioms negative_comparison_is_non_associative
#print axioms negative_unsupported_construct
#print axioms negative_native_ascii_boundary
#print axioms negative_token_budget
#print axioms negative_import_budget
#print axioms negative_integer_budget
#print axioms negative_depth_budget
#print axioms positive_original_byte_spans
#print axioms positive_iterate
#print axioms positive_iterate_ast_and_spans
#print axioms negative_iterate_unknown_function
#print axioms negative_iterate_unknown_initial
#print axioms negative_iterate_dynamic_count
#print axioms negative_iterate_wrong_arity

end SciCert.Language.Syntax
