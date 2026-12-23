import SciCert.Wire.ResourceSoundness
import SciCert.Language.V1.Parser

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-! Independent source, span, grammar and resource admission for the bounded
language/v1 correspondence parser.  The candidate parser is never called by
these validators.  No completeness, typing, execution, scientific or compiler
claim is made. -/
namespace SciCert.Language.V1.Parser

open SciCert.Wire

/-- UTF-8 bytes occupied by an AST span. -/
def sourceSlice (bytes : List UInt8) (span : Span) : List UInt8 :=
  (bytes.drop span.start).take (span.finish - span.start)

/-- Recompute one-based line and UTF-8 scalar column from original bytes. -/
def positionLoop (line column : Nat) : List UInt8 → Nat × Nat
  | [] => (line, column)
  | 13 :: 10 :: rest => positionLoop (line + 1) 1 rest
  | 10 :: rest => positionLoop (line + 1) 1 rest
  | byte :: rest =>
      positionLoop line (if isContinuation byte then column else column + 1) rest

def sourcePosition (bytes : List UInt8) (offset : Nat) : Nat × Nat :=
  positionLoop 1 1 (bytes.take offset)

def validSpan (bytes : List UInt8) (span : Span) : Bool :=
  span.start ≤ span.finish && span.finish ≤ bytes.length &&
    sourcePosition bytes span.start = (span.line, span.column)

/-- Only whitespace, LF/CRLF and hash comments may occur between tokens. -/
def commentTail : List UInt8 → Option (List UInt8)
  | [] => some []
  | byte :: rest =>
      if byte.toNat == 10 || byte.toNat == 13 then some (byte :: rest)
      else commentTail rest

def triviaLoop : Nat → List UInt8 → Bool
  | 0, _ => false
  | fuel + 1, [] => true
  | fuel + 1, 32 :: rest | fuel + 1, 9 :: rest | fuel + 1, 10 :: rest => triviaLoop fuel rest
  | fuel + 1, 13 :: 10 :: rest => triviaLoop fuel rest
  | fuel + 1, 35 :: rest =>
      match commentTail rest with
      | some tail => triviaLoop fuel tail
      | none => false
  | _ + 1, _ => false

def triviaBytes (bytes : List UInt8) : Bool := triviaLoop (bytes.length + 1) bytes

def validGap (bytes : List UInt8) (start finish : Nat) : Bool :=
  start ≤ finish && finish ≤ bytes.length &&
    triviaBytes ((bytes.drop start).take (finish - start))

def identifierBytes (raw : List UInt8) : Bool :=
  match raw with
  | [] => false
  | first :: rest => isIdentifierStart first && rest.all isIdentifierTail

def splitWhere (predicate : UInt8 → Bool) : List UInt8 → List UInt8 →
    Option (List UInt8 × Option (List UInt8))
  | [], reversed => some (reversed.reverse, none)
  | byte :: rest, reversed =>
      if predicate byte then some (reversed.reverse, some rest)
      else splitWhere predicate rest (byte :: reversed)

def exponentMarker (byte : UInt8) : Bool := byte.toNat == 101 || byte.toNat == 69

/-- Independent canonical unsigned grammar; deliberately not `validUnsigned`. -/
def unsignedBytes (raw : List UInt8) : Bool :=
  match raw with
  | [] => false
  | [digit] => isDigit digit
  | first :: rest => 49 ≤ first.toNat && first.toNat ≤ 57 && rest.all isDigit

def mantissaBytes (raw : List UInt8) : Bool :=
  match splitWhere (fun byte => byte.toNat == 46) raw [] with
  | some (whole, none) => unsignedBytes whole
  | some (whole, some fraction) =>
      unsignedBytes whole && !fraction.isEmpty && fraction.all isDigit &&
        !fraction.any (fun byte => byte.toNat == 46)
  | none => false

def exponentDigits (raw : List UInt8) : List UInt8 :=
  match raw with
  | sign :: rest => if sign.toNat == 43 || sign.toNat == 45 then rest else raw
  | [] => []

def exponentBytes (raw : List UInt8) : Bool :=
  unsignedBytes (exponentDigits raw) && !raw.any exponentMarker

/-- Independent exact-number grammar; no candidate-parser routine is used. -/
def numericLexeme (text : String) : Bool :=
  match splitWhere exponentMarker (utf8Bytes text) [] with
  | some (mantissa, none) => mantissaBytes mantissa
  | some (mantissa, some exponent) => mantissaBytes mantissa && exponentBytes exponent
  | none => false

def directStringContent (raw : List UInt8) : Bool :=
  raw.all (fun byte => byte.toNat ≥ 32 && byte.toNat != 127 &&
    byte.toNat != 92 && byte.toNat != 34)

def tokenLiteralCorrect (bytes : List UInt8) (token : Token) : Bool :=
  let raw := sourceSlice bytes token.location
  match token.kind with
  | .word value => raw == utf8Bytes value && identifierBytes raw
  | .number text => raw == utf8Bytes text && numericLexeme text
  | .text value =>
      let content := utf8Bytes value
      raw == [asciiByte 34] ++ content ++ [asciiByte 34] && directStringContent content &&
        bytesString content == some value
  | .symbol value => raw == utf8Bytes value
  | .eof => raw.isEmpty

structure Cursor where
  previous : Nat
  tokens : List Token

/-- Consume one independently checked token and the exact trivia before it. -/
def consume (bytes : List UInt8) (cursor : Cursor) (expected : TokenKind) :
    Option (Token × Cursor) :=
  match cursor.tokens with
  | [] => none
  | token :: rest =>
      if token.kind == expected && validSpan bytes token.location &&
          tokenLiteralCorrect bytes token && validGap bytes cursor.previous token.location.start then
        some (token, ⟨token.location.finish, rest⟩)
      else none

def ensure (condition : Bool) : Option Unit := if condition then some () else none

def rootSpan (span : Span) (start finish : Nat) : Bool :=
  span.start == start && span.finish == finish

mutual
  /-- Match an already supplied expression against tokens and original bytes.
      This is a grammar relation, not a call to the candidate expression parser. -/
  def grammarExpr (bytes : List UInt8) : Nat → Expr → Cursor → Option Cursor
    | 0, _, _ => none
    | fuel + 1, expr, cursor =>
        match expr with
        | .number span text => do
            ensure (rootSpan span span.start span.finish)
            let token ← consume bytes cursor (.number text)
            ensure (token.fst.location == span)
            pure token.snd
        | .string span value => do
            let token ← consume bytes cursor (.text value)
            ensure (token.fst.location == span)
            pure token.snd
        | .boolean span value => do
            let token ← consume bytes cursor (.word (if value then "true" else "false"))
            ensure (token.fst.location == span)
            pure token.snd
        | .name span name => do
            ensure (!keyword name)
            let token ← consume bytes cursor (.word name)
            ensure (token.fst.location == span)
            pure token.snd
        | .array span items => do
            let opening ← consume bytes cursor (.symbol "[")
            ensure (span.start == opening.fst.location.start)
            let afterItems ← grammarArrayItems bytes fuel items opening.snd
            let closing ← consume bytes afterItems (.symbol "]")
            ensure (span.finish == closing.fst.location.finish)
            pure closing.snd
        | .record span spans names members => do
            let opening ← consume bytes cursor (.symbol "{")
            ensure (span.start == opening.fst.location.start)
            let afterMembers ← grammarRecordMembers bytes fuel spans names members opening.snd
            let closing ← consume bytes afterMembers (.symbol "}")
            ensure (span.finish == closing.fst.location.finish)
            pure closing.snd
        | .unary span operator operand => do
            ensure (operator == "+" || operator == "-" || operator == "not")
            let kind := if operator == "not" then TokenKind.word operator else TokenKind.symbol operator
            let opening ← consume bytes cursor kind
            ensure (span.start == opening.fst.location.start)
            let afterOperand ← grammarExpr bytes fuel operand opening.snd
            ensure (span.finish == operand.span.finish)
            pure afterOperand
        | .binary span operator left right => do
            ensure (["==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "^"].elem operator ||
              operator == "and" || operator == "or")
            let afterLeft ← grammarExpr bytes fuel left cursor
            let kind := if operator == "and" || operator == "or"
              then TokenKind.word operator else TokenKind.symbol operator
            let operation ← consume bytes afterLeft kind
            let afterRight ← grammarExpr bytes fuel right operation.snd
            ensure (rootSpan span left.span.start right.span.finish)
            pure afterRight
        | .conditional span condition thenBranch elseBranch => do
            let opening ← consume bytes cursor (.word "if")
            ensure (span.start == opening.fst.location.start)
            let afterCondition ← grammarExpr bytes fuel condition opening.snd
            let thenToken ← consume bytes afterCondition (.word "then")
            let afterThen ← grammarExpr bytes fuel thenBranch thenToken.snd
            let elseToken ← consume bytes afterThen (.word "else")
            let afterElse ← grammarExpr bytes fuel elseBranch elseToken.snd
            ensure (span.finish == elseBranch.span.finish)
            pure afterElse
        | .call span callee spans names arguments => do
            let afterCallee ← grammarExpr bytes fuel callee cursor
            let opening ← consume bytes afterCallee (.symbol "(")
            let afterArguments ← grammarArguments bytes fuel spans names arguments opening.snd
            let closing ← consume bytes afterArguments (.symbol ")")
            ensure (rootSpan span callee.span.start closing.fst.location.finish)
            pure closing.snd
        | .field span value name => do
            let afterValue ← grammarExpr bytes fuel value cursor
            let dot ← consume bytes afterValue (.symbol ".")
            let field ← consume bytes dot.snd (.word name)
            ensure (rootSpan span value.span.start field.fst.location.finish)
            pure field.snd
        | .index span value indices => do
            ensure (!indices.isEmpty)
            let afterValue ← grammarExpr bytes fuel value cursor
            let opening ← consume bytes afterValue (.symbol "[")
            let afterIndices ← grammarArrayItems bytes fuel indices opening.snd
            let closing ← consume bytes afterIndices (.symbol "]")
            ensure (rootSpan span value.span.start closing.fst.location.finish)
            pure closing.snd
        | .group span value => do
            let opening ← consume bytes cursor (.symbol "(")
            ensure (span.start == opening.fst.location.start)
            let afterValue ← grammarExpr bytes fuel value opening.snd
            let closing ← consume bytes afterValue (.symbol ")")
            ensure (span.finish == closing.fst.location.finish)
            pure closing.snd

  def grammarArrayItems (bytes : List UInt8) : Nat → List Expr → Cursor → Option Cursor
    | 0, _, _ => none
    | fuel + 1, items, cursor =>
        match items with
        | [] => some cursor
        | [value] => grammarExpr bytes fuel value cursor
        | value :: rest => do
            let afterValue ← grammarExpr bytes fuel value cursor
            let comma ← consume bytes afterValue (.symbol ",")
            grammarArrayItems bytes fuel rest comma.snd

  def grammarArguments (bytes : List UInt8) : Nat → List Span → List (Option String) →
      List Expr → Cursor → Option Cursor
    | 0, _, _, _, _ => none
    | fuel + 1, spans, names, values, cursor =>
        match spans, names, values with
        | [], [], [] => some cursor
        | [span], [name], [value] => grammarArgument bytes fuel span name value cursor
        | span :: otherSpans, name :: otherNames, value :: otherValues => do
            let afterValue ← grammarArgument bytes fuel span name value cursor
            let comma ← consume bytes afterValue (.symbol ",")
            grammarArguments bytes fuel otherSpans otherNames otherValues comma.snd
        | _, _, _ => none

  def grammarArgument (bytes : List UInt8) (fuel : Nat) (span : Span)
      (name : Option String) (value : Expr) (cursor : Cursor) : Option Cursor :=
    match fuel with
    | 0 => none
    | fuel + 1 => do
        let (start, remaining) ←
          match name with
          | none => some (value.span.start, cursor)
          | some identifier => do
              let nameToken ← consume bytes cursor (.word identifier)
              let equals ← consume bytes nameToken.snd (.symbol "=")
              some (nameToken.fst.location.start, equals.snd)
        ensure (span.start == start)
        let afterValue ← grammarExpr bytes fuel value remaining
        ensure (span.finish == value.span.finish)
        pure afterValue

  def grammarRecordMembers (bytes : List UInt8) : Nat → List Span → List String →
      List Expr → Cursor → Option Cursor
    | 0, _, _, _, _ => none
    | fuel + 1, spans, names, values, cursor =>
        match spans, names, values with
        | [], [], [] => some cursor
        | [span], [name], [value] => grammarRecordMember bytes fuel span name value cursor
        | span :: otherSpans, name :: otherNames, value :: otherValues => do
            let afterValue ← grammarRecordMember bytes fuel span name value cursor
            let comma ← consume bytes afterValue (.symbol ",")
            grammarRecordMembers bytes fuel otherSpans otherNames otherValues comma.snd
        | _, _, _ => none

  def grammarRecordMember (bytes : List UInt8) (fuel : Nat) (span : Span)
      (name : String) (value : Expr) (cursor : Cursor) : Option Cursor :=
    match fuel with
    | 0 => none
    | fuel + 1 => do
        let nameToken ← consume bytes cursor (.word name)
        let colon ← consume bytes nameToken.snd (.symbol ":")
        let afterValue ← grammarExpr bytes fuel value colon.snd
        ensure (rootSpan span nameToken.fst.location.start value.span.finish)
        pure afterValue
end

def grammarType (bytes : List UInt8) (annotation : TypeAnnotation) (cursor : Cursor) :
    Option Cursor :=
  match annotation with
  | .primitive span name => do
      ensure (primitiveType name && !keyword name)
      let token ← consume bytes cursor (.word name)
      ensure (token.fst.location == span)
      pure token.snd

def grammarParameters (bytes : List UInt8) : Nat → List Parameter → Cursor → Option Cursor
  | 0, _, _ => none
  | fuel + 1, parameters, cursor =>
      match parameters with
      | [] => some cursor
      | [parameter] => grammarParameter bytes fuel parameter cursor
      | parameter :: rest => do
          let afterParameter ← grammarParameter bytes fuel parameter cursor
          let comma ← consume bytes afterParameter (.symbol ",")
          grammarParameters bytes fuel rest comma.snd
where
  grammarParameter (bytes : List UInt8) (fuel : Nat) (parameter : Parameter) (cursor : Cursor) :
      Option Cursor :=
    match fuel with
    | 0 => none
    | _ + 1 => do
        ensure (!keyword parameter.name)
        let name ← consume bytes cursor (.word parameter.name)
        let colon ← consume bytes name.snd (.symbol ":")
        let afterType ← grammarType bytes parameter.annotation colon.snd
        ensure (rootSpan parameter.location name.fst.location.start parameter.annotation.span.finish)
        pure afterType

def grammarDeclaration (bytes : List UInt8) (fuel : Nat) (declaration : Declaration)
    (cursor : Cursor) : Option Cursor :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match declaration with
      | .input value => do
          ensure (!keyword value.name)
          let opening ← consume bytes cursor (.word "input")
          let name ← consume bytes opening.snd (.word value.name)
          let colon ← consume bytes name.snd (.symbol ":")
          let afterType ← grammarType bytes value.annotation colon.snd
          let semicolon ← consume bytes afterType (.symbol ";")
          ensure (rootSpan value.location opening.fst.location.start semicolon.fst.location.finish)
          pure semicolon.snd
      | .letBinding value => do
          ensure (!keyword value.name)
          let opening ← consume bytes cursor (.word "let")
          let name ← consume bytes opening.snd (.word value.name)
          let afterAnnotation ←
            match value.annotation with
            | none => pure name.snd
            | some annotation => do
                let colon ← consume bytes name.snd (.symbol ":")
                grammarType bytes annotation colon.snd
          let equals ← consume bytes afterAnnotation (.symbol "=")
          let afterValue ← grammarExpr bytes fuel value.value equals.snd
          let semicolon ← consume bytes afterValue (.symbol ";")
          ensure (rootSpan value.location opening.fst.location.start semicolon.fst.location.finish)
          pure semicolon.snd
      | .function value => do
          ensure (!keyword value.name)
          let opening ← consume bytes cursor (.word "fn")
          let name ← consume bytes opening.snd (.word value.name)
          let parametersOpen ← consume bytes name.snd (.symbol "(")
          let afterParameters ← grammarParameters bytes fuel value.parameters parametersOpen.snd
          let parametersClose ← consume bytes afterParameters (.symbol ")")
          let arrow ← consume bytes parametersClose.snd (.symbol "->")
          let afterResult ← grammarType bytes value.result arrow.snd
          let bodyOpen ← consume bytes afterResult (.symbol "{")
          let returnToken ← consume bytes bodyOpen.snd (.word "return")
          let afterValue ← grammarExpr bytes fuel value.body.value returnToken.snd
          let semicolon ← consume bytes afterValue (.symbol ";")
          let bodyClose ← consume bytes semicolon.snd (.symbol "}")
          ensure (rootSpan value.body.location returnToken.fst.location.start semicolon.fst.location.finish)
          ensure (rootSpan value.location opening.fst.location.start bodyClose.fst.location.finish)
          pure bodyClose.snd

def grammarDeclarations (bytes : List UInt8) : Nat → List Declaration → Cursor → Option Cursor
  | 0, _, _ => none
  | fuel + 1, declarations, cursor =>
      match declarations with
      | [] => some cursor
      | declaration :: rest => do
          let afterDeclaration ← grammarDeclaration bytes fuel declaration cursor
          grammarDeclarations bytes fuel rest afterDeclaration

def splitDotsLoop : List Char → List Char → List String → List String
  | [], reversed, components => ((String.mk reversed.reverse) :: components).reverse
  | '.' :: rest, reversed, components =>
      splitDotsLoop rest [] (String.mk reversed.reverse :: components)
  | char :: rest, reversed, components => splitDotsLoop rest (char :: reversed) components

def qualifiedComponents (name : String) : List String := splitDotsLoop name.toList [] []

private def moduleComponentAllowed (first : Bool) (name : String) : Bool :=
  !keyword name || (!first && (name == "study" || name == "submission"))

def grammarQualifiedName (bytes : List UInt8) : Nat → Bool → List String → Span → Nat → Cursor → Option Cursor
  | 0, _, _, _, _, _ => none
  | fuel + 1, first, components, span, start, cursor =>
      match components with
      | [] => none
      | [component] => do
          ensure (moduleComponentAllowed first component)
          let token ← consume bytes cursor (.word component)
          ensure (rootSpan span start token.fst.location.finish)
          pure token.snd
      | component :: rest => do
          ensure (moduleComponentAllowed first component)
          let token ← consume bytes cursor (.word component)
          let dot ← consume bytes token.snd (.symbol ".")
          grammarQualifiedName bytes fuel false rest span start dot.snd

/-- Whole original source, including the final trivia gap and EOF position. -/
def grammarDocument (bytes : List UInt8) (tokens : List Token) (module : Module) : Bool :=
  let result := do
    let language ← consume bytes ⟨0, tokens⟩ (.word "language")
    let languageValue ← consume bytes language.snd (.text module.language)
    ensure (languageValue.fst.location == module.languageSpan)
    let languageEnd ← consume bytes languageValue.snd (.symbol ";")
    let moduleKeyword ← consume bytes languageEnd.snd (.word "module")
    let components := qualifiedComponents module.name
    let first ← components.head?
    let firstToken ← consume bytes moduleKeyword.snd (.word first)
    ensure (moduleComponentAllowed true first)
    let afterName ←
      match components with
      | [_] => do
          ensure (rootSpan module.nameSpan firstToken.fst.location.start firstToken.fst.location.finish)
          pure firstToken.snd
      | _ :: rest =>
          grammarQualifiedName bytes (bytes.length + 1) true components module.nameSpan
            firstToken.fst.location.start moduleKeyword.snd
      | [] => none
    let versionKeyword ← consume bytes afterName (.word "version")
    let versionValue ← consume bytes versionKeyword.snd (.text module.version)
    ensure (versionValue.fst.location == module.versionSpan)
    let versionEnd ← consume bytes versionValue.snd (.symbol ";")
    let afterDeclarations ← grammarDeclarations bytes (bytes.length + 1) module.declarations versionEnd.snd
    let eof ← consume bytes afterDeclarations .eof
    ensure (eof.fst.location.start == bytes.length && eof.snd.tokens.isEmpty)
    pure ()
  result.isSome

mutual
  def spansExpr (bytes : List UInt8) (expr : Expr) : Bool :=
    validSpan bytes expr.span &&
      match expr with
      | .number _ _ | .string _ _ | .boolean _ _ | .name _ _ => true
      | .array _ items => spansExpressions bytes items
      | .record _ spans names members =>
          spans.length == names.length && names.length == members.length &&
            spans.all (validSpan bytes) && spansExpressions bytes members
      | .unary _ _ operand => spansExpr bytes operand
      | .binary _ _ left right => spansExpr bytes left && spansExpr bytes right
      | .conditional _ condition thenBranch elseBranch =>
          spansExpr bytes condition && spansExpr bytes thenBranch && spansExpr bytes elseBranch
      | .call _ callee spans names arguments =>
          spans.length == names.length && names.length == arguments.length &&
            validSpan bytes callee.span && spansExpr bytes callee &&
            spans.all (validSpan bytes) && spansExpressions bytes arguments
      | .field _ value _ | .index _ value [] => spansExpr bytes value
      | .index _ value indices => spansExpr bytes value && spansExpressions bytes indices
      | .group _ value => spansExpr bytes value

  def spansExpressions (bytes : List UInt8) : List Expr → Bool
    | [] => true
    | value :: rest => spansExpr bytes value && spansExpressions bytes rest
end

def spansDeclaration (bytes : List UInt8) (declaration : Declaration) : Bool :=
  match declaration with
  | .input value =>
      validSpan bytes value.location && validSpan bytes value.annotation.span
  | .letBinding value =>
      validSpan bytes value.location && spansExpr bytes value.value &&
        match value.annotation with
        | none => true
        | some annotation => validSpan bytes annotation.span
  | .function value =>
      validSpan bytes value.location && validSpan bytes value.result.span &&
        validSpan bytes value.body.location && spansExpr bytes value.body.value &&
        value.parameters.all (fun parameter =>
          validSpan bytes parameter.location && validSpan bytes parameter.annotation.span)

def spansDocument (bytes : List UInt8) (module : Module) : Bool :=
  validSpan bytes module.languageSpan && validSpan bytes module.nameSpan &&
    validSpan bytes module.versionSpan && module.declarations.all (spansDeclaration bytes)

def numericWithin (limits : Limits) (text : String) : Bool :=
  let raw := utf8Bytes text
  let digits := raw.countP isDigit
  let exponentWithin :=
    match splitWhere exponentMarker raw [] with
    | some (_, some exponent) => decimalValue (exponentDigits exponent) ≤ limits.maxDecimalExponent
    | _ => true
  digits ≤ limits.maxNumericDigits && exponentWithin

def tokenWithin (limits : Limits) (token : Token) : Bool :=
  match token.kind with
  | .number text => numericWithin limits text
  | .text _ => token.location.finish - token.location.start ≤ limits.maxStringBytes
  | _ => true

mutual
  def exprDepth : Expr → Nat
    | .number _ _ | .string _ _ | .boolean _ _ | .name _ _ => 1
    | .array _ items | .index _ _ items => 1 + expressionDepth items
    | .record _ _ _ members => 1 + expressionDepth members
    | .unary _ _ operand | .field _ operand _ | .group _ operand => 1 + exprDepth operand
    | .binary _ _ left right => 1 + max (exprDepth left) (exprDepth right)
    | .conditional _ condition thenBranch elseBranch =>
        1 + max (exprDepth condition) (max (exprDepth thenBranch) (exprDepth elseBranch))
    | .call _ callee _ _ arguments => 1 + max (exprDepth callee) (expressionDepth arguments)

  def expressionDepth : List Expr → Nat
    | [] => 0
    | value :: rest => max (exprDepth value) (expressionDepth rest)

  def exprNodes : Expr → Nat
    | .number _ _ | .string _ _ | .boolean _ _ | .name _ _ => 1
    | .array _ items | .index _ _ items => 1 + expressionNodes items
    | .record _ _ _ members => 1 + expressionNodes members
    | .unary _ _ operand | .field _ operand _ | .group _ operand => 1 + exprNodes operand
    | .binary _ _ left right => 1 + exprNodes left + exprNodes right
    | .conditional _ condition thenBranch elseBranch =>
        1 + exprNodes condition + exprNodes thenBranch + exprNodes elseBranch
    | .call _ callee _ _ arguments => 1 + exprNodes callee + expressionNodes arguments

  def expressionNodes : List Expr → Nat
    | [] => 0
    | value :: rest => exprNodes value + expressionNodes rest
end

def declarationDepth : Declaration → Nat
  | .input _ => 0
  | .letBinding value => exprDepth value.value
  | .function value => 1 + exprDepth value.body.value

def declarationNodes : Declaration → Nat
  | .input _ => 0
  | .letBinding value => exprNodes value.value
  | .function value => exprNodes value.body.value

def declarationsDepth : List Declaration → Nat
  | [] => 0
  | value :: rest => max (declarationDepth value) (declarationsDepth rest)

def declarationsNodes : List Declaration → Nat
  | [] => 0
  | value :: rest => declarationNodes value + declarationsNodes rest

def nestingLoop (limit current maximum : Nat) : List Token → Bool
  | [] => maximum ≤ limit
  | token :: rest =>
      match token.kind with
      | .symbol "[" | .symbol "{" | .symbol "(" =>
          nestingLoop limit (current + 1) (max maximum (current + 1)) rest
      | .symbol "]" | .symbol "}" | .symbol ")" =>
          current > 0 && nestingLoop limit (current - 1) maximum rest
      | _ => nestingLoop limit current maximum rest

def resourcesDocument (limits : Limits) (bytes : List UInt8) (tokens : List Token)
    (module : Module) : Bool :=
  limits.maxSourceBytes > 0 && limits.maxTokens > 0 && limits.maxDepth > 0 &&
    limits.maxNumericDigits > 0 && limits.maxDecimalExponent > 0 &&
    limits.maxStringBytes > 0 && limits.maxDeclarations > 0 &&
    bytes.length ≤ limits.maxSourceBytes && tokens.length - 1 ≤ limits.maxTokens &&
    tokens.all (tokenWithin limits) && module.declarations.length ≤ limits.maxDeclarations &&
    declarationsDepth module.declarations ≤ limits.maxDepth &&
    declarationsNodes module.declarations ≤ tokens.length &&
    nestingLoop limits.maxDepth 0 0 tokens

/-- These propositions are the independent acceptance relations. -/
def Document (limits : Limits) (bytes : List UInt8) (tokens : List Token) (module : Module) : Prop :=
  lex limits bytes = some tokens ∧ grammarDocument bytes tokens module = true

def SpansCorrect (bytes : List UInt8) (module : Module) : Prop :=
  spansDocument bytes module = true

def ResourceCorrect (limits : Limits) (bytes : List UInt8) (tokens : List Token)
    (module : Module) : Prop :=
  resourcesDocument limits bytes tokens module = true

def Admissible (limits : Limits) (bytes : List UInt8) (tokens : List Token) (module : Module) : Prop :=
  Document limits bytes tokens module ∧ SpansCorrect bytes module ∧
    ResourceCorrect limits bytes tokens module

instance (limits : Limits) (bytes : List UInt8) (tokens : List Token) (module : Module) :
    Decidable (Admissible limits bytes tokens module) := by
  unfold Admissible Document SpansCorrect ResourceCorrect
  infer_instance

/-- Public parser: candidate recognition is necessary but never sufficient. -/
def parseBytes (limits : Limits) (bytes : List UInt8) : Option Module :=
  match lex limits bytes with
  | none => none
  | some tokens =>
      match parseCandidate limits bytes with
      | none => none
      | some module => if Admissible limits bytes tokens module then some module else none

/-- Host comparison is part of admission, not a post-hoc formatting claim. -/
def parseHostBytes (limits : Limits) (bytes : List UInt8) (host : HostModule) : Option Module :=
  match parseBytes limits bytes with
  | none => none
  | some native => if hostView native == host then some native else none

theorem parseBytes_sound {limits : Limits} {bytes : List UInt8} {result : Module}
    (success : parseBytes limits bytes = some result) :
    ∃ tokens, Admissible limits bytes tokens result := by
  cases lexed : lex limits bytes with
  | none => simp [parseBytes, lexed] at success
  | some tokens =>
      cases parsed : parseCandidate limits bytes with
      | none => simp [parseBytes, lexed, parsed] at success
      | some module =>
          by_cases admitted : Admissible limits bytes tokens module
          · simp [parseBytes, lexed, parsed, admitted] at success
            subst result
            exact ⟨tokens, admitted⟩
          · simp [parseBytes, lexed, parsed, admitted] at success

theorem hostView_sound {limits : Limits} {bytes : List UInt8} {host : HostModule}
    (success : (parseHostBytes limits bytes host).isSome = true) :
    ∃ native tokens, hostView native = host ∧ Admissible limits bytes tokens native := by
  cases parsed : parseBytes limits bytes with
  | none => simp [parseHostBytes, parsed] at success
  | some native =>
      by_cases correspondence : hostView native = host
      · obtain ⟨tokens, admitted⟩ := parseBytes_sound parsed
        exact ⟨native, tokens, correspondence, admitted⟩
      · simp [parseHostBytes, parsed, correspondence] at success

#print axioms parseBytes_sound
#print axioms hostView_sound

end SciCert.Language.V1.Parser
