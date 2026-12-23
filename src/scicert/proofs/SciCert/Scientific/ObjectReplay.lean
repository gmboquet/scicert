import SciCert.Scientific.Dimensions
import SciCert.Scientific.Measures
import SciCert.Wire.Fields

/-! Bounded exact denotation for W38 scientific host objects.

Rational seven-axis indices reuse `Scientific.Dimensions.Exponents`; exact unit
reading/conversion is the rational-axis counterpart of `Scientific.Measures`.
This module replays mathematical correspondence only. It gives no physical,
empirical, reviewer, full-W38, or production-admission authority. -/
namespace SciCert.Scientific.ObjectReplay

open SciCert.Wire

abbrev Dimension := Dimensions.Exponents
abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 4096
abbrev array? := @Fields.array?
abbrev decodeBytes := @Fields.decodeBytes

def string? : Value → Option String
  | .string text => some text
  | _ => none

def integer? : Value → Option Int
  | .integer value => some value
  | _ => none

def boolean? : Value → Option Bool
  | .bool value => some value
  | _ => none

def optionalString? : Value → Option (Option String)
  | .null => some none
  | .string text => some (some text)
  | _ => none

def rawFields? : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

def DimensionValid (dimension : Dimension) : Prop :=
  ∀ axis, -127 ≤ dimension axis ∧ dimension axis ≤ 127

instance (dimension : Dimension) : Decidable (DimensionValid dimension) := by
  unfold DimensionValid
  infer_instance

inductive Ty where
  | integer
  | rational
  | quantity (dimension : Dimension)
  deriving DecidableEq

structure ExactValue where
  ty : Ty
  number : ℚ
  deriving DecidableEq

def Ty.compatible (actual expected : Ty) : Bool :=
  match actual, expected with
  | .integer, .integer | .integer, .rational | .rational, .rational => true
  | .quantity first, .quantity second => first = second
  | _, _ => false

def ExactValue.valid (value : ExactValue) : Bool :=
  match value.ty with
  | .integer => value.number.den = 1
  | .rational | .quantity _ => true

def ExactValue.matches (value : ExactValue) (expected : Ty) : Bool :=
  value.valid && value.ty.compatible expected

/-- Scalar integer/rational tags do not change exact numerical equality. -/
def ExactValue.same (first second : ExactValue) : Bool :=
  match first.ty, second.ty with
  | .quantity left, .quantity right => left = right && first.number = second.number
  | .quantity _, _ | _, .quantity _ => false
  | _, _ => first.number = second.number

inductive Expr where
  | literal (value : ExactValue)
  | variable (name : String)
  | unary (operator : String) (operand : Expr)
  | binary (operator : String) (left right : Expr)
  | power (base : Expr) (exponent : Int)
  deriving DecidableEq

structure Variable where
  name : String
  ty : Ty
  role : String
  deriving DecidableEq

structure Space where
  name : String
  ty : Ty
  members : List ExactValue
  deriving DecidableEq

structure Atom where
  value : ExactValue
  mass : ℚ
  deriving DecidableEq

structure Distribution where
  name : String
  sampleSpace : String
  atoms : List Atom
  deriving DecidableEq

structure Context where
  vars : List Variable
  spaces : List Space
  distributions : List Distribution
  deriving DecidableEq

structure Binding where
  name : String
  value : ExactValue
  deriving DecidableEq

structure UnitEntry where
  name : String
  dimension : Dimension
  scale : ℚ
  reading : ℚ
  reference : ℚ
  deriving DecidableEq

structure ConversionEntry where
  source : String
  destination : String
  value : ℚ
  deriving DecidableEq

structure ExpressionEntry where
  name : String
  expression : Expr
  value : ExactValue
  deriving DecidableEq

structure EquationEntry where
  name : String
  left : Expr
  right : Expr
  leftValue : ExactValue
  rightValue : ExactValue
  holds : Bool
  deriving DecidableEq

structure ProbabilityEntry where
  distribution : String
  event : List ExactValue
  value : ℚ
  deriving DecidableEq

structure Packet where
  sourceSha256 : Option String
  sourceBytes : Nat
  contextSha256 : String
  context : Context
  units : List UnitEntry
  conversions : List ConversionEntry
  bindings : List Binding
  expressions : List ExpressionEntry
  equations : List EquationEntry
  probabilities : List ProbabilityEntry
  deriving DecidableEq

def decodeDimension (value : Value) : Option Dimension := do
  let entries ← array? rational? value
  match entries with
  | [length, mass, time, current, temperature, amount, luminous] =>
      let dimension : Dimension :=
        ![length, mass, time, current, temperature, amount, luminous]
      if DimensionValid dimension then some dimension else none
  | _ => none

def decodeTy (value : Value) : Option Ty := do
  let fields ← object? ["kind", "dimension"] value
  let kind ← string? (← field? fields "kind")
  match kind with
  | "integer" =>
      match ← field? fields "dimension" with
      | .null => some .integer
      | _ => none
  | "rational" =>
      match ← field? fields "dimension" with
      | .null => some .rational
      | _ => none
  | "quantity" => some (.quantity (← decodeDimension (← field? fields "dimension")))
  | _ => none

def decodeExactValue (value : Value) : Option ExactValue := do
  let fields ← object? ["type", "value"] value
  let ty ← decodeTy (← field? fields "type")
  let number ← rational? (← field? fields "value")
  let result : ExactValue := ⟨ty, number⟩
  if result.valid then some result else none

def decodeVariable (value : Value) : Option Variable := do
  let fields ← object? ["name", "type", "role"] value
  some ⟨← string? (← field? fields "name"), ← decodeTy (← field? fields "type"),
    ← string? (← field? fields "role")⟩

def decodeSpace (value : Value) : Option Space := do
  let fields ← object? ["name", "type", "members"] value
  some ⟨← string? (← field? fields "name"), ← decodeTy (← field? fields "type"),
    ← array? decodeExactValue (← field? fields "members")⟩

def decodeAtom (value : Value) : Option Atom := do
  let fields ← object? ["value", "mass"] value
  some ⟨← decodeExactValue (← field? fields "value"), ← rational? (← field? fields "mass")⟩

def decodeDistribution (value : Value) : Option Distribution := do
  let fields ← object? ["name", "sample_space", "atoms"] value
  some ⟨← string? (← field? fields "name"), ← string? (← field? fields "sample_space"),
    ← array? decodeAtom (← field? fields "atoms")⟩

def decodeContext (value : Value) : Option Context := do
  let fields ← object? ["format", "vars", "spaces", "distributions"] value
  literal? "scicert-w38-native-context/0.1" (← field? fields "format")
  some ⟨← array? decodeVariable (← field? fields "vars"),
    ← array? decodeSpace (← field? fields "spaces"),
    ← array? decodeDistribution (← field? fields "distributions")⟩

def decodeBinding (value : Value) : Option Binding := do
  let fields ← object? ["name", "value"] value
  some ⟨← string? (← field? fields "name"), ← decodeExactValue (← field? fields "value")⟩

def decodeUnit (value : Value) : Option UnitEntry := do
  let fields ← object? ["name", "dimension", "scale", "reading", "reference"] value
  some ⟨← string? (← field? fields "name"), ← decodeDimension (← field? fields "dimension"),
    ← rational? (← field? fields "scale"), ← rational? (← field? fields "reading"),
    ← rational? (← field? fields "reference")⟩

def decodeConversion (value : Value) : Option ConversionEntry := do
  let fields ← object? ["source", "destination", "value"] value
  some ⟨← string? (← field? fields "source"), ← string? (← field? fields "destination"),
    ← rational? (← field? fields "value")⟩

def decodeExpr : Nat → Value → Option Expr
  | 0, _ => none
  | fuel + 1, value => do
      let tagFields ← rawFields? value
      let tag ← string? (← field? tagFields "tag")
      match tag with
      | "literal" =>
          let fields ← object? ["tag", "value"] value
          some (.literal (← decodeExactValue (← field? fields "value")))
      | "variable" =>
          let fields ← object? ["tag", "name"] value
          some (.variable (← string? (← field? fields "name")))
      | "unary" =>
          let fields ← object? ["tag", "operator", "operand"] value
          some (Expr.unary (← string? (← field? fields "operator"))
            (← decodeExpr fuel (← field? fields "operand")))
      | "binary" =>
          let fields ← object? ["tag", "operator", "left", "right"] value
          some (Expr.binary (← string? (← field? fields "operator"))
            (← decodeExpr fuel (← field? fields "left")) (← decodeExpr fuel (← field? fields "right")))
      | "power" =>
          let fields ← object? ["tag", "base", "exponent"] value
          some (Expr.power (← decodeExpr fuel (← field? fields "base"))
            (← integer? (← field? fields "exponent")))
      | _ => none

def decodeExpressionEntry (value : Value) : Option ExpressionEntry := do
  let fields ← object? ["name", "expression", "value"] value
  some ⟨← string? (← field? fields "name"),
    ← decodeExpr 128 (← field? fields "expression"),
    ← decodeExactValue (← field? fields "value")⟩

def decodeEquationEntry (value : Value) : Option EquationEntry := do
  let fields ← object? ["name", "left", "right", "left_value", "right_value", "holds"] value
  some ⟨← string? (← field? fields "name"), ← decodeExpr 128 (← field? fields "left"),
    ← decodeExpr 128 (← field? fields "right"), ← decodeExactValue (← field? fields "left_value"),
    ← decodeExactValue (← field? fields "right_value"), ← boolean? (← field? fields "holds")⟩

def decodeProbabilityEntry (value : Value) : Option ProbabilityEntry := do
  let fields ← object? ["distribution", "event", "value"] value
  some ⟨← string? (← field? fields "distribution"),
    ← array? decodeExactValue (← field? fields "event"), ← rational? (← field? fields "value")⟩

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "profile", "source_sha256", "source_bytes",
    "context_sha256", "context", "units", "conversions", "bindings", "expressions",
    "equations", "probabilities"] value
  literal? "scicert-w38-scientific-object-replay/0.1" (← field? fields "format")
  literal? "bounded-exact-scientific-object-denotation/v1" (← field? fields "profile")
  some ⟨← optionalString? (← field? fields "source_sha256"),
    ← natural? 4096 (← field? fields "source_bytes"),
    ← string? (← field? fields "context_sha256"), ← decodeContext (← field? fields "context"),
    ← array? decodeUnit (← field? fields "units"),
    ← array? decodeConversion (← field? fields "conversions"),
    ← array? decodeBinding (← field? fields "bindings"),
    ← array? decodeExpressionEntry (← field? fields "expressions"),
    ← array? decodeEquationEntry (← field? fields "equations"),
    ← array? decodeProbabilityEntry (← field? fields "probabilities")⟩

def Context.variable? (context : Context) (name : String) : Option Variable :=
  (context.vars.find? (fun varEntry => varEntry.name = name))

def Context.space? (context : Context) (name : String) : Option Space :=
  (context.spaces.find? (fun space => space.name = name))

def Context.distribution? (context : Context) (name : String) : Option Distribution :=
  (context.distributions.find? (fun distribution => distribution.name = name))

def binding? (bindings : List Binding) (name : String) : Option ExactValue :=
  (bindings.find? (fun binding => binding.name = name)).map Binding.value

def addValues (subtract : Bool) (first second : ExactValue) : Option ExactValue :=
  let number := if subtract then first.number - second.number else first.number + second.number
  match first.ty, second.ty with
  | .integer, .integer => some ⟨.integer, number⟩
  | .integer, .rational | .rational, .integer | .rational, .rational =>
      some ⟨.rational, number⟩
  | .quantity left, .quantity right =>
      if left = right then some ⟨.quantity left, number⟩ else none
  | _, _ => none

def scalarProductType (division : Bool) (first second : Ty) : Option Ty :=
  match first, second with
  | .integer, .integer => some (if division then .rational else .integer)
  | .integer, .rational | .rational, .integer | .rational, .rational => some .rational
  | _, _ => none

def multiplyValues (division : Bool) (first second : ExactValue) : Option ExactValue := do
  if division && second.number = 0 then none
  let number := if division then first.number / second.number else first.number * second.number
  match first.ty, second.ty with
  | .quantity left, .quantity right =>
      some ⟨.quantity (if division then left - right else left + right), number⟩
  | .quantity dimension, _ =>
      if second.ty = .integer ∨ second.ty = .rational then
        some ⟨.quantity dimension, number⟩ else none
  | _, .quantity dimension =>
      if first.ty = .integer ∨ first.ty = .rational then
        some ⟨.quantity dimension, number⟩ else none
  | _, _ => some ⟨← scalarProductType division first.ty second.ty, number⟩

def powerValue (exponent : Int) (base : ExactValue) : Option ExactValue :=
  if -32 ≤ exponent ∧ exponent ≤ 32 then
    match base.ty with
    | .quantity dimension => some ⟨.quantity ((exponent : ℚ) • dimension), base.number ^ exponent⟩
    | .integer => some ⟨if 0 ≤ exponent then .integer else .rational, base.number ^ exponent⟩
    | .rational => some ⟨.rational, base.number ^ exponent⟩
  else none

def evaluate (bindings : List Binding) : Expr → Option ExactValue
  | .literal value => some value
  | .variable name => binding? bindings name
  | .unary operator operand => do
      let value ← evaluate bindings operand
      if operator = "+" then some value
      else if operator = "-" then some ⟨value.ty, -value.number⟩
      else none
  | .binary operator left right => do
      let first ← evaluate bindings left
      let second ← evaluate bindings right
      if operator = "+" then addValues false first second
      else if operator = "-" then addValues true first second
      else if operator = "*" then multiplyValues false first second
      else if operator = "/" then multiplyValues true first second
      else none
  | .power base exponent => do powerValue exponent (← evaluate bindings base)

def totalMass (distribution : Distribution) : ℚ :=
  (distribution.atoms.map Atom.mass).sum

def probability (distribution : Distribution) (event : List ExactValue) : ℚ :=
  ((distribution.atoms.filter (fun atom => event.contains atom.value)).map Atom.mass).sum

def validContext (context : Context) : Bool :=
  let names := context.vars.map Variable.name ++ context.spaces.map Space.name ++
    context.distributions.map Distribution.name
  decide names.Nodup &&
  context.vars.all (fun varEntry => ["parameter", "state", "input", "output"].contains varEntry.role) &&
  context.spaces.all (fun space =>
    decide space.members.Nodup && space.members.all (fun value => value.matches space.ty)) &&
  context.distributions.all (fun distribution =>
    match context.space? distribution.sampleSpace with
    | none => false
    | some space =>
        !distribution.atoms.isEmpty &&
        decide (totalMass distribution = 1) &&
        distribution.atoms.all (fun atom => 0 ≤ atom.mass && atom.mass ≤ 1 &&
          space.members.contains atom.value) &&
        decide (distribution.atoms.map Atom.value).Nodup)

def validUnits (units : List UnitEntry) : Bool :=
  decide (units.map UnitEntry.name).Nodup &&
  units.all (fun unit => 0 < unit.scale && unit.reference = unit.scale * unit.reading)

def unit? (units : List UnitEntry) (name : String) : Option UnitEntry :=
  units.find? (fun unit => unit.name = name)

def validConversions (units : List UnitEntry) (conversions : List ConversionEntry) : Bool :=
  conversions.all (fun conversion =>
    match unit? units conversion.source, unit? units conversion.destination with
    | some source, some destination =>
        source.dimension = destination.dimension &&
        conversion.value = source.reference / destination.scale
    | _, _ => false)

def validBindings (context : Context) (bindings : List Binding) : Bool :=
  decide (bindings.map Binding.name).Nodup &&
  bindings.all (fun binding =>
    match context.variable? binding.name with
    | some varEntry => binding.value.matches varEntry.ty
    | none => false)

def validExpressions (bindings : List Binding) (expressions : List ExpressionEntry) : Bool :=
  decide (expressions.map ExpressionEntry.name).Nodup &&
  expressions.all (fun entry => evaluate bindings entry.expression = some entry.value)

def validEquations (bindings : List Binding) (equations : List EquationEntry) : Bool :=
  decide (equations.map EquationEntry.name).Nodup &&
  equations.all (fun entry =>
    match evaluate bindings entry.left, evaluate bindings entry.right with
    | some left, some right =>
        left = entry.leftValue && right = entry.rightValue && left.same right = entry.holds
    | _, _ => false)

def validProbabilities (context : Context) (entries : List ProbabilityEntry) : Bool :=
  entries.all (fun entry =>
    match context.distribution? entry.distribution with
    | none => false
    | some distribution =>
        match context.space? distribution.sampleSpace with
        | none => false
        | some space =>
            entry.event.all space.members.contains &&
            entry.value = probability distribution entry.event)

def validDigest (digest : String) : Bool := Measures.digestSyntax digest

def Packet.Valid (packet : Packet) : Prop :=
  packet.sourceBytes ≤ 4096 ∧
  packet.sourceSha256.all (fun digest => validDigest digest = true) ∧
  validDigest packet.contextSha256 = true ∧
  validContext packet.context = true ∧
  validUnits packet.units = true ∧
  validConversions packet.units packet.conversions = true ∧
  validBindings packet.context packet.bindings = true ∧
  validExpressions packet.bindings packet.expressions = true ∧
  validEquations packet.bindings packet.equations = true ∧
  validProbabilities packet.context packet.probabilities = true

instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance

/-- Packet-specific canonical JSON encoding as short tokens. Admitted names are
host-checked identifiers and all remaining strings are fixed ASCII formats,
roles, operators, or lowercase SHA-256 digests, so no escaping is required. -/
abbrev JsonTokens := List String

def jsonString (text : String) : JsonTokens := ["\"", text, "\""]

def jsonObject (fields : List (String × JsonTokens)) : JsonTokens :=
  ["{"] ++ List.intercalate [","]
    (fields.map (fun field => jsonString field.1 ++ [":"] ++ field.2)) ++ ["}"]

def jsonArray (entries : List JsonTokens) : JsonTokens :=
  ["["] ++ List.intercalate [","] entries ++ ["]"]

def jsonBool (value : Bool) : JsonTokens := if value then ["true"] else ["false"]

def jsonRational (value : ℚ) : JsonTokens :=
  [toString value.num, "/", toString value.den]

def jsonRationalString (value : ℚ) : JsonTokens :=
  ["\""] ++ jsonRational value ++ ["\""]

def jsonDimension (dimension : Dimension) : JsonTokens :=
  jsonArray [jsonRationalString (dimension 0), jsonRationalString (dimension 1),
    jsonRationalString (dimension 2), jsonRationalString (dimension 3),
    jsonRationalString (dimension 4), jsonRationalString (dimension 5),
    jsonRationalString (dimension 6)]

def jsonTy : Ty → JsonTokens
  | .integer => jsonObject [("dimension", ["null"]), ("kind", jsonString "integer")]
  | .rational => jsonObject [("dimension", ["null"]), ("kind", jsonString "rational")]
  | .quantity dimension => jsonObject [
      ("dimension", jsonDimension dimension), ("kind", jsonString "quantity")]

def jsonValue (value : ExactValue) : JsonTokens :=
  jsonObject [("type", jsonTy value.ty), ("value", jsonRationalString value.number)]

def jsonVariable (varEntry : Variable) : JsonTokens :=
  jsonObject [("name", jsonString varEntry.name), ("role", jsonString varEntry.role),
    ("type", jsonTy varEntry.ty)]

def jsonSpace (space : Space) : JsonTokens :=
  jsonObject [("members", jsonArray (space.members.map jsonValue)),
    ("name", jsonString space.name), ("type", jsonTy space.ty)]

def jsonAtom (atom : Atom) : JsonTokens :=
  jsonObject [("mass", jsonRationalString atom.mass), ("value", jsonValue atom.value)]

def jsonDistribution (distribution : Distribution) : JsonTokens :=
  jsonObject [("atoms", jsonArray (distribution.atoms.map jsonAtom)),
    ("name", jsonString distribution.name), ("sample_space", jsonString distribution.sampleSpace)]

def jsonContext (context : Context) : JsonTokens :=
  jsonObject [("distributions", jsonArray (context.distributions.map jsonDistribution)),
    ("format", jsonString "scicert-w38-native-context/0.1"),
    ("spaces", jsonArray (context.spaces.map jsonSpace)),
    ("variables", jsonArray (context.vars.map jsonVariable))]

def jsonBinding (binding : Binding) : JsonTokens :=
  jsonObject [("name", jsonString binding.name), ("value", jsonValue binding.value)]

def jsonUnit (unit : UnitEntry) : JsonTokens :=
  jsonObject [("dimension", jsonDimension unit.dimension), ("name", jsonString unit.name),
    ("reading", jsonRationalString unit.reading),
    ("reference", jsonRationalString unit.reference),
    ("scale", jsonRationalString unit.scale)]

def jsonConversion (conversion : ConversionEntry) : JsonTokens :=
  jsonObject [("destination", jsonString conversion.destination),
    ("source", jsonString conversion.source), ("value", jsonRationalString conversion.value)]

def jsonExpr : Expr → JsonTokens
  | .literal value => jsonObject [("tag", jsonString "literal"), ("value", jsonValue value)]
  | .variable name => jsonObject [("name", jsonString name), ("tag", jsonString "variable")]
  | .unary operator operand => jsonObject [("operand", jsonExpr operand),
      ("operator", jsonString operator), ("tag", jsonString "unary")]
  | .binary operator left right => jsonObject [("left", jsonExpr left),
      ("operator", jsonString operator), ("right", jsonExpr right), ("tag", jsonString "binary")]
  | .power base exponent => jsonObject [("base", jsonExpr base),
      ("exponent", [toString exponent]), ("tag", jsonString "power")]

def jsonExpressionEntry (entry : ExpressionEntry) : JsonTokens :=
  jsonObject [("expression", jsonExpr entry.expression), ("name", jsonString entry.name),
    ("value", jsonValue entry.value)]

def jsonEquationEntry (entry : EquationEntry) : JsonTokens :=
  jsonObject [("holds", jsonBool entry.holds), ("left", jsonExpr entry.left),
    ("left_value", jsonValue entry.leftValue), ("name", jsonString entry.name),
    ("right", jsonExpr entry.right), ("right_value", jsonValue entry.rightValue)]

def jsonProbabilityEntry (entry : ProbabilityEntry) : JsonTokens :=
  jsonObject [("distribution", jsonString entry.distribution),
    ("event", jsonArray (entry.event.map jsonValue)), ("value", jsonRationalString entry.value)]

def jsonOptionalString : Option String → JsonTokens
  | none => ["null"]
  | some text => jsonString text

def encodePacket (packet : Packet) : JsonTokens :=
  jsonObject [
    ("bindings", jsonArray (packet.bindings.map jsonBinding)),
    ("context", jsonContext packet.context),
    ("context_sha256", jsonString packet.contextSha256),
    ("conversions", jsonArray (packet.conversions.map jsonConversion)),
    ("equations", jsonArray (packet.equations.map jsonEquationEntry)),
    ("expressions", jsonArray (packet.expressions.map jsonExpressionEntry)),
    ("format", jsonString "scicert-w38-scientific-object-replay/0.1"),
    ("probabilities", jsonArray (packet.probabilities.map jsonProbabilityEntry)),
    ("profile", jsonString "bounded-exact-scientific-object-denotation/v1"),
    ("source_bytes", [toString packet.sourceBytes]),
    ("source_sha256", jsonOptionalString packet.sourceSha256),
    ("units", jsonArray (packet.units.map jsonUnit))]

/-- Kernel-reducible encoding for the admitted ASCII-only JSON fragment. For
ASCII this is exactly UTF-8; avoiding `ByteArray` and variable-width characters
keeps original-byte replay decidable by kernel reduction. -/
def ascii (text : String) : List UInt8 :=
  text.data.map (fun character => UInt8.ofNat character.val.toNat)

def encodePacketBytes (packet : Packet) : List UInt8 :=
  (encodePacket packet).flatMap ascii

/-- Exact conversion preserves the reference quantity; no calibration is asserted. -/
theorem conversion_preserves_reference (source destination : UnitEntry)
    (positive : 0 < destination.scale) :
    destination.scale * (source.reference / destination.scale) = source.reference := by
  field_simp [ne_of_gt positive]

theorem evaluate_literal (bindings : List Binding) (value : ExactValue) :
    evaluate bindings (.literal value) = some value := rfl

/-- Closed same-dimension addition preserves the dimension and adds exact
reference values. This is arithmetic replay only, not physical qualification. -/
theorem evaluate_same_dimension_quantity_addition
    (bindings : List Binding) (dimension : Dimension) (first second : ℚ) :
    evaluate bindings (.binary "+"
      (.literal ⟨.quantity dimension, first⟩)
      (.literal ⟨.quantity dimension, second⟩)) =
      some ⟨.quantity dimension, first + second⟩ := by
  simp [evaluate, addValues]

theorem probability_empty (distribution : Distribution) :
    probability distribution [] = 0 := by
  simp [probability]

#print axioms conversion_preserves_reference
#print axioms evaluate_literal
#print axioms evaluate_same_dimension_quantity_addition
#print axioms probability_empty

end SciCert.Scientific.ObjectReplay
