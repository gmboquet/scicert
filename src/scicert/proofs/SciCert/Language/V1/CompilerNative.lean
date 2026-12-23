/-! # Fragment-scoped v1 native translation and meaning preservation

This module admits canonical closed pure expressions and ordered immutable
bindings ending in result, encoded by `encodeModule` and `encodeDecls`.  It is not a model of the complete
SciCert 1.0 parser, checker, module system, loops, effects, or runtime.

The source and typed-IR evaluators below are separate recursive interpreters.
Both retain exact values, failure/resource outcomes, completed step counts, and
branch/binding traces.  `translation_preserves` is universally quantified over
admitted syntax, source offsets, declaration offsets, and execution budgets.
Original-byte and per-compilation controls are separate theorems; SHA-256 and the
Python frontend remain in the explicitly host-bound trusted computing base.
-/

namespace SciCert.Language.V1.CompilerNative

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Dimension where
  length : Int := 0
  mass : Int := 0
  time : Int := 0
  current : Int := 0
  temperature : Int := 0
  amount : Int := 0
  luminous : Int := 0
  deriving DecidableEq, Repr

def Dimension.zero : Dimension := {}
def Dimension.add (left right : Dimension) : Dimension :=
  ⟨left.length + right.length, left.mass + right.mass, left.time + right.time,
    left.current + right.current, left.temperature + right.temperature,
    left.amount + right.amount, left.luminous + right.luminous⟩
def Dimension.sub (left right : Dimension) : Dimension :=
  ⟨left.length - right.length, left.mass - right.mass, left.time - right.time,
    left.current - right.current, left.temperature - right.temperature,
    left.amount - right.amount, left.luminous - right.luminous⟩
def Dimension.multiply (d : Dimension) (exponent : Int) : Dimension :=
  ⟨d.length * exponent, d.mass * exponent, d.time * exponent, d.current * exponent,
    d.temperature * exponent, d.amount * exponent, d.luminous * exponent⟩
def Dimension.valid (value : Dimension) : Bool :=
  decide (-127 ≤ value.length ∧ value.length ≤ 127) &&
  decide (-127 ≤ value.mass ∧ value.mass ≤ 127) &&
  decide (-127 ≤ value.time ∧ value.time ≤ 127) &&
  decide (-127 ≤ value.current ∧ value.current ≤ 127) &&
  decide (-127 ≤ value.temperature ∧ value.temperature ≤ 127) &&
  decide (-127 ≤ value.amount ∧ value.amount ≤ 127) &&
  decide (-127 ≤ value.luminous ∧ value.luminous ≤ 127)

def metre : Dimension := { length := 1 }
def second : Dimension := { time := 1 }

/-- Unit exponents preserve original sign and digits, including explicit plus and zero. -/
inductive ExponentSign where
  | unsigned | plus | minus
  deriving DecidableEq, Repr

def exponentValue (sign : ExponentSign) (digits : List UInt8) : Int :=
  let magnitude : Nat := digits.foldl (fun n byte => n * 10 + (byte.toNat - 48)) 0
  if sign = .minus then -(magnitude : Int) else magnitude

inductive Unit where
  | metre | second
  | kilometre | centimetre | millimetre | kilogram | gram | milligram
  | millisecond | minute | hour | ampere | kelvin | mole | candela
  | hertz | newton | joule | watt | pascal | one
  | coulomb | volt | farad | siemens | ohm
  | tesla | millitesla | microtesla | nanotesla | picotesla
  | product (left right : Unit) | quotient (left right : Unit)
  | group (inner : Unit)
  | power (base : Unit) (sign : ExponentSign) (digits : List UInt8)
  deriving DecidableEq, Repr

def Unit.dimension : Unit → Dimension
  | .metre | .kilometre | .centimetre | .millimetre => { length := 1 }
  | .second | .millisecond | .minute | .hour => { time := 1 }
  | .kilogram | .gram | .milligram => { mass := 1 }
  | .ampere => { current := 1 }
  | .kelvin => { temperature := 1 }
  | .mole => { amount := 1 }
  | .candela => { luminous := 1 }
  | .hertz => { time := -1 }
  | .newton => { mass := 1, length := 1, time := -2 }
  | .joule => { mass := 1, length := 2, time := -2 }
  | .watt => { mass := 1, length := 2, time := -3 }
  | .pascal => { mass := 1, length := -1, time := -2 }
  | .coulomb => { current := 1, time := 1 }
  | .volt => { mass := 1, length := 2, time := -3, current := -1 }
  | .farad => { mass := -1, length := -2, time := 4, current := 2 }
  | .siemens => { mass := -1, length := -2, time := 3, current := 2 }
  | .ohm => { mass := 1, length := 2, time := -3, current := -2 }
  | .tesla | .millitesla | .microtesla | .nanotesla | .picotesla =>
    { mass := 1, time := -2, current := -1 }
  | .one => {}
  | .product left right => left.dimension.add right.dimension
  | .quotient left right => left.dimension.sub right.dimension
  | .group inner => inner.dimension
  | .power base sign digits =>
      base.dimension.multiply (exponentValue sign digits)

def Unit.scale : Unit → Rat
  | .kilometre => 1000
  | .centimetre => 1 / 100
  | .millimetre | .gram | .millisecond => 1 / 1000
  | .millitesla => 1 / 1000
  | .milligram | .microtesla => 1 / 1000000
  | .nanotesla => 1 / 1000000000
  | .picotesla => 1 / 1000000000000
  | .minute => 60
  | .hour => 3600
  | .product left right => left.scale * right.scale
  | .quotient left right => left.scale / right.scale
  | .group inner => inner.scale
  | .power base sign digits => base.scale ^ exponentValue sign digits
  | _ => 1

/-- Kernel-reducible ASCII conversion for fixed grammar tokens only. -/
def ascii (text : String) : List UInt8 :=
  text.data.map (fun character => UInt8.ofNat character.val.toNat)

/-- Source identifiers and reservations mirror the original-name ingress
    contract. Imported alpha-renaming must not erase a forbidden declaration. -/
def identifierCharacters (s : List UInt8) := match s with
  | [] => false
  | c :: cs =>
    let letter := fun (x : UInt8) => x == 95 || (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122)
    letter c && cs.all (fun x => letter x || (48 ≤ x && x ≤ 57))

def keywordNames : List (List UInt8) :=
  ["and", "as", "assurance", "break", "claim", "collect", "constraint", "continue", "dataset", "distribution", "else", "emit", "enum", "equation", "experiment", "false", "fn", "for", "foreign", "if", "import", "in", "inference", "input", "language", "let", "match", "module", "not", "or", "output", "parallel", "parameter", "record", "return", "study", "submission", "then", "true", "type", "validation", "var", "version", "while", "with"].map ascii

def keywordName (s : List UInt8) : Bool := keywordNames.contains s
def bindingIdentifier (s : List UInt8) : Bool := identifierCharacters s && !keywordName s

def sourcePath (part : List UInt8) : List UInt8 → Bool
  | [] => bindingIdentifier part.reverse
  | 46::rest => bindingIdentifier part.reverse && sourcePath [] rest
  | c::rest => sourcePath (c::part) rest

def sourceVersion (version : List UInt8) : Bool :=
  let letter := fun (c : UInt8) => (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
  let digit := fun (c : UInt8) => 48 ≤ c && c ≤ 57
  match version with
  | [] => false
  | c::cs => version.length ≤ 64 && (letter c || digit c) &&
      cs.all (fun x => letter x || digit x || x == 95 || x == 45 || x == 46)

def sourceHeader (name version : List UInt8) := sourcePath [] name && sourceVersion version

theorem identifier_keyword_reservation (name : List UInt8) (reserved : keywordName name = true) :
    bindingIdentifier name = false := by simp [bindingIdentifier,reserved]

def builtinNames : List (List UInt8) :=
  ["abs", "affine_point", "assumption_set", "bootstrap_mean_bounds", "claim_target", "complex", "conjugate", "energy_score_bounds", "evidence", "exp_bounds", "formal_evidence_matches", "imag_part", "interval_distance", "len", "log_bounds", "log_mixture_bounds", "magnitude_in", "max", "mean", "min", "norm_bounds", "norm_squared", "oscillator_bounds", "point_coordinate", "proposition", "quantity_of", "range", "real_part", "replace_fields", "same_phase", "select_where", "sqrt_bounds", "sum", "weighted_composition", "weighted_crps", "weighted_crps_bounds", "weighted_quantile"].map ascii

def reservedTypeNames : List (List UInt8) :=
  ["AffinePoint", "Array", "AssumptionSet", "Bool", "ClaimTarget", "Complex", "Evidence", "Function", "GenericFunction", "Integer", "Proposition", "Quantity", "QuantityProduct", "QuantityRatio", "Rational", "Real", "Record", "String", "Tensor", "Type", "Vector"].map ascii

def builtinName (s : List UInt8) : Bool := builtinNames.contains s
def reservedName (s : List UInt8) : Bool := builtinName s || reservedTypeNames.contains s
def moduleBindingName (s : List UInt8) : Bool := bindingIdentifier s && !reservedName s
def localBindingName (s : List UInt8) : Bool := bindingIdentifier s && !builtinName s

theorem module_binding_reservation (name : List UInt8) (reserved : reservedName name = true) :
    moduleBindingName name = false := by simp [moduleBindingName,reserved]

theorem local_binding_reservation (name : List UInt8) (reserved : builtinName name = true) :
    localBindingName name = false := by simp [localBindingName,reserved]

#print axioms identifier_keyword_reservation
#print axioms module_binding_reservation
#print axioms local_binding_reservation

def Unit.body : Unit → List UInt8
  | .metre => ascii "m" | .kilometre => ascii "km" | .centimetre => ascii "cm" | .millimetre => ascii "mm"
  | .second => ascii "s" | .millisecond => ascii "ms" | .minute => ascii "min" | .hour => ascii "h"
  | .kilogram => ascii "kg" | .gram => ascii "g" | .milligram => ascii "mg"
  | .ampere => ascii "A" | .kelvin => ascii "K" | .mole => ascii "mol" | .candela => ascii "cd"
  | .hertz => ascii "Hz" | .newton => ascii "N" | .joule => ascii "J" | .watt => ascii "W"
  | .pascal => ascii "Pa" | .one => ascii "1"
  | .coulomb => ascii "C" | .volt => ascii "V" | .farad => ascii "F"
  | .siemens => ascii "S" | .ohm => ascii "Ohm"
  | .tesla => ascii "T" | .millitesla => ascii "mT" | .microtesla => ascii "uT"
  | .nanotesla => ascii "nT" | .picotesla => ascii "pT"
  | .product left right => left.body ++ [42] ++ right.body
  | .quotient left right => left.body ++ [47] ++ right.body
  | .group inner => [40] ++ inner.body ++ [41]
  | .power base sign digits =>
      base.body ++ [94] ++ (match sign with | .unsigned => [] | .plus => [43] | .minus => [45]) ++ digits

def Unit.token (unit : Unit) : List UInt8 := [91] ++ unit.body ++ [93]

/-- The grammar is left associative at product precedence. A right product or a
    powered power needs its own source parentheses to change the parse. -/
def Unit.isFactor : Unit → Bool
  | .product .. | .quotient .. => false
  | _ => true

def Unit.isBase : Unit → Bool
  | .product .. | .quotient .. | .power .. => false
  | _ => true

def natBits (value : Nat) : Nat := if value = 0 then 0 else Nat.log2 value + 1
def intBits (value : Int) : Nat := natBits value.natAbs
def ratBits (value : Rat) : Nat := max (intBits value.num) (natBits value.den)

def Unit.bounded (unit : Unit) : Bool :=
  unit.dimension.valid && decide (ratBits unit.scale ≤ 4096)

def Unit.wellFormed (depth : Nat) : Unit → Bool
  | .product left right => right.isFactor && left.wellFormed depth && right.wellFormed depth &&
      (Unit.product left right).bounded
  | .quotient left right => right.isFactor && left.wellFormed depth && right.wellFormed depth &&
      (Unit.quotient left right).bounded
  | .group inner => decide (depth < 32) && inner.wellFormed (depth + 1)
  | .power base sign digits => base.isBase && base.wellFormed depth &&
      decide (1 ≤ digits.length ∧ digits.length ≤ 2) &&
      (digits.length == 1 || digits.head? != some 48) &&
      digits.all (fun b => decide (48 ≤ b ∧ b ≤ 57)) &&
      decide ((exponentValue sign digits).natAbs ≤ 32) && (Unit.power base sign digits).bounded
  | _ => true

def Unit.admitted (unit : Unit) : Bool := decide (unit.body.length ≤ 256) && unit.wellFormed 0

/-- Coherent SI identities for charge storage and the conduction branches. -/
theorem electrical_dimensions :
    (Unit.product .ampere .second).dimension = Unit.coulomb.dimension ∧
    (Unit.product .volt .ampere).dimension = Unit.watt.dimension ∧
    (Unit.product .farad .volt).dimension = Unit.coulomb.dimension ∧
    (Unit.product .siemens .volt).dimension = Unit.ampere.dimension ∧
    (Unit.product .ohm .ampere).dimension = Unit.volt.dimension ∧
    (Unit.product .coulomb .volt).dimension = Unit.joule.dimension := by decide

/-- A field times area has the dimension of voltage times time. -/
theorem magnetic_units :
    (Unit.product .tesla (.product .metre .metre)).dimension =
      (Unit.product .volt .second).dimension ∧
    Unit.nanotesla.dimension = Unit.tesla.dimension ∧
    Unit.millitesla.scale * 1000 = Unit.tesla.scale ∧
    Unit.microtesla.scale * 1000 = Unit.millitesla.scale ∧
    Unit.nanotesla.scale * 1000 = Unit.microtesla.scale ∧
    Unit.picotesla.scale * 1000 = Unit.nanotesla.scale := by decide

#print axioms electrical_dimensions
#print axioms magnetic_units

/-- A nominal affine coordinate chart. Celsius and Fahrenheit offsets apply only to points. -/
inductive PointChart where
  | linear (unit : Unit) | celsius | fahrenheit
  deriving DecidableEq, Repr

def PointChart.dimension : PointChart → Dimension
  | .linear u => u.dimension
  | .celsius | .fahrenheit => Unit.kelvin.dimension

def PointChart.body : PointChart → List UInt8
  | .linear u => u.body
  | .celsius => ascii "degC"
  | .fahrenheit => ascii "degF"

def PointChart.admitted : PointChart → Bool
  | .linear u => u.admitted
  | .celsius | .fahrenheit => true

def PointChart.scale : PointChart → Rat
  | .linear u => u.scale
  | .celsius => 1
  | .fahrenheit => 5/9

def PointChart.shift : PointChart → Rat
  | .linear _ => 0
  | .celsius => 5463/20
  | .fahrenheit => 45967/180

def PointChart.toReference (c : PointChart) (q : Rat) : Rat := c.scale*q + c.shift
def PointChart.fromReference (c : PointChart) (q : Rat) : Rat := (q-c.shift)/c.scale

def validOrigin (o : List UInt8) : Bool := o.length == 71 && o.take 7 == ascii "sha256:" &&
  (o.drop 7).all (fun x => (48 ≤ x && x ≤ 57) || (97 ≤ x && x ≤ 102))

inductive PointOp where
  | make (chart : PointChart) (origin : List UInt8)
  | coordinate (chart : PointChart)
  deriving DecidableEq, Repr

def PointOp.name : PointOp → List UInt8
  | .make .. => ascii "affine_point"
  | .coordinate _ => ascii "point_coordinate"

def PointOp.strings : PointOp → List (List UInt8)
  | .make c o => [c.body,o]
  | .coordinate c => [c.body]

def PointOp.trailing (op : PointOp) : List UInt8 :=
  op.strings.flatMap (fun b => [44,32,34] ++ b ++ [34]) ++ [41]

structure CallSites where
  callee : Span
  strings : List Span
  deriving DecidableEq, Repr

def stringSites (start : Nat) : List (List UInt8) → List Span
  | [] => []
  | b::bs => let stop := start + 2 + b.length
             ⟨start,stop⟩ :: stringSites (stop+2) bs

def PointOp.sites (op : PointOp) (offset operandLength : Nat) : CallSites :=
  let endName := offset + op.name.length
  ⟨⟨offset,endName⟩, stringSites (endName+1+operandLength+2) op.strings⟩

inductive UnaryOp where
  | plus | minus | not
  deriving DecidableEq, Repr

inductive BinaryOp where
  | add | sub | mul | div | power | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr

/-- Literal digits remain original ASCII bytes throughout translation.  Keeping
    them in the syntax avoids opaque `Nat`-to-`String` rendering in the kernel. -/
inductive Expr where
  | name (bytes : List UInt8)
  | number (digits : List UInt8)
  | boolean (value : Bool)
  | quantity (digits : List UInt8) (unit : Unit)
  | affine (op : PointOp) (operand : Expr)
  | unary (operator : UnaryOp) (operand : Expr)
  | binary (operator : BinaryOp) (left right : Expr)
  | conditional (condition thenBranch otherwiseBranch : Expr)
  deriving DecidableEq, Repr

inductive Ty where
  | integer | rational | boolean | quantity (dimension : Dimension) | point (dimension : Dimension) (origin : List UInt8)
  deriving DecidableEq, Repr

/-- Intrinsic callees remain names in the original source. A projected
    environment must not erase a binding that shadows one of those callees. -/
def Expr.callsClear (names : List (List UInt8)) : Expr → Bool
  | .affine op a => !(names.contains op.name) && a.callsClear names
  | .unary _ a => a.callsClear names
  | .binary _ a b => a.callsClear names && b.callsClear names
  | .conditional c a b => c.callsClear names && a.callsClear names && b.callsClear names
  | _ => true

inductive IR where
  | name (span : Span) (type : Option Ty) (bytes : List UInt8)
  | number (span : Span) (type : Option Ty) (digits : List UInt8)
  | boolean (span : Span) (type : Option Ty) (value : Bool)
  | quantity (span : Span) (type : Option Ty) (digits : List UInt8) (unit : Unit)
  | affine (span : Span) (type : Option Ty) (op : PointOp) (sites : CallSites) (operand : IR)
  | unary (span : Span) (type : Option Ty) (operator : UnaryOp) (operand : IR)
  | binary (span : Span) (type : Option Ty) (operator : BinaryOp) (left right : IR)
  | conditional (span : Span) (type : Option Ty) (condition thenBranch otherwiseBranch : IR)
  deriving DecidableEq, Repr

/-- The host admits only the parser's canonical decimal/exponent spelling and
    bounds its exponent and normalized rational value.  This total fold retains
    the original bytes while recovering the exact significand and base-ten scale. -/
structure LiteralParts where
  significand : Nat := 0
  fractionalDigits : Nat := 0
  exponent : Nat := 0
  negativeExponent : Bool := false
  inFraction : Bool := false
  inExponent : Bool := false

def literalStep (parts : LiteralParts) (byte : UInt8) : LiteralParts :=
  if byte = 46 then { parts with inFraction := true }
  else if byte = 69 || byte = 101 then { parts with inExponent := true }
  else if parts.inExponent then
    if byte = 45 then { parts with negativeExponent := true }
    else if byte = 43 then parts
    else { parts with exponent := parts.exponent * 10 + (byte.toNat - 48) }
  else
    { parts with
      significand := parts.significand * 10 + (byte.toNat - 48)
      fractionalDigits := parts.fractionalDigits + (if parts.inFraction then 1 else 0) }

def literalParts (digits : List UInt8) : LiteralParts := digits.foldl literalStep {}
def literalExponent (digits : List UInt8) : Nat := (literalParts digits).exponent

def literalIsInteger (digits : List UInt8) : Bool :=
  digits.all (fun byte => byte != 46 && byte != 69 && byte != 101)

def literalValue (digits : List UInt8) : Rat :=
  let parts := literalParts digits
  let scale : Int := (if parts.negativeExponent then -(parts.exponent : Int) else parts.exponent) -
    parts.fractionalDigits
  if scale ≥ 0 then ((parts.significand * 10 ^ scale.toNat : Nat) : Rat)
  else (parts.significand : Rat) / ((10 ^ (-scale).toNat : Nat) : Rat)

/-- Canonical source bytes are constructed without `String.append`,
    `String.length`, or numeric string rendering. -/
def encodeExpr : Expr → List UInt8
  | .name bytes => bytes
  | .number digits => digits
  | .boolean value => ascii (if value then "true" else "false")
  | .quantity digits unit => digits ++ unit.token
  | .affine op operand => op.name ++ [40] ++ encodeExpr operand ++ op.trailing
  | .unary .plus operand => ascii "(+" ++ encodeExpr operand ++ ascii ")"
  | .unary .minus operand => ascii "(-" ++ encodeExpr operand ++ ascii ")"
  | .unary .not operand => ascii "(not " ++ encodeExpr operand ++ ascii ")"
  | .binary operator left right =>
      let token := match operator with
        | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .power => "^"
        | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="
        | .gt => ">" | .ge => ">=" | .and => " and " | .or => " or "
      ascii "(" ++ encodeExpr left ++ ascii token ++ encodeExpr right ++ ascii ")"
  | .conditional condition thenBranch otherwiseBranch =>
      ascii "(if " ++ encodeExpr condition ++ ascii " then " ++ encodeExpr thenBranch ++
        ascii " else " ++ encodeExpr otherwiseBranch ++ ascii ")"

def namedModulePrefix (name version : List UInt8) : List UInt8 :=
  ascii "language \"1.0\"; module " ++ name ++ ascii " version \"" ++ version ++ ascii "\";\n"
def modulePrefix : List UInt8 := namedModulePrefix (ascii "native.fragment") (ascii "1")
def bindingPrefix : List UInt8 := ascii "let result = "
def encodeNamedModule (name version : List UInt8) (expression : Expr) : List UInt8 :=
  namedModulePrefix name version ++ bindingPrefix ++ encodeExpr expression ++ ascii ";"
def encodeModule (expression : Expr) : List UInt8 :=
  modulePrefix ++ bindingPrefix ++ encodeExpr expression ++ ascii ";"
def declarationOffset : Nat := modulePrefix.length
def expressionOffset : Nat := (modulePrefix ++ bindingPrefix).length

def sourceSpan (offset : Nat) (expression : Expr) : Span :=
  ⟨offset, offset + (encodeExpr expression).length⟩

def numericJoin : Ty → Ty → Option Ty
  | .integer, .integer => some .integer
  | .integer, .rational | .rational, .integer | .rational, .rational => some .rational
  | _, _ => none

def typeJoin : Ty → Ty → Option Ty
  | .integer, right => numericJoin .integer right
  | .rational, right => numericJoin .rational right
  | .boolean, .boolean => some .boolean
  | .point d o, .point e p => if d = e && o = p then some (.point d o) else none
  | .quantity left, .quantity right => if left = right then some (.quantity left) else none
  | _, _ => none

def numericType : Ty → Bool
  | .integer | .rational | .quantity _ => true
  | _ => false

/-- The source checker statically determines an expression's integer value only
    from integer literals, signs, and bounded arithmetic. A lexical name is
    deliberately dynamic, even when its initializer happens to be constant. -/
def constantInteger : Expr → Option Int
  | .number digits => if literalIsInteger digits then some (exponentValue .unsigned digits) else none
  | .unary .plus e => constantInteger e
  | .unary .minus e => (constantInteger e).map (- ·)
  | .binary op l r => do
      let a ← constantInteger l
      let b ← constantInteger r
      if max a.natAbs b.natAbs > 65536 then none
      else match op with
        | .add => some (a + b)
        | .sub => some (a - b)
        | .mul => some (a * b)
        | .power => if 0 ≤ b && b ≤ 32 && intBits a * b.toNat ≤ 4096 then some (a ^ b.toNat) else none
        | _ => none
  | _ => none

def powerType (base exponent : Ty) (constant : Option Int) : Option Ty :=
  if exponent != .integer then none
  else match base with
    | .integer => some (if constant.any (fun n => n ≥ 0) then .integer else .rational)
    | .rational => some .rational
    | .quantity dim => do
      let n ← constant
      let result := dim.multiply n
      if n.natAbs ≤ 32 && result.valid then some (.quantity result) else none
    | .boolean | .point .. => none

def inferIn (types : List (List UInt8 × Ty)) : Expr → Option Ty
  | .name bytes => types.lookup bytes
  | .number digits => some (if literalIsInteger digits then .integer else .rational)
  | .boolean _ => some .boolean
  | .quantity _ unit => if unit.admitted then some (.quantity unit.dimension) else none
  | .affine op arg => do
      let ty ← inferIn types arg
      match op, ty with
      | .make c o, .integer | .make c o, .rational =>
        if c.admitted && validOrigin o then some (.point c.dimension o) else none
      | .coordinate c, .point d _ => if c.admitted && c.dimension == d then some .rational else none
      | _, _ => none
  | .unary operator operand =>
      match inferIn types operand with
      | none => none
      | some type =>
          match operator with
          | .not => if type = .boolean then some .boolean else none
          | .plus | .minus => if numericType type then some type else none
  | .binary operator left right =>
      match inferIn types left, inferIn types right with
      | some leftType, some rightType =>
          match operator with
          | .power => powerType leftType rightType (constantInteger right)
          | .and | .or =>
              if leftType = .boolean && rightType = .boolean then some .boolean else none
          | .eq | .ne => (typeJoin leftType rightType).map (fun _ => .boolean)
          | .lt | .le | .gt | .ge =>
              match typeJoin leftType rightType with
              | some (.point ..) => some .boolean
              | some type => if numericType type then some .boolean else none
              | none => none
          | .add | .sub =>
              match leftType, rightType with
              | .point d o, .quantity e => if d == e then some (.point d o) else none
              | .quantity e, .point d o => if operator == .add && d == e then some (.point d o) else none
              | .point d o, .point e p => if operator == .sub && d == e && o == p then some (.quantity d) else none
              | .point .., _ | _, .point .. => none
              | .quantity leftDimension, .quantity rightDimension =>
                  if leftDimension = rightDimension then some (.quantity leftDimension) else none
              | .quantity _, _ | _, .quantity _ => none
              | _, _ => typeJoin leftType rightType
          | .mul | .div =>
              match leftType, rightType with
              | .integer, .integer => some (if operator = .div then .rational else .integer)
              | .integer, .rational | .rational, .integer | .rational, .rational => some .rational
              | .quantity leftDimension, .quantity rightDimension =>
                  some (.quantity (if operator = .mul then leftDimension.add rightDimension
                    else leftDimension.sub rightDimension))
              | .quantity leftDimension, _ =>
                  if numericType rightType then some (.quantity leftDimension) else none
              | _, .quantity rightDimension =>
                  if numericType leftType then
                    some (.quantity (if operator = .mul then rightDimension else Dimension.zero.sub rightDimension))
                  else none
              | _, _ => none
      | _, _ => none
  | .conditional condition thenBranch otherwiseBranch =>
      match inferIn types condition with
      | some .boolean =>
          match inferIn types thenBranch, inferIn types otherwiseBranch with
          | some left, some right => typeJoin left right
          | _, _ => none
      | _ => none

def infer := inferIn []

/-- A literal in Rational context widens exactly. The context descends through
    conditional result branches, never through the Boolean guard or an operator. -/
def irType : IR → Option Ty
  | .affine _ ty _ _ _ => ty
  | .number _ ty _ | .name _ ty _ | .boolean _ ty _ | .quantity _ ty _ _
    | .unary _ ty _ _ | .binary _ ty _ _ _ | .conditional _ ty _ _ _ => ty

def widenToRational : IR → IR
  | .number span _ digits => .number span (some .rational) digits
  | .conditional span _ cond yes no =>
    let yes' := widenToRational yes
    let no' := widenToRational no
    let ty := do typeJoin (← irType yes') (← irType no')
    .conditional span ty cond yes' no'
  | other => other

def conditionalContext (expected : Option Ty) (ir : IR) : IR :=
  if expected == some .rational then widenToRational ir else ir

/-- Total lowering; ill-typed generic syntax receives `none` type metadata and
cannot be admitted by the host certificate bridge. -/
def translateIn (types : List (List UInt8 × Ty)) (offset : Nat) : Expr → IR
  | .name bytes => .name (sourceSpan offset (.name bytes)) (types.lookup bytes) bytes
  | .number digits =>
      .number (sourceSpan offset (.number digits)) (inferIn types (.number digits)) digits
  | .boolean value => .boolean (sourceSpan offset (.boolean value)) (some .boolean) value
  | .quantity digits unit =>
      .quantity (sourceSpan offset (.quantity digits unit))
        (inferIn types (.quantity digits unit)) digits unit
  | .affine op arg =>
      let atCall := Expr.affine op arg
      .affine (sourceSpan offset atCall) (inferIn types atCall) op (op.sites offset (encodeExpr arg).length)
        (translateIn types (offset + op.name.length + 1) arg)
  | .unary operator operand =>
      let source := Expr.unary operator operand
      .unary (sourceSpan offset source) (inferIn types source) operator
        (translateIn types (offset + 1 + (if operator = .not then 4 else 1)) operand)
  | .binary operator left right =>
      let source := Expr.binary operator left right
      let separator := match operator with
        | .and | .or => 5
        | .add | .sub | .mul | .div | .power | .lt | .gt => 1
        | .eq | .ne | .le | .ge => 2
      .binary (sourceSpan offset source) (inferIn types source) operator
        (translateIn types (offset + 1) left)
        (translateIn types (offset + 1 + (encodeExpr left).length + separator) right)
  | .conditional condition thenBranch otherwiseBranch =>
      let source := Expr.conditional condition thenBranch otherwiseBranch
      .conditional (sourceSpan offset source) (inferIn types source)
        (translateIn types (offset + 4) condition)
        (translateIn types (offset + 4 + (encodeExpr condition).length + 6) thenBranch)
        (conditionalContext (inferIn types thenBranch)
          (translateIn types (offset + 4 + (encodeExpr condition).length + 6 +
            (encodeExpr thenBranch).length + 6) otherwiseBranch))

def translateAt := translateIn []

inductive Value where
  | number (value : Rat)
  | boolean (value : Bool)
  | quantity (value : Rat) (dimension : Dimension)
  | point (value : Rat) (dimension : Dimension) (origin : List UInt8)
  deriving DecidableEq, Repr

inductive Code where
  | resourceLimit | divisionByZero | unitMismatch | numericType | conditionType
  | unitDimensionLimit | phaseUndefined | indexBounds | emptyReduction | invalidRange | dependencyCycle
  deriving DecidableEq, Repr

inductive Status where
  | success | failure | resource
  deriving DecidableEq, Repr

inductive Event where
  | branch (span : Span) (selected : Bool)
  | binding (span : Span)
  | call (span : Span) (name : List UInt8)
  | returned (span : Span) (name : List UInt8)
  | callFailed (span : Span) (name : List UInt8) (reason : Code)
  deriving DecidableEq, Repr

structure Outcome where
  status : Status
  code : Option Code
  value : Option Value
  steps : Nat
  trace : List Event
  failureSpan : Option Span
  deriving DecidableEq, Repr

structure Limits where
  maxSteps : Nat
  maxDepth : Nat
  maxBits : Nat
  maxTraceEvents : Nat
  maxCalls : Nat
  maxElements : Nat
  deriving DecidableEq, Repr

structure Failure where
  code : Code
  span : Span
  deriving DecidableEq, Repr

structure EvalState where
  calls : Nat := 0
  steps : Nat := 0
  trace : List Event := []
  deriving DecidableEq, Repr

abbrev EvalM (α : Type) := EvalState → (Except Failure α) × EvalState

def evalPure (value : α) : EvalM α := fun state => (.ok value, state)
def evalBind (action : EvalM α) (next : α → EvalM β) : EvalM β := fun state =>
  match action state with
  | (.error failure, following) => (.error failure, following)
  | (.ok value, following) => next value following
instance : Monad EvalM where
  pure := evalPure
  bind := evalBind

def fail (code : Code) (span : Span) : EvalM α := fun state =>
  (.error ⟨code, span⟩, state)

/-- The reference interpreter increments before testing its exclusive ceiling. -/
def startNode (limits : Limits) (span : Span) (depth : Nat) : EvalM _root_.Unit :=
  fun state =>
    let following := { state with steps := state.steps + 1 }
    if following.steps > limits.maxSteps then
      (.error ⟨.resourceLimit, span⟩, following)
    else if depth ≥ limits.maxDepth then
      (.error ⟨.resourceLimit, span⟩, following)
    else
      (.ok (), following)

def bounded (limits : Limits) (span : Span) (value : Value) : EvalM Value :=
  let width := match value with
    | .number number => ratBits number
    | .quantity number _ | .point number _ _ => ratBits number
    | .boolean _ => 0
  if width > limits.maxBits then fail .resourceLimit span else pure value

def emit (limits : Limits) (event : Event) : EvalM _root_.Unit := fun state =>
  if state.trace.length ≥ limits.maxTraceEvents then
    -- A secondary diagnostic must never overwrite the failing operation.
    -- Normal events still fail at their own source site on exhaustion.
    match event with
    | .callFailed .. => (.ok (), state)
    | .branch span _ | .binding span | .call span _ | .returned span _ =>
      (.error ⟨.resourceLimit, span⟩, state)
  else
    (.ok (), { state with trace := state.trace ++ [event] })

/-- At the ceiling an extra diagnostic cannot displace the original fault. -/
theorem full_trace_preserves_fault (lim : Limits) (st : EvalState)
    (site : Span) (name : List UInt8) (fault : Failure)
    (full : st.trace.length ≥ lim.maxTraceEvents) :
    evalBind (emit lim (.callFailed site name fault.code))
      (fun _ => fail (α := _root_.Unit) fault.code fault.span) st = (.error fault, st) := by
  cases fault
  simp [evalBind, emit, full, fail]

theorem full_trace_rejects_return (lim : Limits) (st : EvalState)
    (site : Span) (name : List UInt8) (full : st.trace.length ≥ lim.maxTraceEvents) :
    emit lim (.returned site name) st = (.error ⟨.resourceLimit, site⟩, st) := by
  simp [emit, full]

#print axioms full_trace_preserves_fault
#print axioms full_trace_rejects_return

def numericParts : Value → Except Code (Rat × Dimension × Bool)
  | .number value => .ok (value, Dimension.zero, false)
  | .quantity value dimension => .ok (value, dimension, true)
  | .boolean _ | .point .. => .error .numericType

def comparison (operator : BinaryOp) (left right : Rat) : Bool :=
  match operator with
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .gt => decide (left > right)
  | .ge => decide (left ≥ right)
  | _ => false

def valueEqual : Value → Value → Bool
  | .number left, .number right => decide (left = right)
  | .boolean left, .boolean right => decide (left = right)
  | .point x d o, .point y e p => x == y && d == e && o == p
  | .quantity left leftDimension, .quantity right rightDimension =>
      decide (left = right) && decide (leftDimension = rightDimension)
  | _, _ => false

def affineBinary (op : BinaryOp) (a b : Value) : Option (Except Code Value) :=
  match a, b with
  | .point x d o, .quantity y e =>
    some (if d != e then .error .unitMismatch else match op with
      | .add => .ok (.point (x+y) d o) | .sub => .ok (.point (x-y) d o) | _ => .error .numericType)
  | .quantity x d, .point y e o =>
    some (if d != e then .error .unitMismatch else if op == .add then .ok (.point (x+y) d o) else .error .numericType)
  | .point x d o, .point y e p =>
    some (if d != e || o != p then .error .unitMismatch else match op with
      | .sub => .ok (.quantity (x-y) d)
      | .lt | .le | .gt | .ge => .ok (.boolean (comparison op x y))
      | _ => .error .numericType)
  | _, _ => none

/-- Shared exact scalar operations are used by two independently recursive
syntax evaluators.  Neither side calls the other side's evaluator. -/
def binaryValue (limits : Limits) (operator : BinaryOp) (left right : Value) : Except Code Value :=
  if operator = .eq then pure (.boolean (valueEqual left right))
  else if operator = .ne then pure (.boolean (!valueEqual left right))
  else if let some v := affineBinary operator left right then v
  else do
    let (leftNumber, leftDimension, leftQuantity) ← numericParts left
    let (rightNumber, rightDimension, rightQuantity) ← numericParts right
    match operator with
    | .power =>
        let exponent := rightNumber.num
        let magnitude := exponent.natAbs
        let dim := leftDimension.multiply exponent
        if rightQuantity || rightNumber.den != 1 then .error .numericType
        else if leftNumber == 0 && exponent < 0 then .error .divisionByZero
        else if magnitude > limits.maxBits || ratBits leftNumber * magnitude > limits.maxBits then .error .resourceLimit
        else if !dim.valid then .error .unitDimensionLimit
        else
          let value := leftNumber ^ exponent
          pure (if leftQuantity then .quantity value dim else .number value)
    | .add | .sub | .lt | .le | .gt | .ge =>
        if leftDimension != rightDimension || leftQuantity != rightQuantity then
          .error .unitMismatch
        else
          match operator with
          | .lt | .le | .gt | .ge => pure (.boolean (comparison operator leftNumber rightNumber))
          | .add =>
              let value := leftNumber + rightNumber
              pure (if leftQuantity then .quantity value leftDimension else .number value)
          | .sub =>
              let value := leftNumber - rightNumber
              pure (if leftQuantity then .quantity value leftDimension else .number value)
          | _ => .error .numericType
    | .mul | .div =>
        if operator = .div && rightNumber = 0 then .error .divisionByZero
        else
          let value := if operator = .mul then leftNumber * rightNumber else leftNumber / rightNumber
          let dimension := if operator = .mul then leftDimension.add rightDimension
            else leftDimension.sub rightDimension
          if !dimension.valid then .error .unitDimensionLimit
          else pure (if leftQuantity || rightQuantity then .quantity value dimension else .number value)
    | _ => .error .numericType

def unaryValue (operator : UnaryOp) (value : Value) : Except Code Value :=
  match operator with
  | .not =>
      match value with
      | .boolean boolean => pure (.boolean (!boolean))
      | _ => .error .conditionType
  | .plus | .minus => do
      let (number, dimension, quantity) ← numericParts value
      let result := if operator = .plus then number else -number
      pure (if quantity then .quantity result dimension else .number result)

def liftValue (limits : Limits) (span : Span) (result : Except Code Value) : EvalM Value :=
  match result with
  | .error code => fail code span
  | .ok value => bounded limits span value

def readPointStrings (limits : Limits) (depth : Nat) : List (List UInt8) → List Span → EvalM _root_.Unit
  | [], [] => pure ()
  | b::bs, s::ss => do
      startNode limits s depth
      if b.length > limits.maxElements then fail .resourceLimit s
      else readPointStrings limits depth bs ss
  | _, _ => fail .numericType ⟨0,0⟩

def finishPoint (limits : Limits) (span : Span) (op : PointOp) (arg : Value) : EvalM Value := fun state =>
  let next := {state with calls := state.calls+1}
  if next.calls > limits.maxCalls then fail .resourceLimit span next
  else (match op,arg with
    | .make c o,.number n => bounded limits span (.point (c.toReference n) c.dimension o)
    | .coordinate c,.point n d _ =>
      if c.dimension == d then bounded limits span (.number (c.fromReference n)) else fail .unitMismatch span
    | _,_ => fail .numericType span) next

/-- The reference runtime bounds the explicit decimal exponent before allocating
    its exact rational value. -/
def sourceNumber (limits : Limits) (span : Span) (depth : Nat) (digits : List UInt8) : EvalM Value := do
  startNode limits span depth
  if 4 * literalExponent digits > limits.maxBits then fail .resourceLimit span
  else bounded limits span (.number (literalValue digits))

def irNumber (limits : Limits) (span : Span) (depth : Nat) (digits : List UInt8) : EvalM Value := do
  startNode limits span depth
  if 4 * literalExponent digits > limits.maxBits then fail .resourceLimit span
  else bounded limits span (.number (literalValue digits))

/-- Independent executable source semantics, including the synthetic numeric
node used by the committed v1 quantity interpreter. -/
def evalSourceIn (values : List (List UInt8 × Value)) (limits : Limits) (offset depth : Nat) : Expr → EvalM Value
  | .name bytes => do
      let span := sourceSpan offset (.name bytes)
      startNode limits span depth
      match values.lookup bytes with
      | some value => bounded limits span value
      | none => fail .numericType span
  | .number digits =>
      sourceNumber limits (sourceSpan offset (.number digits)) depth digits
  | .boolean value => do
      let span := sourceSpan offset (.boolean value)
      startNode limits span depth
      bounded limits span (.boolean value)
  | .quantity digits unit => do
      let span := sourceSpan offset (.quantity digits unit)
      startNode limits span depth
      let number ← sourceNumber limits span (depth + 1) digits
      match number with
      | .number number => bounded limits span (.quantity (number * unit.scale) unit.dimension)
      | _ => fail .numericType span
  | .affine op arg => do
      let span := sourceSpan offset (.affine op arg)
      let sites := op.sites offset (encodeExpr arg).length
      startNode limits span depth
      startNode limits sites.callee (depth+1)
      let v ← evalSourceIn values limits (offset+op.name.length+1) (depth+1) arg
      readPointStrings limits (depth+1) op.strings sites.strings
      finishPoint limits span op v
  | .unary operator operand => do
      let source := Expr.unary operator operand
      let span := sourceSpan offset source
      startNode limits span depth
      let value ← evalSourceIn values limits
        (offset + 1 + (if operator = .not then 4 else 1)) (depth + 1) operand
      liftValue limits span (unaryValue operator value)
  | .binary operator left right => do
      let source := Expr.binary operator left right
      let span := sourceSpan offset source
      startNode limits span depth
      let separator := match operator with
        | .and | .or => 5
        | .add | .sub | .mul | .div | .power | .lt | .gt => 1
        | .eq | .ne | .le | .ge => 2
      let leftValue ← evalSourceIn values limits (offset + 1) (depth + 1) left
      match operator with
      | .and =>
          match leftValue with
          | .boolean false => bounded limits span (.boolean false)
          | .boolean true => do
              let rightValue ← evalSourceIn values limits
                (offset + 1 + (encodeExpr left).length + separator) (depth + 1) right
              match rightValue with
              | .boolean value => bounded limits span (.boolean value)
              | _ => fail .conditionType span
          | _ => fail .conditionType span
      | .or =>
          match leftValue with
          | .boolean true => bounded limits span (.boolean true)
          | .boolean false => do
              let rightValue ← evalSourceIn values limits
                (offset + 1 + (encodeExpr left).length + separator) (depth + 1) right
              match rightValue with
              | .boolean value => bounded limits span (.boolean value)
              | _ => fail .conditionType span
          | _ => fail .conditionType span
      | _ => do
          let rightValue ← evalSourceIn values limits
            (offset + 1 + (encodeExpr left).length + separator) (depth + 1) right
          liftValue limits span (binaryValue limits operator leftValue rightValue)
  | .conditional condition thenBranch otherwiseBranch => do
      let source := Expr.conditional condition thenBranch otherwiseBranch
      let span := sourceSpan offset source
      startNode limits span depth
      let test ← evalSourceIn values limits (offset + 4) (depth + 1) condition
      match test with
      | .boolean selected => do
          emit limits (.branch span selected)
          if selected then
            evalSourceIn values limits (offset + 4 + (encodeExpr condition).length + 6)
              (depth + 1) thenBranch
          else
            evalSourceIn values limits (offset + 4 + (encodeExpr condition).length + 6 +
              (encodeExpr thenBranch).length + 6) (depth + 1) otherwiseBranch
      | _ => fail .conditionType span

def evalSource := evalSourceIn []

/-- Independent typed-IR semantics.  Stored types and spans are consumed as IR
metadata; the IR evaluator is not an alias for `evalSource`. -/
def evalIRIn (values : List (List UInt8 × Value)) (limits : Limits) (depth : Nat) : IR → EvalM Value
  | .name span _ bytes => do
      startNode limits span depth
      match values.lookup bytes with
      | some value => bounded limits span value
      | none => fail .numericType span
  | .number span _ digits => irNumber limits span depth digits
  | .boolean span _ value => do
      startNode limits span depth
      bounded limits span (.boolean value)
  | .quantity span _ digits unit => do
      startNode limits span depth
      let number ← irNumber limits span (depth + 1) digits
      match number with
      | .number number => bounded limits span (.quantity (number * unit.scale) unit.dimension)
      | _ => fail .numericType span
  | .affine span _ op sites arg => do
      startNode limits span depth
      startNode limits sites.callee (depth+1)
      let v ← evalIRIn values limits (depth+1) arg
      readPointStrings limits (depth+1) op.strings sites.strings
      finishPoint limits span op v
  | .unary span _ operator operand => do
      startNode limits span depth
      let value ← evalIRIn values limits (depth + 1) operand
      liftValue limits span (unaryValue operator value)
  | .binary span _ operator left right => do
      startNode limits span depth
      let leftValue ← evalIRIn values limits (depth + 1) left
      match operator with
      | .and =>
          match leftValue with
          | .boolean false => bounded limits span (.boolean false)
          | .boolean true => do
              let rightValue ← evalIRIn values limits (depth + 1) right
              match rightValue with
              | .boolean value => bounded limits span (.boolean value)
              | _ => fail .conditionType span
          | _ => fail .conditionType span
      | .or =>
          match leftValue with
          | .boolean true => bounded limits span (.boolean true)
          | .boolean false => do
              let rightValue ← evalIRIn values limits (depth + 1) right
              match rightValue with
              | .boolean value => bounded limits span (.boolean value)
              | _ => fail .conditionType span
          | _ => fail .conditionType span
      | _ => do
          let rightValue ← evalIRIn values limits (depth + 1) right
          liftValue limits span (binaryValue limits operator leftValue rightValue)
  | .conditional span _ condition thenBranch otherwiseBranch => do
      startNode limits span depth
      let test ← evalIRIn values limits (depth + 1) condition
      match test with
      | .boolean selected => do
          emit limits (.branch span selected)
          if selected then evalIRIn values limits (depth + 1) thenBranch
          else evalIRIn values limits (depth + 1) otherwiseBranch
      | _ => fail .conditionType span

def evalIR := evalIRIn []

def finishModule (declaration : Span) (limits : Limits)
    (result : Except Failure Value) (state : EvalState) : Outcome :=
  let (finalResult, finalState) := match result with
    | .ok value => (do emit limits (.binding declaration); pure value) state
    | .error failure => (.error failure, state)
  match finalResult with
  | .ok value =>
      ⟨.success, none, some value, finalState.steps, finalState.trace, none⟩
  | .error failure =>
      let status := if failure.code = .resourceLimit then .resource else .failure
      ⟨status, some failure.code, none, finalState.steps, finalState.trace, some failure.span⟩

def irSpan : IR → Span
  | .affine span _ _ _ _ => span
  | .name span _ _ => span
  | .number span _ _ | .boolean span _ _ | .quantity span _ _ _ => span
  | .unary span _ _ _ | .binary span _ _ _ _ | .conditional span _ _ _ _ => span

def runSource (limits : Limits) (offset declaration : Nat) (expression : Expr) : Outcome :=
  let (result, state) := evalSource limits offset 0 expression {}
  let declarationSpan := ⟨declaration, (sourceSpan offset expression).stop + 1⟩
  finishModule declarationSpan limits result state

def runIR (limits : Limits) (declaration : Nat) (expression : IR) : Outcome :=
  let (result, state) := evalIR limits 0 expression {}
  let declarationSpan := ⟨declaration, (irSpan expression).stop + 1⟩
  finishModule declarationSpan limits result state

theorem widening_preserves_evaluation (values : List (List UInt8 × Value)) (limits : Limits)
    (depth : Nat) (ir : IR) :
    evalIRIn values limits depth (widenToRational ir) = evalIRIn values limits depth ir := by
  induction ir generalizing depth <;> first | rfl | simp [widenToRational, evalIRIn, *]

theorem conditional_context_preserves_evaluation (values : List (List UInt8 × Value))
    (limits : Limits) (depth : Nat) (expected : Option Ty) (ir : IR) :
    evalIRIn values limits depth (conditionalContext expected ir) = evalIRIn values limits depth ir := by
  unfold conditionalContext
  split <;> simp only [widening_preserves_evaluation]

/-- The generic theorem covers successful values, failures, resource exhaustion,
step counts, and complete retained traces for every admitted expression. -/
theorem evalSourceIn_evalIRIn (types : List (List UInt8 × Ty)) (values : List (List UInt8 × Value))
    (limits : Limits) (offset depth : Nat) (expression : Expr) :
    evalSourceIn values limits offset depth expression = evalIRIn values limits depth (translateIn types offset expression) := by
  induction expression generalizing offset depth with
  | name bytes => rfl
  | number value => rfl
  | boolean value => rfl
  | quantity value unit => rfl
  | affine op arg ih => simp [evalSourceIn, evalIRIn, translateIn, ih]
  | unary operator operand inductionHypothesis =>
      simp [evalSourceIn, evalIRIn, translateIn, sourceSpan, inductionHypothesis]
  | binary operator left right leftHypothesis rightHypothesis =>
      simp [evalSourceIn, evalIRIn, translateIn, sourceSpan, encodeExpr,
        leftHypothesis, rightHypothesis]
  | conditional condition thenBranch otherwiseBranch conditionHypothesis
      thenHypothesis otherwiseHypothesis =>
      simp [evalSourceIn, evalIRIn, translateIn, sourceSpan, encodeExpr,
        conditional_context_preserves_evaluation, conditionHypothesis, thenHypothesis, otherwiseHypothesis]

theorem evalSource_evalIR (limits : Limits) (offset depth : Nat) (expression : Expr) :
    evalSource limits offset depth expression = evalIR limits depth (translateAt offset expression) :=
  evalSourceIn_evalIRIn [] [] limits offset depth expression

theorem irSpan_translate (offset : Nat) (expression : Expr) :
    irSpan (translateAt offset expression) = sourceSpan offset expression := by
  cases expression <;> rfl

theorem translation_preserves (limits : Limits) (offset declaration : Nat) (expression : Expr) :
    runSource limits offset declaration expression =
      runIR limits declaration (translateAt offset expression) := by
  simp [runSource, runIR, evalSource_evalIR, irSpan_translate]

/-- Canonical immutable top-level bindings. Every name in an initializer must be
    available from preceding declarations. Source and IR retain each spelling. -/
inductive Annotation where
  | integer | rational | boolean | quantity (unit : Unit) | point (c : PointChart) (o : List UInt8)
  deriving Repr, DecidableEq

def Annotation.bytes : Annotation → List UInt8
  | .point c o => ascii "AffinePoint<\"" ++ c.body ++ ascii "\", \"" ++ o ++ ascii "\">"
  | .integer => ascii "Integer"
  | .rational => ascii "Rational"
  | .boolean => ascii "Bool"
  | .quantity u => ascii "Quantity<\"" ++ u.body ++ ascii "\">"

/-- Only source type constructor names participate in module lookup. Quoted
    unit/origin text is not a reference to an imported namespace. -/
def Annotation.namesClear (names : List (List UInt8)) (a : Annotation) : Bool :=
  !(names.contains (a.bytes.takeWhile (fun c => c != 60)))

def unshadowedNames (names bound : List (List UInt8)) : List (List UInt8) :=
  names.filter (fun name => !(bound.any (fun key => name == key || (key ++ [46]).isPrefixOf name)))

def Annotation.resolved : Annotation → Option Ty
  | .point c o => if c.admitted && validOrigin o then some (.point c.dimension o) else none
  | .integer => some .integer
  | .rational => some .rational
  | .boolean => some .boolean
  | .quantity u => if u.admitted then some (.quantity u.dimension) else none

structure SourceDecl where
  name : List UInt8
  rhs : Expr
  annotation : Option Annotation
  deriving Repr, DecidableEq

def SourceDecl.namespaceClear (names bound : List (List UInt8)) (d : SourceDecl) : Bool :=
  let visible := unshadowedNames names bound
  d.annotation.all (fun a => a.namesClear visible) && d.rhs.callsClear visible

structure IRDecl where
  span : Span
  name : List UInt8
  rhs : IR
  annotation : Option (Span × Annotation × Ty)
  deriving Repr, DecidableEq

def SourceDecl.prefix (d : SourceDecl) := ascii "let " ++ d.name ++
  (d.annotation.map (fun a => ascii ": " ++ a.bytes)).getD [] ++ ascii " = "
def SourceDecl.bytes (d : SourceDecl) := d.prefix ++ encodeExpr d.rhs ++ [59]
def SourceDecl.span (d : SourceDecl) (offset : Nat) : Span := ⟨offset, offset + d.bytes.length⟩
def SourceDecl.rhsOffset (d : SourceDecl) (offset : Nat) := offset + d.prefix.length

def SourceDecl.bindingType (d : SourceDecl) (types : List (List UInt8 × Ty)) : Option Ty := do
  let inferred ← inferIn types d.rhs
  match d.annotation with
  | none => pure inferred
  | some a =>
    let expected ← a.resolved
    if inferred = expected ∨ (inferred = .integer ∧ expected = .rational) then some expected else none

def SourceDecl.lower (d : SourceDecl) (types : List (List UInt8 × Ty)) (offset : Nat) (bound : Ty) : IRDecl :=
  let ir := translateIn types (d.rhsOffset offset) d.rhs
  let aStart := offset + (ascii "let ").length + d.name.length + (ascii ": ").length
  ⟨d.span offset, d.name, if d.annotation = some .rational then widenToRational ir else ir,
    d.annotation.map (fun a => (⟨aStart, aStart + a.bytes.length⟩, a, bound))⟩

def encodeDecls : List SourceDecl → List UInt8
  | [] => []
  | d :: ds => d.bytes ++ (if ds.isEmpty then [] else [10]) ++ encodeDecls ds

def translateDecls (types : List (List UInt8 × Ty)) (offset : Nat) :
    List SourceDecl → Option (List IRDecl)
  | [] => some []
  | d :: ds => do
      if (types.lookup d.name).isSome || !moduleBindingName d.name then none else pure ()
      let typ ← d.bindingType types
      let span := d.span offset
      let following ← translateDecls ((d.name, typ) :: types) (span.stop + 1) ds
      pure (d.lower types offset typ :: following)

def evalSourceDecls (limits : Limits) (values : List (List UInt8 × Value)) (offset : Nat) :
    List SourceDecl → EvalM Value
  | [] => match values.lookup (ascii "result") with
      | some value => pure value
      | none => fail .numericType ⟨0,0⟩
  | d :: ds => do
      let value ← evalSourceIn values limits (d.rhsOffset offset) 0 d.rhs
      emit limits (.binding (d.span offset))
      evalSourceDecls limits ((d.name, value) :: values) ((d.span offset).stop + 1) ds

def evalIRDecls (limits : Limits) (values : List (List UInt8 × Value)) :
    List IRDecl → EvalM Value
  | [] => match values.lookup (ascii "result") with
      | some value => pure value
      | none => fail .numericType ⟨0,0⟩
  | d :: ds => do
      let value ← evalIRIn values limits 0 d.rhs
      emit limits (.binding d.span)
      evalIRDecls limits ((d.name, value) :: values) ds

theorem declaration_translation_preserves (limits : Limits) (source : List SourceDecl)
    (types : List (List UInt8 × Ty)) (values : List (List UInt8 × Value))
    (offset : Nat) (ir : List IRDecl) (h : translateDecls types offset source = some ir) :
    evalSourceDecls limits values offset source = evalIRDecls limits values ir := by
  induction source generalizing types values offset ir with
  | nil =>
      simp [translateDecls] at h
      subst ir
      rfl
  | cons d ds ih =>
      cases duplicate : ((types.lookup d.name).isSome || !moduleBindingName d.name) <;> simp [translateDecls, duplicate] at h
      cases inferred : d.bindingType types with
      | none => simp [inferred] at h
      | some ty =>
        cases tail : translateDecls ((d.name, ty) :: types) ((d.span offset).stop + 1) ds with
        | none => simp [inferred, tail] at h
        | some rest =>
          simp [inferred, tail] at h
          subst ir
          simp only [evalSourceDecls, evalIRDecls, SourceDecl.lower,
            evalSourceIn_evalIRIn types values limits (d.rhsOffset offset) 0 d.rhs]
          split <;> (try simp only [widening_preserves_evaluation]) <;> congr 1 <;> funext value <;>
            exact congrArg (fun (action : EvalM Value) => do
              emit limits (.binding (d.span offset)); action)
              (ih ((d.name, ty) :: types) ((d.name, value) :: values)
                ((d.span offset).stop + 1) rest tail)

def declOutcome (action : EvalM Value) : Outcome :=
  let (result, state) := action {}
  match result with
  | .ok value => ⟨.success, none, some value, state.steps, state.trace, none⟩
  | .error f => ⟨if f.code = .resourceLimit then .resource else .failure, some f.code,
      none, state.steps, state.trace, some f.span⟩

/-! ## Deliberate native negative controls -/

def controlExpression : Expr :=
  .conditional (.boolean true) (.number [49]) (.number [57, 57])
def controlIR : IR := translateAt 0 controlExpression
def controlLimits : Limits := ⟨20, 20, 1024, 20, 20, 100⟩
def exhaustedLimits : Limits := ⟨0, 20, 1024, 20, 20, 100⟩
def divisionExpression : Expr :=
  .binary .div (.number [49]) (.number [48])
def divisionOutcome : Outcome := runSource controlLimits 0 0 divisionExpression

def changedIR : IR :=
  match controlIR with
  | .conditional span type condition thenBranch _ =>
      .conditional span type condition thenBranch
        (.number ⟨22, 24⟩ (some .integer) [49, 48, 48])
  | other => other

theorem changed_ir_rejected : translateAt 0 controlExpression ≠ changedIR := by
  decide +kernel

theorem changed_source_bytes_rejected :
    encodeModule controlExpression ≠ encodeModule (.number [49]) := by
  decide +kernel

theorem changed_unit_rejected :
    translateAt 0 (.quantity [49] .metre) ≠ translateAt 0 (.quantity [49] .second) := by
  decide +kernel

/-- Ungrouped "kg/m/s" encodes only the left-associated AST. A mistaken right
    association would have the same spelling and a different dimension. -/
theorem unit_grouping_controls :
    let left := Unit.quotient (.quotient .kilogram .metre) .second
    let wrong := Unit.quotient .kilogram (.quotient .metre .second)
    let grouped := Unit.quotient .kilogram (.group (.quotient .metre .second))
    left.body = wrong.body ∧ left.admitted = true ∧ wrong.admitted = false ∧
      grouped.admitted = true ∧ grouped.body ≠ left.body ∧ left.dimension ≠ grouped.dimension := by
  decide +kernel

/-- Independent limits check intermediate results, even if a later operation
    cancels an excessive dimension, and reject unsafe source exponents. -/
theorem unit_limit_controls :
    let axis32 := Unit.power .metre .unsigned [51, 50]
    let axis128 := Unit.product (.product axis32 axis32) (.group (.product axis32 axis32))
    (Unit.quotient axis128 .metre).admitted = false ∧
      (Unit.power .metre .minus [51, 51]).admitted = false ∧
      (Unit.power .metre .plus [48, 49]).admitted = false := by
  decide +kernel

/-- Substitution of a later declaration or reuse of an existing name fails
    translation, also when the initializer is a statically unselected branch. -/
theorem lexical_scope_controls :
    let x := ascii "x"
    let y := ascii "y"
    let one := Expr.number [49]
    let guarded := Expr.conditional (.boolean true) one (.name y)
    translateDecls [] 0 [⟨x, one, none⟩, ⟨x, one, none⟩] = none ∧
      translateDecls [] 0 [⟨x, guarded, none⟩, ⟨y, one, none⟩] = none ∧
      translateDecls [] 0 [⟨x, .name x, none⟩] = none := by
  decide +kernel

theorem annotation_controls :
    let x := ascii "x"
    let wrong : SourceDecl := ⟨x, .quantity [49] .metre, some (.quantity .second)⟩
    let valid : SourceDecl := ⟨x, .quantity [49] .centimetre, some (.quantity .metre)⟩
    let narrowed : SourceDecl := ⟨x, .number (ascii "1.0"), some .integer⟩
    translateDecls [] 0 [wrong] = none ∧ valid.bindingType [] = some (.quantity metre) ∧
      translateDecls [] 0 [narrowed] = none := by
  decide +kernel

/-- Numeric exponents may depend on a prior Integer. Dimensional exponents must
    be statically known, bounded and preserve the seven-axis dimension budget. -/
theorem power_type_controls :
    let n := Expr.name (ascii "n")
    let x := Expr.quantity [50] .metre
    let signed := Expr.unary .minus (.binary .add (.number [49]) (.number [50]))
    inferIn [(ascii "n", .integer)] (.binary .power (.number [50]) n) = some .rational ∧
      inferIn [(ascii "n", .integer)] (.binary .power x n) = none ∧
      infer (.binary .power x signed) = some (.quantity { length := -3 }) ∧
      infer (.binary .power x (.number [51, 51])) = none ∧
      powerType (.quantity { length := 64 }) .integer (some 2) = none := by
  decide +kernel

theorem power_evaluation_controls :
    let zero := Expr.number [48]
    let one := Expr.number [49]
    let two := Expr.number [50]
    (runSource controlLimits 0 0 (.binary .power zero zero)).value = some (.number 1) ∧
      (runSource controlLimits 0 0 (.binary .power zero (.unary .minus one))).code = some .divisionByZero ∧
      (runSource {controlLimits with maxBits := 3} 0 0 (.binary .power two two)).code = some .resourceLimit ∧
      (runSource controlLimits 0 0 (.binary .power (.quantity [50] .metre) (.unary .minus two))).value =
        some (.quantity (1/4) { length := -2 }) := by
  decide +kernel

theorem exhausted_budget_is_resource :
    (runSource exhaustedLimits 0 0 controlExpression).status = .resource ∧
    (runSource exhaustedLimits 0 0 controlExpression).code = some .resourceLimit := by
  decide +kernel

theorem division_failure_is_not_success :
    divisionOutcome.status = .failure ∧ divisionOutcome.code = some .divisionByZero ∧
    divisionOutcome.value = none := by
  decide +kernel

theorem changed_failure_status_rejected :
    divisionOutcome ≠ { divisionOutcome with status := .success } := by
  decide +kernel

theorem changed_trace_rejected :
    runSource controlLimits 0 0 controlExpression ≠
      { runSource controlLimits 0 0 controlExpression with trace := [] } := by
  decide +kernel

#print axioms lexical_scope_controls
#print axioms annotation_controls
#print axioms power_type_controls
#print axioms power_evaluation_controls
#print axioms widening_preserves_evaluation
#print axioms declaration_translation_preserves
#print axioms evalSource_evalIR
#print axioms irSpan_translate
#print axioms translation_preserves
#print axioms changed_ir_rejected
#print axioms changed_source_bytes_rejected
#print axioms changed_unit_rejected
#print axioms unit_grouping_controls
#print axioms unit_limit_controls
#print axioms exhausted_budget_is_resource
#print axioms division_failure_is_not_success
#print axioms changed_failure_status_rejected
#print axioms changed_trace_rejected

end SciCert.Language.V1.CompilerNative
