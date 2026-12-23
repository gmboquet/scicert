import SciCert.Scientific.Measures

/-! # Bounded typed scientific IR

This module mirrors the first pure finite fragment of `language/typed_ir.py`.
It reuses `SciCert.Dimension` and the affine point/difference typing and exact
rational evaluation from `SciCert.Scientific.Measures`.  It is not a parser,
compiler, executor, probability-measure construction, empirical validator, or
qualification result.  Every example below is closed and kernel-decidable.
-/

namespace SciCert.Language.TypedIR

abbrev Unit := SciCert.Scientific.Measures.Unit
abbrev MeasureTy := SciCert.Scientific.Measures.Ty
abbrev Dimension := SciCert.Dimension

/-- Half-open source-byte offsets; source identity is not a proof of origin. -/
structure SourceSpan where
  source : String
  start : Nat
  finish : Nat
  deriving DecidableEq

def SourceSpan.Valid (span : SourceSpan) : Bool :=
  0 < span.source.length && span.source.length ≤ 256 &&
  span.start ≤ span.finish && span.finish ≤ 2147483647

structure FrameId where name : String deriving DecidableEq
structure CoordinateId where name : String deriving DecidableEq
structure TimeId where name : String deriving DecidableEq
structure SetId where name : String deriving DecidableEq
structure LawId where name : String deriving DecidableEq
structure AssumptionId where name : String deriving DecidableEq
structure ExecutionId where name : String deriving DecidableEq

/-- Seven-dimensional affine units plus nominal coordinate/frame/time indices. -/
inductive Ty where
  | rational
  | boolean
  | quantity (unit : Unit) (frame : Option FrameId)
      (coordinate : Option CoordinateId) (time : Option TimeId)
  | record (fields : List (String × Ty))
  | array (shape : List Nat) (element : Ty)
  | interval (element : Ty)
  | identifiedSet (element : Ty) (identity : SetId)
  | probabilityLaw (sample : Ty) (identity : LawId)
  | missing (present : Ty)

mutual
  /-- Explicit structural equality keeps bounded kernel reduction transparent. -/
  def Ty.beq : Ty → Ty → Bool
    | .rational, .rational => true
    | .boolean, .boolean => true
    | .quantity u f c t, .quantity v g d s => u == v && f == g && c == d && t == s
    | .record left, .record right => fieldsBEq left right
    | .array ls le, .array rs re => ls == rs && le.beq re
    | .interval left, .interval right => left.beq right
    | .identifiedSet le li, .identifiedSet re ri => le.beq re && li == ri
    | .probabilityLaw ls li, .probabilityLaw rs ri => ls.beq rs && li == ri
    | .missing left, .missing right => left.beq right
    | _, _ => false

  def fieldsBEq : List (String × Ty) → List (String × Ty) → Bool
    | [], [] => true
    | (ln, lt) :: ls, (rn, rt) :: rs => ln == rn && lt.beq rt && fieldsBEq ls rs
    | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩

def shapeValid (shape : List Nat) : Bool :=
  0 < shape.length && shape.length ≤ 8 &&
  shape.all (fun n => 0 < n && n ≤ 4096) &&
  shape.foldl (· * ·) 1 ≤ 65536

def Ty.numeric : Ty → Bool
  | .rational | .quantity _ _ _ _ => true
  | _ => false

/-- Local checks are complemented by recursive child checks in `typeOf`. -/
def Ty.localValid : Ty → Bool
  | .rational | .boolean => true
  | .quantity unit frame coordinate _ =>
      decide unit.Valid && (!coordinate.isSome || frame.isSome)
  | .record fields => (fields.map Prod.fst).Nodup
  | .array shape element =>
      shapeValid shape && element.numeric && element.localValid
  | .interval element => element.numeric && element.localValid
  | .identifiedSet element _ => element.numeric && element.localValid
  | .probabilityLaw sample _ => sample.numeric && sample.localValid
  | .missing present => present.numeric && present.localValid

mutual
  /-- Recursive well-formedness for types not introduced by a checked child. -/
  def Ty.valid : Ty → Bool
    | .rational | .boolean => true
    | .quantity unit frame coordinate _ => decide unit.Valid && (!coordinate.isSome || frame.isSome)
    | .record fields => (fields.map Prod.fst).Nodup && validFields fields
    | .array shape element => shapeValid shape && element.numeric && element.valid
    | .interval element => element.numeric && element.valid
    | .identifiedSet element _ => element.numeric && element.valid
    | .probabilityLaw sample _ => sample.numeric && sample.valid
    | .missing present => present.numeric && present.valid

  def validFields : List (String × Ty) → Bool
    | [] => true
    | (_, type) :: rest => type.valid && validFields rest
end

inductive BinOp where | add | sub | mul deriving DecidableEq

def BinOp.toOperator : BinOp → SciCert.Scientific.Measures.Operator
  | .add => .add
  | .sub => .sub
  | .mul => .mul

inductive CompareOp where | eq | ne | lt | le | gt | ge deriving DecidableEq

/-- Effect rows are finite sets represented by five independent bits. -/
structure Effects where
  random : Bool := false
  io : Bool := false
  external : Bool := false
  resource : Bool := false
  opaqueEffect : Bool := false
  deriving DecidableEq

def Effects.pure : Effects := {}
def Effects.randomOnly : Effects := { random := true }
def Effects.union (a b : Effects) : Effects where
  random := a.random || b.random
  io := a.io || b.io
  external := a.external || b.external
  resource := a.resource || b.resource
  opaqueEffect := a.opaqueEffect || b.opaqueEffect

inductive Expr where
  | rational (value : ℚ)
  | boolean (value : Bool)
  | quantity (type : Ty) (reading : ℚ)
  | record (declared : Ty) (fields : List (String × Expr))
  | array (declared : Ty) (values : List Expr)
  | missing (present : Ty) (reason : String)
  | binary (operator : BinOp) (left right : Expr)
  | comparison (operator : CompareOp) (left right : Expr)
  | conditional (condition thenBranch elseBranch : Expr)
  | interval (lower upper : Expr)
  | identifiedSet (identity : SetId) (intervals : List Expr)
  | probabilityLaw (identity : LawId) (sample : Ty) (parameters : Expr)
  | sample (law : Expr)
  | opaque (operation : ExecutionId) (result : Ty) (effects : Effects)

mutual
  def effectsOf : Expr → Effects
    | .rational _ | .boolean _ | .quantity _ _ | .missing _ _ => .pure
    | .record _ fields => effectsOfFields fields
    | .array _ values => effectsOfList values
    | .binary _ left right => (effectsOf left).union (effectsOf right)
    | .comparison _ left right => (effectsOf left).union (effectsOf right)
    | .conditional condition thenBranch elseBranch =>
        (effectsOf condition).union (effectsOf thenBranch) |>.union (effectsOf elseBranch)
    | .interval lower upper => (effectsOf lower).union (effectsOf upper)
    | .identifiedSet _ intervals => effectsOfList intervals
    | .probabilityLaw _ _ parameters => effectsOf parameters
    | .sample law => (effectsOf law).union .randomOnly
    | .opaque _ _ effects => effects

  def effectsOfFields : List (String × Expr) → Effects
    | [] => .pure
    | (_, value) :: rest => (effectsOf value).union (effectsOfFields rest)

  def effectsOfList : List Expr → Effects
    | [] => .pure
    | value :: rest => (effectsOf value).union (effectsOfList rest)
end

/-- Reuse the owned affine inference relation; scale/offset never affect its type. -/
def inferQuantity (operator : BinOp) (left right : Ty) : Option Ty :=
  match left, right with
  | .quantity u frame coordinate time, .quantity v otherFrame otherCoordinate otherTime =>
      match operator with
      | .mul =>
          if frame.isNone && coordinate.isNone && time.isNone &&
              otherFrame.isNone && otherCoordinate.isNone && otherTime.isNone then
            match SciCert.Scientific.Measures.infer operator.toOperator u.type v.type with
            | none => none
            | some ⟨output, _⟩ =>
                if SciCert.Scientific.Measures.dimensionValid output.dimension then
                  some (.quantity ⟨output, 1, 0⟩ none none none)
                else none
          else none
      | .add | .sub =>
          if frame == otherFrame && coordinate == otherCoordinate && time == otherTime then
            match SciCert.Scientific.Measures.infer operator.toOperator u.type v.type with
            | none => none
            | some ⟨output, _⟩ =>
                if SciCert.Scientific.Measures.dimensionValid output.dimension then
                  some (.quantity ⟨output, 1, 0⟩ frame coordinate time)
                else none
          else none
  | _, _ => none

def inferInterval (left right : Ty) : Option Ty :=
  match left, right with
  | .rational, .rational => some (.interval .rational)
  | .quantity u frame coordinate time, .quantity v otherFrame otherCoordinate otherTime =>
      if u.type == v.type && frame == otherFrame &&
          coordinate == otherCoordinate && time == otherTime then
        some (.interval (.quantity ⟨u.type, 1, 0⟩ frame coordinate time))
      else none
  | _, _ => none

def compatibleNumeric (left right : Ty) : Option Ty :=
  match left, right with
  | .rational, .rational => some .rational
  | .quantity u frame coordinate time, .quantity v otherFrame otherCoordinate otherTime =>
      if u.type == v.type && frame == otherFrame &&
          coordinate == otherCoordinate && time == otherTime then
        some (.quantity ⟨u.type, 1, 0⟩ frame coordinate time)
      else none
  | _, _ => none

def inferComparison (left right : Ty) : Option Ty :=
  match compatibleNumeric left right with
  | some _ => some .boolean
  | none => none

def inferConditional (left right : Ty) : Option Ty := compatibleNumeric left right

mutual
  /-- Total decidable typing for the admitted first-order term language. -/
  def typeOf : Expr → Option Ty
    | .rational _ => some .rational
    | .boolean _ => some .boolean
    | .quantity type _ =>
        match type with
        | .quantity _ _ _ _ => if type.valid then some type else none
        | _ => none
    | .record declared fields =>
        match declared with
        | .record expected =>
            if declared.valid && (fields.map Prod.fst).Nodup &&
                fields.map Prod.fst == expected.map Prod.fst && checkFields expected fields then
              some declared
            else none
        | _ => none
    | .array declared values =>
        match declared with
        | .array shape element =>
            if declared.valid && values.length == shape.foldl (· * ·) 1 &&
                checkElements element values then
              some declared
            else none
        | _ => none
    | .missing present _ =>
        if present.valid then some (.missing present) else none
    | .binary operator left right =>
        match typeOf left, typeOf right with
        | some .rational, some .rational => some .rational
        | some leftType, some rightType => inferQuantity operator leftType rightType
        | _, _ => none
    | .comparison _operator left right =>
        match typeOf left, typeOf right with
        | some leftType, some rightType => inferComparison leftType rightType
        | _, _ => none
    | .conditional condition thenBranch elseBranch =>
        match typeOf condition, typeOf thenBranch, typeOf elseBranch with
        | some .boolean, some leftType, some rightType => inferConditional leftType rightType
        | _, _, _ => none
    | .interval lower upper =>
        match typeOf lower, typeOf upper with
        | some leftType, some rightType => inferInterval leftType rightType
        | _, _ => none
    | .identifiedSet identity intervals =>
        match inferSet intervals with
        | none => none
        | some element => some (.identifiedSet element identity)
    | .probabilityLaw identity sample parameters =>
        if sample.valid && effectsOf parameters == .pure then
          match typeOf parameters with
          | some (.record _) => some (.probabilityLaw sample identity)
          | _ => none
        else none
    | .sample law =>
        match typeOf law with
        | some (.probabilityLaw sample _) => some sample
        | _ => none
    | .opaque _ result effects =>
        if result.valid && effects.opaqueEffect && effects.external then some result else none

  def checkFields : List (String × Ty) → List (String × Expr) → Bool
    | [], [] => true
    | (name, expected) :: types, (actual, value) :: values =>
        name == actual &&
        (match typeOf value with
         | some inferred => inferred == expected
         | none => false) &&
        checkFields types values
    | _, _ => false

  def checkElements : Ty → List Expr → Bool
    | _, [] => true
    | element, value :: rest =>
        (match typeOf value with
         | some inferred => inferred == element
         | none => false) && checkElements element rest

  def inferSet : List Expr → Option Ty
    | [] => none
    | interval :: rest =>
        match typeOf interval with
        | some (.interval element) =>
            if sameSetElements element rest then some element else none
        | _ => none

  def sameSetElements : Ty → List Expr → Bool
    | _, [] => true
    | element, interval :: rest =>
        (match typeOf interval with
         | some (.interval actual) => actual == element
         | _ => false) && sameSetElements element rest
end

inductive Value where
  | rational (value : ℚ)
  | boolean (value : Bool)
  | quantity (type : MeasureTy) (reference : ℚ)
  | record (fields : List (String × Value))
  | array (shape : List Nat) (elements : List Value)
  | missing (present : Ty) (reason : String)
  | interval (lower upper : Value)
  | identifiedSet (identity : SetId) (intervals : List Value)
  | probabilityLaw (identity : LawId) (sample : Ty) (parameters : Value)
  deriving BEq

def applyRational (operator : BinOp) (left right : ℚ) : ℚ :=
  match operator with
  | .add => left + right
  | .sub => left - right
  | .mul => left * right

def applyComparison (operator : CompareOp) (left right : ℚ) : Bool :=
  match operator with
  | .eq => decide (left = right)
  | .ne => decide (left ≠ right)
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .gt => decide (left > right)
  | .ge => decide (left ≥ right)

def compareNumeric (operator : CompareOp) (left right : Value) : Option Value :=
  match left, right with
  | .rational x, .rational y => some (.boolean (applyComparison operator x y))
  | .quantity leftType x, .quantity rightType y =>
      if leftType == rightType then some (.boolean (applyComparison operator x y)) else none
  | _, _ => none

def orderedNumeric : Value → Value → Bool
  | .rational lower, .rational upper => decide (lower ≤ upper)
  | .quantity leftType lower, .quantity rightType upper =>
      leftType == rightType && decide (lower ≤ upper)
  | _, _ => false

mutual
  /-- Exact finite denotation.  Random and opaque executions have no value. -/
  def denote : Expr → Option Value
    | .rational value => some (.rational value)
    | .boolean value => some (.boolean value)
    | .quantity type reading =>
        match type with
        | .quantity unit _ _ _ =>
            if unit.Valid then some (.quantity unit.type (unit.scale * reading + unit.offset)) else none
        | _ => none
    | .record _ fields => denoteFields fields
    | .array declared values =>
        match declared with
        | .array shape _ =>
            if shapeValid shape && values.length == shape.foldl (· * ·) 1 then
              match denoteList values with
              | none => none
              | some elements => some (.array shape elements)
            else none
        | _ => none
    | .missing present reason => some (.missing present reason)
    | .binary operator left right =>
        match denote left, denote right with
        | some (.rational x), some (.rational y) => some (.rational (applyRational operator x y))
        | some (.quantity leftType x), some (.quantity rightType y) =>
            match SciCert.Scientific.Measures.infer operator.toOperator leftType rightType with
            | none => none
            | some ⟨output, typed⟩ => some (.quantity output (typed.evaluateQ ⟨x⟩ ⟨y⟩).value)
        | _, _ => none
    | .comparison operator left right =>
        match denote left, denote right with
        | some x, some y => compareNumeric operator x y
        | _, _ => none
    | .conditional condition thenBranch elseBranch =>
        if effectsOf condition == .pure && effectsOf thenBranch == .pure && effectsOf elseBranch == .pure then
          match denote condition with
          | some (.boolean true) => denote thenBranch
          | some (.boolean false) => denote elseBranch
          | _ => none
        else none
    | .interval lower upper =>
        match denote lower, denote upper with
        | some x, some y => if orderedNumeric x y then some (.interval x y) else none
        | _, _ => none
    | .identifiedSet identity intervals =>
        match denoteList intervals with
        | none => none
        | some values =>
            if values.isEmpty || !values.all (fun value => match value with | .interval _ _ => true | _ => false) then
              none
            else some (.identifiedSet identity values)
    | .probabilityLaw identity sample parameters =>
        match denote parameters with
        | none => none
        | some value => some (.probabilityLaw identity sample value)
    | .sample _ | .opaque _ _ _ => none

  def denoteFields : List (String × Expr) → Option Value
    | [] => some (.record [])
    | (name, expression) :: rest =>
        match denote expression, denoteFields rest with
        | some value, some (.record fields) => some (.record ((name, value) :: fields))
        | _, _ => none

  def denoteList : List Expr → Option (List Value)
    | [] => some []
    | expression :: rest =>
        match denote expression, denoteList rest with
        | some value, some values => some (value :: values)
        | _, _ => none
end

/-- Full pure checking requires both a type and an exact denotation. -/
def checkPure (expression : Expr) : Option (Ty × Value) :=
  if effectsOf expression == .pure then
    match typeOf expression, denote expression with
    | some type, some value => some (type, value)
    | _, _ => none
  else none

structure SourcedExpr where
  span : SourceSpan
  expression : Expr

def SourcedExpr.checkPure (sourced : SourcedExpr) : Option (Ty × Value) :=
  if sourced.span.Valid then TypedIR.checkPure sourced.expression else none

/-- Empirical premises remain explicit and are never transformed into validity. -/
structure EmpiricalAssumption where
  identity : AssumptionId
  statement : String
  span : SourceSpan

def EmpiricalAssumption.empiricalValidityEstablished (_ : EmpiricalAssumption) : Prop := False
def EmpiricalAssumption.qualificationEstablished (_ : EmpiricalAssumption) : Prop := False

/-! ## Closed positive examples and negative controls -/

def metreType : Ty := .quantity ⟨.difference { length := 1 }, 1, 0⟩ none none none
def secondType : Ty := .quantity ⟨.difference { time := 1 }, 1, 0⟩ none none none
def kelvinDifference : Ty := .quantity ⟨.difference { temperature := 1 }, 1, 0⟩ none none none
def celsiusOrigin : String := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def celsiusType : Ty :=
  .quantity ⟨.point { temperature := 1 } celsiusOrigin, 1, 5463 / 20⟩ none none none

def goodArray : Expr := .array (.array [2, 2] .rational) [.rational 1, .rational 2, .rational 3, .rational 4]
def badShape : Expr := .array (.array [2, 2] .rational) [.rational 1]
def badDimension : Expr := .binary .add (.quantity metreType 1) (.quantity secondType 1)
def badAffineAddition : Expr := .binary .add (.quantity celsiusType 20) (.quantity celsiusType 21)
def affineTranslation : Expr := .binary .add (.quantity celsiusType 20) (.quantity kelvinDifference 5)
def goodInterval : Expr := .interval (.rational 0) (.rational 1)
def duplicateRecord : Expr :=
  .record (.record [("x", .rational)]) [("x", .rational 0), ("x", .rational 1)]
def missingArithmetic : Expr := .binary .add (.missing .rational "offline") (.rational 1)
def emptyParameters : Expr := .record (.record []) []
def bernoulliLaw : Expr := .probabilityLaw ⟨"law:bernoulli"⟩ .rational emptyParameters
def bernoulliSample : Expr := .sample bernoulliLaw
def effectfulArithmetic : Expr := .binary .add bernoulliSample (.rational 1)
def unknownFieldRecord : Expr :=
  .record (.record [("x", .rational)]) [("y", .rational 0)]
def absentFieldRecord : Expr :=
  .record (.record [("x", .rational), ("y", .rational)]) [("x", .rational 0)]
def badAffineMultiplication : Expr :=
  .binary .mul (.quantity celsiusType 20) (.quantity kelvinDifference 2)
def reversedInterval : Expr := .interval (.rational 1) (.rational 0)
def unmarkedOpaque : Expr := .opaque ⟨"execution:foreign"⟩ .rational .pure
def goodIdentifiedSet : Expr := .identifiedSet ⟨"set:range"⟩ [goodInterval]
def kilometreType : Ty := .quantity ⟨.difference { length := 1 }, 1000, 0⟩ none none none
def booleanComparison : Expr := .comparison .ge (.quantity kilometreType 1) (.quantity metreType 1000)
def trueConditional : Expr :=
  .conditional (.comparison .lt (.rational 1) (.rational 2)) (.quantity kilometreType 2) (.quantity metreType 1500)
def falseConditional : Expr := .conditional (.boolean false) (.rational (2 / 3)) (.rational (9 / 4))
def badConditionalCondition : Expr := .conditional (.rational 1) (.rational 2) (.rational 3)
def badConditionalBranches : Expr :=
  .conditional (.boolean true) (.quantity metreType 1) (.quantity secondType 1)
def badComparison : Expr := .comparison .eq (.rational 1) (.quantity metreType 1)
def effectfulConditional : Expr := .conditional (.boolean true) (.rational 1) bernoulliSample

theorem positive_boolean_comparison :
    denote booleanComparison = some (.boolean true) := by
  norm_num [booleanComparison, kilometreType, metreType, denote, compareNumeric, applyComparison,
    SciCert.Scientific.Measures.Unit.Valid, SciCert.Scientific.Measures.Ty.Valid,
    SciCert.Scientific.Measures.dimensionValid]

theorem positive_conditional_denotation :
    typeOf trueConditional = some metreType ∧
    denote trueConditional = some (.quantity (.difference { length := 1 }) 2000) ∧
    denote falseConditional = some (.rational (9 / 4)) := by
  norm_num [trueConditional, falseConditional, kilometreType, metreType, typeOf, inferConditional,
    inferComparison, compatibleNumeric, denote, compareNumeric, applyComparison, effectsOf,
    Ty.valid, Ty.beq, Effects.union, Effects.pure,
    SciCert.Scientific.Measures.Unit.Valid, SciCert.Scientific.Measures.Ty.Valid,
    SciCert.Scientific.Measures.dimensionValid]

theorem negative_comparison_type : typeOf badComparison = none := by rfl

theorem negative_conditional_type :
    typeOf badConditionalCondition = none ∧ typeOf badConditionalBranches = none := by
  exact ⟨rfl, rfl⟩

theorem negative_conditional_effect :
    denote effectfulConditional = none ∧ (effectsOf effectfulConditional).random = true := by
  exact ⟨rfl, rfl⟩

theorem positive_array_type :
    typeOf goodArray = some (.array [2, 2] .rational) := by
  simp [goodArray, typeOf, checkElements, Ty.valid, Ty.numeric, shapeValid]
  rfl

theorem positive_affine_denotation :
    denote affineTranslation = some (.quantity (.point { temperature := 1 } celsiusOrigin) (5963 / 20)) := by
  simp [affineTranslation, celsiusType, kelvinDifference, celsiusOrigin, denote,
    SciCert.Scientific.Measures.infer, SciCert.Scientific.Measures.Operation.evaluateQ,
    SciCert.Scientific.Measures.Unit.Valid, SciCert.Scientific.Measures.Ty.Valid,
    SciCert.Scientific.Measures.dimensionValid, SciCert.Scientific.Measures.digestSyntax,
    BinOp.toOperator]
  norm_num

theorem positive_interval :
    denote goodInterval = some (.interval (.rational 0) (.rational 1)) := by rfl

theorem positive_identified_set : (typeOf goodIdentifiedSet).isSome = true := by rfl

theorem positive_probability_effects :
    typeOf bernoulliSample = some .rational ∧ effectsOf bernoulliSample = .randomOnly := by
  exact ⟨rfl, rfl⟩

theorem negative_dimension : typeOf badDimension = none := by rfl

theorem negative_affine_addition : typeOf badAffineAddition = none := by rfl

theorem negative_affine_multiplication : typeOf badAffineMultiplication = none := by rfl

theorem negative_shape : typeOf badShape = none := by rfl

theorem negative_duplicate_field : typeOf duplicateRecord = none := by rfl

theorem negative_unknown_field : typeOf unknownFieldRecord = none := by rfl

theorem negative_missing_field : typeOf absentFieldRecord = none := by rfl

theorem negative_missing_arithmetic : typeOf missingArithmetic = none := by rfl

theorem negative_interval_order : denote reversedInterval = none := by rfl

theorem negative_opaque_effect : typeOf unmarkedOpaque = none := by rfl

theorem negative_hidden_effect :
    denote effectfulArithmetic = none ∧ (effectsOf effectfulArithmetic).random = true := by
  exact ⟨rfl, rfl⟩

/-- The native test replays this whole bounded contract, not only a type example. -/
def nativeContract : Bool :=
  (typeOf goodArray).isSome && (denote affineTranslation).isSome &&
  (checkPure goodInterval).isSome && (typeOf goodIdentifiedSet).isSome &&
  (denote booleanComparison).isSome && (denote trueConditional).isSome &&
  (denote falseConditional).isSome && (typeOf badComparison).isNone &&
  (typeOf badConditionalCondition).isNone && (typeOf badConditionalBranches).isNone &&
  (denote effectfulConditional).isNone && (effectsOf effectfulConditional).random &&
  (effectsOf bernoulliSample).random &&
  (typeOf badDimension).isNone && (typeOf badAffineAddition).isNone &&
  (typeOf badAffineMultiplication).isNone && (typeOf badShape).isNone &&
  (typeOf duplicateRecord).isNone && (typeOf unknownFieldRecord).isNone &&
  (typeOf absentFieldRecord).isNone && (typeOf missingArithmetic).isNone &&
  (denote reversedInterval).isNone && (typeOf unmarkedOpaque).isNone &&
  (denote effectfulArithmetic).isNone && (effectsOf effectfulArithmetic).random

#print axioms positive_boolean_comparison
#print axioms positive_conditional_denotation
#print axioms negative_comparison_type
#print axioms negative_conditional_type
#print axioms negative_conditional_effect
#print axioms positive_array_type
#print axioms positive_affine_denotation
#print axioms positive_interval
#print axioms positive_identified_set
#print axioms positive_probability_effects
#print axioms negative_dimension
#print axioms negative_affine_addition
#print axioms negative_affine_multiplication
#print axioms negative_shape
#print axioms negative_duplicate_field
#print axioms negative_unknown_field
#print axioms negative_missing_field
#print axioms negative_missing_arithmetic
#print axioms negative_interval_order
#print axioms negative_opaque_effect
#print axioms negative_hidden_effect

end SciCert.Language.TypedIR
