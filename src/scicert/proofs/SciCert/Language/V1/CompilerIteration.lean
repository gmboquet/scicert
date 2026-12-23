import SciCert.Language.V1.CompilerNative

/-! Source-bound translation of bounded iteration and ordered record collection.
    Child indices address earlier rows in a postorder executable program.
    Validator failure is represented by none, never by a language outcome. -/
namespace SciCert.Language.V1.CompilerIteration
open CompilerNative

private def sourceBytes (text : String) : List UInt8 := text.toUTF8.data.toList

inductive Ty where
  | stmt | integer | rational | length | boolean | array (size : Option Nat) | integerArray
  | record (name : String) | recordArray (name : String)
  deriving DecidableEq, Repr, Inhabited

inductive Op where
  | program (modName version : String)
  | inputRational (name : String)
  | recordDecl (name : String) (fields : List String) | construct (name : String)
  | fn (name : String) (parameter : Option String) (result : Ty)
  | fnInteger (name parameter : String) (result : Ty)
  | collectFn (name collected recordName : String)
  | parallelCollect (index collected bound : String)
  | emitCall (fn argument : String)
  | binding | call (name : String) | array | range
  | num (text : String) | decimal (text : String) | qty (text unitName : String) | ref (name : String)
  | add (parens : Bool) | sub (parens : Bool) | mul (parens : Bool) | div (parens : Bool)
  | neg (parens : Bool) | lt (parens : Bool)
  | varDecl (name : String) | varRational (name : String) | letDecl (name : String)
  | assign (name : String) | ret
  | forLoop (name : String) | whileLoop | stopLoop | nextLoop
  deriving DecidableEq, Repr, Inhabited

structure Instr where
  op : Op
  children : List Nat
  deriving DecidableEq, Repr, Inhabited

structure Located extends Instr where
  site : Span
  deriving DecidableEq, Repr

structure Row extends Located where
  ty : Ty
  deriving DecidableEq, Repr

structure Signature where
  name : String
  parameter : Option (String × Ty)
  result : Ty

abbrev RecordSchemas := List (String × List String)

private def Op.signature : Op → Option Signature
  | .fn name param result => some ⟨name, param.map fun p => (p, .array none), result⟩
  | .fnInteger name param result => some ⟨name, some (param, .integer), result⟩
  | _ => none

private def Op.localName : Op → Option String
  | .varDecl name | .varRational name | .letDecl name => some name
  | _ => none

private def Op.binary : Op → Option (BinaryOp × Bool)
  | .add parens => some (.add, parens)
  | .sub parens => some (.sub, parens)
  | .mul parens => some (.mul, parens)
  | .div parens => some (.div, parens)
  | .lt parens => some (.lt, parens)
  | _ => none

private def precedence : BinaryOp → Nat
  | .lt => 1
  | .add | .sub => 2
  | .mul | .div => 3
  | _ => 0

private def Op.barePrecedence (op : Op) : Option Nat :=
  match op.binary with
  | some (operator, false) => some (precedence operator)
  | _ => if op == .neg false then some 4 else none

/-- Check which bare operations may be immediate operands. A parenthesized
    child binds as an atom. Sums and products associate left, and comparisons
    have two sum operands. -/
def groupingValid (p : Array Row) (r : Row) : Bool :=
  let operand (index minimum : Nat) :=
    match p[index]? with
    | some child => child.op.barePrecedence.all (fun power => decide (minimum ≤ power))
    | none => false
  match r.op.binary, r.op, r.children with
  | some (op, _), _, [left, right] =>
    let power := precedence op
    operand left (if op == .lt then power + 1 else power) && operand right (power + 1)
  | none, .neg _, [child] => operand child 4
  | _, _, _ => true

def decimalDigits (bs : List UInt8) : Bool :=
  !bs.isEmpty && bs.length <= 32 && bs.all (fun b => 48 <= b && b <= 57)

def decimalToken (text : String) (fraction : Bool) : Bool :=
  let canonicalInt := fun (bs : List UInt8) =>
    decimalDigits bs && (bs.length == 1 || bs.head? != some 48)
  let bytes := sourceBytes text
  let whole := bytes.takeWhile (· != 46)
  let rest := bytes.drop whole.length
  canonicalInt whole && (rest.isEmpty || (fraction && decimalDigits (rest.drop 1)))

def separators (op : Op) (n : Nat) : Option (List String) := do
  let blockTail (count : Nat) := List.replicate (count - 1) " " ++ [" }"]
  match op with
  | .program m v =>
    guard (n ≥ 2 && sourceHeader (sourceBytes m) (sourceBytes v))
    return ["language \"1.0\"; module " ++ m ++ " version \"" ++ v ++ "\";\n"] ++
      List.replicate (n - 1) "\n" ++ [""]
  | .inputRational name =>
    guard (n == 0 && moduleBindingName (sourceBytes name))
    return ["input " ++ name ++ ": Rational;"]
  | .recordDecl name fields =>
    guard (n == 0 && moduleBindingName (sourceBytes name))
    guard (!fields.isEmpty && fields.all (fun label => localBindingName (sourceBytes label)))
    let declarations := String.intercalate " " (fields.map (· ++ ": Rational;"))
    return ["record " ++ name ++ " { " ++ declarations ++ " }"]
  | .construct name =>
    guard (n > 0 && moduleBindingName (sourceBytes name))
    return (name ++ "(") :: List.replicate (n - 1) ", " ++ [")"]
  | .collectFn name collected recordName =>
    guard (n == 1 && moduleBindingName (sourceBytes name) && moduleBindingName (sourceBytes recordName) &&
      localBindingName (sourceBytes collected))
    return ["fn " ++ name ++ "() -> Array<" ++ recordName ++ "> { ", " return " ++ collected ++ "; }"]
  | .parallelCollect index collected bound =>
    guard (n == 1 && localBindingName (sourceBytes index) && localBindingName (sourceBytes collected) &&
      decimalToken bound false)
    return ["parallel for " ++ index ++ " in range(" ++ bound ++ ") collect " ++ collected ++ " { emit ", "; }"]
  | .emitCall fn argument =>
    guard (n == 0 && moduleBindingName (sourceBytes fn) && localBindingName (sourceBytes argument))
    return [fn ++ "(" ++ argument ++ ")"]
  | .fn .. | .fnInteger .. =>
    let sig ← op.signature
    guard (n > 0 && moduleBindingName (sourceBytes sig.name))
    let arg ← match sig.parameter with
      | none => pure ""
      | some (p, t) => do
        guard (localBindingName (sourceBytes p))
        match t with
        | .array none => pure (p ++ ": Array<Quantity<\"m\">>")
        | .integer => pure (p ++ ": Integer")
        | _ => none
    let typ ← match sig.result with
      | .integer => pure "Integer"
      | .rational => pure "Rational"
      | .length => pure "Quantity<\"m\">"
      | .record name => do guard (moduleBindingName (sourceBytes name)); pure name
      | _ => none
    return ("fn " ++ sig.name ++ "(" ++ arg ++ ") -> " ++ typ ++ " { ") :: blockTail n
  | .binding => return ["let result = ", ";"]
  | .call name => return if n == 0 then [name ++ "()"] else [name ++ "(", ")"]
  | .array => return if n == 0 then ["[]"] else ["["] ++ List.replicate (n-1) ", " ++ ["]"]
  | .range => do guard (n == 1); return ["range(", ")"]
  | .num s => do guard (decimalToken s false); return [s]
  | .decimal s => do guard (decimalToken s true && (sourceBytes s).contains 46); return [s]
  | .qty s u => do
    guard (decimalToken s true && ["m","cm","mm"].contains u)
    return [s ++ "[" ++ u ++ "]"]
  | .ref s => do guard (localBindingName (sourceBytes s)); return [s]
  | .add p | .sub p | .mul p | .div p | .lt p =>
    let symbol := match op with
      | .sub _ => "-" | .mul _ => "*" | .div _ => "/" | .lt _ => "<" | _ => "+"
    return [if p then "(" else "", symbol, if p then ")" else ""]
  | .neg p => return [if p then "(-" else "-", if p then ")" else ""]
  | .varDecl s => do guard (localBindingName (sourceBytes s)); return ["var " ++ s ++ " = ", ";"]
  | .varRational s => do guard (localBindingName (sourceBytes s)); return ["var " ++ s ++ ": Rational = ", ";"]
  | .letDecl s => do guard (localBindingName (sourceBytes s)); return ["let " ++ s ++ " = ", ";"]
  | .assign s => do guard (localBindingName (sourceBytes s)); return [s ++ " := ", ";"]
  | .ret => return ["return ", ";"]
  | .forLoop s => do
    guard (localBindingName (sourceBytes s))
    if n == 1 then return ["for " ++ s ++ " in ", " {  }"]
    return ["for " ++ s ++ " in ", " { "] ++ blockTail (n-1)
  | .whileLoop => do
    if n == 2 then return ["while (", ") limit ", " {  }"]
    return ["while (", ") limit ", " { "] ++ blockTail (n-2)
  | .stopLoop => return ["break;"]
  | .nextLoop => return ["continue;"]

private def sourceSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10

private def collapseSpaces (bytes : List UInt8) : List UInt8 :=
  let (reversed, _) := bytes.foldl (fun (acc, inSpace) byte =>
    if sourceSpace byte then (if inSpace then acc else 32 :: acc, true)
    else (byte :: acc, false)) ([], false)
  reversed.reverse

private def trimSpaces (bytes : List UInt8) : List UInt8 :=
  (((bytes.dropWhile sourceSpace).reverse).dropWhile sourceSpace).reverse

/-- Preserve required whitespace at child boundaries. Spaces inside a gap may
    change width, but they may neither split nor join adjacent tokens. -/
def gapMatches (expected actual : List UInt8) : Bool :=
  expected == actual ||
    let a := collapseSpaces actual
    let e := collapseSpaces expected
    (!e.head?.any sourceSpace || a.head?.any sourceSpace) &&
      (!e.getLast?.any sourceSpace || a.getLast?.any sourceSpace) &&
      trimSpaces e == trimSpaces a

private def tokenEdge (original : List UInt8) (index : Nat) : Bool :=
  original[index]?.any (fun byte => !sourceSpace byte)

/-- The compiler positions are witnesses. Check the actual text between
    adjacent children and keep non-module spans anchored at source tokens. -/
def nodeBytes (original : List UInt8) (p : Array Row) (i : Nat) (r : Row) : Bool := Id.run do
  let some gaps := separators r.op r.children.length | return false
  if gaps.length != r.children.length + 1 || !groupingValid p r then return false
  if r.site.start > r.site.stop || r.site.stop > original.length then return false
  let anchored : Bool := match r.op with
    | .program .. => true
    | _ => r.site.start < r.site.stop && tokenEdge original r.site.start &&
        tokenEdge original (r.site.stop - 1)
  if !anchored then return false
  let mut cursor := r.site.start
  for (k, gap) in r.children.zip gaps do
    let some child := p[k]? | return false
    if k >= i || cursor > child.site.start || child.site.start > child.site.stop ||
        child.site.stop > r.site.stop then return false
    if !gapMatches (sourceBytes gap) ((original.drop cursor).take (child.site.start - cursor)) then return false
    cursor := child.site.stop
  return gapMatches (sourceBytes gaps.getLast!) ((original.drop cursor).take (r.site.stop - cursor))

private def maxRows : Nat := 128

def layoutValid (original : List UInt8) (rows : List Row) : Bool := Id.run do
  if rows.length > maxRows then return false
  let some root := rows.getLast? | return false
  if root.site != (⟨0,original.length⟩ : Span) then return false
  let edges := rows.flatMap (fun r => r.children)
  if edges.length != rows.length - 1 || !(List.range (rows.length - 1)).all edges.contains then return false
  return rows.zipIdx.all (fun (r,i) => nodeBytes original rows.toArray i r)

theorem oversized_rows_rejected (original : List UInt8) (rows : List Row)
    (oversized : 128 < rows.length) : layoutValid original rows = false := by
  simp [layoutValid, maxRows, oversized]

abbrev TypeEnv := List (String × Ty × Bool)

private def Signature.parameters (sig : Signature) : TypeEnv :=
  sig.parameter.toList.map fun (name, ty) => (name, ty, false)

private def Ty.isNumber (ty : Ty) : Bool := ty == .integer || ty == .rational

private def Ty.accepts (declared actual : Ty) : Bool :=
  declared == actual || (declared == .rational && actual == .integer)

private def assignmentTarget (env : TypeEnv) (name : String) (actual : Ty) : Option Ty :=
  match env.lookup name with
  | some (declared, true) => if declared.accepts actual then some declared else none
  | _ => none

theorem assignmentTarget_exact (env : TypeEnv) (name : String) (actual declared : Ty) :
    assignmentTarget env name actual = some declared ↔
      env.lookup name = some (declared, true) ∧ declared.accepts actual = true := by
  cases target : env.lookup name with
  | none => simp [assignmentTarget, target]
  | some pair =>
    rcases pair with ⟨found, mutable⟩
    cases mutable
    · simp [assignmentTarget, target]
    · by_cases same : found = declared
      · subst found
        cases compatible : declared.accepts actual <;> simp [assignmentTarget, target, compatible]
      · cases compatible : found.accepts actual <;> simp [assignmentTarget, target, compatible, same]

private def arithmeticType (op : BinaryOp) (left right : Ty) : Option Ty :=
  if left.isNumber && right.isNumber then
    some (if op == .lt then .boolean
      else if op == .div || left == .rational || right == .rational then .rational else .integer)
  else if left == .length && right == .length then
    match op with
    | .add => some .length
    | .lt => some .boolean
    | _ => none
  else none

private def checkOrdinary (declared expected : Ty) (scope : TypeEnv)
    (children : List Nat) (check : Nat → Option TypeEnv) : Option TypeEnv := do
  guard (declared == expected)
  for k in children do let _ ← check k
  pure scope

private def checkBlock (p : Array Row) (check : TypeEnv → Nat → Option TypeEnv)
    (scope : TypeEnv) (keys : List Nat) : Option TypeEnv := do
  let names := keys.filterMap fun key => p[key]?.bind (·.op.localName)
  guard names.Nodup
  keys.foldlM check scope

private def iteratedType : Ty → Option Ty
  | .array _ => some .length
  | .integerArray => some .integer
  | _ => none

private def callArguments : Option (String × Ty) → List Ty → Bool
  | none, [] | some (_, .array none), [.array (some _)] | some (_, .integer), [.integer] => true
  | _, _ => false

private def checkRowIn (p : Array Row) (sig : Signature) (records : RecordSchemas) :
    Nat → TypeEnv → Nat → Option Ty → Bool → Option TypeEnv
  | 0, _, _, _, _ => none
  | fuel+1, env, index, context, insideLoop => do
    let r ← p[index]?
    let child inLoop scope k := checkRowIn p sig records fuel scope k none inLoop
    let kids ← r.children.mapM fun k => p[k]?
    let types := kids.map Row.ty
    let ordinaryWith (expected : Option Ty) (t : Ty) :=
      checkOrdinary r.ty t env r.children (fun k => checkRowIn p sig records fuel env k expected insideLoop)
    let ordinary := ordinaryWith none
    let block (inLoop : Bool) := checkBlock p (child inLoop)
    match r.op, types with
    | .program .., _ =>
      guard (types.length ≥ 2 && types.all (· == .stmt))
      ordinary .stmt
    | .inputRational _, [] | .recordDecl .., [] | .binding, [_] => ordinary .stmt
    | .construct name, _ =>
      guard ((env.lookup name).isNone)
      let fields ← records.lookup name
      guard (types.length == fields.length && types.all Ty.isNumber)
      ordinaryWith (some .rational) (.record name)
    | .fn .., _ | .fnInteger .., _ =>
      guard (r.ty == .stmt)
      let scope := sig.parameters ++ env
      let _ ← block false scope r.children
      return env
    | .call name, _ =>
      guard (name == sig.name && callArguments sig.parameter types)
      ordinary sig.result
    | .array, _ =>
      guard (types.all (· == .length))
      ordinary (.array (some types.length))
    | .range, [.integer] => ordinary .integerArray
    | .num s, [] => do
      guard (decimalToken s false)
      ordinary (if context == some .rational then .rational else .integer)
    | .decimal s, [] => do guard (decimalToken s true && (sourceBytes s).contains 46); ordinary .rational
    | .qty _ u, [] => do guard (["m","cm","mm"].contains u); ordinary .length
    | .ref n, [] =>
      let (t, _) ← env.lookup n
      ordinary t
    | .add _, [a,b] | .sub _, [a,b] | .mul _, [a,b] | .div _, [a,b] | .lt _, [a,b] =>
      let (operator, _) ← r.op.binary
      ordinary (← arithmeticType operator a b)
    | .neg _, [t] => do guard t.isNumber; ordinary t
    | .varDecl name, [t] =>
      let _ ← ordinary .stmt
      return (name,t,true) :: env
    | .varRational name, [t] =>
      guard (Ty.rational.accepts t)
      let _ ← ordinaryWith (some .rational) .stmt
      return (name,.rational,true) :: env
    | .letDecl name, [t] =>
      let _ ← ordinary .stmt
      return (name,t,false) :: env
    | .assign name, [t] =>
      let declared ← assignmentTarget env name t
      ordinaryWith (some declared) .stmt
    | .ret, [t] =>
      guard (sig.result.accepts t)
      ordinaryWith (some sig.result) .stmt
    | .forLoop name, iterable :: _ =>
      guard (r.ty == .stmt)
      let element ← iteratedType iterable
      let _ ← child insideLoop env r.children.head!
      let _ ← block true ((name,element,false)::env) r.children.tail!
      return env
    | .whileLoop, .boolean :: .integer :: _ =>
      guard (r.ty == .stmt)
      for k in r.children.take 2 do let _ ← child insideLoop env k
      let _ ← block true env (r.children.drop 2)
      return env
    | .stopLoop, [] | .nextLoop, [] => do
      guard insideLoop
      ordinary .stmt
    | _, _ => none

def checkRow (p : Array Row) (sig : Signature) (fuel : Nat) (env : TypeEnv)
    (index : Nat) : Option TypeEnv :=
  checkRowIn p sig [] fuel env index none false

/-- At a worker boundary, explicit loop control is invalid regardless of
    whether execution would reach the row. -/
theorem checkRow_rejects_unscoped_loop_control
    (p : Array Row) (sig : Signature) (fuel index : Nat) (env : TypeEnv)
    (op : Op) (site : Span) (ty : Ty)
    (found : p[index]? = some ⟨⟨⟨op, []⟩, site⟩, ty⟩)
    (control : op = .stopLoop ∨ op = .nextLoop) :
    checkRow p sig fuel env index = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rcases control with rfl | rfl <;> simp [checkRow, checkRowIn, found, guard]

inductive Val where
  | scalar (v : Value)
  | array (xs : List Value)
  | record (name : String) (fields : List (String × Rat))
  | recordArray (name : String) (items : List (List (String × Rat)))
  deriving DecidableEq, Repr

/-- Runtime values realize the source's scalar, array and nominal record
    types. Field arity and names are checked by the record constructor. -/
def Val.HasType : Ty → Val → Prop
  | .integer, .scalar (.number n) => n.den = 1
  | .rational, .scalar (.number _) => True
  | .length, .scalar (.quantity _ d) => d = metre
  | .boolean, .scalar (.boolean _) => True
  | .array size, .array values =>
    (∀ n, size = some n → values.length = n) ∧
      ∀ value ∈ values, ∃ q, value = .quantity q metre
  | .integerArray, .array values =>
    ∀ value ∈ values, ∃ q, value = .number q ∧ q.den = 1
  | .record name, .record actual _ | .recordArray name, .recordArray actual _ => actual = name
  | _, _ => False

/-- Record payloads use exactly the labels in the declared schema, in
    declaration order. A record array has a declared schema even when empty. -/
def Val.MatchesSchemas (schemas : RecordSchemas) : Val → Prop
  | .record name fields => schemas.lookup name = some (fields.map Prod.fst)
  | .recordArray name items => ∃ labels, schemas.lookup name = some labels ∧
      ∀ fields ∈ items, fields.map Prod.fst = labels
  | _ => True

theorem Val.HasType.of_accepts (value : Val) (actual declared : Ty)
    (typed : value.HasType actual) (accepted : declared.accepts actual = true) :
    value.HasType declared := by
  simp [Ty.accepts] at accepted
  rcases accepted with rfl | ⟨rfl, rfl⟩
  · exact typed
  · cases value with
    | scalar value => cases value <;> simp [Val.HasType] at typed ⊢
    | array | record | recordArray => simp [Val.HasType] at typed

private theorem numericType_cases (ty : Ty) (numeric : ty.isNumber = true) :
    ty = .integer ∨ ty = .rational := by
  simpa [Ty.isNumber] using numeric

private theorem Val.HasType.numericShape {value : Val} {ty : Ty}
    (typed : value.HasType ty) (numeric : ty.isNumber = true) :
    ∃ q, value = .scalar (.number q) := by
  rcases numericType_cases ty numeric with rfl | rfl <;>
    cases value <;> simp_all [Val.HasType]
  all_goals rename_i scalar; cases scalar <;> simp_all

/-- Static and runtime environments agree in binding order, including
    shadowed names. Mutability belongs to the static environment. -/
inductive LocalsTyped : TypeEnv → List (String × Val) → Prop where
  | nil : LocalsTyped [] []
  | cons {name ty mutable value types values} (typed : value.HasType ty)
      (tail : LocalsTyped types values) :
      LocalsTyped ((name, ty, mutable) :: types) ((name, value) :: values)

theorem LocalsTyped.length (aligned : LocalsTyped types values) : types.length = values.length := by
  induction aligned with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem LocalsTyped.lookup (aligned : LocalsTyped types values)
    (found : types.lookup name = some (ty, mutable)) :
    ∃ value, values.lookup name = some value ∧ value.HasType ty := by
  induction aligned with
  | nil => simp at found
  | @cons key current writable value types values typed _ ih =>
    by_cases same : name = key
    · subst key
      simp at found
      exact ⟨value, by simp, found.1 ▸ typed⟩
    · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using ih (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using found)

theorem LocalsTyped.append (front : LocalsTyped prefixTypes prefixValues)
    (base : LocalsTyped types values) :
    LocalsTyped (prefixTypes ++ types) (prefixValues ++ values) := by
  induction front with
  | nil => exact base
  | cons typed _ ih => exact .cons typed ih

theorem LocalsTyped.drop (aligned : LocalsTyped types values) (count : Nat) :
    LocalsTyped (types.drop count) (values.drop count) := by
  induction aligned generalizing count with
  | nil => simp; exact .nil
  | cons typed tail ih =>
    cases count with
    | zero => exact .cons typed tail
    | succ count => exact ih count

def buildRecord (name : String) (fields : List String) (values : List Rat) : Option Val :=
  if fields.length = values.length then some (.record name (fields.zip values)) else none

theorem buildRecord_preserves_fields (name : String) (fields : List String) (values : List Rat)
    (arity : fields.length = values.length) :
    buildRecord name fields values = some (.record name (fields.zip values)) ∧
      (fields.zip values).map Prod.fst = fields ∧ (fields.zip values).map Prod.snd = values := by
  exact ⟨by simp [buildRecord, arity], List.map_fst_zip (Nat.le_of_eq arity),
    List.map_snd_zip (Nat.le_of_eq arity.symm)⟩

theorem buildRecord_matches_schema (name : String) (fields : List String) (values : List Rat)
    (schemas : RecordSchemas) (declared : schemas.lookup name = some fields)
    (built : buildRecord name fields values = some value) : value.MatchesSchemas schemas := by
  by_cases arity : fields.length = values.length
  · obtain ⟨executed, labels, _⟩ := buildRecord_preserves_fields name fields values arity
    rw [built] at executed
    have exactValue := Option.some.inj executed
    subst value
    simpa only [Val.MatchesSchemas, labels] using declared
  · simp [buildRecord, arity] at built

inductive Event where
  | call (site : Span) (name : String)
  | iteration (site : Span) (index : Nat)
  | stopLoop (site : Span) | nextLoop (site : Span)
  | returned (site : Span) (name : String)
  | failed (site : Span) (name : String)
  | binding (site : Span)
  | parallelStart (site : Span) (tasks : Nat)
  | taskStart (site : Span) (index : Nat) | taskSuccess (site : Span) (index : Nat)
  | callFailed (site : Span) (name : String) (reason : Code)
  | taskFailed (site : Span) (index : Nat) (reason : Code)
  | parallelAborted (site : Span) (neverStarted : List Nat)
  deriving DecidableEq, Repr

structure VM where
  env : List (String × Val) := []
  records : RecordSchemas := []
  steps : Nat := 0
  events : List Event := []

private def VM.context (state : VM) : List (String × Val) × RecordSchemas :=
  (state.env, state.records)

private def FrameSchemas (schemas : RecordSchemas) (state : VM) : Prop :=
  state.records = schemas ∧ ∀ value ∈ state.env, value.2.MatchesSchemas schemas

abbrev M := StateT VM Option

def tick : M _root_.Unit := do
  guard ((← get).steps < 4096)
  modify fun s => {s with steps := s.steps + 1}

theorem tick_exact (before : VM) :
    tick before = if before.steps < 4096 then some ((), {before with steps := before.steps + 1}) else none := by
  by_cases fits : before.steps < 4096 <;>
    simp [tick, Bind.bind, StateT.bind, guard, MonadState.get, getThe, MonadStateOf.get, StateT.get,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure,
      failure, Alternative.failure, StateT.failure, fits]

def emitEvent (e : Event) : M _root_.Unit := modify fun s => {s with events := s.events ++ [e]}
def invalid : M α := fun _ => none
def liftOpt (x : Option α) : M α := match x with | some v => pure v | none => invalid

def scalar : Val → M Value
  | .scalar x => pure x
  | _ => invalid

private inductive RuntimeError where
  | diagnosed (failure : Failure)
  | whileLimit (span : Span)

private def RuntimeError.diagnostic : RuntimeError → Failure
  | .diagnosed failure => failure
  | .whileLimit span => ⟨.resourceLimit, span⟩

/-- Runtime diagnostics keep the state. Rejection in the underlying Option
    covers malformed rows and exhausted checker resources. -/
private abbrev CheckedM := ExceptT RuntimeError M

private def diagnose (code : Code) (site : Span) : CheckedM α :=
  throw (.diagnosed ⟨code, site⟩)

private def checkedOption (value : Option α) : CheckedM α := ExceptT.lift (liftOpt value)

private def checkedScalar (value : Val) : CheckedM Value := ExceptT.lift (scalar value)

private def requireChecked (ok : Bool) : CheckedM _root_.Unit :=
  if ok then pure () else ExceptT.lift invalid

/-- Single-argument range visits integers from zero up to the exclusive stop.
    A nonpositive stop produces an empty sequence. -/
def rangeValues (stop : Int) : List Value :=
  (List.range stop.toNat).map (fun (i : Nat) => .number (i : Rat))

theorem rangeValues_length (stop : Int) : (rangeValues stop).length = stop.toNat := by
  simp [rangeValues]

theorem rangeValues_at (stop : Int) (i : Nat) (inRange : i < stop.toNat) :
    (rangeValues stop)[i]? = some (.number (i : Rat)) := by
  simp [rangeValues, inRange]

/-- Reject a noninteger or a range larger than the bounded checker fragment.
    This allocation guard is a validation failure. -/
def checkedRange (bound : Rat) : Option (List Value) :=
  if bound.den = 1 ∧ bound.num.toNat ≤ 4096 then some (rangeValues bound.num) else none

theorem checkedRange_exact (bound : Rat) (values : List Value) :
    checkedRange bound = some values ↔
      bound.den = 1 ∧ bound.num.toNat ≤ 4096 ∧ rangeValues bound.num = values := by
  by_cases admitted : bound.den = 1 ∧ bound.num.toNat ≤ 4096 <;>
    simp [checkedRange, ← and_assoc, admitted]

theorem checkedRange_typed (bound : Rat) (values : List Value)
    (accepted : checkedRange bound = some values) : (Val.array values).HasType .integerArray := by
  rcases (checkedRange_exact bound values).mp accepted with ⟨_, _, rfl⟩
  intro item member
  rcases List.mem_map.mp member with ⟨i, _, rfl⟩
  exact ⟨i, rfl, Rat.den_natCast i⟩

/-- For an integer stop, allocation is the only range admission check. -/
theorem checkedRange_none_iff (bound : Rat) (integral : bound.den = 1) :
    checkedRange bound = none ↔ 4096 < bound.num.toNat := by
  simp [checkedRange, integral]

private def rangeFromScalar : Value → CheckedM Val
  | .number stop => do return .array (← checkedOption (checkedRange stop))
  | _ => ExceptT.lift invalid

private def profileLimits : Limits := ⟨100000, 64, 16384, 100000, 10000, 65536⟩

private def checkedArithmetic (site : Span) (result : Except Code Value) : CheckedM Val :=
  let bounded (value : Value) :=
    match value with
    | .number n | .quantity n _ =>
      if ratBits n > profileLimits.maxBits then diagnose .resourceLimit site
      else pure (.scalar value)
    | .boolean _ => pure (.scalar value)
    | .point .. => ExceptT.lift invalid
  match result with
  | .ok value => bounded value
  | .error .divisionByZero => diagnose .divisionByZero site
  | .error _ => ExceptT.lift invalid

private def numberOperands (left right : Value) : CheckedM (Rat × Rat) :=
  match left, right with
  | .number a, .number b => pure (a, b)
  | _, _ => ExceptT.lift invalid

private def evalNumericBinary (site : Span) (operator : BinaryOp) (left right : Value) : CheckedM Val := do
  let (a, b) ← numberOperands left right
  checkedArithmetic site (binaryValue profileLimits operator (.number a) (.number b))

private def evalNumericMinus (site : Span) (value : Value) : CheckedM Val := do
  let (a, _) ← numberOperands value value
  checkedArithmetic site (unaryValue .minus (.number a))

private def readNumeric (name : String) : CheckedM Val :=
  ExceptT.mk fun state =>
    match state.env.lookup name with
    | some (.scalar (.number q)) => some (.ok (.scalar (.number q)), state)
    | _ => none

theorem readNumeric_respects_binding (name : String) (before : VM) (types : TypeEnv)
    (ty : Ty) (mutable : Bool) (aligned : LocalsTyped types before.env)
    (found : types.lookup name = some (ty, mutable)) (numeric : ty.isNumber = true) :
    ∃ q, (readNumeric name).run before = some (.ok (.scalar (.number q)), before) ∧
      (Val.scalar (.number q)).HasType ty := by
  rcases aligned.lookup found with ⟨value, looked, typed⟩
  rcases typed.numericShape numeric with ⟨q, rfl⟩
  refine ⟨q, ?_, typed⟩
  change (match before.env.lookup name with
    | some (.scalar (.number x)) => some (Except.ok (ε := RuntimeError) (Val.scalar (.number x)), before)
    | _ => none) = some (Except.ok (Val.scalar (.number q)), before)
  rw [looked]

private def evalExpr (p : Array Row) : Nat → Nat → CheckedM Val
  | 0, _ => ExceptT.lift invalid
  | fuel+1, index => do
    let r ← checkedOption p[index]?
    tick
    match r.op, r.children with
    | .ref n, [] =>
      if r.ty.isNumber then readNumeric n else checkedOption ((← get).env.lookup n)
    | .num s, [] | .decimal s, [] => return .scalar (.number (literalValue (sourceBytes s)))
    | .qty s u, [] =>
      tick
      let scale : Rat := if u == "mm" then 1/1000 else if u == "cm" then 1/100 else 1
      return .scalar (.quantity (literalValue (sourceBytes s) * scale) metre)
    | .array, ks => return .array (← ks.mapM fun k => evalExpr p fuel k >>= checkedScalar)
    | .construct name, ks =>
      tick -- constructor lookup
      let fields ← checkedOption ((← get).records.lookup name)
      let values ← ks.mapM fun k => do
        let .number q ← evalExpr p fuel k >>= checkedScalar | ExceptT.lift invalid
        return q
      checkedOption (buildRecord name fields values)
    | .range, [bound] =>
      tick -- builtin callee lookup
      let stop ← evalExpr p fuel bound >>= checkedScalar
      rangeFromScalar stop
    | .add _, [a,b] | .sub _, [a,b] | .mul _, [a,b] | .div _, [a,b] | .lt _, [a,b] =>
      let (operator, _) ← checkedOption r.op.binary
      let x ← evalExpr p fuel a >>= checkedScalar
      let y ← evalExpr p fuel b >>= checkedScalar
      if r.ty.isNumber then evalNumericBinary r.site operator x y
      else checkedArithmetic r.site (binaryValue profileLimits operator x y)
    | .neg _, [a] =>
      let x ← evalExpr p fuel a >>= checkedScalar
      evalNumericMinus r.site x
    | _,_ => ExceptT.lift invalid


-- Read-only actions preserve local bindings and the schema table.
private def KeepsLocals (action : CheckedM α) : Prop :=
  ∀ before result after, action.run before = some (result, after) → after.context = before.context

private theorem KeepsLocals.locals (keeps : KeepsLocals action)
    (ran : action.run before = some (result, after)) : after.env = before.env :=
  congrArg Prod.fst (keeps _ _ _ ran)

private theorem KeepsLocals.schemas (keeps : KeepsLocals action)
    (ran : action.run before = some (result, after)) : after.records = before.records :=
  congrArg Prod.snd (keeps _ _ _ ran)

private theorem KeepsLocals.bind (first : KeepsLocals (action : CheckedM α))
    (rest : ∀ value, KeepsLocals (next value : CheckedM β)) : KeepsLocals (action >>= next) := by
  intro before result after ran
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at ran
  cases executed : action before with
  | none => simp [executed] at ran
  | some response =>
    rcases response with ⟨outcome, mid⟩
    cases outcome with
    | error error =>
      simp [executed, ExceptT.bindCont, Pure.pure, StateT.pure] at ran
      exact ran.2 ▸ first _ _ _ executed
    | ok value =>
      simp [executed, ExceptT.bindCont] at ran
      exact (rest value _ _ _ ran).trans (first _ _ _ executed)

private theorem KeepsLocals.pure (value : α) : KeepsLocals (pure value) := by
  intro before result after ran
  change some (Except.ok (ε := RuntimeError) value, before) = some (result, after) at ran
  simp at ran
  exact ran.2.symm ▸ rfl

private theorem KeepsLocals.reject : KeepsLocals (ExceptT.lift (invalid : M α)) := by
  intro before result after ran
  change none = some (result, after) at ran
  contradiction

private theorem KeepsLocals.get : KeepsLocals (get : CheckedM VM) := by
  intro before result after ran
  change some (Except.ok (ε := RuntimeError) before, before) = some (result, after) at ran
  simp at ran
  exact ran.2.symm ▸ rfl

private theorem KeepsLocals.option (x : Option α) : KeepsLocals (checkedOption x) := by
  cases x
  · exact .reject
  · exact .pure _

private theorem KeepsLocals.scalar (x : Val) : KeepsLocals (checkedScalar x) := by
  cases x
  · exact .pure _
  all_goals exact .reject

private theorem KeepsLocals.diagnose (code : Code) (site : Span) :
    KeepsLocals (diagnose code site : CheckedM α) := by
  intro before result after ran
  change some (Except.error (α := α) (RuntimeError.diagnosed ⟨code, site⟩), before) =
    some (result, after) at ran
  simp at ran
  exact ran.2.symm ▸ rfl

private theorem KeepsLocals.tick_run : KeepsLocals (ExceptT.lift tick : CheckedM _root_.Unit) := by
  intro before result after ran
  simp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, StateT.map, tick_exact] at ran
  split at ran
  · simp at ran
    exact ran.2.symm ▸ rfl
  · simp at ran

private theorem KeepsLocals.readNumeric (name : String) : KeepsLocals (readNumeric name) := by
  intro before result after ran
  change (match before.env.lookup name with
    | some (.scalar (.number q)) => some (Except.ok (ε := RuntimeError) (Val.scalar (.number q)), before)
    | _ => none) = some (result, after) at ran
  split at ran
  · simp at ran
    exact ran.2.symm ▸ rfl
  · simp at ran

private theorem KeepsLocals.arithmetic (site : Span) (result : Except Code Value) :
    KeepsLocals (checkedArithmetic site result) := by
  cases result with
  | ok value =>
    cases value <;> simp only [checkedArithmetic]
    all_goals first
      | exact .reject
      | exact .pure _
      | split <;> first | exact .diagnose _ _ | exact .pure _
  | error code => cases code <;> first | exact .diagnose _ _ | exact .reject

private theorem KeepsLocals.operands (left right : Value) : KeepsLocals (numberOperands left right) := by
  unfold numberOperands
  split <;> first | exact .pure _ | exact .reject

private theorem KeepsLocals.numericBinary (site : Span) (op : BinaryOp) (x y : Value) :
    KeepsLocals (evalNumericBinary site op x y) := by
  unfold evalNumericBinary
  apply KeepsLocals.bind (.operands _ _)
  intro pair
  rcases pair with ⟨a, b⟩
  exact .arithmetic _ _

private theorem KeepsLocals.numericMinus (site : Span) (value : Value) :
    KeepsLocals (evalNumericMinus site value) := by
  unfold evalNumericMinus
  apply KeepsLocals.bind (.operands _ _)
  rintro ⟨a, _⟩
  exact .arithmetic _ _

private theorem KeepsLocals.mapM {action : α → CheckedM β}
    (each : ∀ index, KeepsLocals (action index)) (indices : List α) :
    KeepsLocals (indices.mapM action) := by
  induction indices with
  | nil => simpa using (KeepsLocals.pure ([] : List β))
  | cons index indices ih =>
    rw [List.mapM_cons]
    exact .bind (each index) fun _ => .bind ih fun _ => .pure _

private theorem evalExpr_keeps (p : Array Row) (fuel index : Nat) : KeepsLocals (evalExpr p fuel index) := by
  revert index
  induction fuel with
  | zero => exact fun _ => .reject
  | succ fuel ih =>
    intro index
    rw [evalExpr]
    apply KeepsLocals.bind (.option _)
    intro row
    apply KeepsLocals.bind KeepsLocals.tick_run
    intro _
    split
    · split
      · exact KeepsLocals.readNumeric _
      · exact .bind .get fun _ => .option _
    · exact .pure _
    · exact .pure _
    · exact .bind .tick_run fun _ => .pure _
    · exact .bind (.mapM (fun k => .bind (ih k) fun v => .scalar v) _) fun _ => .pure _
    · apply KeepsLocals.bind KeepsLocals.tick_run
      intro _
      apply KeepsLocals.bind (.bind .get fun _ => .option _)
      intro fields
      apply KeepsLocals.bind (KeepsLocals.mapM ?_ _)
      · intro values
        exact .option _
      · intro k
        apply KeepsLocals.bind (.bind (ih k) fun v => .scalar v)
        intro v
        split <;> first | exact .pure _ | exact .reject
    · apply KeepsLocals.bind KeepsLocals.tick_run
      intro _
      apply KeepsLocals.bind (.bind (ih _) fun v => .scalar v)
      intro v
      unfold rangeFromScalar
      split
      · exact .bind (.option _) fun _ => .pure _
      · exact .reject
    all_goals first
      | exact .reject
      | exact .bind (.bind (ih _) fun v => .scalar v) fun _ => .numericMinus _ _
      | apply KeepsLocals.bind (.option _)
        rintro ⟨op, _⟩
        apply KeepsLocals.bind (.bind (ih _) fun v => .scalar v)
        intro lhs
        apply KeepsLocals.bind (.bind (ih _) fun v => .scalar v)
        intro rhs
        split <;> first | exact .numericBinary _ _ _ _ | exact .arithmetic _ _

theorem evalExpr_preserves_locals (p : Array Row) (fuel index : Nat)
    (before after : VM) (result : Except RuntimeError Val)
    (ran : (evalExpr p fuel index).run before = some (result, after)) :
    after.env = before.env := (evalExpr_keeps p fuel index).locals ran

def expr (p : Array Row) (fuel index : Nat) : M Val := do
  let .ok value ← (evalExpr p fuel index).run | invalid
  return value

inductive RationalOperator where
  | add | subtract | multiply | divide

private def RationalOperator.instruction : RationalOperator → Bool → Op
  | .add => .add
  | .subtract => .sub
  | .multiply => .mul
  | .divide => .div

private def RationalOperator.native : RationalOperator → BinaryOp
  | .add => .add
  | .subtract => .sub
  | .multiply => .mul
  | .divide => .div

/-- Mathematical scalar operations, separate from native values and dimensions. -/
def RationalOperator.apply : RationalOperator → Rat → Rat → Except Code Rat
  | .add, x, y => .ok (x + y)
  | .subtract, x, y => .ok (x - y)
  | .multiply, x, y => .ok (x * y)
  | .divide, x, y => if y = 0 then .error .divisionByZero else .ok (x / y)

private theorem numericBinary_exact (operator : RationalOperator) (a b : Rat) :
    binaryValue profileLimits operator.native (.number a) (.number b) =
      (operator.apply a b).map Value.number := by
  cases operator with
  | add | subtract | multiply => rfl
  | divide =>
    by_cases zero : b = 0 <;>
      simp [zero, RationalOperator.apply, RationalOperator.native, binaryValue, affineBinary,
        numericParts, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Dimension.zero, Dimension.sub, Dimension.valid, Except.map]

private theorem numericMinus_exact (a : Rat) :
    unaryValue .minus (.number a) = .ok (.number (-a)) := rfl

private def denoteBinary (site : Span) (op : RationalOperator) (left right : Value) : CheckedM Val := do
  let (a, b) ← numberOperands left right
  checkedArithmetic site ((op.apply a b).map Value.number)

private theorem evalNumericBinary_agrees (site : Span) (op : RationalOperator) (left right : Value) :
    evalNumericBinary site op.native left right = denoteBinary site op left right := by
  simp [evalNumericBinary, denoteBinary, numericBinary_exact]

inductive RationalExpr where
  | literal (text : String)
  | ref (name : String)
  | negate (site : Span) (argument : RationalExpr)
  | binary (site : Span) (op : RationalOperator) (left right : RationalExpr)

/-- Interpret a rational tree left to right. The checker supplies node ticks,
    variable lookups, diagnostic positions, and the arithmetic width limit. -/
private def denoteRational : RationalExpr → CheckedM Val
  | .literal text => do
    tick
    return .scalar (.number (literalValue (sourceBytes text)))
  | .ref name => do
    tick
    readNumeric name
  | .negate site argument => do
    tick
    let v ← denoteRational argument >>= checkedScalar
    let (a, _) ← numberOperands v v
    checkedArithmetic site (.ok (.number (-a)))
  | .binary site op left right => do
    tick
    let x ← denoteRational left >>= checkedScalar
    let y ← denoteRational right >>= checkedScalar
    denoteBinary site op x y

private structure Charged (α : Type) where
  result : Except RuntimeError α
  steps : Nat

private def Charged.prepend (steps : Nat) (charged : Charged α) : Charged α :=
  ⟨charged.result, steps + charged.steps⟩

private def Charged.run (charged : Charged α) (before : VM) :
    Option (Except RuntimeError α × VM) :=
  if before.steps + charged.steps ≤ 4096 then
    some (charged.result, {before with steps := before.steps + charged.steps})
  else none

private def AgreesWithCharge (locals : List (String × Val)) (action : CheckedM α)
    (charged : Charged α) : Prop :=
  ∀ before : VM, before.env = locals → before.steps ≤ 4096 → action.run before = charged.run before

private theorem AgreesWithCharge.pure (value : α) :
    AgreesWithCharge locals (pure value) ⟨.ok value, 0⟩ := by
  intro before _ within
  change some (Except.ok (ε := RuntimeError) value, before) =
    (Charged.mk (.ok value) 0).run before
  simp [Charged.run, within]

private theorem AgreesWithCharge.tick : AgreesWithCharge locals (ExceptT.lift tick) ⟨.ok (), 1⟩ := by
  intro before _ _
  simp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, StateT.map, tick_exact, Charged.run]
  by_cases fits : before.steps < 4096
  · have paid : before.steps + 1 ≤ 4096 := by omega
    simp [fits, paid]
  · have unpaid : ¬ before.steps + 1 ≤ 4096 := by omega
    simp [fits, unpaid]

private theorem AgreesWithCharge.bind_ok
    (head : AgreesWithCharge locals action ⟨.ok value, headSteps⟩)
    (next : AgreesWithCharge locals (resume value : CheckedM β) tail) :
    AgreesWithCharge locals (action >>= resume) (tail.prepend headSteps) := by
  intro before aligned within
  have executed : action before = (Charged.mk (.ok value) headSteps).run before :=
    head before aligned within
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, executed]
  by_cases paid : before.steps + headSteps ≤ 4096
  · let middle : VM := {before with steps := before.steps + headSteps}
    have continued : resume value middle = tail.run middle := next middle aligned paid
    simp [Charged.run, paid, ExceptT.bindCont, continued, middle, Charged.prepend, Nat.add_assoc]
  · have unpaid : ¬ before.steps + (headSteps + tail.steps) ≤ 4096 := by omega
    simp [Charged.run, Charged.prepend, paid, unpaid]

private theorem AgreesWithCharge.bind_error {action : CheckedM α}
    (head : AgreesWithCharge locals action ⟨.error error, steps⟩) (resume : α → CheckedM β) :
    AgreesWithCharge locals (action >>= resume) ⟨.error error, steps⟩ := by
  intro before aligned within
  have executed : action before = (Charged.mk (.error error) steps).run before :=
    head before aligned within
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, executed, Charged.run]
  split <;> simp [ExceptT.bindCont, Pure.pure, StateT.pure]

private def RefusesWithBudget (locals : List (String × Val)) (action : CheckedM α) : Prop :=
  ∀ before : VM, before.env = locals → before.steps ≤ 4096 → action.run before = none

private theorem RefusesWithBudget.bind_before
    (head : AgreesWithCharge locals action ⟨.ok value, steps⟩)
    (tail : RefusesWithBudget locals (next value : CheckedM β)) :
    RefusesWithBudget locals (action >>= next) := by
  intro before aligned within
  have executed : action before = (Charged.mk (.ok value) steps).run before :=
    head before aligned within
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, executed]
  by_cases paid : before.steps + steps ≤ 4096
  · let middle : VM := {before with steps := before.steps + steps}
    have refused : next value middle = none := tail middle aligned paid
    simp [Charged.run, paid, ExceptT.bindCont, refused, middle]
  · simp [Charged.run, paid]

private theorem AgreesWithCharge.diagnose (code : Code) (site : Span) :
    AgreesWithCharge locals (diagnose code site : CheckedM α) ⟨.error (.diagnosed ⟨code, site⟩), 0⟩ := by
  intro before _ within
  change some (Except.error (α := α) (.diagnosed ⟨code, site⟩), before) =
    (Charged.mk (.error (.diagnosed ⟨code, site⟩)) 0).run before
  simp [Charged.run, within]

private def Charged.arithmetic (site : Span) (calculated : Except Code Rat) : Charged Val :=
  match calculated with
  | .error code => ⟨.error (.diagnosed ⟨code, site⟩), 0⟩
  | .ok value =>
    if profileLimits.maxBits < ratBits value then ⟨.error (.diagnosed ⟨.resourceLimit, site⟩), 0⟩
    else ⟨.ok (.scalar (.number value)), 0⟩

private def Charged.NumberOrDiagnostic (charged : Charged Val) : Prop :=
  match charged.result with
  | .ok (.scalar (.number _)) => True
  | .ok _ => False
  | .error error => error.diagnostic.code = .divisionByZero ∨ error.diagnostic.code = .resourceLimit

private theorem Charged.arithmetic_exact (site : Span) (calculated : Except Code Rat)
    (legitimate : ∀ code, calculated = .error code → code = .divisionByZero) :
    (Charged.arithmetic site calculated).NumberOrDiagnostic ∧
      AgreesWithCharge locals (checkedArithmetic site (calculated.map Value.number))
        (Charged.arithmetic site calculated) := by
  cases calculated with
  | error code =>
    have codeEq := legitimate code rfl
    subst code
    exact ⟨Or.inl rfl, AgreesWithCharge.diagnose _ _⟩
  | ok value =>
    by_cases wide : profileLimits.maxBits < ratBits value
    · simpa [Charged.arithmetic, Charged.NumberOrDiagnostic, RuntimeError.diagnostic, checkedArithmetic, Except.map, wide] using
        (AgreesWithCharge.diagnose (locals := locals) (α := Val) .resourceLimit site)
    · simpa [Charged.arithmetic, Charged.NumberOrDiagnostic, RuntimeError.diagnostic, checkedArithmetic, Except.map, wide] using
        (AgreesWithCharge.pure (locals := locals) (Val.scalar (.number value)))

private def Charged.thenNumber (charged : Charged Val) (next : Rat → Option (Charged Val)) :
    Option (Charged Val) :=
  match charged.result with
  | .error error => some ⟨.error error, charged.steps⟩
  | .ok (.scalar (.number value)) => (next value).map (Charged.prepend charged.steps)
  | .ok _ => none

private def rationalReference (locals : List (String × Val)) : RationalExpr → Option (Charged Val)
  | .literal text => some ⟨.ok (.scalar (.number (literalValue (sourceBytes text)))), 1⟩
  | .ref name =>
    match locals.lookup name with
    | some (.scalar (.number value)) => some ⟨.ok (.scalar (.number value)), 1⟩
    | _ => none
  | .negate site expression => do
    let argument ← rationalReference locals expression
    (argument.thenNumber fun value => some (Charged.arithmetic site (.ok (-value)))).map (Charged.prepend 1)
  | .binary site operator left right => do
    let lhs ← rationalReference locals left
    (lhs.thenNumber fun x => do
      let rhs ← rationalReference locals right
      rhs.thenNumber fun y => some (Charged.arithmetic site (operator.apply x y))).map (Charged.prepend 1)

private theorem AgreesWithCharge.thenNumber (head : AgreesWithCharge locals action charged)
    (numeric : charged.NumberOrDiagnostic) (reference : Rat → Option (Charged Val))
    (resume : Value → CheckedM Val)
    (rest : ∀ value, ∃ paid, reference value = some paid ∧ paid.NumberOrDiagnostic ∧
      AgreesWithCharge locals (resume (.number value)) paid) :
    ∃ paid, charged.thenNumber reference = some paid ∧ paid.NumberOrDiagnostic ∧
      AgreesWithCharge locals ((action >>= checkedScalar) >>= resume) paid := by
  rcases charged with ⟨outcome, steps⟩
  cases outcome with
  | error error =>
    exact ⟨_, rfl, numeric, AgreesWithCharge.bind_error
      (AgreesWithCharge.bind_error head checkedScalar) resume⟩
  | ok value =>
    cases value <;> try contradiction
    case scalar scalar =>
      cases scalar <;> try contradiction
      case number value =>
        obtain ⟨tail, defined, typed, agrees⟩ := rest value
        have cast : AgreesWithCharge locals (checkedScalar (.scalar (.number value))) ⟨.ok (.number value), 0⟩ :=
          AgreesWithCharge.pure _
        have scalarRead : AgreesWithCharge locals (action >>= checkedScalar) ⟨.ok (.number value), steps⟩ := by
          simpa [Charged.prepend] using AgreesWithCharge.bind_ok head cast
        refine ⟨tail.prepend steps, ?_, typed, AgreesWithCharge.bind_ok scalarRead agrees⟩
        simp [Charged.thenNumber, defined]

/-- Compose a numeric read with a later computation that may return any value. -/
private theorem AgreesWithCharge.readNumber (head : AgreesWithCharge locals action charged)
    (numeric : charged.NumberOrDiagnostic) (reference : Rat → Option (Charged Val))
    (resume : Value → CheckedM Val)
    (rest : ∀ value, ∃ paid, reference value = some paid ∧
      AgreesWithCharge locals (resume (.number value)) paid) :
    ∃ paid, charged.thenNumber reference = some paid ∧
      AgreesWithCharge locals ((action >>= checkedScalar) >>= resume) paid := by
  rcases charged with ⟨outcome, steps⟩
  cases outcome with
  | error error =>
    exact ⟨_, rfl, AgreesWithCharge.bind_error (AgreesWithCharge.bind_error head checkedScalar) resume⟩
  | ok value =>
    cases value <;> try contradiction
    case scalar scalar =>
      cases scalar <;> try contradiction
      case number value =>
        obtain ⟨tail, defined, agrees⟩ := rest value
        have cast : AgreesWithCharge locals (checkedScalar (.scalar (.number value))) ⟨.ok (.number value), 0⟩ :=
          AgreesWithCharge.pure _
        have scalarRead : AgreesWithCharge locals (action >>= checkedScalar) ⟨.ok (.number value), steps⟩ := by
          simpa [Charged.prepend] using AgreesWithCharge.bind_ok head cast
        exact ⟨tail.prepend steps, by simp [Charged.thenNumber, defined],
          AgreesWithCharge.bind_ok scalarRead agrees⟩

private theorem RationalOperator.failure_code (operator : RationalOperator) (a b : Rat)
    (failed : operator.apply a b = .error code) : code = .divisionByZero := by
  cases operator <;> simp [RationalOperator.apply] at failed
  case divide =>
    split at failed
    · simpa using failed.symm
    · contradiction

private theorem chargedNegation (site : Span) (q : Rat) :
    (Charged.arithmetic site (.ok (-q))).NumberOrDiagnostic ∧
      AgreesWithCharge locals (do
        let (a, _) ← numberOperands (.number q) (.number q)
        checkedArithmetic site (.ok (.number (-a)))) (Charged.arithmetic site (.ok (-q))) := by
  obtain ⟨valid, checked⟩ := Charged.arithmetic_exact (locals := locals) site (.ok (-q)) (by simp)
  refine ⟨valid, ?_⟩
  have exactRead := AgreesWithCharge.bind_ok
    (resume := fun operands : Rat × Rat =>
      checkedArithmetic site ((Except.ok (-operands.1) : Except Code Rat).map Value.number))
    (AgreesWithCharge.pure (locals := locals) (q, q)) checked
  simpa [Charged.prepend, Except.map] using exactRead

private theorem chargedBinary (site : Span) (operator : RationalOperator) (a b : Rat) :
    (Charged.arithmetic site (operator.apply a b)).NumberOrDiagnostic ∧
      AgreesWithCharge locals (denoteBinary site operator (.number a) (.number b))
        (Charged.arithmetic site (operator.apply a b)) := by
  obtain ⟨valid, checked⟩ := Charged.arithmetic_exact (locals := locals) site (operator.apply a b)
    (fun _ => operator.failure_code a b)
  refine ⟨valid, ?_⟩
  unfold denoteBinary
  have exactRead := AgreesWithCharge.bind_ok
    (resume := fun operands : Rat × Rat =>
      checkedArithmetic site ((operator.apply operands.1 operands.2).map Value.number))
    (AgreesWithCharge.pure (locals := locals) (a, b)) checked
  simpa [Charged.prepend] using exactRead

private theorem decimalToken_integer_digits (text : String) (valid : decimalToken text false = true) :
    ∀ byte ∈ sourceBytes text, 48 ≤ byte ∧ byte ≤ 57 := by
  simp only [decimalToken, Bool.and_eq_true, Bool.false_and, Bool.or_false,
    List.isEmpty_iff] at valid
  let pred : UInt8 → Bool := (· != 46)
  let bytes := sourceBytes text
  let whole := bytes.takeWhile pred
  have parts : whole ++ bytes.drop whole.length = bytes := by
    dsimp [whole]
    rw [List.takeWhile_eq_take_findIdx_not, List.length_take]
    rw [Nat.min_eq_left List.findIdx_le_length]
    exact List.take_append_drop _ _
  have noRest : bytes.drop whole.length = [] := valid.2
  rw [noRest, List.append_nil] at parts
  have digit := valid.1.1
  change decimalDigits whole = true at digit
  rw [parts] at digit
  simp only [decimalDigits, Bool.and_eq_true] at digit
  have all := digit.2
  simpa [List.all_eq_true] using all

private theorem literalStep_unscaled (bytes : List UInt8) (parts : LiteralParts)
    (digits : ∀ b ∈ bytes, b ≠ 46 ∧ b ≠ 69 ∧ b ≠ 101)
    (unscaled : parts.inFraction = false ∧ parts.inExponent = false ∧
      parts.fractionalDigits = 0 ∧ parts.exponent = 0) :
    let result := bytes.foldl literalStep parts
    result.inFraction = false ∧ result.inExponent = false ∧
      result.fractionalDigits = 0 ∧ result.exponent = 0 := by
  induction bytes generalizing parts with
  | nil => exact unscaled
  | cons b tail ih =>
    have head := digits b (by simp)
    apply ih
    · intro byte member
      exact digits byte (by simp [member])
    · rcases unscaled with ⟨fraction, exponent, places, power⟩
      simp [literalStep, head.1, head.2.1, head.2.2, fraction, exponent, places, power]

theorem integer_literal_den_one (text : String) (valid : decimalToken text false = true) :
    (literalValue (sourceBytes text)).den = 1 := by
  have digits := decimalToken_integer_digits text valid
  have unscaled := literalStep_unscaled (sourceBytes text) {}
    (fun b member => by
      obtain ⟨low, high⟩ := digits b member
      change 48 ≤ b.toNat at low
      change b.toNat ≤ 57 at high
      refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> subst b
      · exact (by decide : ¬ 48 ≤ (46 : UInt8).toNat) low
      · exact (by decide : ¬ (69 : UInt8).toNat ≤ 57) high
      · exact (by decide : ¬ (101 : UInt8).toNat ≤ 57) high)
    (by decide)
  have places : (literalParts (sourceBytes text)).fractionalDigits = 0 := unscaled.2.2.1
  have exponent : (literalParts (sourceBytes text)).exponent = 0 := unscaled.2.2.2
  simp [literalValue, places, exponent]

private theorem intCast_num (q : Rat) (integral : q.den = 1) : (q.num : Rat) = q :=
  Rat.ext (Rat.num_intCast _) ((Rat.den_intCast _).trans integral.symm)

private theorem negate_typed (q : Rat) (type : Ty) (numeric : type.isNumber = true)
    (typed : (Val.scalar (.number q)).HasType type) :
    (Val.scalar (.number (-q))).HasType type := by
  rcases numericType_cases type numeric with rfl | rfl
  · change q.den = 1 at typed
    change (-q).den = 1
    rw [← intCast_num q typed, ← Rat.intCast_neg, Rat.den_intCast]
  · trivial

theorem rationalOperator_result_typed (op : RationalOperator) (l r result : Ty)
    (a b q : Rat) (leftNumeric : l.isNumber = true) (rightNumeric : r.isNumber = true)
    (leftTyped : (Val.scalar (.number a)).HasType l) (rightTyped : (Val.scalar (.number b)).HasType r)
    (rule : arithmeticType op.native l r = some result) (succeeded : op.apply a b = .ok q) :
    (Val.scalar (.number q)).HasType result := by
  rcases numericType_cases l leftNumeric with rfl | rfl <;>
    rcases numericType_cases r rightNumeric with rfl | rfl
  case inl.inl =>
    change a.den = 1 at leftTyped
    change b.den = 1 at rightTyped
    cases op
    case divide =>
      simp [arithmeticType, Ty.isNumber, RationalOperator.native] at rule
      subst result
      trivial
    all_goals
      simp [arithmeticType, Ty.isNumber, RationalOperator.native] at rule
      subst result
      simp [RationalOperator.apply] at succeeded
      subst q
      change _ = 1
      rw [← intCast_num a leftTyped, ← intCast_num b rightTyped]
      first
      | rw [← Rat.intCast_add, Rat.den_intCast]
      | rw [← Rat.intCast_sub, Rat.den_intCast]
      | rw [← Rat.intCast_mul, Rat.den_intCast]
  all_goals
    cases op <;> simp [arithmeticType, Ty.isNumber, RationalOperator.native] at rule <;>
      subst result <;> trivial

/-- Result typing for the literal, local lookup and exact rational arithmetic
    represented by a numeric row witness. -/
inductive RationalExpr.WellTyped (env : TypeEnv) : RationalExpr → Ty → Prop where
  | integer (valid : decimalToken text false = true) : WellTyped env (.literal text) .integer
  | rational : WellTyped env (.literal text) .rational
  | ref (lookup : env.lookup name = some (ty, mutable)) (numeric : ty.isNumber = true) :
      WellTyped env (.ref name) ty
  | negate (argument : WellTyped env x ty) (numeric : ty.isNumber = true) :
      WellTyped env (.negate site x) ty
  | binary {x y l r ty site op} (left : WellTyped env x l) (right : WellTyped env y r)
      (leftNumeric : l.isNumber = true) (rightNumeric : r.isNumber = true)
      (rule : arithmeticType op.native l r = some ty) :
      WellTyped env (.binary site op x y) ty

/-- Every admitted rational tree has a measured outcome. Its charge stops at
    the first error, and the executable evaluator agrees at every step budget. -/
private theorem RationalExpr.WellTyped.charged (typed : RationalExpr.WellTyped types expression ty)
    (aligned : LocalsTyped types locals) :
    ∃ paid, rationalReference locals expression = some paid ∧ paid.NumberOrDiagnostic ∧
      AgreesWithCharge locals (denoteRational expression) paid := by
  induction typed with
  | @integer text valid | @rational text =>
    let value := Val.scalar (.number (literalValue (sourceBytes text)))
    refine ⟨_, rfl, True.intro, ?_⟩
    exact AgreesWithCharge.bind_ok (resume := fun _ => pure value) .tick (.pure value)
  | @ref name ty mutable typed numeric =>
    obtain ⟨value, found, valueTyped⟩ := aligned.lookup typed
    obtain ⟨q, rfl⟩ := valueTyped.numericShape numeric
    have looked : AgreesWithCharge locals (readNumeric name) ⟨.ok (.scalar (.number q)), 0⟩ := by
      intro before entry within
      change (match before.env.lookup name with
        | some (.scalar (.number number)) => some (Except.ok (ε := RuntimeError) (Val.scalar (.number number)), before)
        | _ => none) = (Charged.mk (.ok (.scalar (.number q))) 0).run before
      have lookup : before.env.lookup name = some (.scalar (.number q)) := entry.symm ▸ found
      simp [lookup, Charged.run, within]
    refine ⟨(Charged.mk (.ok (Val.scalar (.number q))) 0).prepend 1, ?_, True.intro, ?_⟩
    · simp [rationalReference, found, Charged.prepend]
    · exact AgreesWithCharge.bind_ok (resume := fun _ => readNumeric name) .tick looked
  | @negate argument ty site typed numeric ih =>
    obtain ⟨head, reference, measured, executes⟩ := ih
    let finish (value : Value) : CheckedM Val := do
      let (a, _) ← numberOperands value value
      checkedArithmetic site (.ok (.number (-a)))
    obtain ⟨tail, model, valid, agrees⟩ :=
      AgreesWithCharge.thenNumber executes measured
        (fun q => some (Charged.arithmetic site (.ok (-q)))) finish
        (fun q => ⟨_, rfl, (chargedNegation (locals := locals) site q).1, (chargedNegation site q).2⟩)
    refine ⟨tail.prepend 1, ?_, valid, ?_⟩
    · simp [rationalReference, reference, model]
    · exact AgreesWithCharge.bind_ok
        (resume := fun _ => (denoteRational argument >>= checkedScalar) >>= finish) .tick agrees
  | @binary lhs rhs l r ty site op left right leftNumeric rightNumeric rule leftIH rightIH =>
    obtain ⟨head, leftModel, leftMeasured, leftRuns⟩ := leftIH
    obtain ⟨following, rightModel, rightMeasured, rightRuns⟩ := rightIH
    let afterLeft (x : Rat) : Option (Charged Val) := do
      let rhsReport ← rationalReference locals rhs
      rhsReport.thenNumber fun y => some (Charged.arithmetic site (op.apply x y))
    let executeRight (x : Value) : CheckedM Val := do
      let y ← denoteRational rhs >>= checkedScalar
      denoteBinary site op x y
    have rightProgress (x : Rat) : ∃ paid, afterLeft x = some paid ∧ paid.NumberOrDiagnostic ∧
        AgreesWithCharge locals (executeRight (.number x)) paid := by
      obtain ⟨paid, model, valid, runs⟩ :=
        AgreesWithCharge.thenNumber rightRuns rightMeasured
          (fun y => some (Charged.arithmetic site (op.apply x y))) (denoteBinary site op (.number x))
          (fun y => ⟨_, rfl, (chargedBinary (locals := locals) site op x y).1, (chargedBinary site op x y).2⟩)
      exact ⟨paid, by simpa [afterLeft, rightModel] using model, valid, runs⟩
    obtain ⟨tail, model, valid, runs⟩ :=
      AgreesWithCharge.thenNumber leftRuns leftMeasured afterLeft executeRight rightProgress
    refine ⟨tail.prepend 1, ?_, valid, ?_⟩
    · change (do
        let lhs ← rationalReference locals lhs
        (lhs.thenNumber afterLeft).map (Charged.prepend 1)) = some (tail.prepend 1)
      simp [leftModel, model]
    · exact AgreesWithCharge.bind_ok
        (resume := fun _ => (denoteRational lhs >>= checkedScalar) >>= executeRight) .tick runs

private def Charged.HasType (charged : Charged Val) (ty : Ty) : Prop :=
  match charged.result with
  | .ok value => value.HasType ty
  | .error _ => True

private theorem Charged.thenNumber_typed {head result : Charged Val} {next : Rat → Option (Charged Val)}
    (incoming : head.HasType inputTy)
    (uses : ∀ value out, (Val.scalar (.number value)).HasType inputTy →
      next value = some out → out.HasType outputTy)
    (reported : head.thenNumber next = some result) : result.HasType outputTy := by
  rcases head with ⟨outcome, steps⟩
  cases outcome with
  | error err =>
    have same := Option.some.inj reported
    subst result
    trivial
  | ok value =>
    cases value <;> try contradiction
    case scalar value =>
      cases value <;> try contradiction
      case number number =>
        obtain ⟨out, exactNext, same⟩ := Option.map_eq_some_iff.mp reported
        subst result
        exact uses number out incoming exactNext

private theorem Charged.arithmetic_typed (site : Span) (calculated : Except Code Rat)
    (valid : ∀ q, calculated = .ok q → (Val.scalar (.number q)).HasType ty) :
    (Charged.arithmetic site calculated).HasType ty := by
  cases calculated with
  | error _ => trivial
  | ok q =>
    by_cases wide : profileLimits.maxBits < ratBits q
    · simp [Charged.arithmetic, Charged.HasType, wide]
    · simpa [Charged.arithmetic, Charged.HasType, wide] using valid q rfl

/-- Reference typing applies even when evaluating the reference's reached
    prefix would require more steps than the checker can supply. -/
private theorem RationalExpr.WellTyped.reference_typed {charged : Charged Val} (typed : RationalExpr.WellTyped types expression ty)
    (aligned : LocalsTyped types locals) (defined : rationalReference locals expression = some charged) :
    charged.HasType ty := by
  induction typed generalizing charged with
  | @integer text token =>
    simp [rationalReference] at defined
    subst charged
    exact integer_literal_den_one text token
  | rational =>
    simp [rationalReference] at defined
    subst charged
    trivial
  | @ref name ty mutable typed numeric =>
    obtain ⟨value, found, valueTyped⟩ := aligned.lookup typed
    obtain ⟨q, rfl⟩ := valueTyped.numericShape numeric
    simp [rationalReference, found] at defined
    subst charged
    exact valueTyped
  | @negate arg ty site typed numeric ih =>
    unfold rationalReference at defined
    obtain ⟨first, reference, rest⟩ := Option.bind_eq_some_iff.mp defined
    obtain ⟨last, ran, same⟩ := Option.map_eq_some_iff.mp rest
    subst charged
    change last.HasType ty
    apply Charged.thenNumber_typed (ih reference) _ ran
    intro q result operand returned
    have chosen := Option.some.inj returned
    subst result
    apply Charged.arithmetic_typed
    intro after exactValue
    have sameValue := Except.ok.inj exactValue
    subst after
    exact negate_typed q ty numeric operand
  | @binary lhs rhs l r ty site op left right leftNumeric rightNumeric rule leftIH rightIH =>
    unfold rationalReference at defined
    obtain ⟨lhsCharge, evaluatedLeft, rest⟩ := Option.bind_eq_some_iff.mp defined
    obtain ⟨last, ran, same⟩ := Option.map_eq_some_iff.mp rest
    subst charged
    change last.HasType ty
    apply Charged.thenNumber_typed (leftIH evaluatedLeft) _ ran
    intro x result leftTyped continuation
    obtain ⟨rhsCharge, evaluatedRight, returned⟩ := Option.bind_eq_some_iff.mp continuation
    apply Charged.thenNumber_typed (rightIH evaluatedRight) _ returned
    intro y measured rightTyped exactly
    have chosen := Option.some.inj exactly
    subst measured
    apply Charged.arithmetic_typed
    exact fun q => rationalOperator_result_typed op l r ty x y q
      leftNumeric rightNumeric leftTyped rightTyped rule

/-- The expression witness ties each constructor and operand order to an
    indexed row. Sites on operations come directly from the row. -/
inductive RationalRows (p : Array Row) : Nat → Nat → RationalExpr → Prop where
  | integer {fuel index text site type}
      (source : p[index]? = some ⟨⟨⟨.num text, []⟩, site⟩, type⟩)
      (numeric : type.isNumber = true) :
      RationalRows p (fuel + 1) index (.literal text)
  | decimal {fuel index text site type}
      (source : p[index]? = some ⟨⟨⟨.decimal text, []⟩, site⟩, type⟩)
      (numeric : type.isNumber = true) :
      RationalRows p (fuel + 1) index (.literal text)
  | ref {fuel index name site type}
      (source : p[index]? = some ⟨⟨⟨.ref name, []⟩, site⟩, type⟩)
      (numeric : type.isNumber = true) :
      RationalRows p (fuel + 1) index (.ref name)
  | negate {fuel index child body site type parens}
      (source : p[index]? = some ⟨⟨⟨.neg parens, [child]⟩, site⟩, type⟩)
      (numeric : type.isNumber = true)
      (argument : RationalRows p fuel child body) :
      RationalRows p (fuel + 1) index (.negate site body)
  | binary {fuel index left right lhs rhs site type parens op}
      (source : p[index]? = some ⟨⟨⟨op.instruction parens, [left, right]⟩, site⟩, type⟩)
      (numeric : type.isNumber = true)
      (leftRows : RationalRows p fuel left lhs) (rightRows : RationalRows p fuel right rhs) :
      RationalRows p (fuel + 1) index (.binary site op lhs rhs)

/-- The indexed evaluator and rational denotation agree as stateful
    computations, including rejection, diagnostics, steps, and retained state. -/
theorem rationalRows_execution (p : Array Row) (fuel index : Nat) (expression : RationalExpr)
    (witness : RationalRows p fuel index expression) :
    evalExpr p fuel index = denoteRational expression := by
  induction witness with
  | integer source _ => simp [evalExpr, source, denoteRational, checkedOption, liftOpt]
  | decimal source _ => simp [evalExpr, source, denoteRational, checkedOption, liftOpt]
  | ref source numeric => simp [evalExpr, source, numeric, denoteRational, checkedOption, liftOpt]
  | negate source _ _ ih =>
    simp [evalExpr, source, ih, denoteRational, checkedOption, liftOpt, evalNumericMinus, numericMinus_exact]
  | @binary fuel index left right lhs rhs site type parens op source numeric _ _ leftIH rightIH =>
    have agrees := evalNumericBinary_agrees site op
    cases op <;> simp [RationalOperator.native] at agrees <;>
      simp [evalExpr, source, numeric, denoteRational, leftIH, rightIH, checkedOption, liftOpt,
        RationalOperator.instruction, Op.binary, agrees]

/-- Successful executions obey a result predicate in a typed environment.
    Validation rejection and diagnosed failures carry no result value. -/
private def Returns (env : TypeEnv) (action : CheckedM α) (post : α → Prop) : Prop :=
  ∀ before value after, LocalsTyped env before.env →
    action.run before = some (.ok value, after) → post value

private theorem Returns.pure (valid : post value) : Returns env (pure value) post := by
  intro before observed after _ ran
  change some (Except.ok (ε := RuntimeError) value, before) = some (Except.ok observed, after) at ran
  simp at ran
  exact ran.1 ▸ valid

private theorem Returns.bind (readOnly : KeepsLocals (first : CheckedM α))
    (head : Returns env first (pre : α → Prop))
    (tail : ∀ value, pre value → Returns env (next value : CheckedM β) post) :
    Returns env (first >>= next) post := by
  intro before observed after aligned ran
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at ran
  cases step : first before with
  | none => simp [step] at ran
  | some response =>
    rcases response with ⟨result, mid⟩
    cases result with
    | error error => simp [step, ExceptT.bindCont, Pure.pure, StateT.pure] at ran
    | ok value =>
      simp [step, ExceptT.bindCont] at ran
      have binding : LocalsTyped env mid.env := (readOnly.locals step).symm ▸ aligned
      exact tail value (head _ _ _ aligned step) _ _ _ binding ran

private theorem Returns.afterTick
    (rest : ∀ u : _root_.Unit, Returns env (next u : CheckedM α) post) :
    Returns env ((ExceptT.lift tick) >>= next) post :=
  .bind KeepsLocals.tick_run (fun _ _ _ _ _ => True.intro) (fun value _ => rest value)

private theorem checkedArithmetic_success (site : Span) (result : Except Code Value)
    (before after : VM) (v : Val) (ran : (checkedArithmetic site result).run before = some (.ok v, after)) :
    ∃ output, result = .ok output ∧ v = .scalar output := by
  have pureValue (value : Value) (ran : (pure (α := Val) (.scalar value) : CheckedM Val).run before =
      some (.ok v, after)) : v = .scalar value := by
    change some (Except.ok (ε := RuntimeError) (Val.scalar value), before) = some (.ok v, after) at ran
    simp at ran
    exact ran.1.symm
  cases result with
  | ok output =>
    refine ⟨output, rfl, ?_⟩
    cases output <;> simp only [checkedArithmetic] at ran
    case number | quantity =>
      split at ran
      · change some (Except.error (α := Val) (RuntimeError.diagnosed ⟨.resourceLimit, site⟩), before) =
          some (.ok v, after) at ran
        simp at ran
      · exact pureValue _ ran
    case boolean => exact pureValue _ ran
    case point =>
      change (none : Option (Except RuntimeError Val × VM)) = some (Except.ok v, after) at ran
      simp at ran
  | error code =>
    cases code <;> simp only [checkedArithmetic] at ran
    case divisionByZero =>
      change some (Except.error (α := Val) (RuntimeError.diagnosed ⟨.divisionByZero, site⟩), before) =
        some (.ok v, after) at ran
      simp at ran
    all_goals
      change (none : Option (Except RuntimeError Val × VM)) = some (Except.ok v, after) at ran
      simp at ran

private theorem denoteRational_keepsLocals (expression : RationalExpr) : KeepsLocals (denoteRational expression) := by
  induction expression with
  | literal => exact .bind .tick_run fun _ => .pure _
  | ref => exact .bind .tick_run fun _ => .readNumeric _
  | negate _ _ ih =>
    apply KeepsLocals.bind .tick_run
    intro _
    exact .bind (.bind ih .scalar) fun v =>
      .bind (.operands v v) fun pair => .arithmetic _ (.ok (.number (-pair.1)))
  | binary _ _ _ _ left right =>
    apply KeepsLocals.bind .tick_run
    intro _
    apply KeepsLocals.bind (.bind left .scalar)
    intro lhs
    apply KeepsLocals.bind (.bind right .scalar)
    intro rhs
    exact .bind (.operands lhs rhs) fun _ => .arithmetic _ _

private def TypedNumber (ty : Ty) (value : Value) : Prop :=
  ∃ q, value = .number q ∧ (Val.scalar (.number q)).HasType ty

private theorem Returns.numericScalar (numeric : ty.isNumber = true)
    (typed : Returns env action (fun value => value.HasType ty))
    (readOnly : KeepsLocals action) :
    Returns env (action >>= checkedScalar) (TypedNumber ty) := by
  refine Returns.bind (post := TypedNumber ty) (next := checkedScalar) readOnly typed ?_
  intro value type
  rcases type.numericShape numeric with ⟨q, rfl⟩
  exact Returns.pure (post := TypedNumber ty) ⟨q, rfl, type⟩

private theorem denoteRational_typed (typed : RationalExpr.WellTyped env expression ty) :
    Returns env (denoteRational expression) (fun v => v.HasType ty) := by
  induction typed with
  | integer valid =>
    exact .afterTick fun _ => .pure (integer_literal_den_one _ valid)
  | rational =>
    exact .afterTick fun _ => .pure True.intro
  | @ref name ty mutable looked numeric =>
    apply Returns.afterTick (post := fun v : Val => v.HasType ty)
    intro _ before value after aligned ran
    rcases readNumeric_respects_binding _ before _ _ _ aligned looked numeric with ⟨q, read, typed⟩
    rw [read] at ran
    simp at ran
    exact ran.1 ▸ typed
  | @negate arg ty site typed numeric ih =>
    simp only [denoteRational]
    apply Returns.afterTick (post := fun v : Val => v.HasType ty)
    intro _
    apply Returns.bind (post := fun v : Val => v.HasType ty) (.bind (denoteRational_keepsLocals arg) .scalar)
      (.numericScalar numeric ih (denoteRational_keepsLocals arg))
    rintro _ ⟨q, rfl, operand⟩
    have operands : Returns env (numberOperands (.number q) (.number q)) (· = (q, q)) := .pure rfl
    apply Returns.bind (post := fun v : Val => v.HasType ty) (.operands _ _) operands
    rintro _ rfl
    intro before value after _ ran
    rcases checkedArithmetic_success _ _ before after value ran with ⟨output, equality, rfl⟩
    cases equality
    exact negate_typed q ty numeric operand
  | @binary x y l r ty site op _ _ leftNumeric rightNumeric rule leftIH rightIH =>
    simp only [denoteRational, denoteBinary]
    apply Returns.afterTick (post := fun v : Val => v.HasType ty)
    intro _
    apply Returns.bind (post := fun v : Val => v.HasType ty) (.bind (denoteRational_keepsLocals x) .scalar)
      (.numericScalar leftNumeric leftIH (denoteRational_keepsLocals x))
    rintro _ ⟨a, rfl, leftTyped⟩
    apply Returns.bind (post := fun v : Val => v.HasType ty) (.bind (denoteRational_keepsLocals y) .scalar)
      (.numericScalar rightNumeric rightIH (denoteRational_keepsLocals y))
    rintro _ ⟨b, rfl, rightTyped⟩
    have operands : Returns env (numberOperands (.number a) (.number b)) (· = (a, b)) := .pure rfl
    apply Returns.bind (post := fun v : Val => v.HasType ty) (.operands _ _) operands
    rintro _ rfl
    intro before value after _ ran
    rcases checkedArithmetic_success _ _ before after value ran with ⟨output, equality, rfl⟩
    cases result : op.apply a b with
    | error code => simp [result, Except.map] at equality
    | ok q =>
      simp [result, Except.map] at equality
      subst output
      exact rationalOperator_result_typed op l r ty a b q leftNumeric rightNumeric leftTyped rightTyped rule result

/-- A typed numeric witness gives the result type of the existing row
    evaluator without adding a runtime type guard. -/
theorem rationalRows_result_typed (witness : RationalRows p fuel index expression)
    (typing : expression.WellTyped env ty) (initial : LocalsTyped env before.env)
    (ran : (evalExpr p fuel index).run before = some (.ok value, after)) : value.HasType ty := by
  rw [rationalRows_execution p fuel index expression witness] at ran
  exact denoteRational_typed typing before value after initial ran

private theorem RationalRows.located (witness : RationalRows p fuel index expression) :
    ∃ row, p[index]? = some row ∧ row.ty.isNumber = true := by
  cases witness with
  | integer source numeric | decimal source numeric | ref source numeric
  | negate source numeric _ | binary source numeric _ _ =>
    exact ⟨_, source, numeric⟩

private theorem passedGuard {condition : Prop} [Decidable condition] {rest : Option α} {value : α}
    (accepted : (do guard condition; rest) = some value) :
    condition ∧ rest = some value := by
  by_cases holds : condition
  · exact ⟨holds, by simpa [guard, holds] using accepted⟩
  · simp [guard, holds, Bind.bind, Option.bind, failure, Alternative.failure] at accepted

set_option maxHeartbeats 2000000 in
/-- A successful check supplies typing for the row witness. The evaluator's
    expression fuel and the whole program checker's remaining fuel may differ. -/
theorem RationalRows.checked_typing (witness : RationalRows p evalFuel index expression)
    (admitted : checkRowIn p sig records checkFuel env index context insideLoop = some checked) :
    ∃ row, p[index]? = some row ∧ expression.WellTyped env row.ty := by
  induction witness generalizing checkFuel context checked with
  | @integer ef i text site ty source numeric =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      have checkedLiteral : (do
          guard (decimalToken text false)
          guard (ty == (if context == some .rational then .rational else .integer))
          pure env : Option TypeEnv) = some checked := by
        simpa [checkRowIn, checkOrdinary, source] using admitted
      refine ⟨_, source, ?_⟩
      rcases numericType_cases ty numeric with rfl | rfl
      · exact .integer (passedGuard checkedLiteral).1
      · exact .rational
  | @decimal ef i text site ty source numeric =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      have checkedLiteral : (do
          guard (decimalToken text true && (sourceBytes text).contains 46)
          guard (ty == .rational)
          pure env : Option TypeEnv) = some checked := by
        simpa [checkRowIn, checkOrdinary, source] using admitted
      have eq : ty = .rational := by
        simpa using (passedGuard (passedGuard checkedLiteral).2).1
      subst ty
      exact ⟨_, source, .rational⟩
  | @ref ef i name site ty source numeric =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      cases found : env.lookup name with
      | none => simp [checkRowIn, checkOrdinary, source, found] at admitted
      | some matched =>
        rcases matched with ⟨declared, mutable⟩
        have checkedRef : (do guard (ty == declared); pure env : Option TypeEnv) =
            some checked := by
          simpa [checkRowIn, checkOrdinary, source, found] using admitted
        have eq : ty = declared := by simpa using (passedGuard checkedRef).1
        subst declared
        exact ⟨_, source, .ref found numeric⟩
  | @negate ef i child arg site ty parens source numeric childRows ih =>
    rcases childRows.located with ⟨operand, located, operandNumeric⟩
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      let checkArg := checkRowIn p sig records fuel env child none insideLoop
      have checkedNeg : (do
          guard (ty == operand.ty)
          let _ ← checkArg
          pure env : Option TypeEnv) = some checked := by
        cases childCheck : checkArg <;>
          simpa [checkRowIn, checkOrdinary, source, located, operandNumeric, List.forIn_cons, Bind.bind, Option.bind,
            checkArg, childCheck] using admitted
      obtain ⟨matched, childChecked⟩ := passedGuard checkedNeg
      have eq : ty = operand.ty := by simpa using matched
      rcases Option.bind_eq_some_iff.mp childChecked with ⟨found, checkedChild, _⟩
      rcases ih checkedChild with ⟨same, fetched, childTyped⟩
      rw [located] at fetched
      cases fetched
      exact ⟨_, source, eq.symm ▸ RationalExpr.WellTyped.negate childTyped operandNumeric⟩
  | @binary ef i l r lhs rhs site ty parens op source numeric lRows rRows leftIH rightIH =>
    rcases lRows.located with ⟨left, lFound, leftNumeric⟩
    rcases rRows.located with ⟨right, rFound, rightNumeric⟩
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      let checkLeft := checkRowIn p sig records fuel env l none insideLoop
      let checkRight := checkRowIn p sig records fuel env r none insideLoop
      have checkedBinary : (do
          let inferred ← arithmeticType op.native left.ty right.ty
          guard (ty == inferred)
          let _ ← checkLeft
          let _ ← checkRight
          pure env : Option TypeEnv) = some checked := by
        cases leftCheck : checkLeft <;> cases rightCheck : checkRight <;> cases op <;>
          simpa [checkRowIn, checkOrdinary, source, RationalOperator.instruction, RationalOperator.native,
            Op.binary, lFound, rFound, List.forIn_cons, Bind.bind, Option.bind,
            checkLeft, checkRight, leftCheck, rightCheck] using admitted
      rcases Option.bind_eq_some_iff.mp checkedBinary with ⟨inferred, rule, rest⟩
      obtain ⟨typeMatch, rest⟩ := passedGuard rest
      have eq : ty = inferred := by simpa using typeMatch
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, checkedLeft, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, checkedRight, _⟩
      rcases leftIH checkedLeft with ⟨sameLeft, fetchedLeft, leftTyped⟩
      rcases rightIH checkedRight with ⟨sameRight, fetchedRight, rightTyped⟩
      rw [lFound] at fetchedLeft
      rw [rFound] at fetchedRight
      cases fetchedLeft
      cases fetchedRight
      subst inferred
      exact ⟨_, source, .binary leftTyped rightTyped leftNumeric rightNumeric rule⟩

/-- The existing static checker and evaluator agree on the result type of
    every indexed expression covered by the numeric projection. -/
theorem checked_numeric_result (witness : RationalRows p evalFuel index expression)
    (source : p[index]? = some row)
    (admitted : checkRowIn p sig records checkFuel env index context insideLoop = some checked)
    (initial : LocalsTyped env before.env)
    (ran : (evalExpr p evalFuel index).run before = some (.ok value, after)) : value.HasType row.ty := by
  rcases witness.checked_typing admitted with ⟨inferred, fetched, typing⟩
  rw [source] at fetched
  cases fetched
  exact rationalRows_result_typed witness typing initial ran

private theorem checkOrdinary_sound (declared expected : Ty) (scope checked : TypeEnv)
    (keys : List Nat) (check : Nat → Option TypeEnv)
    (admitted : checkOrdinary declared expected scope keys check = some checked) :
    declared = expected ∧ ∀ key ∈ keys, ∃ result, check key = some result := by
  unfold checkOrdinary at admitted
  rcases passedGuard admitted with ⟨matched, ran⟩
  refine ⟨by simpa using matched, ?_⟩
  clear admitted matched
  induction keys with
  | nil => simp
  | cons key keys ih =>
    cases found : check key with
    | none => simp [List.forIn_cons, Bind.bind, Option.bind, found] at ran
    | some result =>
      simp [List.forIn_cons, Bind.bind, Option.bind, found] at ran
      intro selected member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨result, found⟩
      · exact ih ran selected inTail

private theorem resolvedChildren (p : Array Row) (keys : List Nat) (rows : List Row)
    (resolved : keys.mapM (fun k => p[k]?) = some rows) :
    rows.length = keys.length ∧ ∀ key ∈ keys, ∃ row, p[key]? = some row ∧ row ∈ rows := by
  induction keys generalizing rows with
  | nil => simp at resolved; subst rows; simp
  | cons key keys ih =>
    rw [List.mapM_cons] at resolved
    rcases Option.bind_eq_some_iff.mp resolved with ⟨row, hrow, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨rest, hrest, answer⟩
    have given : row :: rest = rows := Option.some.inj answer
    subst rows
    rcases ih rest hrest with ⟨count, child⟩
    refine ⟨by simp [count], ?_⟩
    intro k member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨row, hrow, by simp⟩
    · obtain ⟨r, address, present⟩ := child k inTail
      exact ⟨r, address, List.mem_cons_of_mem row present⟩

private theorem Returns.reject : Returns env (ExceptT.lift (invalid : M α)) post := by
  intro before observed after _ ran
  change (none : Option (Except RuntimeError α × VM)) = some (Except.ok observed, after) at ran
  simp at ran


private theorem Returns.afterReject (next : α → CheckedM β) :
    Returns env ((ExceptT.lift (invalid : M α)) >>= next) post := by
  intro before observed after _ ran
  change (none : Option (Except RuntimeError β × VM)) = some (Except.ok observed, after) at ran
  simp at ran

private theorem Returns.option (value : Option α)
    (typed : ∀ result, value = some result → post result) :
    Returns env (checkedOption value) post := by
  cases value with
  | none => exact .reject
  | some value => exact .pure (typed value rfl)

private theorem Returns.ignore (action : CheckedM α) : Returns env action (fun _ => True) :=
  fun _ _ _ _ _ => True.intro

private theorem Returns.mapM {source : List α} (action : α → CheckedM β)
    (noWrite : ∀ index, KeepsLocals (action index))
    (each : ∀ index ∈ source, Returns env (action index) post) :
    Returns env (source.mapM action) (fun values =>
      values.length = source.length ∧ ∀ value ∈ values, post value) := by
  induction source with
  | nil => exact .pure (by simp)
  | cons index rest ih =>
    rw [List.mapM_cons]
    apply Returns.bind (post := fun values : List β => values.length = (index :: rest).length ∧
      ∀ value ∈ values, post value) (noWrite index) (each index (by simp))
    intro value valueTyped
    apply Returns.bind (post := fun values : List β => values.length = (index :: rest).length ∧
      ∀ value ∈ values, post value) (.mapM noWrite rest) (ih fun i hi => each i (by simp [hi]))
    rintro tail ⟨count, typedTail⟩
    apply Returns.pure
    refine ⟨by simp [count], ?_⟩
    intro v inList
    rcases List.mem_cons.mp inList with rfl | inTail
    · exact valueTyped
    · exact typedTail v inTail

private theorem Returns.typedScalar (source : KeepsLocals action)
    (typed : Returns env action (fun v => v.HasType ty)) :
    Returns env (action >>= checkedScalar) (fun value => (Val.scalar value).HasType ty) := by
  refine .bind (next := checkedScalar) (post := fun value => (Val.scalar value).HasType ty)
    source typed ?_
  intro value correct
  cases value
  · exact .pure correct
  all_goals exact .reject

private theorem Returns.lookup (found : env.lookup name = some (ty, writable)) :
    Returns env (do checkedOption ((← get).env.lookup name) : CheckedM Val) (fun v => v.HasType ty) := by
  have readsState : Returns env (get : CheckedM VM) (fun state => LocalsTyped env state.env) := by
    intro before value after aligned ran
    change some (Except.ok (ε := RuntimeError) before, before) = some (Except.ok value, after) at ran
    simp at ran
    exact ran.1 ▸ aligned
  apply Returns.bind (post := fun v : Val => v.HasType ty) .get readsState
  intro state current
  rcases current.lookup found with ⟨v, value, typed⟩
  rw [value]
  exact .pure typed

private theorem Returns.readNumber (found : env.lookup name = some (ty, writable))
    (numeric : ty.isNumber = true) :
    Returns env (readNumeric name) (fun v => v.HasType ty) := by
  intro before v after aligned ran
  rcases readNumeric_respects_binding name before env ty writable aligned found numeric with ⟨q, got, typed⟩
  rw [got] at ran
  simp at ran
  exact ran.1 ▸ typed

private theorem Val.HasType.lengthShape (typed : (Val.scalar value).HasType .length) :
    ∃ q, value = .quantity q metre := by
  cases value
  case quantity q d => exact ⟨q, by simp [(show d = metre from typed)]⟩
  all_goals simp [Val.HasType] at typed

private theorem Returns.arithmetic (site : Span) (operation : Except Code Value)
    (typed : ∀ v, operation = .ok v → (Val.scalar v).HasType ty) :
    Returns env (checkedArithmetic site operation) (fun v => v.HasType ty) := by
  intro before value after _ ran
  rcases checkedArithmetic_success site operation before after value ran with ⟨output, succeeded, rfl⟩
  exact typed output succeeded

private theorem Returns.negate (site : Span) (ty : Ty) (scalar : Value)
    (numeric : ty.isNumber = true) (typed : (Val.scalar scalar).HasType ty) :
    Returns env (evalNumericMinus site scalar) (fun v => v.HasType ty) := by
  rcases typed.numericShape numeric with ⟨q, equality⟩
  simp at equality
  subst scalar
  change Returns env (do
    let (a, _) ← (Pure.pure (q, q) : CheckedM (Rat × Rat))
    checkedArithmetic site (unaryValue .minus (.number a))) (fun v => v.HasType ty)
  have operands : Returns env (Pure.pure (q, q) : CheckedM (Rat × Rat)) (· = (q, q)) := .pure rfl
  apply Returns.bind (post := fun v : Val => v.HasType ty) (.pure _) operands
  rintro _ rfl
  change Returns env (checkedArithmetic site (unaryValue .minus (.number q))) (fun v => v.HasType ty)
  rw [numericMinus_exact]
  apply Returns.arithmetic
  intro v ok
  cases ok
  exact negate_typed q ty numeric typed

private theorem scalarBinary_value_typed (op : BinaryOp) (l r ty : Ty)
    (x y out : Value) (allowed : op ∈ [.add, .sub, .mul, .div, .lt])
    (left : (Val.scalar x).HasType l) (right : (Val.scalar y).HasType r)
    (inferred : arithmeticType op l r = some ty)
    (ran : binaryValue profileLimits op x y = .ok out) : (Val.scalar out).HasType ty := by
  by_cases numeric : l.isNumber = true ∧ r.isNumber = true
  · rcases left.numericShape numeric.1 with ⟨a, aShape⟩
    rcases right.numericShape numeric.2 with ⟨b, bShape⟩
    simp at aShape bShape
    subst x
    subst y
    have go (math : RationalOperator) (same : math.native = op) : (Val.scalar out).HasType ty := by
      rw [← same, numericBinary_exact] at ran
      rw [← same] at inferred
      cases exactRun : math.apply a b with
      | error code => simp [exactRun, Except.map] at ran
      | ok q =>
        simp [exactRun, Except.map] at ran
        subst out
        exact rationalOperator_result_typed math l r ty a b q numeric.1 numeric.2 left right inferred exactRun
    simp at allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl
    · exact go .add rfl
    · exact go .subtract rfl
    · exact go .multiply rfl
    · exact go .divide rfl
    · simp [arithmeticType, numeric.1, numeric.2] at inferred
      subst ty
      have isBoolean : binaryValue profileLimits .lt (.number a) (.number b) =
          .ok (.boolean (decide (a < b))) := rfl
      rw [isBoolean] at ran
      cases ran
      trivial
  · have length : l = .length ∧ r = .length := by
      by_cases both : l = .length ∧ r = .length
      · exact both
      · simp [arithmeticType, numeric, both] at inferred
    rcases length with ⟨rfl, rfl⟩
    rcases left.lengthShape with ⟨a, rfl⟩
    rcases right.lengthShape with ⟨b, rfl⟩
    simp at allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl <;>
      simp [arithmeticType, Ty.isNumber] at inferred
    · subst ty
      have sum : binaryValue profileLimits .add (.quantity a metre) (.quantity b metre) =
          .ok (.quantity (a + b) metre) := by
        simp [binaryValue, affineBinary, numericParts, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [sum] at ran
      cases ran
      rfl
    · subst ty
      have lt : binaryValue profileLimits .lt (.quantity a metre) (.quantity b metre) =
          .ok (.boolean (decide (a < b))) := by
        simp [binaryValue, affineBinary, numericParts, Bind.bind, Except.bind, Pure.pure, Except.pure, comparison]
      rw [lt] at ran
      cases ran
      trivial

private theorem Returns.binary (site : Span) (op : BinaryOp) (l r ty : Ty) (x y : Value)
    (allowed : op ∈ [.add, .sub, .mul, .div, .lt])
    (left : (Val.scalar x).HasType l) (right : (Val.scalar y).HasType r)
    (inferred : arithmeticType op l r = some ty) :
    Returns env (if ty.isNumber then evalNumericBinary site op x y
      else checkedArithmetic site (binaryValue profileLimits op x y)) (fun v => v.HasType ty) := by
  split
  · cases x <;> cases y
    case number.number a b =>
      have operands : Returns env (numberOperands (.number a) (.number b)) (· = (a, b)) := .pure rfl
      apply Returns.bind (post := fun v : Val => v.HasType ty) (.operands _ _) operands
      rintro _ rfl
      exact .arithmetic _ _ fun v ran => scalarBinary_value_typed op l r ty _ _ v allowed left right inferred ran
    all_goals exact Returns.afterReject _
  · exact .arithmetic _ _ fun v ran => scalarBinary_value_typed op l r ty x y v allowed left right inferred ran

private theorem checkBinaryRow (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (scope result : TypeEnv) (fuel index left right : Nat) (candidate first second : Row)
    (context : Option Ty) (insideLoop : Bool) (op : BinaryOp) (parens : Bool)
    (found : p[index]? = some candidate) (keys : candidate.children = [left, right])
    (foundLeft : p[left]? = some first) (foundRight : p[right]? = some second)
    (recognized : candidate.op.binary = some (op, parens))
    (accepted : checkRowIn p sig records (fuel + 1) scope index context insideLoop = some result) :
    op ∈ [.add, .sub, .mul, .div, .lt] ∧
      ∃ ty, arithmeticType op first.ty second.ty = some ty ∧
        checkOrdinary candidate.ty ty scope [left, right] (fun child =>
          checkRowIn p sig records fuel scope child none insideLoop) = some result := by
  cases kind : candidate.op <;> simp [kind, Op.binary] at recognized
  all_goals
    rcases recognized with ⟨native, _⟩
    refine ⟨by simp [← native], ?_⟩
    have binaryCheck : (do
        let ty ← arithmeticType op first.ty second.ty
        checkOrdinary candidate.ty ty scope [left, right] (fun child =>
          checkRowIn p sig records fuel scope child none insideLoop)) = some result := by
      simpa [checkRowIn, found, keys, foundLeft, foundRight, kind, Op.binary, ← native] using accepted
    exact Option.bind_eq_some_iff.mp binaryCheck

private theorem recordResult_typed (name : String) (fields : List String) (values : List Rat)
    (built : buildRecord name fields values = some v) : v.HasType (.record name) := by
  by_cases arity : fields.length = values.length
  · simp [buildRecord, arity] at built
    subst v
    rfl
  · simp [buildRecord, arity] at built

set_option maxHeartbeats 2400000 in
private theorem checkedExpression_returns (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (env : TypeEnv) (evalFuel checkFuel index : Nat) (candidate : Row) (context : Option Ty)
    (insideLoop : Bool) (validated : TypeEnv)
    (located : p[index]? = some candidate)
    (admitted : checkRowIn p sig records checkFuel env index context insideLoop = some validated) :
    Returns env (evalExpr p evalFuel index) (fun v => v.HasType candidate.ty) := by
  induction evalFuel generalizing checkFuel index candidate context validated with
  | zero => exact .reject
  | succ evalFuel ih =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ fuel =>
      have resolved : ∃ rows, candidate.children.mapM (fun k => p[k]?) = some rows := by
        cases found : candidate.children.mapM (fun k => p[k]?) with
        | none => simp [checkRowIn, located, found] at admitted
        | some rows => exact ⟨rows, rfl⟩
      rcases resolved with ⟨kids, mapChildren⟩
      have ⟨childCount, addr⟩ := resolvedChildren p candidate.children kids mapChildren
      simp only [evalExpr, located]
      have gotRow : Returns env (checkedOption (some candidate)) (· = candidate) := .pure rfl
      apply Returns.bind (post := fun v : Val => v.HasType candidate.ty) (.option _) gotRow
      intro current exactRow
      subst current
      apply Returns.afterTick (post := fun v : Val => v.HasType candidate.ty)
      intro _
      split
      · rename_i name opEq keyEq
        cases found : env.lookup name with
        | none => simp [checkRowIn, located, opEq, keyEq, found] at admitted
        | some binding =>
          rcases binding with ⟨ty, writable⟩
          have check : checkOrdinary candidate.ty ty env [] (fun k =>
              checkRowIn p sig records fuel env k none insideLoop) = some validated := by
            simpa [checkRowIn, located, opEq, keyEq, found] using admitted
          have tyIs := (checkOrdinary_sound _ _ _ _ _ _ check).1
          rw [tyIs]
          split
          · exact Returns.readNumber found (by assumption)
          · exact Returns.lookup found
      · rename_i text opEq keyEq
        let expected := if context == some .rational then Ty.rational else Ty.integer
        have check : (do
            guard (decimalToken text false)
            checkOrdinary candidate.ty expected env [] (fun k =>
              checkRowIn p sig records fuel env k none insideLoop)) = some validated := by
          simpa [checkRowIn, located, opEq, keyEq, expected] using admitted
        rcases passedGuard check with ⟨token, children⟩
        have tyIs := (checkOrdinary_sound _ _ _ _ _ _ children).1
        rw [tyIs]
        unfold expected
        split
        · exact .pure True.intro
        · exact .pure (integer_literal_den_one text token)
      · rename_i text opEq keyEq
        have check : (do
            guard (decimalToken text true && (sourceBytes text).contains 46)
            checkOrdinary candidate.ty .rational env [] (fun k =>
              checkRowIn p sig records fuel env k none insideLoop)) = some validated := by
          simpa [checkRowIn, located, opEq, keyEq] using admitted
        rw [(checkOrdinary_sound _ _ _ _ _ _ (passedGuard check).2).1]
        exact .pure True.intro
      · rename_i text u opEq keyEq
        have check : (do
            guard (["m","cm","mm"].contains u)
            checkOrdinary candidate.ty .length env [] (fun k =>
              checkRowIn p sig records fuel env k none insideLoop)) = some validated := by
          simpa [checkRowIn, located, opEq, keyEq] using admitted
        rw [(checkOrdinary_sound _ _ _ _ _ _ (passedGuard check).2).1]
        exact .afterTick fun _ => .pure rfl
      · rename_i opEq
        let keys := candidate.children
        let inspect := fun k => checkRowIn p sig records fuel env k none insideLoop
        have check : (do
            guard ((kids.map Row.ty).all (· == .length))
            checkOrdinary candidate.ty (.array (some kids.length)) env keys inspect) =
            some validated := by
          simpa [checkRowIn, located, opEq, mapChildren, keys, inspect] using admitted
        have accepted := passedGuard check
        rcases checkOrdinary_sound _ _ _ _ _ _ accepted.2 with ⟨result, allChecked⟩
        rw [result]
        have lengths : ∀ k ∈ keys, Returns env (evalExpr p evalFuel k >>= checkedScalar)
            (fun v => (Val.scalar v).HasType .length) := by
          intro k member
          obtain ⟨child, refers, present⟩ := addr k member
          obtain ⟨scope, ok⟩ := allChecked k member
          have dimension : child.ty = .length := by
            have item := List.mem_map_of_mem (f := Row.ty) present
            have items := List.all_eq_true.mp accepted.1
            simpa using items _ item
          have typed := ih fuel k child none scope refers ok
          rw [dimension] at typed
          exact .typedScalar (evalExpr_keeps _ _ _) typed
        have noWrite k : KeepsLocals (evalExpr p evalFuel k >>= checkedScalar) :=
          .bind (evalExpr_keeps _ _ _) .scalar
        apply Returns.bind (post := fun v : Val => v.HasType (.array (some kids.length)))
          (.mapM noWrite keys) (Returns.mapM _ noWrite lengths)
        rintro values ⟨count, typed⟩
        apply Returns.pure
        refine ⟨?_, fun value mem => (typed value mem).lengthShape⟩
        intro k exactSize
        have targetCount : keys.length = kids.length := childCount.symm
        simp at exactSize
        exact count.trans (targetCount.trans exactSize)
      · rename_i name opEq
        let keys := candidate.children
        let inspect := fun k => checkRowIn p sig records fuel env k (some .rational) insideLoop
        have constraint : (do
            guard ((env.lookup name).isNone)
            let fields ← records.lookup name
            guard (kids.length == (fields : List String).length && (kids.map Row.ty).all Ty.isNumber)
            checkOrdinary candidate.ty (.record name) env keys inspect) = some validated := by
          simpa [checkRowIn, located, opEq, mapChildren, keys, inspect] using admitted
        rcases Option.bind_eq_some_iff.mp (passedGuard constraint).2 with ⟨_, _, checkedFields⟩
        rw [(checkOrdinary_sound _ _ _ _ _ _ (passedGuard checkedFields).2).1]
        apply Returns.afterTick (post := fun v : Val => v.HasType (.record name))
        intro _
        apply Returns.bind (post := fun v : Val => v.HasType (.record name))
          (.bind .get fun _ => .option _) (.ignore _)
        intro fields _
        apply Returns.bind (post := fun v : Val => v.HasType (.record name)) (.mapM ?_ _) (.ignore _)
        · intro values _
          exact .option _ fun _ built => recordResult_typed name fields values built
        · intro k
          apply KeepsLocals.bind (.bind (evalExpr_keeps _ _ _) .scalar)
          intro v
          split <;> first | exact .pure _ | exact .reject
      · rename_i bound opEq keyEq
        obtain ⟨child, fetched, _⟩ := addr bound (by simp [keyEq])
        have isInteger : child.ty = .integer := by
          by_cases exactType : child.ty = .integer
          · exact exactType
          · cases typed : child.ty <;> simp_all [checkRowIn]
        have check : checkOrdinary candidate.ty .integerArray env [bound] (fun k =>
            checkRowIn p sig records fuel env k none insideLoop) = some validated := by
          simpa [checkRowIn, located, opEq, keyEq, fetched, isInteger] using admitted
        rw [(checkOrdinary_sound _ _ _ _ _ _ check).1]
        apply Returns.afterTick (post := fun v : Val => v.HasType .integerArray)
        intro _
        apply Returns.bind (post := fun v : Val => v.HasType .integerArray)
          (.bind (evalExpr_keeps _ _ _) .scalar) (.ignore _)
        intro operand _
        cases operand
        case number stop =>
          apply Returns.bind (post := fun v : Val => v.HasType .integerArray) (.option _)
            (Returns.option (checkedRange stop) fun values accepted => checkedRange_typed stop values accepted)
          intro values typed
          exact .pure typed
        all_goals exact .reject
      case h_13 =>
        rename_i parens operand opEq keyEq
        obtain ⟨child, fetched, _⟩ := addr operand (by simp [keyEq])
        have constraint : (do
            guard child.ty.isNumber
            checkOrdinary candidate.ty child.ty env [operand] (fun k =>
              checkRowIn p sig records fuel env k none insideLoop)) = some validated := by
          simpa [checkRowIn, located, opEq, keyEq, fetched] using admitted
        rcases passedGuard constraint with ⟨numeric, check⟩
        rcases checkOrdinary_sound _ _ _ _ _ _ check with ⟨typeEq, accepted⟩
        rcases accepted operand (by simp) with ⟨scope, checkedChild⟩
        rw [typeEq]
        apply Returns.bind (post := fun v : Val => v.HasType child.ty)
          (.bind (evalExpr_keeps _ _ _) .scalar)
          (.typedScalar (evalExpr_keeps _ _ _) (ih fuel operand child none scope fetched checkedChild))
        intro value valueTyped
        exact Returns.negate candidate.site child.ty value numeric valueTyped
      case h_14 => exact .reject
      all_goals
        rename_i _ left right _ keyEq
        obtain ⟨first, foundLeft, _⟩ := addr left (by simp [keyEq])
        obtain ⟨second, foundRight, _⟩ := addr right (by simp [keyEq])
        cases operatorRead : candidate.op.binary with
        | none => exact Returns.afterReject _
        | some pair =>
          rcases pair with ⟨op, parens⟩
          rcases checkBinaryRow p sig records env validated fuel index left right candidate first second
            context insideLoop op parens located keyEq foundLeft foundRight operatorRead admitted with
            ⟨allowed, ty, inference, checkedChildren⟩
          rcases checkOrdinary_sound _ _ _ _ _ _ checkedChildren with ⟨ascribed, allChecked⟩
          obtain ⟨leftEnv, leftCheck⟩ := allChecked left (by simp)
          obtain ⟨rightEnv, rightCheck⟩ := allChecked right (by simp)
          rw [ascribed]
          have gotOperator : Returns env (checkedOption (some (op, parens))) (· = (op, parens)) := .pure rfl
          apply Returns.bind (post := fun v : Val => v.HasType ty) (.option _) gotOperator
          intro selected exactOperator
          subst selected
          apply Returns.bind (post := fun v : Val => v.HasType ty)
            (.bind (evalExpr_keeps _ _ _) .scalar)
            (.typedScalar (evalExpr_keeps _ _ _) (ih fuel left first none leftEnv foundLeft leftCheck))
          intro x xTyped
          apply Returns.bind (post := fun v : Val => v.HasType ty)
            (.bind (evalExpr_keeps _ _ _) .scalar)
            (.typedScalar (evalExpr_keeps _ _ _) (ih fuel right second none rightEnv foundRight rightCheck))
          intro y yTyped
          exact Returns.binary candidate.site op first.ty second.ty ty x y allowed xTyped yTyped inference

/-- Every successfully evaluated worker expression has the type ascribed
    by the existing checker in an aligned local environment. -/
theorem checkedExpression_result (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (types : TypeEnv) (evalFuel checkFuel index : Nat) (candidate : Row) (context : Option Ty)
    (insideLoop : Bool) (validated : TypeEnv) (before after : VM) (value : Val)
    (located : p[index]? = some candidate)
    (admitted : checkRowIn p sig records checkFuel types index context insideLoop = some validated)
    (aligned : LocalsTyped types before.env)
    (ran : (evalExpr p evalFuel index).run before = some (.ok value, after)) :
    value.HasType candidate.ty :=
  checkedExpression_returns p sig records types evalFuel checkFuel index candidate context insideLoop
    validated located admitted before value after aligned ran

/-- The public expression evaluator retains the same result type. -/
theorem checkedExpr_result (p : Array Row) (sig : Signature) (types : TypeEnv)
    (evalFuel checkFuel index : Nat) (candidate : Row) (validated : TypeEnv)
    (before after : VM) (value : Val) (located : p[index]? = some candidate)
    (admitted : checkRow p sig checkFuel types index = some validated)
    (aligned : LocalsTyped types before.env) (ran : expr p evalFuel index before = some (value, after)) :
    value.HasType candidate.ty := by
  cases evaluated : (evalExpr p evalFuel index).run before with
  | none => simp [expr, Bind.bind, StateT.bind, evaluated] at ran
  | some result =>
    rcases result with ⟨outcome, following⟩
    cases outcome with
    | error error => simp [expr, Bind.bind, StateT.bind, evaluated, invalid] at ran
    | ok actual =>
      simp [expr, Bind.bind, StateT.bind, Pure.pure, StateT.pure, evaluated] at ran
      have typed := checkedExpression_result p sig [] types evalFuel checkFuel index candidate none false
        validated before following actual located admitted aligned evaluated
      exact ran.1 ▸ typed

/-- Decode a tree and construct its row-coverage proof together. A binary
    row belongs to this fragment only when its result has a numeric kind. -/
def rationalRowsAt (p : Array Row) :
    (fuel index : Nat) → Option { e : RationalExpr // RationalRows p fuel index e }
  | 0, _ => none
  | fuel + 1, index =>
    let binary (op : RationalOperator) (parens : Bool) (left right : Nat) (site : Span) (type : Ty)
        (source : p[index]? = some ⟨⟨⟨op.instruction parens, [left, right]⟩, site⟩, type⟩) :
        Option { e : RationalExpr // RationalRows p (fuel + 1) index e } := do
      if numeric : type.isNumber then
        let leftTree ← rationalRowsAt p fuel left
        let rightTree ← rationalRowsAt p fuel right
        return ⟨.binary site op leftTree.val rightTree.val,
          .binary source numeric leftTree.property rightTree.property⟩
      else none
    match source : p[index]? with
    | some ⟨⟨⟨.num text, []⟩, _⟩, type⟩ =>
      if numeric : type.isNumber then some ⟨.literal text, .integer source numeric⟩ else none
    | some ⟨⟨⟨.decimal text, []⟩, _⟩, type⟩ =>
      if numeric : type.isNumber then some ⟨.literal text, .decimal source numeric⟩ else none
    | some ⟨⟨⟨.ref name, []⟩, _⟩, type⟩ =>
      if numeric : type.isNumber then some ⟨.ref name, .ref source numeric⟩ else none
    | some ⟨⟨⟨.neg _, [argument]⟩, site⟩, type⟩ => do
      if numeric : type.isNumber then
        let tree ← rationalRowsAt p fuel argument
        return ⟨.negate site tree.val, .negate source numeric tree.property⟩
      else none
    | some ⟨⟨⟨.add parens, [left, right]⟩, site⟩, type⟩ => binary .add parens left right site type source
    | some ⟨⟨⟨.sub parens, [left, right]⟩, site⟩, type⟩ => binary .subtract parens left right site type source
    | some ⟨⟨⟨.mul parens, [left, right]⟩, site⟩, type⟩ => binary .multiply parens left right site type source
    | some ⟨⟨⟨.div parens, [left, right]⟩, site⟩, type⟩ => binary .divide parens left right site type source
    | _ => none

inductive Flow where
  | go | stopLoop | nextLoop | returned (value : Val) | exhausted (site : Span)

def withScope (locals : List (String × Val)) (body : M α) : M α := do
  let n := (← get).env.length
  modify fun s => {s with env := locals ++ s.env}
  let flow ← body
  modify fun s => {s with env := s.env.drop (s.env.length - n)}
  return flow

/-- Drop the bindings introduced by the scope while retaining the body's
    updates to the outer frame and all other VM state. -/
theorem withScope_restores_suffix (locals : List (String × Val)) (body : M α)
    (before after : VM) (result : α) (introduced outer : List (String × Val))
    (executed : body {before with env := locals ++ before.env} = some (result, after))
    (partition : after.env = introduced ++ outer) (length : outer.length = before.env.length) :
    withScope locals body before = some (result, {after with env := outer}) := by
  change (body {before with env := locals ++ before.env}).bind
      (fun (observed, state) =>
        let env := state.env.drop (state.env.length - before.env.length)
        some (observed, {state with env := env})) =
    some (result, {after with env := outer})
  rw [executed]
  simp [partition, ← length]

/-- Once the body's static environment has extended the outer frame, leaving
    the scope restores the outer types even if the body changed their values. -/
theorem withScope_preserves_outer_types (locals : List (String × Val)) (body : M α)
    (types introducedTypes : TypeEnv) (before after : VM) (result : α)
    (initial : LocalsTyped types before.env)
    (executed : body {before with env := locals ++ before.env} = some (result, after))
    (final : LocalsTyped (introducedTypes ++ types) after.env) :
    let outer := after.env.drop introducedTypes.length
    withScope locals body before = some (result, {after with env := outer}) ∧
      LocalsTyped types outer := by
  have restored := final.drop introducedTypes.length
  rw [List.drop_left] at restored
  refine ⟨withScope_restores_suffix locals body before after result
    (after.env.take introducedTypes.length) _ executed
    (List.take_append_drop introducedTypes.length after.env).symm
    (restored.length.symm.trans initial.length), restored⟩

private def checkedScope (locals : List (String × Val)) (body : CheckedM Flow) : CheckedM Flow :=
  ExceptT.mk (withScope locals body.run)

private def Flow.advance (insideLoop : Bool) : Flow → Bool
  | .go => true
  | .nextLoop => insideLoop
  | _ => false

private def Flow.exitLoop : Flow → Flow
  | .stopLoop => .go
  | other => other

/-- A return carries a value of the worker's declared result type. -/
def Flow.ValueTyped (ty : Ty) : Flow → Prop
  | .returned value => value.HasType ty
  | _ => True

def Flow.ReturnTyped (ty : Ty) : Except RuntimeError Flow → Prop
  | .ok flow => flow.ValueTyped ty
  | .error _ => True

/-- A reached block boundary retains the incoming frame and the bindings
    introduced during execution. Normal completion reaches the full checked frame. -/
def BlockTyped (base expected : TypeEnv) (ty : Ty) (result : Except RuntimeError Flow)
    (after : VM) : Prop :=
  ∃ introduced : TypeEnv, LocalsTyped (introduced ++ base) after.env ∧
    (result = .ok .go → introduced ++ base = expected) ∧ Flow.ReturnTyped ty result

private theorem BlockTyped.unchanged (aligned : LocalsTyped types after.env)
    (returned : Flow.ReturnTyped ty result) : BlockTyped types types ty result after :=
  ⟨[], aligned, fun _ => rfl, returned⟩

private def Transition (invariant : VM → Prop) (action : CheckedM α)
    (post : Except RuntimeError α → VM → Prop) : Prop :=
  ∀ before result after, invariant before →
    action.run before = some (result, after) → post result after

private abbrev ChecksTransition (base : TypeEnv) {α : Type} :=
  Transition (α := α) (fun state => LocalsTyped base state.env)

private theorem Transition.pure {α : Type} {value : α}
    {post : Except RuntimeError α → VM → Prop}
    (finish : ∀ before : VM, invariant before → post (.ok value) before) :
    Transition invariant (pure value) post := by
  intro before result after aligned ran
  change some (Except.ok (ε := RuntimeError) value, before) = some (result, after) at ran
  simp only [Option.some.injEq, Prod.mk.injEq] at ran
  rcases ran with ⟨rfl, rfl⟩
  exact finish _ aligned

private theorem Transition.reject :
    Transition invariant (ExceptT.lift invalid : CheckedM α) post := by
  intro before result after _ ran
  change (none : Option (Except RuntimeError α × VM)) = some (result, after) at ran
  simp at ran

private theorem ChecksTransition.pure {α : Type} {value : α}
    {post : Except RuntimeError α → VM → Prop}
    (finish : ∀ before : VM, LocalsTyped base before.env → post (.ok value) before) :
    ChecksTransition base (pure value) post := Transition.pure finish

private theorem ChecksTransition.reject :
    ChecksTransition base (ExceptT.lift invalid : CheckedM α) post := Transition.reject

private theorem ChecksTransition.read (readOnly : KeepsLocals (action : CheckedM α))
    (readValue : Returns base action property)
    (resume : ∀ value, property value → ChecksTransition base (next value : CheckedM β) post)
    (diagnosed : ∀ error after, LocalsTyped base after.env → post (.error error) after) :
    ChecksTransition base (action >>= next) post := by
  intro before result after aligned ran
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at ran
  cases observed : action before with
  | none => simp [observed] at ran
  | some response =>
    rcases response with ⟨outcome, middle⟩
    have middleTyped : LocalsTyped base middle.env := (readOnly.locals observed).symm ▸ aligned
    cases outcome with
    | ok value =>
      simp [observed, ExceptT.bindCont] at ran
      exact resume value (readValue _ _ _ aligned observed) _ _ _ middleTyped ran
    | error error =>
      simp [observed, ExceptT.bindCont, Pure.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact diagnosed _ _ middleTyped

private theorem ChecksTransition.readUnit (readOnly : KeepsLocals (action : CheckedM _root_.Unit))
    (resume : ChecksTransition base next post)
    (diagnosed : ∀ error after, LocalsTyped base after.env → post (.error error) after) :
    ChecksTransition base (action >>= fun _ => next) post :=
  .read (property := fun _ => True) readOnly (fun _ _ _ _ _ => True.intro)
    (fun _ _ => resume) diagnosed

private def FrameResult (invariant : VM → Prop) (property : α → Prop) (result : Except RuntimeError α)
    (after : VM) : Prop :=
  invariant after ∧ match result with
    | .ok value => property value
    | .error _ => True

private theorem Transition.bindFrame (typed : Transition invariant action (FrameResult invariant property))
    (resume : ∀ value, property value → Transition invariant (next value : CheckedM β) post)
    (diagnosed : ∀ error after, invariant after → post (.error error) after) :
    Transition invariant (action >>= next) post := by
  intro before result after aligned ran
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at ran
  cases observed : action before with
  | none => simp [observed] at ran
  | some response =>
    rcases response with ⟨outcome, middle⟩
    obtain ⟨middleTyped, valueTyped⟩ := typed _ _ _ aligned observed
    cases outcome with
    | ok value =>
      simp [observed, ExceptT.bindCont] at ran
      exact resume value valueTyped _ _ _ middleTyped ran
    | error error =>
      simp [observed, ExceptT.bindCont, Pure.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact diagnosed _ _ middleTyped

private theorem FrameResult.raised (aligned : invariant after) :
    FrameResult invariant (property : α → Prop) (.error error) after :=
  ⟨aligned, True.intro⟩

private theorem Transition.throwFrame (error : RuntimeError) :
    Transition invariant (throw error) (FrameResult invariant (property : α → Prop)) := by
  intro before result after aligned ran
  change some (Except.error (α := α) error, before) = some (result, after) at ran
  simp only [Option.some.injEq, Prod.mk.injEq] at ran
  rcases ran with ⟨rfl, rfl⟩
  exact FrameResult.raised aligned

private theorem Transition.catchFrame
    (typed : Transition invariant action (FrameResult invariant property))
    (handle : ∀ error, Transition invariant (handler error) (FrameResult invariant property)) :
    Transition invariant (ExceptT.tryCatch action handler) (FrameResult invariant property) := by
  intro before result after aligned ran
  simp only [ExceptT.tryCatch, ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at ran
  cases observed : action before with
  | none => simp [observed] at ran
  | some response =>
    rcases response with ⟨outcome, middle⟩
    have checked := typed _ _ _ aligned observed
    cases outcome with
    | ok value =>
      simp [observed, Pure.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact checked
    | error error =>
      simp [observed] at ran
      exact handle error _ _ _ checked.1 ran

private abbrev FramedExecution (invariant : VM → Prop) (action : CheckedM α) (property : α → Prop) :=
  Transition invariant action (FrameResult invariant property)

private abbrev ScopedResult (env : TypeEnv) {α : Type} :=
  FrameResult (α := α) (fun state => LocalsTyped env state.env)

private theorem ScopedResult.raised (aligned : LocalsTyped base after.env) :
    ScopedResult base (property : α → Prop) (.error error) after := FrameResult.raised aligned

private theorem ChecksTransition.bindScoped (typed : ChecksTransition base action (ScopedResult base property))
    (resume : ∀ value, property value → ChecksTransition base (next value : CheckedM β) post)
    (diagnosed : ∀ error after, LocalsTyped base after.env → post (.error error) after) :
    ChecksTransition base (action >>= next) post := Transition.bindFrame typed resume diagnosed

private theorem ChecksTransition.throwScoped (error : RuntimeError) :
    ChecksTransition base (throw error) (ScopedResult base (property : α → Prop)) :=
  Transition.throwFrame error

private theorem ChecksTransition.catchScoped
    (typed : ChecksTransition base action (ScopedResult base property))
    (handle : ∀ error, ChecksTransition base (handler error) (ScopedResult base property)) :
    ChecksTransition base (ExceptT.tryCatch action handler) (ScopedResult base property) :=
  Transition.catchFrame typed handle

private theorem ChecksTransition.beforeScoped (readOnly : KeepsLocals (action : CheckedM _root_.Unit))
    (resume : ChecksTransition base next (ScopedResult base property)) :
    ChecksTransition base (action >>= fun _ => next) (ScopedResult base property) :=
  .readUnit readOnly resume fun _ _ aligned => .raised aligned

private theorem KeepsLocals.emit (event : Event) : KeepsLocals (ExceptT.lift (emitEvent event)) := by
  intro before result after ran
  change some (Except.ok (ε := RuntimeError) (), {before with events := before.events ++ [event]}) =
    some (result, after) at ran
  simp at ran
  have same := congrArg VM.context ran.2.symm
  exact same

private theorem KeepsLocals.require (ok : Bool) : KeepsLocals (requireChecked ok) := by
  cases ok
  · exact .reject
  · exact .pure ()

private theorem FramedExecution.pure {α : Type} {value : α} {property : α → Prop}
    (typed : property value) : FramedExecution invariant (pure value) property :=
  Transition.pure fun _ aligned => ⟨aligned, typed⟩

private theorem FramedExecution.bind
    (head : FramedExecution invariant action property)
    (rest : ∀ value, property value → FramedExecution invariant (next value : CheckedM β) output) :
    FramedExecution invariant (action >>= next) output :=
  Transition.bindFrame head rest fun _ _ aligned => FrameResult.raised aligned

private theorem FramedExecution.option (option : Option α)
    (typed : ∀ val, option = some val → property val) :
    FramedExecution invariant (checkedOption option) property := by
  cases option with
  | none => exact Transition.reject
  | some value => exact .pure (typed value rfl)

private abbrev SchemaExecution (schemas : RecordSchemas) {α : Type} :=
  FramedExecution (α := α) (FrameSchemas schemas)

private theorem SchemaExecution.read {α : Type} {action : CheckedM α} {property : α → Prop}
    (noWrite : KeepsLocals action)
    (checked : ∀ before value after, FrameSchemas schemas before →
      action.run before = some (.ok value, after) → property value) :
    SchemaExecution schemas action property := by
  intro before result after initial ran
  have frame : FrameSchemas schemas after := by
    simpa only [FrameSchemas, noWrite.locals ran, noWrite.schemas ran] using initial
  cases result with
  | ok value => exact ⟨frame, checked _ _ _ initial ran⟩
  | error => exact ⟨frame, True.intro⟩

private theorem SchemaExecution.ignore (noWrite : KeepsLocals action) :
    SchemaExecution schemas action (fun _ => True) :=
  .read noWrite fun _ _ _ _ _ => True.intro

private theorem SchemaExecution.before (noWrite : KeepsLocals (action : CheckedM _root_.Unit))
    (next : SchemaExecution schemas rest property) :
    SchemaExecution schemas (action >>= fun _ => rest) property :=
  FramedExecution.bind (SchemaExecution.ignore noWrite) fun _ _ => next

private theorem SchemaExecution.inspect : SchemaExecution schemas (get : CheckedM VM) (FrameSchemas schemas) := by
  apply SchemaExecution.read .get
  intro before value after frame ran
  change some (Except.ok (ε := RuntimeError) before, before) = some (.ok value, after) at ran
  simp at ran
  exact ran.1 ▸ frame

private theorem FrameSchemas.lookup (frame : FrameSchemas schemas state)
    (found : state.env.lookup name = some value) : value.MatchesSchemas schemas := by
  obtain ⟨preceding, suffix, env, _⟩ := List.lookup_eq_some_iff.mp found
  exact frame.2 (name, value) (by rw [env]; simp)

private theorem SchemaExecution.readNumeric (name : String) :
    SchemaExecution schemas (readNumeric name) (Val.MatchesSchemas schemas) := by
  apply SchemaExecution.read (.readNumeric name)
  intro before value after frame ran
  change (match before.env.lookup name with
    | some (.scalar (.number q)) => some (Except.ok (ε := RuntimeError) (Val.scalar (.number q)), before)
    | _ => none) = some (.ok value, after) at ran
  split at ran
  · simp at ran
    rw [← ran.1]
    trivial
  · contradiction

private theorem SchemaExecution.arithmetic (site : Span) (result : Except Code Value) :
    SchemaExecution schemas (checkedArithmetic site result) (Val.MatchesSchemas schemas) := by
  apply SchemaExecution.read (.arithmetic site result)
  intro before value after frame ran
  obtain ⟨field, _, rfl⟩ := checkedArithmetic_success site result before after value ran
  trivial

private theorem SchemaExecution.numericBinary (site : Span) (operator : BinaryOp) (left right : Value) :
    SchemaExecution schemas (evalNumericBinary site operator left right) (Val.MatchesSchemas schemas) := by
  unfold evalNumericBinary
  apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (.operands _ _))
  rintro ⟨a, b⟩ _
  exact SchemaExecution.arithmetic _ _

private theorem SchemaExecution.numericMinus (site : Span) (value : Value) :
    SchemaExecution schemas (evalNumericMinus site value) (Val.MatchesSchemas schemas) := by
  unfold evalNumericMinus
  apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (.operands _ _))
  rintro ⟨a, _⟩ _
  exact SchemaExecution.arithmetic _ _

/-- Reading an expression preserves the schema table and every local record
    payload. Constructed records use the table captured at the expression's entry. -/
theorem evalExpr_matches_schemas (p : Array Row) (fuel index : Nat) (schemas : RecordSchemas) :
    SchemaExecution schemas (evalExpr p fuel index) (Val.MatchesSchemas schemas) := by
  cases fuel with
  | zero => exact Transition.reject
  | succ fuel =>
    rw [evalExpr]
    apply FramedExecution.bind (output := Val.MatchesSchemas schemas)
      (SchemaExecution.ignore (.option _))
    intro row _
    apply SchemaExecution.before (property := Val.MatchesSchemas schemas) .tick_run
    have child key : KeepsLocals (evalExpr p fuel key >>= checkedScalar) :=
      .bind (evalExpr_keeps _ _ _) .scalar
    split
    · split
      · exact SchemaExecution.readNumeric _
      · apply FramedExecution.bind (output := Val.MatchesSchemas schemas) SchemaExecution.inspect
        intro state frame
        exact .option _ fun _ found => frame.lookup found
    · exact FramedExecution.pure True.intro
    · exact FramedExecution.pure True.intro
    · exact SchemaExecution.before .tick_run (.pure True.intro)
    · exact FramedExecution.bind (output := Val.MatchesSchemas schemas)
        (SchemaExecution.ignore (.mapM child _)) fun _ _ => .pure True.intro
    · apply SchemaExecution.before (property := Val.MatchesSchemas schemas) .tick_run
      next name keys =>
        have labels : SchemaExecution schemas
            (do let state ← get; checkedOption (state.records.lookup name))
            (fun fields => schemas.lookup name = some fields) := by
          apply FramedExecution.bind (output := fun fields => schemas.lookup name = some fields)
            SchemaExecution.inspect
          intro state frame
          exact .option _ fun _ found => by simpa only [frame.1] using found
        apply FramedExecution.bind (output := Val.MatchesSchemas schemas) labels
        intro fields declared
        apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (.mapM ?_ _))
        · intro values _
          exact .option _ fun _ built => buildRecord_matches_schema name fields values schemas declared built
        · intro key
          apply KeepsLocals.bind (child key)
          intro value
          split <;> first | exact .pure _ | exact .reject
    · apply SchemaExecution.before (property := Val.MatchesSchemas schemas) .tick_run
      apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (child _))
      intro value _
      unfold rangeFromScalar
      split
      · exact FramedExecution.bind (output := Val.MatchesSchemas schemas)
          (SchemaExecution.ignore (.option _)) fun _ _ => .pure True.intro
      · exact Transition.reject
    all_goals first
      | exact Transition.reject
      | exact FramedExecution.bind (output := Val.MatchesSchemas schemas)
          (SchemaExecution.ignore (child _)) fun val _ => SchemaExecution.numericMinus _ val
      | apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (.option _))
        rintro ⟨operator, _⟩ _
        apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (child _))
        intro left _
        apply FramedExecution.bind (output := Val.MatchesSchemas schemas) (SchemaExecution.ignore (child _))
        intro right _
        split <;> first | exact SchemaExecution.numericBinary _ _ _ _ | exact SchemaExecution.arithmetic _ _

private theorem checkedScope_typed (locals : List (String × Val)) (body : CheckedM Flow)
    (initial : LocalsTyped front locals)
    (executes : ChecksTransition (front ++ base) body (BlockTyped (front ++ base) expected ty)) :
    ChecksTransition base (checkedScope locals body)
      (fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result) := by
  intro before result after aligned ran
  change withScope locals body.run before = some (result, after) at ran
  cases executed : body.run {before with env := locals ++ before.env} with
  | none =>
    change (body.run {before with env := locals ++ before.env}).bind _ = some (result, after) at ran
    simp [executed] at ran
  | some response =>
    rcases response with ⟨observed, middle⟩
    obtain ⟨introduced, typed, _, returned⟩ := executes _ _ _ (initial.append aligned) executed
    rw [← List.append_assoc] at typed
    obtain ⟨restored, outerTyped⟩ :=
      withScope_preserves_outer_types locals body.run base (introduced ++ front)
        before middle observed aligned executed typed
    rw [restored] at ran
    simp only [Option.some.injEq, Prod.mk.injEq] at ran
    rcases ran with ⟨rfl, rfl⟩
    exact ⟨outerTyped, returned⟩

/-- Execute exactly the continuing prefix, or stop at a flow value,
    diagnosed error, or checker rejection. -/
private def runSequence (insideLoop : Bool) (step : α → CheckedM Flow) :
    List α → VM → Option (Except RuntimeError Flow × VM)
  | [], before => some (.ok .go, before)
  | index :: remaining, before =>
    match (step index).run before with
    | none => none
    | some (.error error, after) => some (.error error, after)
    | some (.ok flow, after) =>
      if flow.advance insideLoop then runSequence insideLoop step remaining after
      else some (.ok flow, after)

/-- Declarative sequencing retains the last reached state. A stopped or
    diagnosed step has no premise about the unevaluated suffix. -/
private inductive SequenceRun (insideLoop : Bool) (step : α → CheckedM Flow) :
    List α → VM → Except RuntimeError Flow → VM → Prop where
  | done (state : VM) : SequenceRun insideLoop step [] state (.ok .go) state
  | advance {index remaining before middle flow result after}
      (executed : (step index).run before = some (.ok flow, middle))
      (continues : flow.advance insideLoop = true)
      (tail : SequenceRun insideLoop step remaining middle result after) :
      SequenceRun insideLoop step (index :: remaining) before result after
  | stop {index remaining before after flow}
      (executed : (step index).run before = some (.ok flow, after))
      (terminal : flow.advance insideLoop = false) :
      SequenceRun insideLoop step (index :: remaining) before (.ok flow) after
  | diagnose {index remaining before after error}
      (executed : (step index).run before = some (.error error, after)) :
      SequenceRun insideLoop step (index :: remaining) before (.error error) after

theorem runSequence_exact (insideLoop : Bool) (step : α → CheckedM Flow)
    (indices : List α) (before after : VM) (result : Except RuntimeError Flow) :
    runSequence insideLoop step indices before = some (result, after) ↔
      SequenceRun insideLoop step indices before result after := by
  constructor
  · induction indices generalizing before after result with
    | nil =>
      intro checked
      simp [runSequence] at checked
      rcases checked with ⟨rfl, rfl⟩
      exact .done _
    | cons index remaining ih =>
      intro checked
      cases executed : (step index).run before with
      | none => simp [runSequence, executed] at checked
      | some transition =>
        rcases transition with ⟨observed, following⟩
        cases observed with
        | error error =>
          simp [runSequence, executed] at checked
          rcases checked with ⟨rfl, rfl⟩
          exact .diagnose executed
        | ok flow =>
          cases continues : flow.advance insideLoop with
          | false =>
            simp [runSequence, executed, continues] at checked
            rcases checked with ⟨rfl, rfl⟩
            exact .stop executed continues
          | true =>
            simp [runSequence, executed, continues] at checked
            exact .advance executed continues (ih _ _ _ checked)
  · intro observed
    induction observed with
    | done => rfl
    | advance executed continues _ ih => simp [runSequence, executed, continues, ih]
    | stop executed terminal => simp [runSequence, executed, terminal]
    | diagnose executed => simp [runSequence, executed]

theorem runSequence_preserves (insideLoop : Bool) (step : α → CheckedM Flow) (invariant : VM → Prop)
    (stepPreserves : ∀ index before result after, invariant before →
      (step index).run before = some (result, after) → invariant after)
    (indices : List α) (before after : VM) (result : Except RuntimeError Flow)
    (initial : invariant before) (ran : runSequence insideLoop step indices before = some (result, after)) :
    invariant after := by
  have observed := (runSequence_exact insideLoop step indices before after result).mp ran
  clear ran
  induction observed with
  | done => exact initial
  | advance executed _ _ ih => exact ih (stepPreserves _ _ _ _ initial executed)
  | stop executed _ | diagnose executed => exact stepPreserves _ _ _ _ initial executed

private theorem runSequence_typed_scope (insideLoop : Bool) (step : α → CheckedM Flow)
    (indices : List α)
    (stepTyped : ∀ index ∈ indices, ChecksTransition base (step index)
      (fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)) :
    ChecksTransition base (ExceptT.mk (runSequence insideLoop step indices))
      (fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result) := by
  intro before result after aligned ran
  have executed := (runSequence_exact insideLoop step indices before after result).mp ran
  clear ran
  induction executed with
  | done => exact ⟨aligned, True.intro⟩
  | advance head _ _ ih =>
    exact ih (fun index member => stepTyped index (List.mem_cons_of_mem _ member))
      (stepTyped _ List.mem_cons_self _ _ _ aligned head).1
  | stop head _ | diagnose head =>
    exact stepTyped _ List.mem_cons_self _ _ _ aligned head

private theorem runSequence_typed_block (check : TypeEnv → Nat → Option TypeEnv)
    (step : Nat → CheckedM Flow) (indices : List Nat)
    (stepTyped : ∀ scope index checked, check scope index = some checked →
      ChecksTransition scope (step index) (BlockTyped scope checked ty))
    (admitted : indices.foldlM check base = some expected) :
    ChecksTransition base (ExceptT.mk (runSequence false step indices))
      (BlockTyped base expected ty) := by
  intro before result after aligned ran
  have executed := (runSequence_exact false step indices before after result).mp ran
  clear ran
  induction executed generalizing base expected with
  | done =>
    simp at admitted
    subst expected
    exact .unchanged aligned True.intro
  | @advance index remaining _ _ flow result _ head advances _ ih =>
    have normal : flow = .go := by cases flow <;> simp_all [Flow.advance]
    subst flow
    cases checked : check base index with
    | none => simp [List.foldlM_cons, checked] at admitted
    | some following =>
      have rest : remaining.foldlM check following = some expected := by
        simpa [List.foldlM_cons, checked] using admitted
      obtain ⟨front, typed, final, _⟩ := stepTyped _ _ _ checked _ _ _ aligned head
      have followingEq := final rfl
      obtain ⟨tail, tailTyped, tailFinal, returned⟩ := ih rest (followingEq ▸ typed)
      subst following
      exact ⟨tail ++ front, by simpa only [List.append_assoc] using tailTyped,
        fun normal => by simpa only [List.append_assoc] using tailFinal normal, returned⟩
  | @stop index _ _ _ flow head terminal =>
    cases checked : check base index with
    | none => simp [List.foldlM_cons, checked] at admitted
    | some following =>
      obtain ⟨front, typed, _, returned⟩ := stepTyped _ _ _ checked _ _ _ aligned head
      refine ⟨front, typed, ?_, returned⟩
      intro normal
      cases normal
      simp [Flow.advance] at terminal
  | @diagnose index _ _ _ _ head =>
    cases checked : check base index with
    | none => simp [List.foldlM_cons, checked] at admitted
    | some following =>
      obtain ⟨front, typed, _, returned⟩ := stepTyped _ _ _ checked _ _ _ aligned head
      exact ⟨front, typed, by simp, returned⟩

private theorem runSequence_append_completed (insideLoop : Bool) (step : α → CheckedM Flow)
    (completed remaining : List α) (before boundary : VM)
    (ran : runSequence insideLoop step completed before = some (.ok .go, boundary)) :
    runSequence insideLoop step (completed ++ remaining) before =
      runSequence insideLoop step remaining boundary := by
  induction completed generalizing before boundary with
  | nil =>
    simp [runSequence] at ran
    simp [ran]
  | cons index completed ih =>
    cases executed : (step index).run before with
    | none => simp [runSequence, executed] at ran
    | some transition =>
      rcases transition with ⟨observed, middle⟩
      cases observed with
      | error error => simp [runSequence, executed] at ran
      | ok flow =>
        cases continues : flow.advance insideLoop with
        | true =>
          simp [runSequence, executed, continues] at ran ⊢
          exact ih _ _ ran
        | false =>
          simp [runSequence, executed, continues] at ran
          have impossible : flow = .go := ran.1
          subst flow
          simp [Flow.advance] at continues

theorem runSequence_terminal_after_prefix (insideLoop : Bool) (step : α → CheckedM Flow)
    (completed remaining : List α) (index : α) (before boundary after : VM) (flow : Flow)
    (ran : runSequence insideLoop step completed before = some (.ok .go, boundary))
    (stopped : (step index).run boundary = some (.ok flow, after))
    (terminal : flow.advance insideLoop = false) :
    runSequence insideLoop step (completed ++ index :: remaining) before = some (.ok flow, after) := by
  rw [runSequence_append_completed insideLoop step completed (index :: remaining) before boundary ran]
  simp [runSequence, stopped, terminal]

theorem runSequence_diagnostic_after_prefix (insideLoop : Bool) (step : α → CheckedM Flow)
    (completed remaining : List α) (index : α) (before boundary after : VM) (error : RuntimeError)
    (ran : runSequence insideLoop step completed before = some (.ok .go, boundary))
    (failed : (step index).run boundary = some (.error error, after)) :
    runSequence insideLoop step (completed ++ index :: remaining) before = some (.error error, after) := by
  rw [runSequence_append_completed insideLoop step completed (index :: remaining) before boundary ran]
  simp [runSequence, failed]

theorem runSequence_rejection_after_prefix (insideLoop : Bool) (step : α → CheckedM Flow)
    (completed remaining : List α) (index : α) (before boundary : VM)
    (ran : runSequence insideLoop step completed before = some (.ok .go, boundary))
    (rejected : (step index).run boundary = none) :
    runSequence insideLoop step (completed ++ index :: remaining) before = none := by
  rw [runSequence_append_completed insideLoop step completed (index :: remaining) before boundary ran]
  simp [runSequence, rejected]

/-- Update the nearest binding and preserve every other binding and order. -/
def assignLocal (name : String) (value : Val) : List (String × Val) → Option (List (String × Val))
  | [] => none
  | (key, previous) :: remaining =>
    if key = name then some ((key, value) :: remaining)
    else (assignLocal name value remaining).map ((key, previous) :: ·)

theorem assignLocal_nearest (name : String) (value : Val)
    (before after : List (String × Val)) (written : assignLocal name value before = some after) :
    ∃ preceding previous remaining,
      name ∉ preceding.map Prod.fst ∧ before = preceding ++ (name, previous) :: remaining ∧
        after = preceding ++ (name, value) :: remaining := by
  induction before generalizing after with
  | nil => simp [assignLocal] at written
  | cons first remaining ih =>
    rcases first with ⟨key, previous⟩
    by_cases same : key = name
    · subst key
      simp [assignLocal] at written
      subst after
      exact ⟨[], previous, remaining, by simp, rfl, rfl⟩
    · cases found : assignLocal name value remaining with
      | none => simp [assignLocal, same, found] at written
      | some updated =>
        simp [assignLocal, same, found] at written
        subst after
        rcases ih _ found with ⟨preceding, old, tail, different, beforeEq, afterEq⟩
        refine ⟨(key, previous) :: preceding, old, tail, ?_, ?_, ?_⟩
        · simpa [same, Ne.symm same] using different
        · simp [beforeEq]
        · simp [afterEq]

theorem assignLocal_keeps_names (name : String) (value : Val)
    (before after : List (String × Val)) (written : assignLocal name value before = some after) :
    after.map Prod.fst = before.map Prod.fst := by
  rcases assignLocal_nearest name value before after written with ⟨ahead, old, tail, _, in₁, in₂⟩
  simp [in₁, in₂]

theorem LocalsTyped.assign (aligned : LocalsTyped types values)
    (found : types.lookup name = some (ty, mutable)) (typed : value.HasType ty) :
    ∃ updated, assignLocal name value values = some updated ∧ LocalsTyped types updated := by
  induction aligned with
  | nil => simp at found
  | @cons key current writable previous types values previousTyped _ ih =>
    by_cases same : name = key
    · subst key
      simp at found
      refine ⟨(name, value) :: values, by simp [assignLocal], .cons ?_ ‹_›⟩
      exact found.1.symm ▸ typed
    · have tailTarget : types.lookup name = some (ty, mutable) := by
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using found
      rcases ih tailTarget with ⟨updated, written, aligned⟩
      exact ⟨(key, previous) :: updated, by simp [assignLocal, Ne.symm same, written],
        .cons previousTyped aligned⟩

private def storeLocal (name : String) (value : Val) : CheckedM _root_.Unit :=
  ExceptT.mk fun before =>
    (assignLocal name value before.env).map fun env => (.ok (), {before with env := env})

/-- The exact store used by worker statements preserves the static environment
    whenever the checker admits the assignment and the RHS has its checked type. -/
theorem storeLocal_preserves_types (name : String) (value : Val) (before : VM) (types : TypeEnv)
    (actual declared : Ty) (initial : LocalsTyped types before.env)
    (allowed : assignmentTarget types name actual = some declared) (typed : value.HasType actual) :
    ∃ env, (storeLocal name value).run before = some (.ok (), {before with env := env}) ∧
      LocalsTyped types env := by
  rcases (assignmentTarget_exact types name actual declared).mp allowed with ⟨found, compatible⟩
  rcases initial.assign found (typed.of_accepts value actual declared compatible) with ⟨env, written, updated⟩
  refine ⟨env, ?_, updated⟩
  change (assignLocal name value before.env).map
    (fun env => (Except.ok (ε := RuntimeError) (), {before with env := env})) =
    some (Except.ok (), {before with env := env})
  simp only [written, Option.map_some]

private def evalAssignment (p : Array Row) (name : String) (rhs : Nat) : CheckedM Flow := do
  storeLocal name (← evalExpr p 32 rhs)
  return .go

/-- Evaluating the RHS preserves the incoming bindings. The checked store
    then preserves those types using the RHS's static type and the target lookup. -/
theorem evalAssignment_preserves_types (p : Array Row) (name : String) (rhs : Nat)
    (before evaluated : VM) (types : TypeEnv) (value : Val) (actual declared : Ty)
    (initial : LocalsTyped types before.env)
    (admitted : assignmentTarget types name actual = some declared) (typed : value.HasType actual)
    (rhsRun : (evalExpr p 32 rhs).run before = some (.ok value, evaluated)) :
    ∃ env, (evalAssignment p name rhs).run before = some (.ok .go, {evaluated with env := env}) ∧
      LocalsTyped types env := by
  have aligned : LocalsTyped types evaluated.env :=
    (evalExpr_preserves_locals p 32 rhs before evaluated (.ok value) rhsRun).symm ▸ initial
  rcases storeLocal_preserves_types name value evaluated types actual declared aligned admitted typed with
    ⟨env, storeRun, final⟩
  refine ⟨env, ?_, final⟩
  have read : evalExpr p 32 rhs before = some (.ok value, evaluated) := rhsRun
  have store : storeLocal name value evaluated = some (.ok (), {evaluated with env := env}) := storeRun
  simp [evalAssignment, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
    StateT.bind, read, store, Pure.pure, StateT.pure, ExceptT.pure]

private theorem checkSingleton_sound (statementTy : Ty) (scope checked : TypeEnv) (child : Nat)
    (check : Nat → Option TypeEnv)
    (admitted : checkOrdinary statementTy .stmt scope [child] check = some checked) :
    statementTy = .stmt ∧ checked = scope ∧ ∃ result, check child = some result := by
  obtain ⟨typeEq, children⟩ := checkOrdinary_sound statementTy .stmt scope checked [child] check admitted
  obtain ⟨result, childRun⟩ := children child (by simp)
  refine ⟨typeEq, ?_, result, childRun⟩
  simpa [checkOrdinary, typeEq, childRun, List.forIn_cons, guard,
    Bind.bind, Option.bind, failure, Alternative.failure, eq_comm] using admitted

private theorem checkedAssignment_rhs (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (env : TypeEnv) (checkFuel index rhs : Nat) (site : Span) (name : String) (valueRow : Row)
    (context : Option Ty) (insideLoop : Bool) (checked : TypeEnv)
    {statementTy : Ty} (source : p[index]? = some ⟨⟨⟨.assign name, [rhs]⟩, site⟩, statementTy⟩)
    (argument : p[rhs]? = some valueRow)
    (admitted : checkRowIn p sig records (checkFuel + 1) env index context insideLoop = some checked) :
    checked = env ∧ ∃ declared result,
      assignmentTarget env name valueRow.ty = some declared ∧
        checkRowIn p sig records checkFuel env rhs (some declared) insideLoop = some result := by
  cases target : assignmentTarget env name valueRow.ty with
  | none => simp [checkRowIn, source, argument, target] at admitted
  | some declared =>
    have statement : checkOrdinary statementTy .stmt env [rhs]
        (fun k => checkRowIn p sig records checkFuel env k (some declared) insideLoop) = some checked := by
      simpa [checkRowIn, source, argument, target] using admitted
    obtain ⟨_, scopeEq, result, accepted⟩ := checkSingleton_sound _ _ _ _ _ statement
    exact ⟨scopeEq, declared, result, rfl, accepted⟩

/-- For a checked assignment with a numeric expression witness, successful RHS
    evaluation supplies the input to the typed store without a separate result hypothesis. -/
theorem evalAssignment_checked_numeric_preserves (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (types : TypeEnv) (fuel index rhs : Nat) (site : Span) (name : String) (valueRow : Row)
    (context : Option Ty) (insideLoop : Bool) (checked : TypeEnv)
    (source : p[index]? = some ⟨⟨⟨.assign name, [rhs]⟩, site⟩, .stmt⟩)
    (argument : p[rhs]? = some valueRow)
    (admitted : checkRowIn p sig records (fuel + 1) types index context insideLoop = some checked)
    (witness : RationalRows p 32 rhs expression) (before evaluated : VM) (value : Val)
    (initial : LocalsTyped types before.env)
    (rhsRun : (evalExpr p 32 rhs).run before = some (.ok value, evaluated)) :
    ∃ env, (evalAssignment p name rhs).run before = some (.ok .go, {evaluated with env := env}) ∧
      LocalsTyped types env := by
  rcases checkedAssignment_rhs p sig records types fuel index rhs site name valueRow context insideLoop
    checked source argument admitted with ⟨_, declared, _, target, rhsChecked⟩
  have typed := checked_numeric_result witness argument rhsChecked initial rhsRun
  exact evalAssignment_preserves_types p name rhs before evaluated types value valueRow.ty declared
    initial target typed rhsRun

/-- A checked assignment with a successfully evaluated RHS preserves
    typing for every expression admitted by the worker checker. -/
theorem evalAssignment_checked_preserves (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (types : TypeEnv) (fuel index rhs : Nat) (site : Span) (name : String) (valueRow : Row)
    (context : Option Ty) (insideLoop : Bool) (checked : TypeEnv)
    (source : p[index]? = some ⟨⟨⟨.assign name, [rhs]⟩, site⟩, .stmt⟩)
    (argument : p[rhs]? = some valueRow)
    (admitted : checkRowIn p sig records (fuel + 1) types index context insideLoop = some checked)
    (before evaluated : VM) (value : Val) (initial : LocalsTyped types before.env)
    (rhsRun : (evalExpr p 32 rhs).run before = some (.ok value, evaluated)) :
    ∃ env, (evalAssignment p name rhs).run before = some (.ok .go, {evaluated with env := env}) ∧
      LocalsTyped types env := by
  rcases checkedAssignment_rhs p sig records types fuel index rhs site name valueRow context insideLoop
    checked source argument admitted with ⟨_, declared, validated, target, rhsChecked⟩
  have typed := checkedExpression_result p sig records types 32 fuel rhs valueRow (some declared)
    insideLoop validated before evaluated value argument rhsChecked initial rhsRun
  exact evalAssignment_preserves_types p name rhs before evaluated types value valueRow.ty declared
    initial target typed rhsRun

private def declareLocal (name : String) (value : Val) : CheckedM Flow := do
  modify fun state => {state with env := (name, value) :: state.env}
  return .go

private def evalDeclaration (p : Array Row) (name : String) (rhs : Nat) : CheckedM Flow :=
  evalExpr p 32 rhs >>= declareLocal name

private theorem checkedDeclaration_rhs (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index rhs : Nat) (site : Span) (op : Op)
    (name : String) (statementTy : Ty) (valueRow : Row) (context : Option Ty) (insideLoop : Bool)
    (source : p[index]? = some ⟨⟨⟨op, [rhs]⟩, site⟩, statementTy⟩)
    (argument : p[rhs]? = some valueRow)
    (kind : op = .varDecl name ∨ op = .varRational name ∨ op = .letDecl name)
    (admitted : checkRowIn p sig records (fuel + 1) base index context insideLoop = some checked) :
    ∃ declared mutable expected validated,
      checked = (name, declared, mutable) :: base ∧ declared.accepts valueRow.ty = true ∧
      checkRowIn p sig records fuel base rhs expected insideLoop = some validated := by
  have declaredScope (ty : Ty) (writable : Bool) (expected : Option Ty)
      (expressionTy : ty.accepts valueRow.ty = true)
      (statement : (do
        let _ ← checkOrdinary statementTy .stmt base [rhs]
          (fun k => checkRowIn p sig records fuel base k expected insideLoop)
        some ((name, ty, writable) :: base)) = some checked) :
      ∃ declared mutable expected validated,
        checked = (name, declared, mutable) :: base ∧ declared.accepts valueRow.ty = true ∧
        checkRowIn p sig records fuel base rhs expected insideLoop = some validated := by
    obtain ⟨_, didCheck, same⟩ := Option.bind_eq_some_iff.mp statement
    obtain ⟨_, _, validated, accepted⟩ := checkSingleton_sound _ _ _ _ _ didCheck
    exact ⟨ty, writable, expected, validated, (Option.some.inj same).symm, expressionTy, accepted⟩
  rcases kind with rfl | rfl | rfl
  · apply declaredScope valueRow.ty true none (by simp [Ty.accepts])
    simpa [checkRowIn, source, argument] using admitted
  · have statement : (do
        guard (Ty.rational.accepts valueRow.ty)
        let _ ← checkOrdinary statementTy .stmt base [rhs]
          (fun k => checkRowIn p sig records fuel base k (some .rational) insideLoop)
        some ((name, Ty.rational, true) :: base)) = some checked := by
      simpa [checkRowIn, source, argument] using admitted
    obtain ⟨accepts, rest⟩ := passedGuard statement
    exact declaredScope .rational true (some .rational) accepts rest
  · apply declaredScope valueRow.ty false none (by simp [Ty.accepts])
    simpa [checkRowIn, source, argument] using admitted

private theorem BlockTyped.diagnosed (aligned : LocalsTyped base after.env) :
    BlockTyped base expected ty (.error error) after :=
  ⟨[], aligned, by simp, True.intro⟩

private theorem evalDeclaration_checked_typed (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base : TypeEnv) (fuel rhs : Nat) (name : String) (declared : Ty) (mutable : Bool)
    (valueRow : Row) (expected : Option Ty) (insideLoop : Bool) (validated : TypeEnv)
    (argument : p[rhs]? = some valueRow) (accepts : declared.accepts valueRow.ty = true)
    (admitted : checkRowIn p sig records fuel base rhs expected insideLoop = some validated) :
    ChecksTransition base (evalDeclaration p name rhs)
      (BlockTyped base ((name, declared, mutable) :: base) sig.result) := by
  unfold evalDeclaration
  apply ChecksTransition.read (post := BlockTyped base ((name, declared, mutable) :: base) sig.result)
    (evalExpr_keeps p 32 rhs) (checkedExpression_returns p sig records base 32 fuel rhs valueRow expected insideLoop validated argument admitted)
  · intro value typed before result after aligned ran
    change some (Except.ok (ε := RuntimeError) Flow.go, {before with env := (name, value) :: before.env}) =
      some (result, after) at ran
    simp only [Option.some.injEq, Prod.mk.injEq] at ran
    rcases ran with ⟨rfl, rfl⟩
    exact ⟨[(name, declared, mutable)], .cons (typed.of_accepts _ _ _ accepts) aligned,
      fun _ => rfl, True.intro⟩
  · intro _ _ aligned
    exact .diagnosed aligned

private theorem checkedReturn_rhs (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index rhs : Nat) (site : Span) (statementTy : Ty)
    (valueRow : Row) (context : Option Ty) (insideLoop : Bool)
    (source : p[index]? = some ⟨⟨⟨.ret, [rhs]⟩, site⟩, statementTy⟩)
    (argument : p[rhs]? = some valueRow)
    (admitted : checkRowIn p sig records (fuel + 1) base index context insideLoop = some checked) :
    checked = base ∧ sig.result.accepts valueRow.ty = true ∧
      ∃ validated, checkRowIn p sig records fuel base rhs (some sig.result) insideLoop = some validated := by
  have statement : (do
      guard (sig.result.accepts valueRow.ty)
      checkOrdinary statementTy .stmt base [rhs]
        (fun k => checkRowIn p sig records fuel base k (some sig.result) insideLoop)) = some checked := by
    simpa [checkRowIn, source, argument] using admitted
  obtain ⟨accepts, rest⟩ := passedGuard statement
  obtain ⟨_, scopeEq, validated, accepted⟩ := checkSingleton_sound _ _ _ _ _ rest
  exact ⟨scopeEq, accepts, validated, accepted⟩

private theorem evalReturn_checked_typed (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base : TypeEnv) (fuel rhs : Nat) (valueRow : Row) (insideLoop : Bool) (validated : TypeEnv)
    (argument : p[rhs]? = some valueRow) (accepts : sig.result.accepts valueRow.ty = true)
    (admitted : checkRowIn p sig records fuel base rhs (some sig.result) insideLoop = some validated) :
    ChecksTransition base (evalExpr p 32 rhs >>= fun v => pure (.returned v))
      (BlockTyped base base sig.result) := by
  apply ChecksTransition.read (post := BlockTyped base base sig.result)
    (evalExpr_keeps p 32 rhs) (checkedExpression_returns p sig records base 32 fuel rhs valueRow (some sig.result)
      insideLoop validated argument admitted)
  · intro value typed
    exact .pure (fun _ aligned => .unchanged aligned (typed.of_accepts _ _ _ accepts))
  · intro _ _ aligned
    exact .diagnosed aligned

private def runLoop (step : α → CheckedM Flow) (indices : List α) : CheckedM Flow := do
  let outcome ← ExceptT.mk (runSequence true step indices)
  return outcome.exitLoop

private theorem runLoop_typed (step : α → CheckedM Flow) (indices : List α)
    (iteration : ∀ index ∈ indices, ChecksTransition base (step index)
      (fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)) :
    ChecksTransition base (runLoop step indices) (BlockTyped base base ty) := by
  intro before result after aligned ran
  have sequenceTyped := runSequence_typed_scope true step indices iteration
  cases observed : runSequence true step indices before with
  | none => simp [runLoop, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, observed] at ran
  | some response =>
    rcases response with ⟨outcome, middle⟩
    obtain ⟨typed, returned⟩ := sequenceTyped _ _ _ aligned observed
    cases outcome with
    | error error =>
      simp [runLoop, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, observed,
        ExceptT.bindCont, Pure.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact .diagnosed typed
    | ok flow =>
      simp [runLoop, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, observed,
        ExceptT.bindCont, Pure.pure, ExceptT.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact .unchanged typed (by cases flow <;> exact returned)

private def evalFor (p : Array Row) (name : String) (site : Span) (rhs : Nat)
    (body : CheckedM Flow) : CheckedM Flow := do
  let .array saved ← evalExpr p 32 rhs | ExceptT.lift invalid
  let iteration (item : Value × Nat) : CheckedM Flow := do
    let (x, i) := item
    tick
    emitEvent (.iteration site i)
    checkedScope [(name,.scalar x)] body
  runLoop iteration saved.zipIdx

private def whileContinue (site : Span) (limit index : Nat) (body : CheckedM Flow) (yes : Bool) :
    CheckedM Flow :=
  if !yes then pure .stopLoop
  else if index == limit then pure (.exhausted site)
  else do
    requireChecked (decide (index < 4096))
    emitEvent (.iteration site index)
    checkedScope [] body

private def whileIteration (guard : CheckedM Val) (site : Span) (limit index : Nat)
    (body : CheckedM Flow) : CheckedM Flow := do
  let .boolean yes ← guard >>= checkedScalar | ExceptT.lift invalid
  whileContinue site limit index body yes

private def evalWhile (p : Array Row) (site : Span) (cond lim : Nat) (body : CheckedM Flow) : CheckedM Flow := do
  let eval := evalExpr p 32
  let .number bound ← eval lim >>= checkedScalar | ExceptT.lift invalid
  requireChecked (bound.den == 1 && bound.num >= 0)
  let limit := bound.num.toNat
  runLoop (fun i => whileIteration (eval cond) site limit i body) (List.range (min limit 4096 + 1))

private theorem Val.HasType.iterable {value : Val} (typed : value.HasType collection)
    (iteration : iteratedType collection = some element) :
    ∃ xs, value = .array xs ∧ ∀ x ∈ xs, (Val.scalar x).HasType element := by
  cases collection <;> simp [iteratedType] at iteration
  case array size =>
    subst element
    cases value <;> simp [Val.HasType] at typed
    rename_i values
    refine ⟨values, rfl, ?_⟩
    intro x member
    obtain ⟨q, rfl⟩ := typed.2 _ member
    rfl
  case integerArray =>
    subst element
    cases value <;> simp [Val.HasType] at typed
    rename_i values
    refine ⟨values, rfl, ?_⟩
    intro x member
    obtain ⟨q, rfl, integral⟩ := typed _ member
    exact integral

private theorem evalFor_checked_typed (p : Array Row) (name : String) (site : Span) (rhs : Nat)
    (body : CheckedM Flow) (iteration : iteratedType collection = some element)
    (header : Returns base (evalExpr p 32 rhs) (fun value => value.HasType collection))
    (bodyTyped : ChecksTransition ((name, element, false) :: base) body
      (BlockTyped ((name, element, false) :: base) expected ty)) :
    ChecksTransition base (evalFor p name site rhs body) (BlockTyped base base ty) := by
  unfold evalFor
  apply ChecksTransition.read (post := BlockTyped base base ty) (evalExpr_keeps p 32 rhs) header
  · intro value typed
    obtain ⟨xs, rfl, members⟩ := typed.iterable iteration
    apply runLoop_typed
    rintro ⟨value, index⟩ occurs
    have found : value ∈ xs := by
      rw [← List.zipIdx_map_fst 0 xs]
      exact List.mem_map.mpr ⟨(value, index), occurs, rfl⟩
    apply ChecksTransition.readUnit (post := fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)
      .tick_run
    · apply ChecksTransition.readUnit (post := fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)
        (.emit _)
      · exact checkedScope_typed [(name, .scalar value)] body
          (LocalsTyped.cons (members _ found) .nil) bodyTyped
      · exact fun _ _ aligned => ⟨aligned, True.intro⟩
    · exact fun _ _ aligned => ⟨aligned, True.intro⟩
  · exact fun _ _ aligned => .diagnosed aligned

private theorem Val.HasType.booleanShape {value : Val} (typed : value.HasType .boolean) :
    ∃ yes, value = .scalar (.boolean yes) := by
  cases value <;> simp [Val.HasType] at typed
  rename_i scalar
  cases scalar <;> simp_all

private theorem evalWhile_checked_typed (p : Array Row) (site : Span) (cond lim : Nat)
    (body : CheckedM Flow)
    (guardTyped : Returns base (evalExpr p 32 cond) (fun value => value.HasType .boolean))
    (boundTyped : Returns base (evalExpr p 32 lim) (fun value => value.HasType .integer))
    (bodyTyped : ChecksTransition base body (BlockTyped base expected ty)) :
    ChecksTransition base (evalWhile p site cond lim body) (BlockTyped base base ty) := by
  unfold evalWhile whileIteration
  apply ChecksTransition.read (post := BlockTyped base base ty) (.bind (evalExpr_keeps p 32 lim) .scalar)
    (Returns.numericScalar (by rfl) boundTyped (evalExpr_keeps p 32 lim))
  · rintro _ ⟨bound, rfl, _⟩
    apply ChecksTransition.readUnit (post := BlockTyped base base ty) (.require _)
    · apply runLoop_typed
      intro index _
      have guardScalar : Returns base (evalExpr p 32 cond >>= checkedScalar)
          (fun observed => ∃ b, observed = .boolean b) := by
        apply Returns.bind (post := fun v : Value => ∃ b, v = .boolean b) (evalExpr_keeps p 32 cond) guardTyped
        intro value typed
        obtain ⟨b, rfl⟩ := typed.booleanShape
        exact .pure ⟨b, rfl⟩
      apply ChecksTransition.read (post := fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)
        (.bind (evalExpr_keeps p 32 cond) .scalar) guardScalar
      · rintro _ ⟨yes, rfl⟩
        unfold whileContinue
        cases yes
        · exact .pure (fun _ aligned => ⟨aligned, True.intro⟩)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split
          · exact .pure (fun _ aligned => ⟨aligned, True.intro⟩)
          · apply ChecksTransition.readUnit (post := fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)
              (.require _)
            · apply ChecksTransition.readUnit (post := fun result after => LocalsTyped base after.env ∧ Flow.ReturnTyped ty result)
                (.emit _)
              · exact checkedScope_typed [] body .nil bodyTyped
              · exact fun _ _ aligned => ⟨aligned, True.intro⟩
            · exact fun _ _ aligned => ⟨aligned, True.intro⟩
      · exact fun _ _ aligned => ⟨aligned, True.intro⟩
    · exact fun _ _ aligned => .diagnosed aligned
  · exact fun _ _ aligned => .diagnosed aligned

private theorem evalAssignment_typed (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base : TypeEnv) (fuel rhs : Nat) (name : String) (valueRow : Row) (declared : Ty)
    (insideLoop : Bool) (validated : TypeEnv) (argument : p[rhs]? = some valueRow)
    (target : assignmentTarget base name valueRow.ty = some declared)
    (admitted : checkRowIn p sig records fuel base rhs (some declared) insideLoop = some validated) :
    ChecksTransition base (evalAssignment p name rhs) (BlockTyped base base sig.result) := by
  unfold evalAssignment
  apply ChecksTransition.read (post := BlockTyped base base sig.result) (evalExpr_keeps p 32 rhs)
    (checkedExpression_returns p sig records base 32 fuel rhs valueRow (some declared)
      insideLoop validated argument admitted)
  · intro value typed before result after aligned ran
    obtain ⟨env, wrote, final⟩ := storeLocal_preserves_types name value before base _ _ aligned target typed
    have store : storeLocal name value before = some (.ok (), {before with env := env}) := wrote
    simp [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, store,
      ExceptT.bindCont, Pure.pure, ExceptT.pure, StateT.pure] at ran
    rcases ran with ⟨rfl, rfl⟩
    exact .unchanged final True.intro
  · exact fun _ _ aligned => .diagnosed aligned

private theorem checkedFor_body (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index rhs : Nat) (body : List Nat) (site : Span) (name : String)
    (statementTy : Ty) (valueRow : Row) (rows : List Row) (insideLoop : Bool)
    (source : p[index]? = some ⟨⟨⟨.forLoop name, rhs :: body⟩, site⟩, statementTy⟩)
    (children : (rhs :: body).mapM (fun k => p[k]?) = some (valueRow :: rows))
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    checked = base ∧ ∃ element validated expected,
      iteratedType valueRow.ty = some element ∧
      checkRowIn p sig records fuel base rhs none insideLoop = some validated ∧
      body.foldlM (fun scope key => checkRowIn p sig records fuel scope key none true)
        ((name, element, false) :: base) = some expected := by
  have ran : (do
      guard (statementTy == .stmt)
      let element ← iteratedType valueRow.ty
      let _ ← checkRowIn p sig records fuel base rhs none insideLoop
      let _ ← checkBlock p (fun scope key => checkRowIn p sig records fuel scope key none true)
        ((name, element, false) :: base) body
      some base) = some checked := by
    simpa [checkRowIn, source, children] using admitted
  obtain ⟨_, rest⟩ := passedGuard ran
  obtain ⟨element, iterates, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨validated, header, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨expected, block, outcome⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨(Option.some.inj outcome).symm, element, validated, expected, iterates, header,
    (passedGuard block).2⟩

private theorem checkedWhile_body (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index cond lim : Nat) (body : List Nat) (site : Span)
    (statementTy : Ty) (guardRow boundRow : Row) (rows : List Row) (insideLoop : Bool)
    (source : p[index]? = some ⟨⟨⟨.whileLoop, cond :: lim :: body⟩, site⟩, statementTy⟩)
    (children : (cond :: lim :: body).mapM (fun k => p[k]?) = some (guardRow :: boundRow :: rows))
    (hasGuard : guardRow.ty = .boolean) (hasBound : boundRow.ty = .integer)
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    checked = base ∧ ∃ guardChecked boundChecked expected,
      checkRowIn p sig records fuel base cond none insideLoop = some guardChecked ∧
      checkRowIn p sig records fuel base lim none insideLoop = some boundChecked ∧
      body.foldlM (fun scope key => checkRowIn p sig records fuel scope key none true) base =
        some expected := by
  have ran : (do
      guard (statementTy == .stmt)
      for k in [cond, lim] do let _ ← checkRowIn p sig records fuel base k none insideLoop
      let _ ← checkBlock p (fun scope key => checkRowIn p sig records fuel scope key none true) base body
      some base) = some checked := by
    simpa [checkRowIn, source, children, hasGuard, hasBound] using admitted
  obtain ⟨same, rest⟩ := passedGuard ran
  cases guardCheck : checkRowIn p sig records fuel base cond none insideLoop <;>
    cases limitCheck : checkRowIn p sig records fuel base lim none insideLoop <;>
    simp [List.forIn_cons, Bind.bind, Option.bind, guardCheck, limitCheck] at rest
  split at rest
  next => simp_all
  next expected block =>
    exact ⟨(Option.some.inj rest).symm, _, _, expected, rfl, rfl, (passedGuard block).2⟩

private def evalStatementBody (p : Array Row) (evalBlock : List Nat → CheckedM Flow) (r : Row) : CheckedM Flow :=
  match r.op, r.children with
    | .varDecl n, [k] | .varRational n, [k] | .letDecl n, [k] => evalDeclaration p n k
    | .assign n, [k] => evalAssignment p n k
    | .ret, [k] => return .returned (← evalExpr p 32 k)
    | .stopLoop, [] => do emitEvent (.stopLoop r.site); return .stopLoop
    | .nextLoop, [] => do emitEvent (.nextLoop r.site); return .nextLoop
    | .forLoop name, k::body => evalFor p name r.site k (evalBlock body)
    | .whileLoop, cond::lim::body => evalWhile p r.site cond lim (evalBlock body)
    | _, _ => ExceptT.lift invalid

private def evalStatement (p : Array Row) (evalBlock : List Nat → CheckedM Flow) (index : Nat) : CheckedM Flow := do
  let r ← checkedOption p[index]?
  tick
  evalStatementBody p evalBlock r

private def evalStatements (p : Array Row) : Nat → List Nat → CheckedM Flow
  | 0, _ => ExceptT.lift invalid
  | fuel+1, ks => ExceptT.mk (runSequence false (evalStatement p (evalStatements p fuel)) ks)

private def Flow.MatchesSchemas (schemas : RecordSchemas) : Flow → Prop
  | .returned value => value.MatchesSchemas schemas
  | _ => True

private theorem checkedScope_matches_schemas (locals : List (String × Val)) (body : CheckedM Flow)
    (conforming : ∀ binding ∈ locals, binding.2.MatchesSchemas schemas)
    (bodyTyped : SchemaExecution schemas body (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (checkedScope locals body) (Flow.MatchesSchemas schemas) := by
  intro before result after initial ran
  let entry := {before with env := locals ++ before.env}
  have frame : FrameSchemas schemas entry := by
    refine ⟨initial.1, ?_⟩
    intro binding occurs
    rcases List.mem_append.mp occurs with inLocals | inOuter
    · exact conforming binding inLocals
    · exact initial.2 binding inOuter
  change (body.run entry).bind (fun (observed, state) =>
    some (observed, {state with env := state.env.drop (state.env.length - before.env.length)})) =
    some (result, after) at ran
  cases executed : body.run entry with
  | none => simp [executed] at ran
  | some transition =>
    rcases transition with ⟨observed, state⟩
    obtain ⟨preserved, typed⟩ := bodyTyped _ _ _ frame executed
    simp [executed] at ran
    rcases ran with ⟨rfl, rfl⟩
    exact ⟨⟨preserved.1, fun item occurs => preserved.2 item (List.mem_of_mem_drop occurs)⟩, typed⟩

private theorem runSequence_matches_schemas (insideLoop : Bool) (step : α → CheckedM Flow)
    (indices : List α) (each : ∀ index, SchemaExecution schemas (step index) (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (ExceptT.mk (runSequence insideLoop step indices)) (Flow.MatchesSchemas schemas) := by
  intro before result after initial ran
  have observed := (runSequence_exact insideLoop step indices before after result).mp ran
  clear ran
  induction observed with
  | done => exact ⟨initial, True.intro⟩
  | advance head _ _ ih => exact ih (each _ _ _ _ initial head).1
  | stop executed _ | diagnose executed => exact each _ _ _ _ initial executed

private theorem runLoop_matches_schemas (step : α → CheckedM Flow) (indices : List α)
    (each : ∀ index, SchemaExecution schemas (step index) (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (runLoop step indices) (Flow.MatchesSchemas schemas) := by
  unfold runLoop
  apply FramedExecution.bind (output := Flow.MatchesSchemas schemas)
    (runSequence_matches_schemas true step indices each)
  intro flow typed
  exact .pure (by cases flow <;> exact typed)

private theorem evalFor_matches_schemas (p : Array Row) (name : String) (site : Span) (rhs : Nat)
    (body : CheckedM Flow) (bodyTyped : SchemaExecution schemas body (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (evalFor p name site rhs body) (Flow.MatchesSchemas schemas) := by
  unfold evalFor
  apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (SchemaExecution.ignore (evalExpr_keeps _ _ _))
  intro value _
  cases value <;> try exact Transition.reject
  case array saved =>
    apply runLoop_matches_schemas
    rintro ⟨value, index⟩
    apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) .tick_run
    apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) (.emit _)
    apply checkedScope_matches_schemas [(name, .scalar value)] body _ bodyTyped
    intro binding occurs
    simp only [List.mem_singleton] at occurs
    subst binding
    trivial

private theorem evalWhile_matches_schemas (p : Array Row) (site : Span) (cond lim : Nat)
    (body : CheckedM Flow) (bodyTyped : SchemaExecution schemas body (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (evalWhile p site cond lim body) (Flow.MatchesSchemas schemas) := by
  unfold evalWhile whileIteration
  have scalarRead k := SchemaExecution.ignore (schemas := schemas) (.bind (evalExpr_keeps p 32 k) .scalar)
  apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (scalarRead lim)
  intro value _
  cases value <;> try exact Transition.reject
  case number bound =>
    apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) (.require _)
    apply runLoop_matches_schemas
    intro index
    apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (scalarRead cond)
    intro value _
    cases value <;> try exact Transition.reject
    case boolean yes =>
      unfold whileContinue
      cases yes
      · exact FramedExecution.pure (property := Flow.MatchesSchemas schemas) True.intro
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · exact .pure True.intro
        · apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) (.require _)
          apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) (.emit _)
          exact checkedScope_matches_schemas [] body (by simp) bodyTyped

private theorem storeLocal_matches_schemas (name : String) (value : Val)
    (typed : value.MatchesSchemas schemas) :
    SchemaExecution schemas (storeLocal name value) (fun _ => True) := by
  intro before result after initial ran
  change (assignLocal name value before.env).map
    (fun env => (Except.ok (ε := RuntimeError) (), {before with env := env})) = some (result, after) at ran
  cases wrote : assignLocal name value before.env with
  | none => simp [wrote] at ran
  | some env =>
    simp [wrote] at ran
    rcases ran with ⟨rfl, rfl⟩
    obtain ⟨preceding, previous, suffix, _, entry, exit⟩ :=
      assignLocal_nearest name value before.env env wrote
    refine ⟨⟨initial.1, ?_⟩, True.intro⟩
    intro binding occurs
    change binding ∈ env at occurs
    rw [exit] at occurs
    rcases List.mem_append.mp occurs with inPrefix | near
    · exact initial.2 binding (by rw [entry]; exact List.mem_append_left _ inPrefix)
    · rcases List.mem_cons.mp near with same | inSuffix
      · subst binding
        exact typed
      · exact initial.2 binding (by rw [entry]; exact List.mem_append_right _ (List.mem_cons_of_mem _ inSuffix))

private theorem evalDeclaration_matches_schemas (p : Array Row) (name : String) (rhs : Nat) :
    SchemaExecution schemas (evalDeclaration p name rhs) (Flow.MatchesSchemas schemas) := by
  unfold evalDeclaration
  apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (evalExpr_matches_schemas p 32 rhs schemas)
  intro value typed before result after initial ran
  change some (Except.ok (ε := RuntimeError) Flow.go, {before with env := (name, value) :: before.env}) =
    some (result, after) at ran
  simp only [Option.some.injEq, Prod.mk.injEq] at ran
  rcases ran with ⟨rfl, rfl⟩
  refine ⟨⟨initial.1, ?_⟩, True.intro⟩
  intro binding occurs
  rcases List.mem_cons.mp occurs with same | inOuter
  · subst binding
    exact typed
  · exact initial.2 binding inOuter

private theorem evalAssignment_matches_schemas (p : Array Row) (name : String) (rhs : Nat) :
    SchemaExecution schemas (evalAssignment p name rhs) (Flow.MatchesSchemas schemas) := by
  unfold evalAssignment
  apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (evalExpr_matches_schemas p 32 rhs schemas)
  intro value typed
  exact FramedExecution.bind (output := Flow.MatchesSchemas schemas)
    (storeLocal_matches_schemas name value typed) fun _ _ => .pure True.intro

private theorem evalStatementBody_matches_schemas (p : Array Row) (evalBlock : List Nat → CheckedM Flow) (r : Row)
    (bodyTyped : ∀ keys, SchemaExecution schemas (evalBlock keys) (Flow.MatchesSchemas schemas)) :
    SchemaExecution schemas (evalStatementBody p evalBlock r) (Flow.MatchesSchemas schemas) := by
  unfold evalStatementBody
  split
  · exact evalDeclaration_matches_schemas _ _ _
  · exact evalDeclaration_matches_schemas _ _ _
  · exact evalDeclaration_matches_schemas _ _ _
  · exact evalAssignment_matches_schemas _ _ _
  · exact FramedExecution.bind (output := Flow.MatchesSchemas schemas)
      (evalExpr_matches_schemas p 32 _ schemas) fun _ typed => .pure typed
  · exact SchemaExecution.before (.emit _) (.pure True.intro)
  · exact SchemaExecution.before (.emit _) (.pure True.intro)
  · exact evalFor_matches_schemas _ _ _ _ _ (bodyTyped _)
  · exact evalWhile_matches_schemas _ _ _ _ _ (bodyTyped _)
  · exact Transition.reject

/-- Every reached statement boundary keeps records in declaration order,
    including records introduced through assignment or returned from loops. -/
theorem evalStatements_matches_schemas (p : Array Row) (fuel : Nat) (keys : List Nat)
    (schemas : RecordSchemas) :
    SchemaExecution schemas (evalStatements p fuel keys) (Flow.MatchesSchemas schemas) := by
  induction fuel generalizing keys with
  | zero => exact Transition.reject
  | succ fuel ih =>
    rw [evalStatements]
    apply runSequence_matches_schemas
    intro index
    unfold evalStatement
    apply FramedExecution.bind (output := Flow.MatchesSchemas schemas) (SchemaExecution.ignore (.option _))
    intro row _
    apply SchemaExecution.before (property := Flow.MatchesSchemas schemas) .tick_run
    exact evalStatementBody_matches_schemas p _ row ih

private theorem checkRowIn_children (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (source : p[index]? = some row)
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    ∃ kids, row.children.mapM (fun key => p[key]?) = some kids := by
  cases found : row.children.mapM (fun key => p[key]?) with
  | none => simp [checkRowIn, source, found] at admitted
  | some kids => exact ⟨kids, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem resolvedWhileChildren (p : Array Row) (sig : Signature) (records : RecordSchemas)
    {index condition limit : Nat} {body : List Nat}
    (source : p[index]? = some ⟨⟨⟨.whileLoop, condition :: limit :: body⟩, site⟩, ty⟩)
    (children : (condition :: limit :: body).mapM (fun key => p[key]?) = some kids)
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    ∃ guardRow boundRow bodyRows, p[condition]? = some guardRow ∧ p[limit]? = some boundRow ∧
      (condition :: limit :: body).mapM (fun key => p[key]?) = some (guardRow :: boundRow :: bodyRows) ∧
      guardRow.ty = .boolean ∧ boundRow.ty = .integer := by
  rw [List.mapM_cons] at children
  obtain ⟨guardRow, guardSource, tail⟩ := Option.bind_eq_some_iff.mp children
  obtain ⟨rest, restRows, _⟩ := Option.bind_eq_some_iff.mp tail
  rw [List.mapM_cons] at restRows
  obtain ⟨boundRow, boundSource, tail⟩ := Option.bind_eq_some_iff.mp restRows
  obtain ⟨bodyRows, bodySource, _⟩ := Option.bind_eq_some_iff.mp tail
  have resolved : (condition :: limit :: body).mapM (fun key => p[key]?) =
      some (guardRow :: boundRow :: bodyRows) := by
    simp [List.mapM_cons, guardSource, boundSource, bodySource]
  have guardTy : guardRow.ty = .boolean := by
    cases same : guardRow.ty <;> simp [checkRowIn, source, resolved, same] at admitted ⊢
  have boundTy : boundRow.ty = .integer := by
    cases same : boundRow.ty <;> simp [checkRowIn, source, resolved, guardTy, same] at admitted ⊢
  exact ⟨guardRow, boundRow, bodyRows, guardSource, boundSource, resolved, guardTy, boundTy⟩

private theorem checkedControl_scope (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (site : Span) (statementTy : Ty)
    (source : p[index]? = some ⟨⟨⟨op, []⟩, site⟩, statementTy⟩)
    (control : op = .stopLoop ∨ op = .nextLoop)
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    checked = base := by
  have statement : (do
      guard insideLoop
      checkOrdinary statementTy .stmt base []
        (fun k => checkRowIn p sig records fuel base k none insideLoop)) = some checked := by
    rcases control with rfl | rfl <;> simpa [checkRowIn, source] using admitted
  obtain ⟨_, rest⟩ := passedGuard statement
  obtain ⟨_, scope⟩ := passedGuard rest
  exact (Option.some.inj scope).symm

private theorem emitFlow_typed (siteEvent : Event) (flow : Flow)
    (typed : Flow.ReturnTyped ty (.ok flow)) :
    ChecksTransition base (do
      emitEvent siteEvent
      pure flow) (BlockTyped base base ty) := by
  apply ChecksTransition.readUnit (post := BlockTyped base base ty) (.emit _)
  · exact .pure fun _ aligned => .unchanged aligned typed
  · exact fun _ _ aligned => .diagnosed aligned

set_option maxHeartbeats 1600000 in
private theorem evalStatementBody_checked_typed (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (evalBlock : List Nat → CheckedM Flow) (row : Row)
    (childBlock : ∀ keys scope final,
      keys.foldlM (fun env key => checkRowIn p sig records fuel env key none true) scope = some final →
        ChecksTransition scope (evalBlock keys) (BlockTyped scope final sig.result))
    (source : p[index]? = some row)
    (admitted : checkRowIn p sig records (fuel + 1) base index none insideLoop = some checked) :
    ChecksTransition base (evalStatementBody p evalBlock row) (BlockTyped base checked sig.result) := by
  obtain ⟨kids, children⟩ := checkRowIn_children p sig records source admitted
  have locates := (resolvedChildren p row.children kids children).2
  rcases row with ⟨⟨⟨op, keys⟩, site⟩, statementTy⟩
  cases op <;> try exact ChecksTransition.reject
  case varDecl name | varRational name | letDecl name =>
    cases keys with
    | nil => exact .reject
    | cons rhs rest =>
      cases rest with
      | cons => exact .reject
      | nil =>
        obtain ⟨valueRow, argument, _⟩ := locates rhs (by simp)
        obtain ⟨declared, mutable, expected, validated, rfl, accepts, rhsChecked⟩ :=
          checkedDeclaration_rhs p sig records base checked fuel index rhs site _ name
            statementTy valueRow none insideLoop source argument
            (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
            admitted
        exact evalDeclaration_checked_typed p sig records base fuel rhs name declared mutable
          valueRow expected insideLoop validated argument accepts rhsChecked
  case assign name =>
    cases keys with
    | nil => exact .reject
    | cons rhs rest =>
      cases rest with
      | cons => exact .reject
      | nil =>
        obtain ⟨valueRow, argument, _⟩ := locates rhs (by simp)
        obtain ⟨sameScope, declared, validated, target, rhsChecked⟩ :=
          checkedAssignment_rhs p sig records base fuel index rhs site name valueRow none insideLoop
            checked source argument admitted
        subst checked
        exact evalAssignment_typed p sig records base fuel rhs name valueRow declared insideLoop
          validated argument target rhsChecked
  case ret =>
    cases keys with
    | nil => exact .reject
    | cons rhs rest =>
      cases rest with
      | cons => exact .reject
      | nil =>
        obtain ⟨valueRow, argument, _⟩ := locates rhs (by simp)
        obtain ⟨sameScope, accepts, validated, rhsChecked⟩ :=
          checkedReturn_rhs p sig records base checked fuel index rhs site statementTy valueRow none
            insideLoop source argument admitted
        subst checked
        exact evalReturn_checked_typed p sig records base fuel rhs valueRow insideLoop validated
          argument accepts rhsChecked
  case stopLoop | nextLoop =>
    cases keys with
    | cons => exact .reject
    | nil =>
      have same := checkedControl_scope p sig records site statementTy source
        (by first | exact Or.inl rfl | exact Or.inr rfl) admitted
      subst checked
      exact emitFlow_typed _ _ True.intro
  case forLoop name =>
    cases keys with
    | nil => exact .reject
    | cons rhs body =>
      change (rhs :: body).mapM (fun key => p[key]?) = some kids at children
      rw [List.mapM_cons] at children
      obtain ⟨valueRow, argument, tail⟩ := Option.bind_eq_some_iff.mp children
      obtain ⟨bodyRows, rest, _⟩ := Option.bind_eq_some_iff.mp tail
      have resolved : (rhs :: body).mapM (fun key => p[key]?) = some (valueRow :: bodyRows) := by
        simp [List.mapM_cons, argument, rest]
      obtain ⟨sameScope, element, validated, expected, iterates, rhsChecked, bodyChecked⟩ :=
        checkedFor_body p sig records base checked fuel index rhs body site name statementTy
          valueRow bodyRows insideLoop source resolved admitted
      subst checked
      exact evalFor_checked_typed p name site rhs (evalBlock body) iterates
        (checkedExpression_returns p sig records base 32 fuel rhs valueRow none insideLoop
          validated argument rhsChecked) (childBlock _ _ _ bodyChecked)
  case whileLoop =>
    cases keys with
    | nil => exact .reject
    | cons cond rest =>
      cases rest with
      | nil => exact .reject
      | cons lim body =>
        change (cond :: lim :: body).mapM (fun key => p[key]?) = some kids at children
        obtain ⟨guardRow, boundRow, bodyRows, guardSource, boundSource, resolved, guardTy, boundTy⟩ :=
          resolvedWhileChildren p sig records source children admitted
        obtain ⟨sameScope, guardChecked, boundChecked, expected, guardAccepted, boundAccepted, bodyChecked⟩ :=
          checkedWhile_body p sig records base checked fuel index cond lim body site statementTy
            guardRow boundRow bodyRows insideLoop source resolved guardTy boundTy admitted
        subst checked
        have guardResult := checkedExpression_returns p sig records base 32 fuel cond
          guardRow none insideLoop guardChecked guardSource guardAccepted
        have boundResult := checkedExpression_returns p sig records base 32 fuel lim
          boundRow none insideLoop boundChecked boundSource boundAccepted
        rw [guardTy] at guardResult
        rw [boundTy] at boundResult
        exact evalWhile_checked_typed p site cond lim (evalBlock body) guardResult boundResult
          (childBlock _ _ _ bodyChecked)

/-- Every reached statement boundary preserves the checked incoming frame.
    A continuing block realizes its complete checked frame. Returns and
    diagnosed failures preserve only the locals introduced before they exit. -/
theorem evalStatements_checked_typed (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (evalFuel checkFuel : Nat) (keys : List Nat) (base checked : TypeEnv) (insideLoop : Bool)
    (admitted : keys.foldlM (fun scope key => checkRowIn p sig records checkFuel scope key none insideLoop) base =
      some checked) :
    ChecksTransition base (evalStatements p evalFuel keys) (BlockTyped base checked sig.result) := by
  induction evalFuel generalizing checkFuel keys base checked insideLoop with
  | zero => exact .reject
  | succ fuel ih =>
    rw [evalStatements]
    apply runSequence_typed_block (fun scope key =>
      checkRowIn p sig records checkFuel scope key none insideLoop) _ keys _ admitted
    intro scope index expected statement
    cases checkFuel with
    | zero => simp [checkRowIn] at statement
    | succ checkFuel =>
      cases source : p[index]? with
      | none => simp [checkRowIn, source] at statement
      | some row =>
        unfold evalStatement
        rw [source]
        apply ChecksTransition.read (post := BlockTyped scope expected sig.result)
          (.option _) (Returns.option _ (post := (· = row)) (fun _ eq => (Option.some.inj eq).symm))
        · intro found equal
          subst found
          apply ChecksTransition.readUnit (post := BlockTyped scope expected sig.result) .tick_run
          · exact evalStatementBody_checked_typed p sig records (evalStatements p fuel) row
              (fun keys base final block => ih checkFuel keys base final true block) source statement
          · exact fun _ _ aligned => .diagnosed aligned
        · exact fun _ _ aligned => .diagnosed aligned

def statements (p : Array Row) (fuel : Nat) (body : List Nat) : M Flow := do
  let .ok flow ← (evalStatements p fuel body).run | invalid
  return flow

/-- A standalone checked block preserves the incoming bindings. A normal
    completion realizes the static output scope and a return realizes the
    worker's declared result type. -/
theorem statements_checked_typed (p : Array Row) (sig : Signature)
    (evalFuel checkFuel : Nat) (keys : List Nat) (base checked : TypeEnv)
    (before after : VM) (flow : Flow)
    (admitted : keys.foldlM (fun scope key => checkRow p sig checkFuel scope key) base = some checked)
    (initial : LocalsTyped base before.env)
    (ran : statements p evalFuel keys before = some (flow, after)) :
    Flow.ValueTyped sig.result flow ∧
      ∃ introduced : TypeEnv, LocalsTyped (introduced ++ base) after.env ∧
        (flow = .go → introduced ++ base = checked) := by
  cases executed : (evalStatements p evalFuel keys).run before with
  | none =>
    simp [statements, Bind.bind, StateT.bind, executed] at ran
  | some transition =>
    rcases transition with ⟨observed, state⟩
    cases observed with
    | error error =>
      simp [statements, Bind.bind, StateT.bind, executed, invalid] at ran
    | ok value =>
      simp [statements, Bind.bind, StateT.bind, executed, Pure.pure, StateT.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      obtain ⟨introduced, typed, completed, returned⟩ :=
        evalStatements_checked_typed p sig [] evalFuel checkFuel keys base checked false admitted
          _ _ _ initial executed
      exact ⟨returned, introduced, typed, fun done => completed (congrArg Except.ok done)⟩

structure Outcome (α : Type := Value) where
  value : Option α
  whileExhausted : Option Span
  steps : Nat
  trace : List Event
  deriving DecidableEq, Repr

inductive ExecutionResult where
  | success (value : Val)
  | failure (diagnostic : Failure)
  deriving DecidableEq, Repr

structure Execution where
  result : ExecutionResult
  steps : Nat
  trace : List Event
  deriving DecidableEq, Repr

private def observeExecution (result : Except RuntimeError Val × VM) : Execution :=
  let (outcome, state) := result
  let observed := match outcome with
    | .ok value => ExecutionResult.success value
    | .error error => ExecutionResult.failure error.diagnostic
  ⟨observed, state.steps, state.events⟩

/-- The bounded worker's expression evaluator with its language diagnostics. -/
def expressionExecutionAt (rows : Array Row) (fuel index : Nat) (before : VM) : Option Execution :=
  ((evalExpr rows fuel index).run before).map observeExecution

def rationalExecutionAt (rows : Array Row) (fuel index : Nat) (state : VM) : Option Execution := do
  let decoded ← rationalRowsAt rows fuel index
  ((denoteRational decoded.val).run state).map observeExecution

/-- The step charge and outcome of the reached expression prefix, computed
    without spending the caller's remaining checker budget. -/
structure RationalDemand where
  steps : Nat
  result : ExecutionResult
  deriving DecidableEq, Repr

/-- Comparisons reuse the numeric projection's public charge and result. -/
abbrev ExpressionDemand := RationalDemand

def RationalDemand.run (demand : RationalDemand) (before : VM) : Option Execution :=
  if before.steps + demand.steps ≤ 4096 then
    some ⟨demand.result, before.steps + demand.steps, before.events⟩
  else none

private def Charged.toDemand (charged : Charged Val) : RationalDemand :=
  ⟨charged.steps, (observeExecution (charged.result, {})).result⟩

private theorem AgreesWithCharge.execution (agrees : AgreesWithCharge locals action paid)
    (aligned : before.env = locals) (within : before.steps ≤ 4096) :
    (action.run before).map observeExecution = paid.toDemand.run before := by
  rw [agrees before aligned within]
  by_cases fits : before.steps + paid.steps ≤ 4096
  · simp [Charged.run, Charged.toDemand, RationalDemand.run, observeExecution, fits]
  · simp [Charged.run, Charged.toDemand, RationalDemand.run, fits]

def rationalDemandAt (rows : Array Row) (fuel index : Nat) (locals : List (String × Val)) :
    Option RationalDemand := do
  let decoded ← rationalRowsAt rows fuel index
  let expected ← rationalReference locals decoded.val
  return expected.toDemand

structure RangeAllocation where
  site : Span
  requested : Nat
  deriving DecidableEq, Repr

inductive RangeResult where
  | execution (result : ExecutionResult)
  | allocationRefused (refusal : RangeAllocation)
  deriving DecidableEq, Repr

/-- The charge to reach a range decision. A completed expression keeps its
    value or diagnostic. An oversized allocation keeps the original range site. -/
structure RangeDemand where
  steps : Nat
  result : RangeResult
  deriving DecidableEq, Repr

/-- Project a range decision onto the existing evaluator. If the steps do
    not fit, the bound is never fully reached. A reached allocation refusal
    also returns no execution. -/
def RangeDemand.run (demand : RangeDemand) (before : VM) : Option Execution :=
  if before.steps + demand.steps ≤ 4096 then
    match demand.result with
    | .execution result => some ⟨result, before.steps + demand.steps, before.events⟩
    | .allocationRefused _ => none
  else none

private def Charged.toRangeDemand (paid : Charged Val) : RangeDemand :=
  ⟨paid.steps, .execution paid.toDemand.result⟩

private def Charged.rangeDemand (bound : Charged Val) (site : Span) : Option RangeDemand :=
  match bound.result with
  | .error error => some ((Charged.mk (α := Val) (.error error) bound.steps).prepend 2).toRangeDemand
  | .ok (.scalar (.number stop)) =>
    if stop.den = 1 then
      if stop.num.toNat ≤ 4096 then
        some ((Charged.mk (.ok (Val.array (rangeValues stop.num))) bound.steps).prepend 2).toRangeDemand
      else some ⟨2 + bound.steps, .allocationRefused ⟨site, stop.num.toNat⟩⟩
    else none
  | .ok _ => none

/-- Compute a dynamic range's reached prefix from the original indexed bound
    and the incoming locals. Capacity refusals and language diagnostics have
    distinct results. -/
def rangeDemandAt (rows : Array Row) : Nat → Nat → List (String × Val) → Option RangeDemand
  | 0, _, _ => none
  | fuel+1, index, locals => do
    let row ← rows[index]?
    let .range := row.op | none
    let [bound] := row.children | none
    let decoded ← rationalRowsAt rows fuel bound
    let paid ← rationalReference locals decoded.val
    paid.rangeDemand row.site

private theorem AgreesWithCharge.rangeDemand_run (agrees : AgreesWithCharge locals action paid)
    (aligned : before.env = locals) (within : before.steps ≤ 4096) :
    (action.run before).map observeExecution = paid.toRangeDemand.run before := by
  rw [agrees before aligned within]
  by_cases fits : before.steps + paid.steps ≤ 4096
  · simp [Charged.run, Charged.toRangeDemand, Charged.toDemand, RangeDemand.run, observeExecution, fits]
  · simp [Charged.run, Charged.toRangeDemand, Charged.toDemand, RangeDemand.run, fits]

private def rangeAction (bound : CheckedM Val) : CheckedM Val := do
  tick -- range expression
  tick -- builtin callee lookup
  let value ← bound >>= checkedScalar
  rangeFromScalar value

private theorem AgreesWithCharge.beforeRange (head : AgreesWithCharge locals
    ((bound >>= checkedScalar) >>= rangeFromScalar) paid) :
    AgreesWithCharge locals (rangeAction bound) (paid.prepend 2) := by
  have entry := AgreesWithCharge.bind_ok
    (resume := fun _ => (bound >>= checkedScalar) >>= rangeFromScalar) .tick head
  have whole := AgreesWithCharge.bind_ok
    (resume := fun (_ : _root_.Unit) => do
      CompilerIteration.tick
      let value ← bound >>= checkedScalar
      rangeFromScalar value) .tick entry
  change AgreesWithCharge locals (rangeAction bound) ⟨paid.result, 1 + (1 + paid.steps)⟩ at whole
  rw [← Nat.add_assoc] at whole
  exact whole

private theorem RefusesWithBudget.beforeRange
    (head : RefusesWithBudget locals ((bound >>= checkedScalar) >>= rangeFromScalar)) :
    RefusesWithBudget locals (rangeAction bound) := by
  unfold rangeAction
  exact RefusesWithBudget.bind_before .tick (RefusesWithBudget.bind_before .tick head)

private theorem charged_range (site : Span) (agrees : AgreesWithCharge locals bound paid)
    (typed : paid.HasType .integer) :
    ∃ demand, paid.rangeDemand site = some demand ∧
      (∀ refusal, demand.result = .allocationRefused refusal → 4096 < refusal.requested) ∧
      ∀ before, before.env = locals → before.steps ≤ 4096 →
        ((rangeAction bound).run before).map observeExecution = demand.run before := by
  rcases paid with ⟨result, steps⟩
  cases result with
  | error error =>
    refine ⟨((Charged.mk (α := Val) (.error error) steps).prepend 2).toRangeDemand, rfl, ?_, ?_⟩
    · intro refusal rejected
      change RangeResult.execution _ = RangeResult.allocationRefused _ at rejected
      contradiction
    · have tail := AgreesWithCharge.bind_error (AgreesWithCharge.bind_error agrees checkedScalar) rangeFromScalar
      intro before aligned within
      exact (AgreesWithCharge.beforeRange tail).rangeDemand_run aligned within
  | ok value =>
    have typedInteger : value.HasType .integer := typed
    obtain ⟨stop, rfl⟩ := typedInteger.numericShape (by rfl)
    have integral : stop.den = 1 := typedInteger
    have cast : AgreesWithCharge locals (checkedScalar (.scalar (.number stop))) ⟨.ok (.number stop), 0⟩ :=
      AgreesWithCharge.pure _
    have stopAgrees : AgreesWithCharge locals (bound >>= checkedScalar) ⟨.ok (.number stop), steps⟩ := by
      simpa [Charged.prepend] using AgreesWithCharge.bind_ok agrees cast
    by_cases fits : stop.num.toNat ≤ 4096
    · let values := rangeValues stop.num
      have accepted : checkedRange stop = some values :=
        (checkedRange_exact stop values).mpr ⟨integral, fits, rfl⟩
      have allocation : AgreesWithCharge locals (rangeFromScalar (.number stop)) ⟨.ok (.array values), 0⟩ := by
        simpa [rangeFromScalar, accepted, checkedOption, liftOpt] using
          (AgreesWithCharge.pure (locals := locals) (Val.array values))
      have tail : AgreesWithCharge locals ((bound >>= checkedScalar) >>= rangeFromScalar)
          ⟨.ok (.array values), steps⟩ := by
        simpa [Charged.prepend] using AgreesWithCharge.bind_ok stopAgrees allocation
      refine ⟨((Charged.mk (.ok (Val.array values)) steps).prepend 2).toRangeDemand, ?_, ?_, ?_⟩
      · simp [Charged.rangeDemand, integral, fits, values]
      · intro refusal rejected
        change RangeResult.execution _ = RangeResult.allocationRefused _ at rejected
        contradiction
      · intro before aligned within
        exact (AgreesWithCharge.beforeRange tail).rangeDemand_run aligned within
    · have oversized : 4096 < stop.num.toNat := Nat.lt_of_not_ge fits
      refine ⟨⟨2 + steps, .allocationRefused ⟨site, stop.num.toNat⟩⟩, ?_, ?_, ?_⟩
      · simp [Charged.rangeDemand, integral, fits]
      · intro refusal rejected
        have equal := RangeResult.allocationRefused.inj rejected
        subst refusal
        exact oversized
      · have declined : checkedRange stop = none := (checkedRange_none_iff stop integral).mpr oversized
        have allocation : RefusesWithBudget locals (rangeFromScalar (.number stop)) := by
          intro before _ _
          simp [rangeFromScalar, declined, checkedOption, liftOpt, invalid, Bind.bind, ExceptT.bind,
            ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.lift, Functor.map, StateT.map]
        have refused := RefusesWithBudget.beforeRange (RefusesWithBudget.bind_before stopAgrees allocation)
        intro before aligned within
        rw [refused before aligned within]
        by_cases enough : before.steps + (2 + steps) ≤ 4096 <;> simp [RangeDemand.run, enough]

private theorem checkedRange_body (rows : Array Row) (sig : Signature) (records : RecordSchemas)
    (types : TypeEnv) (checkFuel index bound : Nat) (site : Span) (ascribed : Ty)
    (context : Option Ty) (insideLoop : Bool)
    (located : rows[index]? = some ⟨⟨⟨.range, [bound]⟩, site⟩, ascribed⟩)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked) :
    ∃ child scope, rows[bound]? = some child ∧ child.ty = .integer ∧
      checkRowIn rows sig records checkFuel types bound none insideLoop = some scope := by
  cases boundAt : rows[bound]? with
  | none => simp [checkRowIn, located, boundAt] at admitted
  | some child =>
    cases childType : child.ty <;> simp [checkRowIn, located, boundAt, childType] at admitted
    case integer =>
      obtain ⟨_, accepted⟩ := checkOrdinary_sound _ _ _ _ _ _ admitted
      obtain ⟨scope, body⟩ := accepted bound (by simp)
      exact ⟨child, scope, rfl, childType, body⟩

/-- A checked range with a projected rational bound has an exact reached
    prefix. The worker evaluates the bound before allocation, and only an
    integral stop above the allocation capacity can produce a range refusal. -/
theorem checkedRangeProjection_progress (rows : Array Row) (sig : Signature)
    (records : RecordSchemas) (evalFuel checkFuel index bound : Nat) (types : TypeEnv)
    (site : Span) (ascribed : Ty) (context : Option Ty) (insideLoop : Bool) (before : VM)
    (located : rows[index]? = some ⟨⟨⟨.range, [bound]⟩, site⟩, ascribed⟩)
    (decoded : {e : RationalExpr // RationalRows rows evalFuel bound e})
    (projection : rationalRowsAt rows evalFuel bound = some decoded)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, rangeDemandAt rows (evalFuel + 1) index before.env = some demand ∧
      (∀ refusal, demand.result = .allocationRefused refusal → 4096 < refusal.requested) ∧
      expressionExecutionAt rows (evalFuel + 1) index before = demand.run before := by
  obtain ⟨child, scope, boundAt, isInteger, boundCheck⟩ :=
    checkedRange_body rows sig records types checkFuel index bound site ascribed context insideLoop located admitted
  obtain ⟨known, knownAt, typed⟩ := decoded.property.checked_typing boundCheck
  rw [boundAt] at knownAt
  have same := Option.some.inj knownAt
  subst known
  rw [isInteger] at typed
  obtain ⟨paid, reference, _, matchesRun⟩ := typed.charged initial
  have referenceType := typed.reference_typed initial reference
  rw [← rationalRows_execution rows evalFuel bound decoded.val decoded.property] at matchesRun
  obtain ⟨demand, checked, oversized, sound⟩ := charged_range site matchesRun referenceType
  refine ⟨demand, ?_, oversized, ?_⟩
  · simp [rangeDemandAt, located, projection, reference, checked]
  · have rangeEq : evalExpr rows (evalFuel + 1) index = rangeAction (evalExpr rows evalFuel bound) := by
      simp [evalExpr, located, checkedOption, liftOpt, rangeAction]
    simpa only [expressionExecutionAt, rangeEq] using sound before rfl within

/-- Budgeted range progress in the public, unscoped checker interface. -/
theorem projectedRangeExecution_progress (rows : Array Row) (sig : Signature)
    (evalFuel checkFuel index bound : Nat) (types : TypeEnv) (site : Span) (ascribed : Ty) (before : VM)
    (located : rows[index]? = some ⟨⟨⟨.range, [bound]⟩, site⟩, ascribed⟩)
    (decoded : {e : RationalExpr // RationalRows rows evalFuel bound e})
    (projection : rationalRowsAt rows evalFuel bound = some decoded)
    (admitted : checkRow rows sig (checkFuel + 1) types index = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, rangeDemandAt rows (evalFuel + 1) index before.env = some demand ∧
      (∀ refusal, demand.result = .allocationRefused refusal → 4096 < refusal.requested) ∧
      expressionExecutionAt rows (evalFuel + 1) index before = demand.run before :=
  checkedRangeProjection_progress rows sig [] evalFuel checkFuel index bound types site ascribed none
    false before located decoded projection admitted initial within

/-- The evaluator reaches the checked rational prefix precisely when its
    charge fits the remaining budget. The checker may use a contextual
    numeric type and any admitted worker scope. -/
theorem checkedNumericProjection_progress (rows : Array Row) (sig : Signature)
    (records : RecordSchemas) (evalFuel checkFuel index : Nat) (types : TypeEnv)
    (context : Option Ty) (insideLoop : Bool) (before : VM)
    (decoded : {e : RationalExpr // RationalRows rows evalFuel index e})
    (projection : rationalRowsAt rows evalFuel index = some decoded)
    (admitted : checkRowIn rows sig records checkFuel types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) (withinProfile : before.steps ≤ 4096) :
    ∃ demand,
      rationalDemandAt rows evalFuel index before.env = some demand ∧
      rationalExecutionAt rows evalFuel index before =
        if before.steps + demand.steps ≤ 4096 then
          some ⟨demand.result, before.steps + demand.steps, before.events⟩
        else none := by
  obtain ⟨_, _, typed⟩ := decoded.property.checked_typing admitted
  obtain ⟨charged, reference, _, agrees⟩ := typed.charged initial
  refine ⟨charged.toDemand, ?_, ?_⟩
  · simp [rationalDemandAt, projection, reference]
  · have exactSteps := agrees before rfl withinProfile
    have ran : rationalExecutionAt rows evalFuel index before = (charged.run before).map observeExecution := by
      simp [rationalExecutionAt, projection, exactSteps]
    rw [ran]
    by_cases fits : before.steps + charged.steps ≤ 4096
    · simp [Charged.run, Charged.toDemand, fits, observeExecution]
    · simp [Charged.run, Charged.toDemand, fits]

/-- An accepted tree projection gives the original row evaluator's exact
    observable result, including the current trace and error span. -/
theorem rationalExecutionAt_agrees (rows : Array Row) (fuel index : Nat) (state : VM)
    (decoded : { e : RationalExpr // RationalRows rows fuel index e })
    (accepted : rationalRowsAt rows fuel index = some decoded) :
    rationalExecutionAt rows fuel index state = ((evalExpr rows fuel index).run state).map observeExecution := by
  simp [rationalExecutionAt, accepted, rationalRows_execution rows fuel index decoded.val decoded.property]

/-- The public projection accounts for the reached prefix, including when
    an earlier diagnostic skips a later operand. -/
theorem projectedNumericExecution_progress (rows : Array Row) (sig : Signature)
    (evalFuel checkFuel index : Nat) (types : TypeEnv) (before : VM)
    (decoded : {e : RationalExpr // RationalRows rows evalFuel index e})
    (projection : rationalRowsAt rows evalFuel index = some decoded)
    (admitted : checkRow rows sig checkFuel types index = some checked)
    (initial : LocalsTyped types before.env) (withinProfile : before.steps ≤ 4096) :
    ∃ demand,
      rationalDemandAt rows evalFuel index before.env = some demand ∧
      rationalExecutionAt rows evalFuel index before =
        if before.steps + demand.steps ≤ 4096 then
          some ⟨demand.result, before.steps + demand.steps, before.events⟩
        else none :=
  checkedNumericProjection_progress rows sig [] evalFuel checkFuel index types none false before
    decoded projection admitted initial withinProfile

/-- The public numeric replay also preserves the checked result type. -/
theorem projectedNumericExecution_typed (rows : Array Row) (sig : Signature)
    (evalFuel checkFuel index : Nat) (types : TypeEnv) (row : Row) (before : VM)
    (decoded : {e : RationalExpr // RationalRows rows evalFuel index e})
    (located : rows[index]? = some row)
    (projection : rationalRowsAt rows evalFuel index = some decoded)
    (admitted : checkRow rows sig checkFuel types index = some checked)
    (initial : LocalsTyped types before.env)
    (executed : rationalExecutionAt rows evalFuel index before = some outcome)
    (success : outcome.result = .success value) : value.HasType row.ty := by
  rw [rationalExecutionAt_agrees rows evalFuel index before decoded projection] at executed
  cases evaluated : (evalExpr rows evalFuel index).run before with
  | none => simp [evaluated] at executed
  | some transition =>
    rcases transition with ⟨result, after⟩
    simp [evaluated] at executed
    subst outcome
    cases result with
    | error error => simp [observeExecution] at success
    | ok actual =>
      simp [observeExecution] at success
      subst value
      exact checked_numeric_result decoded.property located admitted initial evaluated

private def compareRationals (left right : Rat) : Val :=
  .scalar (.boolean (decide (left < right)))

private theorem checkedNumericComparison (site : Span) (left right : Rat) :
    checkedArithmetic site (binaryValue profileLimits .lt (.number left) (.number right)) =
      pure (compareRationals left right) := by
  simp [compareRationals, binaryValue, affineBinary, numericParts, checkedArithmetic, comparison,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private def numericGuardReference (left : Charged Val) (right : _root_.Unit → Option (Charged Val)) :
    Option (Charged Val) :=
  (left.thenNumber fun a => do
    let rhs ← right ()
    rhs.thenNumber fun b => some ⟨.ok (compareRationals a b), 0⟩).map (Charged.prepend 1)

/-- Exact reached charge for a less-than row with rational-tree operands.
    Computing a left diagnostic does not require the right operand's value. -/
def numericGuardDemandAt (rows : Array Row) : Nat → Nat → List (String × Val) → Option ExpressionDemand
  | 0, _, _ => none
  | fuel+1, main, locals => do
    let row ← rows[main]?
    let .lt _ := row.op | none
    let .boolean := row.ty | none
    let [left, right] := row.children | none
    let lhs ← rationalRowsAt rows fuel left
    let rhs ← rationalRowsAt rows fuel right
    let paid ← rationalReference locals lhs.val
    let guard ← numericGuardReference paid (fun () => rationalReference locals rhs.val)
    return guard.toDemand

private def numericGuardAction (site : Span) (left right : CheckedM Val) : CheckedM Val := do
  tick
  let x ← left >>= checkedScalar
  let y ← right >>= checkedScalar
  checkedArithmetic site (binaryValue profileLimits .lt x y)

private theorem chargedNumericGuard (site : Span)
    (leftAgreement : AgreesWithCharge locals left lhsCharge)
    (leftKind : lhsCharge.NumberOrDiagnostic)
    (rightAgreement : AgreesWithCharge locals right rhsCharge)
    (rightKind : rhsCharge.NumberOrDiagnostic)
    (rightDefined : reference () = some rhsCharge) :
    ∃ paid, numericGuardReference lhsCharge reference = some paid ∧
      AgreesWithCharge locals (numericGuardAction site left right) paid := by
  let afterLeft (a : Rat) : Option (Charged Val) := do
    let rhs ← reference ()
    rhs.thenNumber fun b => some ⟨.ok (compareRationals a b), 0⟩
  let compare (x y : Value) := checkedArithmetic site (binaryValue profileLimits .lt x y)
  let afterValue (x : Value) := (right >>= checkedScalar) >>= compare x
  have continuation (a : Rat) :
      ∃ paid, afterLeft a = some paid ∧ AgreesWithCharge locals (afterValue (.number a)) paid := by
    have finish (b : Rat) :
        ∃ paid, some (Charged.mk (.ok (compareRationals a b)) 0) = some paid ∧
          AgreesWithCharge locals (compare (.number a) (.number b)) paid := by
      change ∃ paid, _ ∧ AgreesWithCharge locals
        (checkedArithmetic site (binaryValue profileLimits .lt (.number a) (.number b))) paid
      rw [checkedNumericComparison]
      exact ⟨_, rfl, .pure _⟩
    obtain ⟨paid, agrees, executed⟩ := AgreesWithCharge.readNumber rightAgreement rightKind _ _ finish
    exact ⟨paid, by simpa [afterLeft, rightDefined] using agrees, executed⟩
  obtain ⟨paid, exactLeft, composed⟩ :=
    AgreesWithCharge.readNumber leftAgreement leftKind afterLeft afterValue continuation
  refine ⟨paid.prepend 1, ?_, ?_⟩
  · change (lhsCharge.thenNumber afterLeft).map (Charged.prepend 1) = some _
    rw [exactLeft]
    rfl
  · exact AgreesWithCharge.bind_ok
      (resume := fun _ => (left >>= checkedScalar) >>= afterValue) .tick composed

private theorem checkedNumericGuard_charge (rows : Array Row) (sig : Signature)
    (records : RecordSchemas) (evalFuel checkFuel index left right : Nat) (types : TypeEnv)
    (site : Span) (parens : Bool) (context : Option Ty) (insideLoop : Bool) (before : VM)
    (located : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
    (lhs : {e : RationalExpr // RationalRows rows evalFuel left e})
    (rhs : {e : RationalExpr // RationalRows rows evalFuel right e})
    (leftProjection : rationalRowsAt rows evalFuel left = some lhs)
    (rightProjection : rationalRowsAt rows evalFuel right = some rhs)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) :
    ∃ paid, numericGuardDemandAt rows (evalFuel + 1) index before.env = some paid.toDemand ∧
      AgreesWithCharge before.env (evalExpr rows (evalFuel + 1) index) paid := by
  obtain ⟨first, foundLeft, _⟩ := lhs.property.located
  obtain ⟨second, foundRight, _⟩ := rhs.property.located
  obtain ⟨_, type, _, accepted⟩ := checkBinaryRow rows sig records types checked checkFuel index
    left right _ first second context insideLoop .lt parens located rfl foundLeft foundRight rfl admitted
  obtain ⟨_, childChecks⟩ := checkOrdinary_sound _ _ _ _ _ _ accepted
  obtain ⟨_, leftCheck⟩ := childChecks left (by simp)
  obtain ⟨_, rightCheck⟩ := childChecks right (by simp)
  obtain ⟨_, _, leftTyped⟩ := lhs.property.checked_typing leftCheck
  obtain ⟨_, _, rightTyped⟩ := rhs.property.checked_typing rightCheck
  obtain ⟨lhsCharge, leftDefined, leftKind, leftAgrees⟩ := leftTyped.charged initial
  obtain ⟨rhsCharge, rightDefined, rightKind, rightAgrees⟩ := rightTyped.charged initial
  rw [← rationalRows_execution _ _ _ _ lhs.property] at leftAgrees
  rw [← rationalRows_execution _ _ _ _ rhs.property] at rightAgrees
  obtain ⟨paid, computed, executes⟩ := chargedNumericGuard site leftAgrees leftKind rightAgrees rightKind
    (reference := fun () => rationalReference before.env rhs.val) rightDefined
  refine ⟨paid, ?_, ?_⟩
  · simp [numericGuardDemandAt, located, leftProjection, rightProjection, leftDefined, computed]
  · simpa [evalExpr, located, numericGuardAction, Ty.isNumber, checkedOption, liftOpt, Op.binary] using executes

/-- A checked arithmetic guard reaches its Boolean result or operand diagnostic
    at the exact charged step, with the prior trace unchanged. -/
theorem checkedNumericGuard_progress (rows : Array Row) (sig : Signature)
    (records : RecordSchemas) (evalFuel checkFuel index left right : Nat) (types : TypeEnv)
    (site : Span) (parens : Bool) (context : Option Ty) (insideLoop : Bool) (before : VM)
    (located : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
    (lhs : {e : RationalExpr // RationalRows rows evalFuel left e})
    (rhs : {e : RationalExpr // RationalRows rows evalFuel right e})
    (leftProjection : rationalRowsAt rows evalFuel left = some lhs)
    (rightProjection : rationalRowsAt rows evalFuel right = some rhs)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, numericGuardDemandAt rows (evalFuel + 1) index before.env = some demand ∧
      expressionExecutionAt rows (evalFuel + 1) index before = demand.run before := by
  obtain ⟨paid, defined, exactCharge⟩ := checkedNumericGuard_charge rows sig records evalFuel checkFuel
    index left right types site parens context insideLoop before located lhs rhs
    leftProjection rightProjection admitted initial
  exact ⟨paid.toDemand, defined, exactCharge.execution rfl within⟩

/-- The guard resource proof applies through the public expression checker. -/
theorem projectedNumericGuard_progress (rows : Array Row) (sig : Signature)
    (evalFuel checkFuel index left right : Nat) (types : TypeEnv) (site : Span) (parens : Bool) (before : VM)
    (located : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
    (lhs : {e : RationalExpr // RationalRows rows evalFuel left e})
    (rhs : {e : RationalExpr // RationalRows rows evalFuel right e})
    (leftProjection : rationalRowsAt rows evalFuel left = some lhs)
    (rightProjection : rationalRowsAt rows evalFuel right = some rhs)
    (admitted : checkRow rows sig (checkFuel + 1) types index = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, numericGuardDemandAt rows (evalFuel + 1) index before.env = some demand ∧
      expressionExecutionAt rows (evalFuel + 1) index before = demand.run before :=
  checkedNumericGuard_progress rows sig [] evalFuel checkFuel index left right types site parens none
    false before located lhs rhs leftProjection rightProjection admitted initial within

private def resumeChargedWhile (site : Span) (limit index : Nat) (body : CheckedM Flow)
    (paid : Charged Val) (before : VM) : Option (Except RuntimeError Flow × VM) :=
  match paid.run before with
  | some (.error error, after) => some (.error error, after)
  | some (.ok (.scalar (.boolean yes)), after) =>
    (whileContinue site limit index body yes).run after
  | _ => none

private theorem whileIteration_exactCharge (agrees : AgreesWithCharge locals condition paid)
    (aligned : before.env = locals) (within : before.steps ≤ 4096)
    (site : Span) (limit index : Nat) (body : CheckedM Flow) :
    (whileIteration condition site limit index body).run before =
      resumeChargedWhile site limit index body paid before := by
  have runCondition : condition before = paid.run before := agrees before aligned within
  simp only [whileIteration, resumeChargedWhile, Bind.bind, ExceptT.bind, ExceptT.run,
    ExceptT.mk, StateT.bind, runCondition]
  cases measured : paid.run before with
  | none => rfl
  | some transition =>
    rcases transition with ⟨answer, after⟩
    cases answer with
    | error error => rfl
    | ok value =>
      cases value <;> try rfl
      case scalar scalar => cases scalar <;> rfl

/-- The original loop step consumes the measured guard prefix before invoking
    any body. A shortage or diagnostic bypasses the continuation. -/
theorem checkedNumericWhileIteration_progress (rows : Array Row) (sig : Signature)
    (records : RecordSchemas) (checkFuel condition left right : Nat) (types : TypeEnv)
    (conditionSite loopSite : Span) (parens insideLoop : Bool) (before : VM)
    (limit index : Nat) (body : CheckedM Flow)
    (located : rows[condition]? = some ⟨⟨⟨.lt parens, [left, right]⟩, conditionSite⟩, .boolean⟩)
    (lhs : {e : RationalExpr // RationalRows rows 31 left e})
    (rhs : {e : RationalExpr // RationalRows rows 31 right e})
    (leftProjection : rationalRowsAt rows 31 left = some lhs)
    (rightProjection : rationalRowsAt rows 31 right = some rhs)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types condition none insideLoop = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ paid, numericGuardDemandAt rows 32 condition before.env = some paid.toDemand ∧
      (whileIteration (evalExpr rows 32 condition) loopSite limit index body).run before =
        resumeChargedWhile loopSite limit index body paid before := by
  obtain ⟨paid, measured, exactCharge⟩ := checkedNumericGuard_charge rows sig records 31 checkFuel
    condition left right types conditionSite parens none insideLoop before located lhs rhs
    leftProjection rightProjection admitted initial
  exact ⟨paid, measured, whileIteration_exactCharge exactCharge rfl within loopSite limit index body⟩

private def lengthValue (amount : Rat) : Value := .quantity amount metre

private def lengthMagnitude : Val → Option Rat
  | .scalar (.quantity amount dim) => if dim = metre then some amount else none
  | _ => none

private def Charged.thenLength (head : Charged Val) (next : Rat → Option (Charged Val)) :
    Option (Charged Val) :=
  match head.result with
  | .error error => some ⟨.error error, head.steps⟩
  | .ok value => do
    let amount ← lengthMagnitude value
    (next amount).map (Charged.prepend head.steps)

private def Charged.SuccessShape (charge : Charged Val) (shape : Val → Prop) : Prop :=
  match charge.result with
  | .ok value => shape value
  | .error _ => True

private def IsLength (value : Val) : Prop := ∃ amount, value = .scalar (lengthValue amount)

private theorem AgreesWithCharge.readLength (head : AgreesWithCharge locals action charged)
    (length : charged.SuccessShape IsLength) (reference : Rat → Option (Charged Val))
    (resume : Value → CheckedM Val) (shape : Val → Prop)
    (rest : ∀ amount, ∃ paid, reference amount = some paid ∧ paid.SuccessShape shape ∧
      AgreesWithCharge locals (resume (lengthValue amount)) paid) :
    ∃ paid, charged.thenLength reference = some paid ∧ paid.SuccessShape shape ∧
      AgreesWithCharge locals ((action >>= checkedScalar) >>= resume) paid := by
  rcases charged with ⟨outcome, steps⟩
  cases outcome with
  | error error =>
    exact ⟨_, rfl, True.intro,
      AgreesWithCharge.bind_error (AgreesWithCharge.bind_error head checkedScalar) resume⟩
  | ok value =>
    obtain ⟨amount, rfl⟩ := length
    obtain ⟨tail, defined, typed, agrees⟩ := rest amount
    have cast : AgreesWithCharge locals (checkedScalar (.scalar (lengthValue amount)))
        ⟨.ok (lengthValue amount), 0⟩ := .pure _
    have scalarRead : AgreesWithCharge locals (action >>= checkedScalar)
        ⟨.ok (lengthValue amount), steps⟩ := by
      simpa [Charged.prepend] using AgreesWithCharge.bind_ok head cast
    exact ⟨tail.prepend steps, by simp [Charged.thenLength, lengthMagnitude, lengthValue, defined],
      typed, AgreesWithCharge.bind_ok scalarRead agrees⟩

private def lengthSumCharge (site : Span) (amount : Rat) : Charged Val :=
  if profileLimits.maxBits < ratBits amount then ⟨.error (.diagnosed ⟨.resourceLimit, site⟩), 0⟩
  else ⟨.ok (.scalar (lengthValue amount)), 0⟩

private theorem lengthSumCharge_exact (site : Span) (left right : Rat) :
    (lengthSumCharge site (left + right)).SuccessShape IsLength ∧
      AgreesWithCharge locals
        (checkedArithmetic site (binaryValue profileLimits .add (lengthValue left) (lengthValue right)))
        (lengthSumCharge site (left + right)) := by
  have sum : binaryValue profileLimits .add (lengthValue left) (lengthValue right) =
      .ok (lengthValue (left + right)) := by
    simp [lengthValue, binaryValue, affineBinary, numericParts, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [sum]
  by_cases wide : profileLimits.maxBits < ratBits (left + right)
  · exact ⟨by simp [lengthSumCharge, wide, Charged.SuccessShape],
      by simpa [lengthSumCharge, lengthValue, checkedArithmetic, wide] using
        (AgreesWithCharge.diagnose (locals := locals) (α := Val) .resourceLimit site)⟩
  · exact ⟨by
      simp only [lengthSumCharge, if_neg wide]
      exact ⟨left + right, rfl⟩,
      by simpa [lengthSumCharge, lengthValue, checkedArithmetic, wide] using
        (AgreesWithCharge.pure (locals := locals) (Val.scalar (lengthValue (left + right))))⟩

private def literalLength (text unitName : String) : Val :=
  let scale : Rat := if unitName == "mm" then 1/1000 else if unitName == "cm" then 1/100 else 1
  .scalar (lengthValue (literalValue (sourceBytes text) * scale))

/-- The length profile admits unit literals, binding references and addition. -/
inductive LengthRows (rows : Array Row) : Nat → Nat → Prop where
  | literal {fuel index text unitName site}
      (located : rows[index]? = some ⟨⟨⟨.qty text unitName, []⟩, site⟩, .length⟩) :
      LengthRows rows (fuel + 1) index
  | ref {fuel index name site}
      (located : rows[index]? = some ⟨⟨⟨.ref name, []⟩, site⟩, .length⟩) :
      LengthRows rows (fuel + 1) index
  | add {fuel index left right site parens}
      (located : rows[index]? = some ⟨⟨⟨.add parens, [left, right]⟩, site⟩, .length⟩)
      (lhs : LengthRows rows fuel left) (rhs : LengthRows rows fuel right) :
      LengthRows rows (fuel + 1) index

private theorem LengthRows.located (witness : LengthRows rows fuel index) :
    ∃ row, rows[index]? = some row ∧ row.ty = .length := by
  cases witness with
  | literal source | ref source | add source _ _ => exact ⟨_, source, rfl⟩

private def lengthBinaryReference (left : Charged Val) (right : _root_.Unit → Option (Charged Val))
    (combine : Rat → Rat → Charged Val) : Option (Charged Val) :=
  (left.thenLength fun a => do
    let rhs ← right ()
    rhs.thenLength fun b => some (combine a b)).map (Charged.prepend 1)

private def lengthReferenceAt (rows : Array Row) :
    Nat → Nat → List (String × Val) → Option (Charged Val)
  | 0, _, _ => none
  | fuel+1, index, locals => do
    let row ← rows[index]?
    match row.op, row.children, row.ty with
    | .qty text unitName, [], .length => some ⟨.ok (literalLength text unitName), 2⟩
    | .ref name, [], .length => do
      let value ← locals.lookup name
      let _ ← lengthMagnitude value
      return ⟨.ok value, 1⟩
    | .add _, [left, right], .length => do
      let lhs ← lengthReferenceAt rows fuel left locals
      lengthBinaryReference lhs (fun () => lengthReferenceAt rows fuel right locals)
        (fun a b => lengthSumCharge row.site (a + b))
    | _, _, _ => none

private theorem checkedLocalType (row : Row) (name : String)
    (found : rows[index]? = some row) (op : row.op = .ref name) (children : row.children = [])
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked) :
    ∃ mutable, types.lookup name = some (row.ty, mutable) := by
  cases lookup : types.lookup name with
  | none => simp [checkRowIn, found, op, children, lookup] at admitted
  | some pair =>
    rcases pair with ⟨ty, mutable⟩
    have check : checkOrdinary row.ty ty types []
        (fun k => checkRowIn rows sig records checkFuel types k none insideLoop) = some checked := by
      simpa [checkRowIn, found, op, children, lookup] using admitted
    have same := (checkOrdinary_sound _ _ _ _ _ _ check).1
    exact ⟨mutable, by simp [same]⟩

private theorem chargedLocalScalar (row : Row) (name : String)
    (found : rows[index]? = some row) (op : row.op = .ref name) (children : row.children = [])
    (nonNumeric : row.ty.isNumber = false) (lookup : locals.lookup name = some value) :
    AgreesWithCharge locals (evalExpr rows (fuel + 1) index) ⟨.ok value, 1⟩ := by
  let fetch : CheckedM Val := do checkedOption ((← get).env.lookup name)
  have reads : AgreesWithCharge locals fetch ⟨.ok value, 0⟩ := by
    intro before aligned within
    have looked : before.env.lookup name = some value := by simpa [aligned] using lookup
    change ((liftOpt (before.env.lookup name)).map Except.ok) before =
      (Charged.mk (.ok value) 0).run before
    simp [looked, liftOpt, StateT.map, Pure.pure, StateT.pure, Charged.run, within]
  have whole := AgreesWithCharge.bind_ok (resume := fun _ => fetch) .tick reads
  simpa [evalExpr, found, op, children, nonNumeric, checkedOption, liftOpt, fetch, Charged.prepend] using whole

private def lengthBinaryAction (site : Span) (op : BinaryOp) (left right : CheckedM Val) :
    CheckedM Val := do
  tick
  let a ← left >>= checkedScalar
  let b ← right >>= checkedScalar
  checkedArithmetic site (binaryValue profileLimits op a b)

private theorem chargedLengthBinary_exact (site : Span) (op : BinaryOp)
    (lhs : AgreesWithCharge locals left lhsCharge) (lhsKind : lhsCharge.SuccessShape IsLength)
    (rhs : AgreesWithCharge locals right rhsCharge) (rhsKind : rhsCharge.SuccessShape IsLength)
    (rightDefined : reference () = some rhsCharge) (combine : Rat → Rat → Charged Val)
    (shape : Val → Prop)
    (finish : ∀ a b, (combine a b).SuccessShape shape ∧ AgreesWithCharge locals
      (checkedArithmetic site (binaryValue profileLimits op (lengthValue a) (lengthValue b))) (combine a b)) :
    ∃ paid, lengthBinaryReference lhsCharge reference combine = some paid ∧ paid.SuccessShape shape ∧
      AgreesWithCharge locals (lengthBinaryAction site op left right) paid := by
  let afterLeft (a : Rat) := do
    let paid ← reference ()
    paid.thenLength fun b => some (combine a b)
  let combineValue (x y : Value) := checkedArithmetic site (binaryValue profileLimits op x y)
  let readRight (x : Value) := (right >>= checkedScalar) >>= combineValue x
  have rest (a : Rat) : ∃ paid, afterLeft a = some paid ∧ paid.SuccessShape shape ∧
      AgreesWithCharge locals (readRight (lengthValue a)) paid := by
    obtain ⟨paid, exactRight, typed, executes⟩ := AgreesWithCharge.readLength rhs rhsKind
      (fun b => some (combine a b)) (combineValue (lengthValue a)) shape
      (fun b => ⟨_, rfl, (finish a b).1, (finish a b).2⟩)
    exact ⟨paid, by simpa [afterLeft, rightDefined] using exactRight, typed, executes⟩
  obtain ⟨paid, exactLeft, typed, executes⟩ := AgreesWithCharge.readLength lhs lhsKind
    afterLeft readRight shape rest
  refine ⟨paid.prepend 1, ?_, typed, ?_⟩
  · change (lhsCharge.thenLength afterLeft).map (Charged.prepend 1) = some _
    rw [exactLeft]
    rfl
  · exact AgreesWithCharge.bind_ok (resume := fun _ => (left >>= checkedScalar) >>= readRight) .tick executes

private theorem LengthRows.charged (witness : LengthRows rows evalFuel index)
    (admitted : checkRowIn rows sig records checkFuel types index context insideLoop = some checked)
    (initial : LocalsTyped types locals) :
    ∃ paid, lengthReferenceAt rows evalFuel index locals = some paid ∧ paid.SuccessShape IsLength ∧
      AgreesWithCharge locals (evalExpr rows evalFuel index) paid := by
  induction witness generalizing checkFuel context checked with
  | @literal fuel index text unitName site located =>
    refine ⟨⟨.ok (literalLength text unitName), 2⟩, by simp [lengthReferenceAt, located], ?_, ?_⟩
    · exact ⟨_, rfl⟩
    · have tail : AgreesWithCharge locals (do
          CompilerIteration.tick
          pure (literalLength text unitName)) ⟨.ok (literalLength text unitName), 1⟩ := by
        simpa [Charged.prepend] using (AgreesWithCharge.bind_ok
          (resume := fun (_ : _root_.Unit) => pure (literalLength text unitName))
          .tick (AgreesWithCharge.pure (locals := locals) (literalLength text unitName)))
      have whole := AgreesWithCharge.bind_ok
        (resume := fun (_ : _root_.Unit) => do
          CompilerIteration.tick
          pure (literalLength text unitName)) .tick tail
      simpa [evalExpr, located, literalLength, lengthValue, checkedOption, liftOpt, Charged.prepend] using whole
  | @ref fuel index name site located =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ checkFuel =>
      obtain ⟨mutable, binding⟩ := checkedLocalType _ name located rfl rfl admitted
      obtain ⟨value, lookup, typed⟩ := initial.lookup binding
      have length : value.HasType .length := typed
      cases value <;> simp [Val.HasType] at length
      rename_i scalar
      obtain ⟨amount, rfl⟩ := Val.HasType.lengthShape typed
      refine ⟨⟨.ok (.scalar (lengthValue amount)), 1⟩, ?_, ⟨amount, rfl⟩, chargedLocalScalar _ name located rfl rfl rfl lookup⟩
      simp [lengthReferenceAt, located, lookup, lengthMagnitude, lengthValue]
  | @add fuel index left right site parens located lhs rhs leftIH rightIH =>
    cases checkFuel with
    | zero => simp [checkRowIn] at admitted
    | succ checkFuel =>
      obtain ⟨first, foundLeft, _⟩ := lhs.located
      obtain ⟨second, foundRight, _⟩ := rhs.located
      obtain ⟨_, _, _, accepted⟩ := checkBinaryRow rows sig records types checked checkFuel index
        left right _ first second context insideLoop .add parens located rfl foundLeft foundRight rfl admitted
      obtain ⟨_, children⟩ := checkOrdinary_sound _ _ _ _ _ _ accepted
      obtain ⟨_, leftCheck⟩ := children left (by simp)
      obtain ⟨_, rightCheck⟩ := children right (by simp)
      obtain ⟨a, leftDefined, leftKind, leftAgrees⟩ := leftIH leftCheck
      obtain ⟨b, rightDefined, rightKind, rightAgrees⟩ := rightIH rightCheck
      let rightReference := fun (_ : _root_.Unit) => lengthReferenceAt rows fuel right locals
      obtain ⟨paid, defined, typed, executes⟩ := chargedLengthBinary_exact site .add
        leftAgrees leftKind rightAgrees rightKind (reference := rightReference) rightDefined
        (fun a b => lengthSumCharge site (a + b)) IsLength (lengthSumCharge_exact site)
      refine ⟨paid, ?_, typed, ?_⟩
      · simpa [lengthReferenceAt, located, leftDefined, rightReference] using defined
      · simpa [evalExpr, located, Ty.isNumber, Op.binary, checkedOption, liftOpt, lengthBinaryAction] using executes

private def lengthGuardDemandAt (rows : Array Row) :
    Nat → Nat → List (String × Val) → Option ExpressionDemand
  | 0, _, _ => none
  | fuel+1, index, locals => do
    let row ← rows[index]?
    let .lt _ := row.op | none
    let .boolean := row.ty | none
    let [left, right] := row.children | none
    let lhs ← lengthReferenceAt rows fuel left locals
    let charge ← lengthBinaryReference lhs (fun () => lengthReferenceAt rows fuel right locals)
      (fun a b => ⟨.ok (compareRationals a b), 0⟩)
    return charge.toDemand

/-- Charge the original guard as a Boolean lookup or a comparison on the
    supported scalar domains. Each comparison uses left-to-right evaluation. -/
def guardDemandAt (rows : Array Row) : Nat → Nat → List (String × Val) → Option ExpressionDemand
  | 0, _, _ => none
  | fuel+1, index, locals =>
    match rows[index]? with
    | some ⟨⟨⟨.ref name, []⟩, _⟩, .boolean⟩ => do
      let some (.scalar (.boolean yes)) := locals.lookup name | none
      return (Charged.mk (.ok (.scalar (.boolean yes))) 1).toDemand
    | _ =>
      (numericGuardDemandAt rows (fuel+1) index locals).orElse
        (fun () => lengthGuardDemandAt rows (fuel+1) index locals)

/-- A guard projection records the source form and both comparison operands. -/
inductive GuardRows (rows : Array Row) : Nat → Nat → Prop where
  | ref {fuel index name site}
      (located : rows[index]? = some ⟨⟨⟨.ref name, []⟩, site⟩, .boolean⟩) :
      GuardRows rows (fuel + 1) index
  | numeric {fuel index left right site parens}
      {lhs : {e : RationalExpr // RationalRows rows fuel left e}}
      {rhs : {e : RationalExpr // RationalRows rows fuel right e}}
      (located : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
      (leftProjection : rationalRowsAt rows fuel left = some lhs)
      (rightProjection : rationalRowsAt rows fuel right = some rhs) :
      GuardRows rows (fuel + 1) index
  | length {fuel index left right site parens}
      (located : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
      (lhs : LengthRows rows fuel left) (rhs : LengthRows rows fuel right) :
      GuardRows rows (fuel + 1) index

/-- Construct a checked length projection by following the indexed operands. -/
def lengthRowsAt (rows : Array Row) : (fuel index : Nat) → Option (PLift (LengthRows rows fuel index))
  | 0, _ => none
  | fuel+1, index =>
    match source : rows[index]? with
    | some ⟨⟨⟨.qty _ _, []⟩, _⟩, .length⟩ => some ⟨.literal source⟩
    | some ⟨⟨⟨.ref _, []⟩, _⟩, .length⟩ => some ⟨.ref source⟩
    | some ⟨⟨⟨.add _, [left, right]⟩, _⟩, .length⟩ => do
      let lhs ← lengthRowsAt rows fuel left
      let rhs ← lengthRowsAt rows fuel right
      return ⟨.add source lhs.down rhs.down⟩
    | _ => none

/-- Reconstruct a guard projection from the original row and operand indices.
    The separate static check supplies type and scope admission. -/
def guardRowsAt (rows : Array Row) : (fuel index : Nat) → Option (PLift (GuardRows rows fuel index))
  | 0, _ => none
  | fuel+1, index =>
    match source : rows[index]? with
    | some ⟨⟨⟨.ref _, []⟩, _⟩, .boolean⟩ => some ⟨.ref source⟩
    | some ⟨⟨⟨.lt _, [left, right]⟩, _⟩, .boolean⟩ =>
      match l : rationalRowsAt rows fuel left, r : rationalRowsAt rows fuel right with
      | some _, some _ => some ⟨.numeric source l r⟩
      | _, _ => do
        let lhs ← lengthRowsAt rows fuel left
        let rhs ← lengthRowsAt rows fuel right
        return ⟨.length source lhs.down rhs.down⟩
    | _ => none

private theorem LengthRows.notNumeric (witness : LengthRows rows fuel index) :
    rationalRowsAt rows fuel index = none := by
  obtain ⟨row, source, typed⟩ := witness.located
  cases projected : rationalRowsAt rows fuel index with
  | none => rfl
  | some decoded =>
    obtain ⟨numeric, found, number⟩ := decoded.property.located
    rw [source] at found
    cases found
    simp [typed, Ty.isNumber] at number

private theorem checkedLengthGuard_charge
    (source : rows[index]? = some ⟨⟨⟨.lt parens, [left, right]⟩, site⟩, .boolean⟩)
    (lhs : LengthRows rows evalFuel left) (rhs : LengthRows rows evalFuel right)
    (admitted : checkRowIn rows sig records (checkFuel + 1) types index context insideLoop = some checked)
    (initial : LocalsTyped types locals) :
    ∃ paid, lengthGuardDemandAt rows (evalFuel + 1) index locals = some paid.toDemand ∧
      AgreesWithCharge locals (evalExpr rows (evalFuel + 1) index) paid := by
  obtain ⟨first, foundLeft, _⟩ := lhs.located
  obtain ⟨second, foundRight, _⟩ := rhs.located
  obtain ⟨_, _, _, accepted⟩ := checkBinaryRow rows sig records types checked checkFuel index
    left right _ first second context insideLoop .lt parens source rfl foundLeft foundRight rfl admitted
  obtain ⟨_, children⟩ := checkOrdinary_sound _ _ _ _ _ _ accepted
  obtain ⟨_, leftCheck⟩ := children left (by simp)
  obtain ⟨_, rightCheck⟩ := children right (by simp)
  obtain ⟨a, leftDefined, leftKind, leftAgrees⟩ := lhs.charged leftCheck initial
  obtain ⟨b, rightDefined, rightKind, rightAgrees⟩ := rhs.charged rightCheck initial
  let compare (a b : Rat) : Charged Val := ⟨.ok (compareRationals a b), 0⟩
  let rightReference := fun (_ : _root_.Unit) => lengthReferenceAt rows evalFuel right locals
  have finish (a b : Rat) : (compare a b).SuccessShape (fun _ => True) ∧ AgreesWithCharge locals
      (checkedArithmetic site (binaryValue profileLimits .lt (lengthValue a) (lengthValue b)))
      (compare a b) := by
    have less : binaryValue profileLimits .lt (lengthValue a) (lengthValue b) =
        .ok (.boolean (decide (a < b))) := by
      simp [lengthValue, binaryValue, affineBinary, numericParts, Bind.bind, Except.bind, Pure.pure,
        Except.pure, comparison]
    exact ⟨True.intro, by simpa [less, compare, compareRationals, checkedArithmetic] using
      (AgreesWithCharge.pure (locals := locals) (compareRationals a b))⟩
  obtain ⟨paid, observed, _, executes⟩ := chargedLengthBinary_exact site .lt leftAgrees leftKind
    rightAgrees rightKind (reference := rightReference) rightDefined compare (fun _ => True) finish
  refine ⟨paid, ?_, ?_⟩
  · simp [lengthGuardDemandAt, source, leftDefined]
    change (lengthBinaryReference a rightReference compare).bind (fun charge => some charge.toDemand) =
      some paid.toDemand
    simp [observed]
  · simpa [evalExpr, source, Ty.isNumber, Op.binary, checkedOption, liftOpt, lengthBinaryAction] using executes

private theorem checkedGuard_charge {before : VM} (witness : GuardRows rows evalFuel index)
    (admitted : checkRowIn rows sig records checkFuel types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) :
    ∃ paid, guardDemandAt rows evalFuel index before.env = some paid.toDemand ∧
      AgreesWithCharge before.env (evalExpr rows evalFuel index) paid := by
  cases checkFuel with
  | zero => simp [checkRowIn] at admitted
  | succ checkFuel =>
    cases witness with
    | @ref fuel index name site located =>
      obtain ⟨mutable, binding⟩ := checkedLocalType _ name located rfl rfl admitted
      obtain ⟨value, lookup, typed⟩ := initial.lookup binding
      obtain ⟨yes, rfl⟩ := Val.HasType.booleanShape typed
      exact ⟨_, by simp [guardDemandAt, located, lookup],
        chargedLocalScalar _ name located rfl rfl rfl lookup⟩
    | @numeric fuel index left right site parens lhs rhs located leftProjection rightProjection =>
      obtain ⟨paid, measured, executes⟩ := checkedNumericGuard_charge rows sig records fuel checkFuel
        index left right types site parens context insideLoop before located lhs rhs
        leftProjection rightProjection admitted initial
      exact ⟨paid, by simp [guardDemandAt, located, measured, Option.orElse], executes⟩
    | @length fuel index left right site parens located lhs rhs =>
      obtain ⟨paid, measured, executes⟩ := checkedLengthGuard_charge located lhs rhs admitted initial
      have numeric : numericGuardDemandAt rows (fuel + 1) index before.env = none := by
        simp [numericGuardDemandAt, located, lhs.notNumeric]
      exact ⟨paid, by simp [guardDemandAt, located, numeric, measured, Option.orElse], executes⟩

/-- The guard projection reports the exact reachable outcome and charge under
    the current locals and the remaining checker budget. -/
theorem checkedGuard_progress {before : VM} (witness : GuardRows rows fuel index)
    (admitted : checkRowIn rows sig records checkFuel types index context insideLoop = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, guardDemandAt rows fuel index before.env = some demand ∧
      expressionExecutionAt rows fuel index before = demand.run before := by
  obtain ⟨paid, measured, executes⟩ := checkedGuard_charge witness admitted initial
  exact ⟨paid.toDemand, measured, executes.execution rfl within⟩

theorem projectedGuard_progress {before : VM} (witness : GuardRows rows fuel index)
    (admitted : checkRow rows sig checkFuel types index = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096) :
    ∃ demand, guardDemandAt rows fuel index before.env = some demand ∧
      expressionExecutionAt rows fuel index before = demand.run before :=
  checkedGuard_progress witness admitted initial within

/-- The original loop step uses the exact resource charge of a projected
    guard before it consumes the Boolean result or evaluates the body. -/
theorem checkedWhileGuard_progress {before : VM} (witness : GuardRows rows 32 condition)
    (admitted : checkRowIn rows sig records checkFuel types condition none insideLoop = some checked)
    (initial : LocalsTyped types before.env) (within : before.steps ≤ 4096)
    (site : Span) (limit index : Nat) (body : CheckedM Flow) :
    ∃ paid, guardDemandAt rows 32 condition before.env = some paid.toDemand ∧
      (whileIteration (evalExpr rows 32 condition) site limit index body).run before =
        resumeChargedWhile site limit index body paid before := by
  obtain ⟨paid, measured, executes⟩ := checkedGuard_charge witness admitted initial
  exact ⟨paid, measured, whileIteration_exactCharge executes rfl within site limit index body⟩

private def whileHeaderReady (rows : Array Row) (statement : Row) : Bool :=
  match statement.op, statement.children with
  | .whileLoop, condition :: limit :: _ =>
    (guardRowsAt rows 32 condition).isSome && (rationalRowsAt rows 32 limit).isSome
  | .whileLoop, _ => false
  | _, _ => true

/-- Every while header in the indexed module has an executable
    projection at the expression depth used by the worker. -/
def whileHeadersReady (rows : Array Row) : Bool :=
  rows.all (whileHeaderReady rows)

theorem whileHeader_projections {rows : Array Row} {index : Nat}
    (ready : whileHeadersReady rows = true)
    (source : rows[index]? = some ⟨⟨⟨.whileLoop, condition :: limit :: body⟩, site⟩, ty⟩) :
    ∃ guardTree limitTree,
      guardRowsAt rows 32 condition = some guardTree ∧ rationalRowsAt rows 32 limit = some limitTree := by
  obtain ⟨inRange, fetched⟩ := Array.getElem?_eq_some_iff.mp source
  have accepted := (Array.all_eq_true.mp ready) index inRange
  rw [fetched] at accepted
  change ((guardRowsAt rows 32 condition).isSome && (rationalRowsAt rows 32 limit).isSome) =
    true at accepted
  obtain ⟨guardReady, limitReady⟩ := Bool.and_eq_true_iff.mp accepted
  cases guardFound : guardRowsAt rows 32 condition with
  | none => simp [guardFound] at guardReady
  | some guardTree =>
    cases limitFound : rationalRowsAt rows 32 limit with
    | none => simp [limitFound] at limitReady
    | some limitTree => exact ⟨guardTree, limitTree, rfl, rfl⟩

/-- At a typed frame, both expressions of an admitted while header have
    exact charges. Each characterization applies at the frame and budget
    at which the evaluator reads that expression. -/
theorem checkedWhileHeader_progress {rows : Array Row} {index : Nat} {before : VM}
    (ready : whileHeadersReady rows = true)
    (source : rows[index]? = some ⟨⟨⟨.whileLoop, condition :: limit :: body⟩, site⟩, ty⟩)
    (admitted : checkRowIn rows sig records (fuel + 1) base index none insideLoop = some checked)
    (initial : LocalsTyped base before.env) (within : before.steps ≤ 4096) :
    ∃ guardDemand limitDemand,
      guardDemandAt rows 32 condition before.env = some guardDemand ∧
      rationalDemandAt rows 32 limit before.env = some limitDemand ∧
      expressionExecutionAt rows 32 condition before = guardDemand.run before ∧
      expressionExecutionAt rows 32 limit before = limitDemand.run before := by
  obtain ⟨guardTree, limitTree, _, limitProjection⟩ := whileHeader_projections ready source
  obtain ⟨kids, children⟩ := checkRowIn_children rows sig records source admitted
  change (condition :: limit :: body).mapM (fun key => rows[key]?) = some kids at children
  obtain ⟨guardRow, boundRow, bodyRows, _, _, resolved, guardTy, boundTy⟩ :=
    resolvedWhileChildren rows sig records source children admitted
  obtain ⟨_, _, _, _, guardAccepted, boundAccepted, _⟩ :=
    checkedWhile_body rows sig records base checked fuel index condition limit body site ty
      guardRow boundRow bodyRows insideLoop source resolved guardTy boundTy admitted
  obtain ⟨guardDemand, measuredGuard, ranGuard⟩ :=
    checkedGuard_progress guardTree.down guardAccepted initial within
  obtain ⟨limitDemand, measuredLimit, ranLimit⟩ :=
    checkedNumericProjection_progress rows sig records 32 fuel limit base none insideLoop before
      limitTree limitProjection boundAccepted initial within
  rw [rationalExecutionAt_agrees rows 32 limit before limitTree limitProjection] at ranLimit
  exact ⟨guardDemand, limitDemand, measuredGuard, measuredLimit, ranGuard, ranLimit⟩

/-- The row shapes dispatched by the worker expression evaluator. A module
    entry call is handled outside this expression grammar. -/
def workerExprForm (row : Row) : Bool :=
  match row.op, row.children with
  | .ref _, [] | .num _, [] | .decimal _, [] | .qty .., [] => true
  | .array, _ | .construct _, _ => true
  | .range, [_] | .neg _, [_] => true
  | .add _, [_, _] | .sub _, [_, _] | .mul _, [_, _] | .div _, [_, _] | .lt _, [_, _] => true
  | _, _ => false

def workerExprReady (rows : Array Row) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, index =>
    (rows[index]?).any fun row => workerExprForm row && row.children.all (workerExprReady rows fuel)

/-- An expression and all its indexed operands fit the worker's expression
    grammar and depth. Static typing and dynamic resources are separate. -/
inductive WorkerExprRows (rows : Array Row) : Nat → Nat → Prop where
  | node {fuel index row} (source : rows[index]? = some row) (form : workerExprForm row = true)
      (operands : ∀ child ∈ row.children, WorkerExprRows rows fuel child) :
      WorkerExprRows rows (fuel + 1) index

theorem workerExprReady_spec :
    workerExprReady rows fuel index = true ↔ WorkerExprRows rows fuel index := by
  induction fuel generalizing index with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [workerExprReady]
    · intro witness
      cases witness
  | succ fuel ih =>
    constructor
    · intro accepted
      cases source : rows[index]? with
      | none => simp [workerExprReady, source] at accepted
      | some row =>
        have checked : (workerExprForm row && row.children.all (workerExprReady rows fuel)) = true := by
          simpa only [workerExprReady, source, Option.any_some] using accepted
        obtain ⟨form, operands⟩ := Bool.and_eq_true_iff.mp checked
        exact .node source form fun child member => (ih (index := child)).mp
          (List.all_eq_true.mp operands child member)
    · intro witness
      cases witness with
      | node source form operands =>
        simp only [workerExprReady, source, Option.any_some, form, Bool.true_and]
        exact List.all_eq_true.mpr fun child member => (ih (index := child)).mpr (operands child member)

/-- The operand and nested-block positions used by the worker statement
    evaluator. An empty loop body is still a block and consumes nesting depth. -/
def workerStatementParts (row : Row) : Option (List Nat × Option (List Nat)) :=
  match row.op, row.children with
  | .varDecl _, [rhs] | .varRational _, [rhs] | .letDecl _, [rhs] | .assign _, [rhs] | .ret, [rhs] =>
    some ([rhs], none)
  | .stopLoop, [] | .nextLoop, [] => some ([], none)
  | .forLoop _, rhs :: body => some ([rhs], some body)
  | .whileLoop, condition :: limit :: body => some ([condition, limit], some body)
  | _, _ => none

def workerBlockReady (rows : Array Row) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, keys => keys.all fun key =>
    (rows[key]?.bind workerStatementParts).any fun (operands, body) =>
      operands.all (workerExprReady rows 32) && body.all (workerBlockReady rows fuel)

mutual
  /-- A statement has executable operands and, when present, an executable nested block. -/
  inductive WorkerStatementRows (rows : Array Row) : Nat → Nat → Prop where
    | node {fuel key row operands body}
        (source : rows[key]? = some row) (classified : workerStatementParts row = some (operands, body))
        (operandsReady : ∀ child ∈ operands, WorkerExprRows rows 32 child)
        (bodyReady : ∀ block, body = some block → WorkerBlockRows rows fuel block) :
        WorkerStatementRows rows fuel key

  /-- Every statement in a worker block has executable syntax, including the
      statements after a return and the bodies of loops that may never run. -/
  inductive WorkerBlockRows (rows : Array Row) : Nat → List Nat → Prop where
    | block {fuel keys} (each : ∀ key ∈ keys, WorkerStatementRows rows fuel key) :
        WorkerBlockRows rows (fuel + 1) keys
end

theorem workerBlockReady_spec :
    workerBlockReady rows fuel keys = true ↔ WorkerBlockRows rows fuel keys := by
  induction fuel generalizing keys with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [workerBlockReady]
    · intro witness
      cases witness
  | succ fuel ih =>
    constructor
    · intro accepted
      refine .block ?_
      intro key member
      have checked := List.all_eq_true.mp accepted key member
      cases source : rows[key]? with
      | none => simp [source] at checked
      | some row =>
        cases classified : workerStatementParts row with
        | none => simp [source, classified] at checked
        | some parts =>
          rcases parts with ⟨operands, body⟩
          have localCheck : (operands.all (workerExprReady rows 32) &&
              body.all (workerBlockReady rows fuel)) = true := by
            simpa [source, classified] using checked
          obtain ⟨allOperands, allBlocks⟩ := Bool.and_eq_true_iff.mp localCheck
          refine .node source classified ?_ ?_
          · intro child belongs
            exact workerExprReady_spec.mp (List.all_eq_true.mp allOperands child belongs)
          · intro block found
            exact (ih (keys := block)).mp ((Option.all_eq_true _ _).mp allBlocks block found)
    · intro witness
      cases witness with
      | block each =>
        simp only [workerBlockReady]
        apply List.all_eq_true.mpr
        intro key member
        cases each key member with
        | node source classified allOperands allBlocks =>
          simp only [source, Option.bind_some, classified, Option.any_some, Bool.and_eq_true_iff]
          exact ⟨List.all_eq_true.mpr fun child belongs => workerExprReady_spec.mpr (allOperands child belongs),
            (Option.all_eq_true _ _).mpr fun block found => (ih (keys := block)).mpr (allBlocks block found)⟩

theorem WorkerBlockRows.forHeader {rows : Array Row} {key fuel : Nat} {keys : List Nat} {site : Span}
    (ready : WorkerBlockRows rows (fuel + 1) keys) (member : key ∈ keys)
    (source : rows[key]? = some ⟨⟨⟨.forLoop name, rhs :: body⟩, site⟩, ty⟩) :
    WorkerExprRows rows 32 rhs ∧ WorkerBlockRows rows fuel body := by
  cases ready with
  | block each =>
    cases each key member with
    | @node _ _ row operands nested found classified allOperands allBlocks =>
      have same := Option.some.inj (found.symm.trans source)
      subst row
      change some ([rhs], some body) = some (operands, nested) at classified
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj classified)
      exact ⟨allOperands rhs (by simp), allBlocks body rfl⟩

/-- Structural executable admission for the original worker body and its
    entry arguments, together with the executable projection of every while
    header. The separate type checker supplies local and result types. -/
structure WorkerCodeRows (rows : Array Row) (arguments statements : List Nat) : Prop where
  argumentsReady : ∀ key ∈ arguments, WorkerExprRows rows 32 key
  workerReady : WorkerBlockRows rows 32 statements
  whileReady : whileHeadersReady rows = true

def workerCodeReady (rows : Array Row) (arguments statements : List Nat) : Bool :=
  arguments.all (workerExprReady rows 32) &&
    (workerBlockReady rows 32 statements && whileHeadersReady rows)

theorem workerCodeReady_spec {arguments statements : List Nat} :
    workerCodeReady rows arguments statements = true ↔ WorkerCodeRows rows arguments statements := by
  simp only [workerCodeReady, Bool.and_eq_true_iff, List.all_eq_true, workerExprReady_spec,
    workerBlockReady_spec]
  exact ⟨fun ⟨argumentsReady, workerReady, whileReady⟩ => ⟨argumentsReady, workerReady, whileReady⟩,
    fun witness => ⟨witness.argumentsReady, witness.workerReady, witness.whileReady⟩⟩

abbrev InputRequest := List (String × Rat)

private structure Collection where
  name : String
  recordName : String
  parallelSite : Span
  workerSite : Span
  count : Nat

private structure ModuleParts where
  inputs : List String
  records : RecordSchemas
  fn : Row
  fnIndex : Nat
  signature : Signature
  collection : Option Collection
  binding : Row

private def checkedCollectionSignature (sig : Signature) (plan : Collection) : Option Collection := do
  let some (_, .integer) := sig.parameter | none
  guard (sig.result == .record plan.recordName)
  guard (plan.count ≤ 4096)
  return plan

private theorem checkedCollectionSignature_sound (sig : Signature) (plan checked : Collection)
    (admitted : checkedCollectionSignature sig plan = some checked) :
    (∃ name, sig.parameter = some (name, .integer)) ∧ sig.result = .record checked.recordName := by
  cases hasParam : sig.parameter with
  | none => simp [checkedCollectionSignature, hasParam] at admitted
  | some param =>
    rcases param with ⟨name, ty⟩
    cases ty <;> simp only [checkedCollectionSignature, hasParam] at admitted
    all_goals try contradiction
    obtain ⟨resultTy, rest⟩ := passedGuard admitted
    obtain ⟨_, same⟩ := passedGuard rest
    have planEq := Option.some.inj same
    subst checked
    exact ⟨⟨name, rfl⟩, by simpa using resultTy⟩

private def checkedCollection (p : Array Row) (sig : Signature) (fn : Row) : Option Collection := do
  let .collectFn name collected recordName := fn.op | none
  let [parallel] := fn.children | none
  let parallel ← p[parallel]?
  let .parallelCollect index target bound := parallel.op | none
  let [worker] := parallel.children | none
  let worker ← p[worker]?
  guard (fn.ty == .stmt && parallel.ty == .stmt && worker.ty == .record recordName)
  guard (collected == target && index != sig.name && worker.op == .emitCall sig.name index &&
    worker.children.isEmpty && decimalToken bound false)
  let count := (literalValue (sourceBytes bound)).num.toNat
  checkedCollectionSignature sig ⟨name, recordName, parallel.site, worker.site, count⟩

private theorem checkedCollection_types (p : Array Row) (sig : Signature) (fn : Row)
    (plan : Collection) (admitted : checkedCollection p sig fn = some plan) :
    (∃ name, sig.parameter = some (name, .integer)) ∧ sig.result = .record plan.recordName := by
  unfold checkedCollection at admitted
  split at admitted
  next =>
    split at admitted
    next =>
      obtain ⟨parallel, _, rest⟩ := Option.bind_eq_some_iff.mp admitted
      split at rest
      next =>
        split at rest
        next =>
          obtain ⟨worker, _, rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨_, rest⟩ := passedGuard rest
          obtain ⟨_, checked⟩ := passedGuard rest
          exact checkedCollectionSignature_sound _ _ _ checked
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

private def recordSchema (row : Row) : Option (String × List String) := do
  let .recordDecl name fields := row.op | none
  guard (row.children.isEmpty && row.ty == .stmt && moduleBindingName (sourceBytes name))
  guard (!fields.isEmpty && fields.all (fun label => localBindingName (sourceBytes label)))
  guard fields.Nodup
  return (name, fields)

private def moduleEntries (p : Array Row) (children : List Nat) :
    Option (Nat × Nat × Option Row × List Nat) := do
  let binding :: entryIndex :: earlier := children.reverse | none
  let entry ← p[entryIndex]?
  match entry.op with
  | .collectFn .. => do
    let worker :: declarations := earlier | none
    pure (binding, worker, some entry, declarations)
  | _ => pure (binding, entryIndex, none, earlier)

private theorem moduleEntries_mem (p : Array Row) (children : List Nat) (binding worker : Nat)
    (collectionRow : Option Row) (declarations : List Nat)
    (admitted : moduleEntries p children = some (binding, worker, collectionRow, declarations)) :
    binding ∈ children ∧ worker ∈ children := by
  cases splitChildren : children.reverse with
  | nil => simp [moduleEntries, splitChildren] at admitted
  | cons tailBinding tail =>
    cases tail with
    | nil => simp [moduleEntries, splitChildren] at admitted
    | cons entryIndex earlier =>
      cases atEntry : p[entryIndex]? with
      | none => simp [moduleEntries, splitChildren, atEntry] at admitted
      | some entry =>
        simp [moduleEntries, splitChildren, atEntry] at admitted
        cases entryOp : entry.op <;> simp [entryOp] at admitted
        all_goals first
          | obtain ⟨rfl, rfl, _, _⟩ := admitted
            exact ⟨List.mem_reverse.mp (by rw [splitChildren]; simp),
              List.mem_reverse.mp (by rw [splitChildren]; simp)⟩
          | skip
        case collectFn =>
          cases earlier with
          | nil => simp at admitted
          | cons f rest =>
            simp at admitted
            obtain ⟨rfl, rfl, _, _⟩ := admitted
            exact ⟨List.mem_reverse.mp (by rw [splitChildren]; simp),
              List.mem_reverse.mp (by rw [splitChildren]; simp)⟩

private def checkResultSchema (sig : Signature) (schemas : RecordSchemas) : Option _root_.Unit :=
  match sig.result with
  | .record name => guard ((schemas.lookup name).isSome)
  | _ => pure ()

private def moduleParts (p : Array Row) : Option ModuleParts := do
  let root ← p.back?
  let .program .. := root.op | none
  let (b, f, collectionRow, reversedDeclarations) ← moduleEntries p root.children
  let declarations ← reversedDeclarations.reverse.mapM fun index => p[index]?
  let (inputs, records) := declarations.partition fun row => match row.op with
    | .inputRational _ => true
    | _ => false
  guard (inputs.length ≤ 16)
  let fn ← p[f]?
  let sig ← fn.op.signature
  let collection ← collectionRow.mapM (checkedCollection p sig)
  let binding ← p[b]?
  guard (binding.op == .binding && sig.name != "result")
  let names ← inputs.mapM fun row => do
    let .inputRational name := row.op | none
    guard (row.children.isEmpty && row.ty == .stmt && moduleBindingName (sourceBytes name))
    return name
  let schemas ← records.mapM recordSchema
  let extra := collection.toList.map (·.name)
  guard ((names ++ schemas.map Prod.fst ++ [sig.name, "result"] ++ extra).Nodup)
  checkResultSchema sig schemas
  return ⟨names, schemas, fn, f, sig, collection, binding⟩

private structure ModuleLocations (p : Array Row) (parts : ModuleParts) : Prop where
  root : ∃ row modName version bindingIndex,
    p.back? = some row ∧ row.op = .program modName version ∧
      bindingIndex ∈ row.children ∧ p[bindingIndex]? = some parts.binding ∧
      parts.fnIndex ∈ row.children
  worker : p[parts.fnIndex]? = some parts.fn
  signature : parts.fn.op.signature = some parts.signature
  binding : parts.binding.op = .binding
  collection : ∀ plan, parts.collection = some plan →
    (∃ name, parts.signature.parameter = some (name, .integer)) ∧
      parts.signature.result = .record plan.recordName
  resultSchema : ∀ name, parts.signature.result = .record name →
    ∃ labels, parts.records.lookup name = some labels

private theorem moduleParts_locations (p : Array Row) (parts : ModuleParts)
    (admitted : moduleParts p = some parts) : ModuleLocations p parts := by
  unfold moduleParts at admitted
  obtain ⟨root, atRoot, rest⟩ := Option.bind_eq_some_iff.mp admitted
  cases rootOp : root.op <;> simp only [rootOp] at rest
  all_goals try contradiction
  case program modName version =>
    obtain ⟨⟨bindingIndex, index, collectionRow, reversed⟩, entries, rest⟩ :=
      Option.bind_eq_some_iff.mp rest
    obtain ⟨bindingInRoot, workerInRoot⟩ :=
      moduleEntries_mem p root.children bindingIndex index collectionRow reversed entries
    obtain ⟨declarations, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, rest⟩ := passedGuard rest
    obtain ⟨fn, atFn, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨sig, signature, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨collection, collected, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨binding, atBinding, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bindingRule, rest⟩ := passedGuard rest
    obtain ⟨names, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨schemas, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, rest⟩ := passedGuard rest
    obtain ⟨_, checkedSchema, finish⟩ := Option.bind_eq_some_iff.mp rest
    have partsEq : ModuleParts.mk names schemas fn index sig collection binding = parts :=
      Option.some.inj finish
    subst parts
    refine ⟨⟨root, modName, version, bindingIndex, atRoot, rootOp, bindingInRoot, atBinding,
      workerInRoot⟩, atFn, signature, ?_, ?_, ?_⟩
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp bindingRule).1
    · intro plan planEq
      change collection = some plan at planEq
      subst collection
      cases collectionRow with
      | none => simp at collected
      | some row =>
        cases found : checkedCollection p sig row with
        | none => simp [found] at collected
        | some inferred =>
          have same : inferred = plan := by simpa [found] using collected
          subst inferred
          exact checkedCollection_types p sig row plan found
    · intro name declared
      change sig.result = .record name at declared
      cases schema : schemas.lookup name with
      | none => simp [checkResultSchema, declared, schema, guard] at checkedSchema
      | some labels => exact ⟨labels, rfl⟩

def inputNames (rows : List Row) : Option (List String) :=
  (moduleParts rows.toArray).map (·.inputs)

/-- The request has the declared names in source order and an exact,
    bounded Rational for every name. -/
def checkedInputs (limits : Limits) (names : List String) (request : InputRequest) :
    Option (List (String × Val)) :=
  if request.map Prod.fst == names && request.all (fun (_, q) => decide (ratBits q ≤ limits.maxBits)) then
    some (request.map fun (name, q) => (name, .scalar (.number q)))
  else none

theorem mismatched_input_names_rejected (limits : Limits) (names : List String) (request : InputRequest)
    (different : request.map Prod.fst ≠ names) : checkedInputs limits names request = none := by
  simp [checkedInputs, different]

theorem checkedInputs_typed (limits : Limits) (names : List String) (request : InputRequest)
    (values : List (String × Val)) (accepted : checkedInputs limits names request = some values) :
    LocalsTyped (names.map fun name => (name, .rational, false)) values := by
  by_cases matching : request.map Prod.fst = names
  · subst names
    by_cases bounded : (request.all fun (_, q) => decide (ratBits q ≤ limits.maxBits)) = true
    · have actual : request.map (fun (name, q) => (name, Val.scalar (.number q))) = values := by
        simpa [checkedInputs, bounded] using accepted
      subst values
      clear accepted bounded
      induction request with
      | nil => exact .nil
      | cons first rest ih =>
        rcases first with ⟨name, q⟩
        exact .cons (by trivial) ih
    · simp [checkedInputs, bounded] at accepted
  · simp [checkedInputs, matching] at accepted

private def workerLocals (sig : Signature) (argument : Option Val) : CheckedM (List (String × Val)) :=
  match sig.parameter, argument with
  | none, none => pure []
  | some (name, _), some v => pure [(name, v)]
  | _, _ => ExceptT.lift invalid

private def runWorker (p : Array Row) (parts : ModuleParts) (site : Span)
    (argument : Option Val) : CheckedM Val := do
  let sig := parts.signature
  let locals ← workerLocals sig argument
  emitEvent (.call site sig.name)
  ExceptT.tryCatch (do
    match ← checkedScope locals (evalStatements p 32 parts.fn.children) with
    | .returned v =>
      emitEvent (.returned site sig.name)
      pure v
    | .exhausted siteAtLimit => throw (.whileLimit siteAtLimit)
    | _ => ExceptT.lift invalid) fun error => do
    emitEvent (.callFailed site sig.name error.diagnostic.code)
    throw error

private def ArgumentTyped (sig : Signature) (argument : Option Val) : Prop :=
  match sig.parameter, argument with
  | none, none => True
  | some (_, ty), some value => value.HasType ty
  | _, _ => False

private theorem workerLocals_keeps (sig : Signature) (argument : Option Val) :
    KeepsLocals (workerLocals sig argument) := by
  cases argEq : sig.parameter with
  | none =>
    cases argument <;> simp only [workerLocals, argEq]
    · exact .pure []
    · exact .reject
  | some pair =>
    rcases pair with ⟨name, ty⟩
    cases argument <;> simp only [workerLocals, argEq]
    · exact .reject
    · exact .pure _

private theorem workerLocals_typed (sig : Signature) (argument : Option Val)
    (typed : ArgumentTyped sig argument) :
    Returns env (workerLocals sig argument) (LocalsTyped sig.parameters) := by
  cases argEq : sig.parameter with
  | none =>
    cases argument <;> simp only [workerLocals, argEq]
    · exact .pure (by simpa [Signature.parameters, argEq] using LocalsTyped.nil)
    · exact .reject
  | some pair =>
    rcases pair with ⟨name, ty⟩
    cases argument with
    | none => simp only [workerLocals, argEq]; exact .reject
    | some value =>
      simp only [workerLocals, argEq]
      have fits : value.HasType ty := by simpa [ArgumentTyped, argEq] using typed
      exact .pure (by simpa [Signature.parameters, argEq] using LocalsTyped.cons fits .nil)

private theorem checkedWorkerBody (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index : Nat) (fn : Row)
    (source : p[index]? = some fn) (signature : fn.op.signature = some sig)
    (admitted : checkRowIn p sig records (fuel + 1) base index none false = some checked) :
    ∃ final, fn.children.foldlM
      (fun scope key => checkRowIn p sig records fuel scope key none false)
      (sig.parameters ++ base) = some final := by
  obtain ⟨kids, children⟩ := checkRowIn_children p sig records source admitted
  have entered : (do
      guard (fn.ty == .stmt)
      let _ ← checkBlock p (fun scope key => checkRowIn p sig records fuel scope key none false)
        (sig.parameters ++ base) fn.children
      some base) = some checked := by
    rcases fn with ⟨⟨⟨op, keys⟩, site⟩, ty⟩
    cases op <;> simp [Op.signature] at signature
    all_goals simpa [checkRowIn, source, children] using admitted
  obtain ⟨_, statement⟩ := passedGuard entered
  obtain ⟨final, body, _⟩ := Option.bind_eq_some_iff.mp statement
  exact ⟨final, (passedGuard body).2⟩

/-- A checked worker call preserves its caller's frame on return and on a
    diagnosed failure. A successful call realizes the declared result type. -/
theorem runWorker_checked_typed (p : Array Row) (parts : ModuleParts)
    (base checked : TypeEnv) (fuel : Nat) (site : Span) (argument : Option Val)
    (source : p[parts.fnIndex]? = some parts.fn)
    (signature : parts.fn.op.signature = some parts.signature)
    (admitted : checkRowIn p parts.signature parts.records (fuel + 1)
      base parts.fnIndex none false = some checked)
    (argumentTyped : ArgumentTyped parts.signature argument) :
    ChecksTransition base (runWorker p parts site argument)
      (ScopedResult base (fun value => value.HasType parts.signature.result)) := by
  obtain ⟨final, checkedBody⟩ := checkedWorkerBody p parts.signature parts.records
    base checked fuel parts.fnIndex parts.fn source signature admitted
  have bodyPreserves := evalStatements_checked_typed p parts.signature parts.records 32 fuel
    parts.fn.children (parts.signature.parameters ++ base) final false checkedBody
  let post := ScopedResult base (fun value : Val => value.HasType parts.signature.result)
  unfold runWorker
  apply ChecksTransition.read (post := post)
    (workerLocals_keeps _ _) (workerLocals_typed _ _ argumentTyped)
  · intro locals localsTyped
    apply ChecksTransition.beforeScoped (property := fun value : Val => value.HasType parts.signature.result)
      (.emit _)
    apply ChecksTransition.catchScoped (property := fun value : Val => value.HasType parts.signature.result)
    · have bodyTyped : ChecksTransition base (checkedScope locals (evalStatements p 32 parts.fn.children))
          (ScopedResult base (Flow.ValueTyped parts.signature.result)) := by
        intro before result after aligned ran
        obtain ⟨frame, value⟩ := checkedScope_typed locals _ localsTyped bodyPreserves _ _ _ aligned ran
        exact ⟨frame, by cases result <;> exact value⟩
      apply ChecksTransition.bindScoped (post := post) bodyTyped
      · intro flow valueTyped
        cases flow with
        | returned value =>
          apply ChecksTransition.beforeScoped (property := fun value : Val => value.HasType parts.signature.result)
            (.emit _)
          exact .pure fun _ aligned => ⟨aligned, valueTyped⟩
        | exhausted => exact .throwScoped _
        | go | stopLoop | nextLoop => exact .reject
      · exact fun _ _ aligned => .raised aligned
    · intro error
      apply ChecksTransition.beforeScoped (property := fun value : Val => value.HasType parts.signature.result)
        (.emit _)
      exact .throwScoped error
  · exact fun _ _ aligned => .raised aligned

private def ArgumentMatchesSchemas (schemas : RecordSchemas) (argument : Option Val) : Prop :=
  ∀ value, argument = some value → value.MatchesSchemas schemas

private theorem workerLocals_matches_schemas (sig : Signature) (argument : Option Val)
    (argumentTyped : ArgumentMatchesSchemas schemas argument) :
    SchemaExecution schemas (workerLocals sig argument)
      (fun locals => ∀ binding ∈ locals, binding.2.MatchesSchemas schemas) := by
  cases param : sig.parameter with
  | none =>
    cases argument <;> simp only [workerLocals, param]
    · exact .pure (by simp)
    · exact Transition.reject
  | some parameter =>
    rcases parameter with ⟨name, type⟩
    cases argument with
    | none => simp only [workerLocals, param]; exact Transition.reject
    | some value =>
      simp only [workerLocals, param]
      exact .pure (by simpa using argumentTyped value rfl)

/-- Worker calls keep the caller's schemas and return structurally conforming
    records, including records read from a local binding. -/
theorem runWorker_matches_schemas (p : Array Row) (parts : ModuleParts) (site : Span)
    (argument : Option Val) (argumentTyped : ArgumentMatchesSchemas schemas argument) :
    SchemaExecution schemas (runWorker p parts site argument) (Val.MatchesSchemas schemas) := by
  unfold runWorker
  apply FramedExecution.bind (output := Val.MatchesSchemas schemas)
    (workerLocals_matches_schemas _ _ argumentTyped)
  intro locals localsTyped
  apply SchemaExecution.before (property := Val.MatchesSchemas schemas) (.emit _)
  apply Transition.catchFrame (property := Val.MatchesSchemas schemas)
  · apply FramedExecution.bind (output := Val.MatchesSchemas schemas)
      (checkedScope_matches_schemas locals _ localsTyped (evalStatements_matches_schemas p 32 _ schemas))
    intro flow typed
    cases flow with
    | returned => exact SchemaExecution.before (.emit _) (.pure typed)
    | exhausted => exact Transition.throwFrame _
    | go | stopLoop | nextLoop => exact Transition.reject
  · intro error
    exact SchemaExecution.before (.emit _) (Transition.throwFrame error)

private abbrev RecordFields := List (String × Rat)
private abbrev Worker := Nat → CheckedM RecordFields

private def recordTask (site : Span) (index : Nat) (before after : VM)
    (completion : List Event) : VM :=
  { after with events := before.events ++ [.taskStart site index] ++ after.events ++ completion }

/-- The worker supplies its local trace. The scheduler carries the earlier
    trace and records the exact remaining list if the task fails. -/
private def runTasks (worker : Worker) (site : Span) :
    List Nat → VM → Option (Except RuntimeError (List RecordFields) × VM)
  | [], state => some (.ok [], state)
  | index :: remaining, state => do
    let (result, after) ← (worker index).run { state with events := [] }
    match result with
    | .ok fields =>
      let next := recordTask site index state after [.taskSuccess site index]
      let (rest, final) ← runTasks worker site remaining next
      return (rest.map (fields :: ·), final)
    | .error error =>
      let failure := error.diagnostic
      let final := recordTask site index state after
        [.taskFailed site index failure.code, .parallelAborted site remaining]
      return (.error (.diagnosed failure), final)

/-- Declarative executions expose a successful prefix and at most one failed
    worker. The failure rule has no premise about the remaining workers. -/
private inductive TaskSchedule (worker : Worker) (site : Span) :
    List Nat → VM → Except RuntimeError (List RecordFields) → VM → Prop where
  | done (state : VM) : TaskSchedule worker site [] state (.ok []) state
  | completed {index remaining before after fields result final}
      (step : (worker index).run { before with events := [] } = some (.ok fields, after))
      (tail : TaskSchedule worker site remaining
        (recordTask site index before after [.taskSuccess site index]) result final) :
      TaskSchedule worker site (index :: remaining) before (result.map (fields :: ·)) final
  | failed {index remaining before after error}
      (step : (worker index).run { before with events := [] } = some (.error error, after)) :
      TaskSchedule worker site (index :: remaining) before (.error (.diagnosed error.diagnostic))
        (recordTask site index before after
          [.taskFailed site index error.diagnostic.code, .parallelAborted site remaining])

theorem runTasks_exact (worker : Worker) (site : Span) (indices : List Nat) (before : VM)
    (result : Except RuntimeError (List RecordFields)) (after : VM) :
    runTasks worker site indices before = some (result, after) ↔
      TaskSchedule worker site indices before result after := by
  constructor
  · induction indices generalizing before result after with
    | nil =>
      intro done
      simp [runTasks] at done
      rcases done with ⟨rfl, rfl⟩
      exact .done _
    | cons index remaining ih =>
      intro replay
      cases step : (worker index).run { before with events := [] } with
      | none => simp [runTasks, step] at replay
      | some executed =>
        rcases executed with ⟨outcome, following⟩
        cases outcome with
        | error error =>
          simp [runTasks, step] at replay
          rcases replay with ⟨rfl, rfl⟩
          exact .failed step
        | ok fields =>
          cases tail : runTasks worker site remaining
              (recordTask site index before following [.taskSuccess site index]) with
          | none => simp [runTasks, step, tail] at replay
          | some last =>
            rcases last with ⟨rest, final⟩
            simp [runTasks, step, tail] at replay
            rcases replay with ⟨rfl, rfl⟩
            exact .completed step (ih _ _ _ tail)
  · intro replay
    induction replay with
    | done => rfl
    | completed step _ ih => simp [runTasks, step, ih]
    | failed step => simp [runTasks, step]

theorem runTasks_preserves_trace (worker : Worker) (site : Span) (indices : List Nat)
    (before after : VM) (result : Except RuntimeError (List RecordFields))
    (h : runTasks worker site indices before = some (result, after)) :
    ∃ suffix, after.events = before.events ++ suffix := by
  have replay := (runTasks_exact worker site indices before result after).mp h
  clear h
  induction replay with
  | done => exact ⟨[], by simp⟩
  | failed step => simp [recordTask, List.append_assoc]
  | completed step tail ih =>
    rcases ih with ⟨suffix, h⟩
    rw [h]
    simp [recordTask, List.append_assoc]

private theorem runTasks_append_of_success (worker : Worker) (site : Span)
    (completed remaining : List Nat) (before boundary : VM) (fields : List RecordFields)
    (completedRun : runTasks worker site completed before = some (.ok fields, boundary)) :
    runTasks worker site (completed ++ remaining) before =
      (runTasks worker site remaining boundary).map
        (fun (result, final) => (result.map (fields ++ ·), final)) := by
  induction completed generalizing before boundary fields with
  | nil =>
    simp [runTasks] at completedRun
    rcases completedRun with ⟨rfl, rfl⟩
    cases suffix : runTasks worker site remaining before with
    | none => simp [suffix]
    | some result =>
      rcases result with ⟨result, final⟩
      cases result <;> simp [suffix, Except.map]
  | cons index completed ih =>
    cases step : (worker index).run { before with events := [] } with
    | none => simp [runTasks, step] at completedRun
    | some executed =>
      rcases executed with ⟨outcome, after⟩
      cases outcome with
      | error error => simp [runTasks, step] at completedRun
      | ok row =>
        cases tail : runTasks worker site completed
            (recordTask site index before after [.taskSuccess site index]) with
        | none => simp [runTasks, step, tail] at completedRun
        | some execution =>
          rcases execution with ⟨result, last⟩
          cases result with
          | error error => simp [runTasks, step, tail, Except.map] at completedRun
          | ok rows =>
            simp [runTasks, step, tail, Except.map] at completedRun
            rcases completedRun with ⟨rfl, rfl⟩
            have extension := ih _ _ _ tail
            cases suffix : runTasks worker site remaining last with
            | none => simp [runTasks, step, extension, suffix]
            | some result =>
              rcases result with ⟨result, final⟩
              cases result <;> simp [runTasks, step, extension, suffix, Except.map]

/-- A successful prefix followed by a diagnosed failure retains that completedRun,
    records the failing task, and identifies the full remaining schedule. -/
theorem runTasks_first_failure (worker : Worker) (site : Span)
    (completed remaining : List Nat) (index : Nat) (before boundary after : VM)
    (fields : List RecordFields) (error : RuntimeError)
    (completedRun : runTasks worker site completed before = some (.ok fields, boundary))
    (failed : (worker index).run { boundary with events := [] } = some (.error error, after)) :
    runTasks worker site (completed ++ index :: remaining) before =
      some (.error (.diagnosed error.diagnostic),
        recordTask site index boundary after
          [.taskFailed site index error.diagnostic.code, .parallelAborted site remaining]) := by
  rw [runTasks_append_of_success worker site completed (index :: remaining) before boundary fields completedRun]
  simp [runTasks, failed, Except.map]

/-- Rejection by a worker's checker remains rejection by the scheduler. -/
theorem runTasks_checker_rejection (worker : Worker) (site : Span)
    (completed remaining : List Nat) (index : Nat) (before boundary : VM)
    (fields : List RecordFields)
    (completedRun : runTasks worker site completed before = some (.ok fields, boundary))
    (rejected : (worker index).run { boundary with events := [] } = none) :
    runTasks worker site (completed ++ index :: remaining) before = none := by
  rw [runTasks_append_of_success worker site completed (index :: remaining) before boundary fields completedRun]
  simp [runTasks, rejected]

private theorem TaskSchedule.result_length (worker : Worker) (site : Span) (indices : List Nat)
    (before after : VM) (result : Except RuntimeError (List RecordFields))
    (observed : TaskSchedule worker site indices before result after) :
    match result with
    | .ok fields => fields.length = indices.length
    | .error _ => True := by
  induction observed with
  | done => rfl
  | failed step => trivial
  | @completed index remaining before after fields result final step tail ih =>
    cases result with
    | error => trivial
    | ok =>
      simp [Except.map] at ih ⊢
      exact ih

theorem runTasks_success_count (worker : Worker) (site : Span) (indices : List Nat)
    (before after : VM) (fields : List RecordFields)
    (h : runTasks worker site indices before = some (.ok fields, after)) :
    fields.length = indices.length :=
  TaskSchedule.result_length worker site indices before after (.ok fields)
    ((runTasks_exact worker site indices before (.ok fields) after).mp h)

private theorem runTasks_typed (worker : Worker) (site : Span) (indices : List Nat)
    (each : ∀ index, ChecksTransition base (worker index) (ScopedResult base fun _ => True)) :
    ChecksTransition base (ExceptT.mk (runTasks worker site indices))
      (ScopedResult base fun _ => True) := by
  intro before result after aligned ran
  have observed := (runTasks_exact worker site indices before result after).mp ran
  clear ran
  induction observed with
  | done => exact ⟨aligned, True.intro⟩
  | @completed index remaining before after fields result final step tail ih =>
    have typed := (each index {before with events := []} _ after aligned step).1
    exact ⟨(ih typed).1, by cases result <;> trivial⟩
  | @failed index remaining before after error step =>
    exact ⟨(each index {before with events := []} _ after aligned step).1, True.intro⟩

private theorem runTasks_matches_schemas (worker : Worker) (site : Span) (indices : List Nat)
    (property : RecordFields → Prop)
    (each : ∀ index, SchemaExecution schemas (worker index) property) :
    SchemaExecution schemas (ExceptT.mk (runTasks worker site indices))
      (fun items => ∀ fields ∈ items, property fields) := by
  intro before result after initial ran
  have schedule := (runTasks_exact worker site indices before result after).mp ran
  clear ran
  induction schedule with
  | done => exact ⟨initial, by simp⟩
  | @completed index remaining before after fields result final step tail ih =>
    obtain ⟨updated, record⟩ := each index {before with events := []} _ after initial step
    obtain ⟨finalShape, items⟩ := ih updated
    refine ⟨finalShape, ?_⟩
    cases result with
    | error => exact True.intro
    | ok rows =>
      intro output occurs
      rcases List.mem_cons.mp occurs with rfl | rest
      · exact record
      · exact items output rest
  | @failed index remaining before after error step =>
    exact ⟨(each index {before with events := []} _ after initial step).1, True.intro⟩

/-- Each task either contributes one complete record or stops collection at
    its failure. The underlying checker may also reject without a verdict. -/
private def runCollection (p : Array Row) (parts : ModuleParts) (plan : Collection)
    (site : Span) : CheckedM Val := do
  emitEvent (.call site plan.name)
  ExceptT.tryCatch (do
    tick -- parallel statement
    tick -- range expression
    tick -- range callee
    tick -- range bound
    emitEvent (.parallelStart plan.parallelSite plan.count)
    let worker (index : Nat) : CheckedM RecordFields := do
      tick -- emit statement
      tick -- worker call
      tick -- worker callee
      tick -- worker argument
      let .record actual fields ←
        runWorker p parts plan.workerSite (some (.scalar (.number (index : Rat)))) | ExceptT.lift invalid
      requireChecked (actual == plan.recordName)
      return fields
    let items ← ExceptT.mk (runTasks worker plan.parallelSite (List.range plan.count))
    tick -- return statement
    tick -- collected value
    emitEvent (.returned site plan.name)
    pure (.recordArray plan.recordName items)) fun error => do
    emitEvent (.callFailed site plan.name error.diagnostic.code)
    throw error

/-- The ordered task scheduler preserves the supplied frame at every task
    boundary. A successful collection returns the record-array type from
    its checked worker signature. -/
theorem runCollection_checked_typed (p : Array Row) (parts : ModuleParts) (plan : Collection)
    (base checked : TypeEnv) (fuel : Nat) (site : Span)
    (source : p[parts.fnIndex]? = some parts.fn)
    (signature : parts.fn.op.signature = some parts.signature)
    (admitted : checkRowIn p parts.signature parts.records (fuel + 1) base parts.fnIndex none false =
      some checked)
    (parameter : ∃ name, parts.signature.parameter = some (name, .integer))
    (resultTy : parts.signature.result = .record plan.recordName) :
    ChecksTransition base (runCollection p parts plan site)
      (ScopedResult base (fun value => value.HasType (.recordArray plan.recordName))) := by
  let property := fun value : Val => value.HasType (.recordArray plan.recordName)
  unfold runCollection
  apply ChecksTransition.beforeScoped (property := property) (.emit _)
  apply ChecksTransition.catchScoped (property := property)
  · apply ChecksTransition.beforeScoped (property := property) (.tick_run)
    apply ChecksTransition.beforeScoped (property := property) (.tick_run)
    apply ChecksTransition.beforeScoped (property := property) (.tick_run)
    apply ChecksTransition.beforeScoped (property := property) (.tick_run)
    apply ChecksTransition.beforeScoped (property := property) (.emit _)
    apply ChecksTransition.bindScoped (post := ScopedResult base property)
    · apply runTasks_typed
      intro index
      apply ChecksTransition.beforeScoped (property := fun _ : RecordFields => True) (.tick_run)
      apply ChecksTransition.beforeScoped (property := fun _ : RecordFields => True) (.tick_run)
      apply ChecksTransition.beforeScoped (property := fun _ : RecordFields => True) (.tick_run)
      apply ChecksTransition.beforeScoped (property := fun _ : RecordFields => True) (.tick_run)
      obtain ⟨name, parameter⟩ := parameter
      have argument : ArgumentTyped parts.signature (some (.scalar (.number (index : Rat)))) := by
        simp [ArgumentTyped, parameter, Val.HasType, Rat.den_natCast]
      have typed := runWorker_checked_typed p parts base checked fuel plan.workerSite _
        source signature admitted argument
      apply ChecksTransition.bindScoped (post := ScopedResult base (fun _ : RecordFields => True)) typed
      · intro observed recordTyped
        cases observed <;> simp [resultTy, Val.HasType] at recordTyped
        case record actual fields =>
          subst actual
          apply ChecksTransition.beforeScoped (property := fun _ : RecordFields => True) (.require _)
          exact .pure fun _ aligned => ⟨aligned, True.intro⟩
      · exact fun _ _ aligned => .raised aligned
    · intro items _
      apply ChecksTransition.beforeScoped (property := property) (.tick_run)
      apply ChecksTransition.beforeScoped (property := property) (.tick_run)
      apply ChecksTransition.beforeScoped (property := property) (.emit _)
      exact .pure fun _ aligned => ⟨aligned, rfl⟩
    · exact fun _ _ aligned => .raised aligned
  · intro error
    apply ChecksTransition.beforeScoped (property := property) (.emit _)
    exact .throwScoped error

/-- Successful collection checks every record against the same declared
    field list, including when a previous worker has modified its own locals. -/
theorem runCollection_matches_schemas (p : Array Row) (parts : ModuleParts) (plan : Collection)
    (site : Span) (labels : List String) (declared : schemas.lookup plan.recordName = some labels) :
    SchemaExecution schemas (runCollection p parts plan site) (Val.MatchesSchemas schemas) := by
  let resultShape := Val.MatchesSchemas schemas
  unfold runCollection
  apply SchemaExecution.before (property := resultShape) (.emit _)
  apply Transition.catchFrame (property := resultShape)
  · apply SchemaExecution.before (property := resultShape) .tick_run
    apply SchemaExecution.before (property := resultShape) .tick_run
    apply SchemaExecution.before (property := resultShape) .tick_run
    apply SchemaExecution.before (property := resultShape) .tick_run
    apply SchemaExecution.before (property := resultShape) (.emit _)
    apply FramedExecution.bind (output := resultShape)
    · apply runTasks_matches_schemas (property := fun fields => fields.map Prod.fst = labels)
      intro index
      let fieldNames := fun fields : RecordFields => fields.map Prod.fst = labels
      apply SchemaExecution.before (property := fieldNames) .tick_run
      apply SchemaExecution.before (property := fieldNames) .tick_run
      apply SchemaExecution.before (property := fieldNames) .tick_run
      apply SchemaExecution.before (property := fieldNames) .tick_run
      have arg : ArgumentMatchesSchemas schemas (some (.scalar (.number (index : Rat)))) := by
        simp [ArgumentMatchesSchemas, Val.MatchesSchemas]
      apply FramedExecution.bind (output := fieldNames) (runWorker_matches_schemas p parts plan.workerSite _ arg)
      intro result conforms
      cases result <;> try exact Transition.reject
      case record actual fields =>
        by_cases same : actual = plan.recordName
        · subst actual
          have found : schemas.lookup plan.recordName = some (fields.map Prod.fst) := conforms
          have exactFields : fields.map Prod.fst = labels :=
            Option.some.inj (found.symm.trans declared)
          exact SchemaExecution.before (.require _) (.pure exactFields)
        · have unequal : (actual == plan.recordName) = false := beq_eq_false_iff_ne.mpr same
          intro before result after _ ran
          change (requireChecked (actual == plan.recordName) >>= fun _ => pure fields).run before =
            some (result, after) at ran
          rw [unequal] at ran
          change (none : Option (Except RuntimeError RecordFields × VM)) = some (result, after) at ran
          contradiction
    · intro items conforms
      apply SchemaExecution.before (property := resultShape) .tick_run
      apply SchemaExecution.before (property := resultShape) .tick_run
      apply SchemaExecution.before (property := resultShape) (.emit _)
      exact .pure ⟨labels, declared, conforms⟩
  · intro error
    exact SchemaExecution.before (.emit _) (Transition.throwFrame error)

private theorem checkedProgram_child (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index : Nat) (root : Row) (modName version : String)
    (source : p[index]? = some root) (programOp : root.op = .program modName version)
    (admitted : checkRowIn p sig records (fuel + 1) base index none false = some checked) :
    ∀ key ∈ root.children, ∃ next, checkRowIn p sig records fuel base key none false = some next := by
  obtain ⟨kids, children⟩ := checkRowIn_children p sig records source admitted
  have checks : (do
      guard ((kids.map Row.ty).length ≥ 2 && (kids.map Row.ty).all (· == .stmt))
      checkOrdinary root.ty .stmt base root.children
        (fun key => checkRowIn p sig records fuel base key none false)) = some checked := by
    simpa [checkRowIn, source, children, programOp] using admitted
  exact (checkOrdinary_sound _ _ _ _ _ _ (passedGuard checks).2).2

private theorem checkedBinding_child (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index key : Nat) (binding value : Row)
    (source : p[index]? = some binding) (bindingOp : binding.op = .binding)
    (child : binding.children = [key]) (argument : p[key]? = some value)
    (admitted : checkRowIn p sig records (fuel + 1) base index none false = some checked) :
    ∃ next, checkRowIn p sig records fuel base key none false = some next := by
  have checks : checkOrdinary binding.ty .stmt base [key]
      (fun k => checkRowIn p sig records fuel base k none false) = some checked := by
    simpa [checkRowIn, source, bindingOp, child, argument] using admitted
  exact (checkOrdinary_sound _ _ _ _ _ _ checks).2 key (by simp)

private theorem evalCallArgument_keeps (p : Array Row) (key : Option Nat) :
    KeepsLocals (key.mapM (evalExpr p 32)) := by
  cases key
  · exact .pure none
  · exact .bind (evalExpr_keeps _ _ _) fun _ => .pure _

private inductive CheckedArguments : Option (String × Ty) → List Ty → Prop where
  | none : CheckedArguments none []
  | integer (name : String) : CheckedArguments (some (name, .integer)) [.integer]
  | array (name : String) (size : Nat) :
      CheckedArguments (some (name, .array none)) [.array (some size)]

private theorem callArguments_sound (accepted : callArguments parameter types = true) :
    CheckedArguments parameter types := by
  unfold callArguments at accepted
  split at accepted
  · exact .none
  · exact .array _ _
  · exact .integer _
  · contradiction

private theorem checkedCall_argument (p : Array Row) (sig : Signature) (records : RecordSchemas)
    (base checked : TypeEnv) (fuel index : Nat) (call : Row)
    (source : p[index]? = some call) (callOp : call.op = .call sig.name)
    (admitted : checkRowIn p sig records (fuel + 1) base index none false = some checked) :
    Returns base (call.children.head?.mapM (evalExpr p 32)) (ArgumentTyped sig) := by
  obtain ⟨kids, located⟩ := checkRowIn_children p sig records source admitted
  have checks : (do
      guard (callArguments sig.parameter (kids.map Row.ty))
      checkOrdinary call.ty sig.result base call.children
        (fun key => checkRowIn p sig records fuel base key none false)) = some checked := by
    simpa [checkRowIn, source, callOp, located] using admitted
  obtain ⟨args, statement⟩ := passedGuard checks
  have children := (checkOrdinary_sound _ _ _ _ _ _ statement).2
  obtain ⟨length, addresses⟩ := resolvedChildren p call.children kids located
  generalize paramEq : sig.parameter = parameter at args
  generalize typesEq : kids.map Row.ty = types at args
  have typedArguments := callArguments_sound args
  cases typedArguments with
  | none =>
    have noKids : kids = [] := List.map_eq_nil_iff.mp typesEq
    have noKeys : call.children = [] := by simpa [noKids] using length.symm
    rw [noKeys]
    exact .pure (by simp [ArgumentTyped, paramEq])
  | integer name | array name size =>
    have singleton : call.children.length = 1 := by
      have sizeEq := congrArg List.length typesEq
      simpa [← length] using sizeEq
    obtain ⟨key, keys⟩ := List.length_eq_one_iff.mp singleton
    obtain ⟨valueRow, atValue, inKids⟩ := addresses key (by simp [keys])
    obtain ⟨final, valueAdmitted⟩ := children key (by simp [keys])
    have valueInTypes := List.mem_map_of_mem (f := Row.ty) inKids
    rw [typesEq] at valueInTypes
    have valueTy := List.mem_singleton.mp valueInTypes
    rw [keys]
    have returns := checkedExpression_returns p sig records base 32 fuel key valueRow none false
      final atValue valueAdmitted
    rw [valueTy] at returns
    apply Returns.bind (post := ArgumentTyped sig) (evalExpr_keeps _ _ _) returns
    intro value valueTyped
    apply Returns.pure (post := ArgumentTyped sig)
    simp only [ArgumentTyped, paramEq]
    first
    | exact valueTyped
    | cases value <;> simp [Val.HasType] at valueTyped ⊢
      exact valueTyped.2

private def callEntry (action : CheckedM Val) : CheckedM Val := do
  tick -- call expression
  tick -- callee lookup
  action

private theorem callEntry_typed (typed : ChecksTransition base action (ScopedResult base property)) :
    ChecksTransition base (callEntry action) (ScopedResult base property) := by
  unfold callEntry
  exact .beforeScoped .tick_run (.beforeScoped .tick_run typed)

private def checkedModuleAction (p : Array Row) (parts : ModuleParts) (call : Row) (types : TypeEnv) :
    Option (CheckedM Val) := do
  let sig := parts.signature
  match parts.collection with
  | none => do
    guard (call.op == .call sig.name)
    let _ ← checkRowIn p sig parts.records 32 types (p.size - 1) none false
    pure (callEntry (do
      let argument ← call.children.head?.mapM (evalExpr p 32)
      runWorker p parts call.site argument))
  | some plan => do
    let root ← p.back?
    guard (root.ty == .stmt && parts.binding.ty == .stmt && call.children.isEmpty &&
      call.op == .call plan.name && call.ty == .recordArray plan.recordName)
    let _ ← checkRowIn p sig parts.records 32 types parts.fnIndex none false
    pure (callEntry (runCollection p parts plan call.site))

private def ModuleParts.resultType (parts : ModuleParts) : Ty :=
  match parts.collection with
  | none => parts.signature.result
  | some plan => .recordArray plan.recordName

/-- The declared result of a bounded serial worker or ordered record collection. -/
def declaredResultType (rows : List Row) : Option Ty :=
  (moduleParts rows.toArray).map ModuleParts.resultType

/-- The record names and ordered labels admitted by the module declaration. -/
def declaredRecordSchemas (rows : List Row) : Option RecordSchemas :=
  (moduleParts rows.toArray).map (·.records)

private theorem checkedModuleAction_typed (p : Array Row) (parts : ModuleParts) (call : Row)
    (key : Nat) (base : TypeEnv) (action : CheckedM Val) (located : ModuleLocations p parts)
    (bindingKeys : parts.binding.children = [key]) (callSource : p[key]? = some call)
    (admitted : checkedModuleAction p parts call base = some action) :
    ChecksTransition base action (ScopedResult base (fun value => value.HasType parts.resultType)) := by
  cases route : parts.collection with
  | none =>
    have serial : (do
        guard (call.op == .call parts.signature.name)
        let _ ← checkRowIn p parts.signature parts.records 32 base (p.size - 1) none false
        pure (callEntry (do
          let argument ← call.children.head?.mapM (evalExpr p 32)
          runWorker p parts call.site argument))) = some action := by
      simpa [checkedModuleAction, route] using admitted
    obtain ⟨isCall, bodyCheck⟩ := passedGuard serial
    obtain ⟨checked, moduleCheck, chosen⟩ := Option.bind_eq_some_iff.mp bodyCheck
    obtain ⟨root, modName, version, bindingIndex, atRoot, programOp, bindingInRoot,
      atBinding, workerInRoot⟩ := located.root
    rw [Array.back?_eq_getElem?] at atRoot
    have children := checkedProgram_child p parts.signature parts.records base checked 31
      (p.size - 1) root modName version atRoot programOp moduleCheck
    obtain ⟨bindingTypes, bindingCheck⟩ := children bindingIndex bindingInRoot
    obtain ⟨workerTypes, workerCheck⟩ := children parts.fnIndex workerInRoot
    obtain ⟨callTypes, callCheck⟩ := checkedBinding_child p parts.signature parts.records
      base bindingTypes 30 bindingIndex key parts.binding call atBinding located.binding
      bindingKeys callSource bindingCheck
    have argument := checkedCall_argument p parts.signature parts.records base callTypes
      29 key call callSource (beq_iff_eq.mp isCall) callCheck
    have actionEq := Option.some.inj chosen
    subst action
    simp only [ModuleParts.resultType, route]
    apply callEntry_typed
    apply ChecksTransition.read (post := ScopedResult base
      (fun value : Val => value.HasType parts.signature.result)) (evalCallArgument_keeps _ _) argument
    · intro actual typed
      exact runWorker_checked_typed p parts base workerTypes 30 call.site actual
        located.worker located.signature workerCheck typed
    · exact fun _ _ aligned => .raised aligned
  | some plan =>
    have parallel : (do
        let root ← p.back?
        guard (root.ty == .stmt && parts.binding.ty == .stmt && call.children.isEmpty &&
          call.op == .call plan.name && call.ty == .recordArray plan.recordName)
        let _ ← checkRowIn p parts.signature parts.records 32 base parts.fnIndex none false
        pure (callEntry (runCollection p parts plan call.site))) = some action := by
      simpa [checkedModuleAction, route] using admitted
    obtain ⟨root, _, rest⟩ := Option.bind_eq_some_iff.mp parallel
    obtain ⟨_, checked⟩ := passedGuard rest
    obtain ⟨workerTypes, workerCheck, chosen⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨parameter, resultTy⟩ := located.collection plan route
    have actionEq := Option.some.inj chosen
    subst action
    simp only [ModuleParts.resultType, route]
    exact callEntry_typed (runCollection_checked_typed p parts plan base workerTypes 31 call.site
      located.worker located.signature workerCheck parameter resultTy)

private def bindOutput (action : CheckedM Val) (site : Span) : CheckedM Val := do
  let value ← action
  emitEvent (.binding site)
  return value

private theorem bindOutput_typed (site : Span)
    (typed : ChecksTransition base action (ScopedResult base property)) :
    ChecksTransition base (bindOutput action site) (ScopedResult base property) := by
  unfold bindOutput
  apply ChecksTransition.bindScoped (post := ScopedResult base property) typed
  · intro value returned
    exact .beforeScoped (.emit _) (.pure fun _ aligned => ⟨aligned, returned⟩)
  · exact fun _ _ aligned => .raised aligned

/-- Add a prior execution charge without changing the input frame or trace. -/
private def VM.addSteps (before : VM) (offset : Nat) : VM :=
  {before with steps := before.steps + offset}

private def chargeResult (offset : Nat) (result : α × VM) : Option (α × VM) :=
  if result.2.steps + offset ≤ 4096 then some (result.1, result.2.addSteps offset) else none

/-- A replay action preserves its result and state under an added prior
    charge exactly when the resulting step count still fits. -/
private structure ActionBudget (action : M α) : Prop where
  bounds : ∀ before value after, before.steps ≤ 4096 → action before = some (value, after) →
    before.steps ≤ after.steps ∧ after.steps ≤ 4096
  offset : ∀ before offset, before.steps + offset ≤ 4096 →
    action (before.addSteps offset) = (action before).bind (chargeResult offset)

private theorem ActionBudget.pure (value : α) : ActionBudget (pure value : M α) := by
  constructor
  · intro before observed after within ran
    cases ran
    exact ⟨Nat.le_refl _, within⟩
  · intro before offset fits
    change some (value, before.addSteps offset) = (some (value, before)).bind (chargeResult offset)
    simp [chargeResult, fits]

private theorem ActionBudget.tick : ActionBudget SciCert.Language.V1.CompilerIteration.tick := by
  constructor
  · intro before result after _ ran
    rw [tick_exact] at ran
    split at ran
    · rename_i fits
      cases ran
      simp only
      omega
    · contradiction
  · intro before offset _
    rw [tick_exact, tick_exact]
    simp only [VM.addSteps]
    by_cases paid : before.steps + offset < 4096
    · have starts : before.steps < 4096 := by omega
      have affordable : before.steps + offset ≤ 4095 := by omega
      simp [paid, starts, affordable, chargeResult, VM.addSteps, Nat.add_right_comm]
    · by_cases starts : before.steps < 4096
      · have unpaid : ¬ before.steps + 1 + offset ≤ 4096 := by omega
        simp [paid, starts, unpaid, chargeResult]
      · simp [paid, starts]

private theorem ActionBudget.bind (first : ActionBudget action) (rest : ∀ value, ActionBudget (next value)) :
    ActionBudget (action >>= next) := by
  constructor
  · intro before value after within ran
    change (action before).bind (fun (x, middle) => next x middle) = some (value, after) at ran
    obtain ⟨⟨x, middle⟩, reached, finished⟩ := Option.bind_eq_some_iff.mp ran
    have initial := first.bounds _ _ _ within reached
    have tail := (rest x).bounds _ _ _ initial.2 finished
    exact ⟨Nat.le_trans initial.1 tail.1, tail.2⟩
  · intro before offset within
    change (action (before.addSteps offset)).bind (fun (x, middle) => next x middle) =
      ((action before).bind (fun (x, middle) => next x middle)).bind (chargeResult offset)
    rw [first.offset before offset within]
    cases reached : action before with
    | none => rfl
    | some prefixResult =>
      rcases prefixResult with ⟨x, middle⟩
      by_cases fits : middle.steps + offset ≤ 4096
      · simp only [Option.bind_some, chargeResult, fits, if_pos]
        exact (rest x).offset middle offset fits
      · simp only [Option.bind_some, chargeResult, fits]
        cases finished : next x middle with
        | none => rfl
        | some result =>
          rcases result with ⟨y, after⟩
          have prior : before.steps ≤ 4096 := by omega
          have initial := first.bounds _ _ _ prior reached
          have tail := (rest x).bounds _ _ _ initial.2 finished
          have unpaid : ¬ after.steps + offset ≤ 4096 := by omega
          simp [chargeResult, unpaid]

private theorem ActionBudget.reject : ActionBudget (invalid : M α) :=
  ⟨fun _ _ _ _ ran => by contradiction, fun _ _ _ => rfl⟩

private theorem ActionBudget.frame (project : VM → Option α) (result : α → β) (update : α → VM → VM)
    (stable : ∀ before prior, project (before.addSteps prior) = project before)
    (uncharged : ∀ value before, (update value before).steps = before.steps)
    (commutes : ∀ value before prior,
      update value (before.addSteps prior) = (update value before).addSteps prior) :
    ActionBudget (fun before => (project before).map fun value => (result value, update value before)) := by
  constructor
  · intro before value after within ran
    cases found : project before with
    | none => simp [found] at ran
    | some item =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
      rcases ran with ⟨_, rfl⟩
      simp [uncharged, within]
  · intro before prior within
    rw [stable]
    cases found : project before with
    | none => rfl
    | some item => simp [commutes, chargeResult, uncharged, within]

private theorem ActionBudget.modify (update : VM → VM)
    (uncharged : ∀ before, (update before).steps = before.steps)
    (commutes : ∀ before prior,
      update (before.addSteps prior) = (update before).addSteps prior) :
    ActionBudget (modify update) :=
  ActionBudget.frame (fun _ => some ()) id (fun _ => update) (fun _ _ => rfl)
    (fun _ => uncharged) (fun _ => commutes)

private abbrev CheckedBudget (action : CheckedM α) : Prop := ActionBudget action.run

private theorem CheckedBudget.pure (value : α) : CheckedBudget (pure value) :=
  ActionBudget.pure (Except.ok (ε := RuntimeError) value)

private theorem CheckedBudget.throw (error : RuntimeError) : CheckedBudget (throw error : CheckedM α) :=
  ActionBudget.pure (Except.error (ε := RuntimeError) error)

private theorem CheckedBudget.reject : CheckedBudget (ExceptT.lift (invalid : M α)) :=
  ActionBudget.reject

private theorem CheckedBudget.bind {action : CheckedM α} {next : α → CheckedM β}
    (first : CheckedBudget action) (rest : ∀ value, CheckedBudget (next value)) :
    CheckedBudget (action >>= next) := by
  apply ActionBudget.bind first
  intro outcome
  cases outcome with
  | error error => exact ActionBudget.pure (Except.error (ε := RuntimeError) error)
  | ok value => exact rest value

private theorem CheckedBudget.catch {action : CheckedM α} {recover : RuntimeError → CheckedM α}
    (first : CheckedBudget action) (handler : ∀ error, CheckedBudget (recover error)) :
    CheckedBudget (ExceptT.tryCatch action recover) := by
  apply ActionBudget.bind first
  intro outcome
  cases outcome with
  | error error => exact handler error
  | ok value => exact ActionBudget.pure (Except.ok (ε := RuntimeError) value)

private theorem CheckedBudget.tick : CheckedBudget (ExceptT.lift tick) :=
  ActionBudget.bind ActionBudget.tick (fun _ => ActionBudget.pure (Except.ok (ε := RuntimeError) ()))

private theorem CheckedBudget.option (value : Option α) : CheckedBudget (checkedOption value) := by
  cases value with
  | none => exact .reject
  | some value => exact .pure value

private theorem CheckedBudget.scalar (value : Val) : CheckedBudget (checkedScalar value) := by
  cases value <;> first | exact .pure _ | exact .reject

private theorem CheckedBudget.lift {action : M α} (budget : ActionBudget action) :
    CheckedBudget (ExceptT.lift action) :=
  ActionBudget.bind budget (fun value => ActionBudget.pure (Except.ok (ε := RuntimeError) value))

private theorem CheckedBudget.emit (event : Event) : CheckedBudget (ExceptT.lift (emitEvent event)) :=
  .lift (ActionBudget.modify (fun state => {state with events := state.events ++ [event]})
    (fun _ => rfl) (fun _ _ => rfl))

private theorem CheckedBudget.require (condition : Bool) : CheckedBudget (requireChecked condition) := by
  cases condition <;> first | exact .pure _ | exact .reject

private theorem CheckedBudget.inspect (project : VM → Option α)
    (stable : ∀ before prior, project (before.addSteps prior) = project before) :
    CheckedBudget (do checkedOption (project (← get))) := by
  have shape : (show CheckedM α from do checkedOption (project (← get))).run =
      (fun before => (project before).map fun value => (Except.ok (ε := RuntimeError) value, before)) := by
    funext before
    change (checkedOption (project before)).run before = _
    cases project before <;> rfl
  change ActionBudget (show CheckedM α from do checkedOption (project (← get))).run
  rw [shape]
  exact ActionBudget.frame project Except.ok (fun _ => id) stable (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem CheckedBudget.mapM {action : α → CheckedM β} (values : List α)
    (each : ∀ value, CheckedBudget (action value)) : CheckedBudget (values.mapM action) := by
  induction values with
  | nil => exact .pure []
  | cons value rest ih =>
    rw [List.mapM_cons]
    exact .bind (each value) (fun _ => .bind ih (fun _ => .pure _))

private theorem checkedArithmetic_budget (site : Span) (calculated : Except Code Value) :
    CheckedBudget (checkedArithmetic site calculated) := by
  cases calculated with
  | ok value =>
    cases value <;> simp only [checkedArithmetic]
    all_goals first
      | exact .reject
      | exact .pure _
      | split <;> first | exact .throw _ | exact .pure _
  | error code => cases code <;> first | exact .throw _ | exact .reject

private theorem numberOperands_budget (left right : Value) : CheckedBudget (numberOperands left right) := by
  cases left <;> cases right <;> first | exact .pure _ | exact .reject

private theorem numericBinary_budget (site : Span) (operator : BinaryOp) (left right : Value) :
    CheckedBudget (evalNumericBinary site operator left right) := by
  apply CheckedBudget.bind (numberOperands_budget left right)
  rintro ⟨a, b⟩
  exact checkedArithmetic_budget _ _

private theorem numericMinus_budget (site : Span) (value : Value) : CheckedBudget (evalNumericMinus site value) := by
  apply CheckedBudget.bind (numberOperands_budget value value)
  rintro ⟨a, b⟩
  exact checkedArithmetic_budget _ _

private theorem readNumeric_budget (name : String) : CheckedBudget (readNumeric name) := by
  let number : VM → Option Val := fun before =>
    match before.env.lookup name with
    | some (.scalar (.number q)) => some (.scalar (.number q))
    | _ => none
  have same : (readNumeric name).run = (fun before => (number before).map fun value => (.ok value, before)) := by
    funext before
    change (match before.env.lookup name with
      | some (.scalar (.number q)) => some (Except.ok (ε := RuntimeError) (Val.scalar (.number q)), before)
      | _ => none) = _
    unfold number
    split <;> rfl
  change ActionBudget (readNumeric name).run
  rw [same]
  exact ActionBudget.frame number (Except.ok (ε := RuntimeError)) (fun _ => id)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem evalExpr_budget (p : Array Row) (fuel index : Nat) : CheckedBudget (evalExpr p fuel index) := by
  revert index
  induction fuel with
  | zero => exact fun _ => .reject
  | succ fuel ih =>
    intro index
    rw [evalExpr]
    apply CheckedBudget.bind (.option _)
    intro row
    apply CheckedBudget.bind .tick
    intro _
    split
    · split
      · exact readNumeric_budget _
      · exact .inspect (fun state => state.env.lookup _) (fun _ _ => rfl)
    · exact .pure _
    · exact .pure _
    · exact .bind .tick fun _ => .pure _
    · exact .bind (.mapM _ (fun k => .bind (ih k) fun value => CheckedBudget.scalar value)) fun _ => .pure _
    · apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind (.inspect (fun state => state.records.lookup _) (fun _ _ => rfl))
      intro fields
      apply CheckedBudget.bind (CheckedBudget.mapM _ ?_)
      · intro values
        exact .option _
      · intro k
        apply CheckedBudget.bind (.bind (ih k) fun v => .scalar v)
        intro value
        split <;> first | exact .pure _ | exact .reject
    · apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind (.bind (ih _) fun v => .scalar v)
      intro value
      unfold rangeFromScalar
      split
      · exact .bind (.option _) fun _ => .pure _
      · exact .reject
    all_goals first
      | exact .reject
      | exact .bind (.bind (ih _) fun v => .scalar v) fun _ => numericMinus_budget _ _
      | apply CheckedBudget.bind (.option _)
        rintro ⟨op, _⟩
        apply CheckedBudget.bind (.bind (ih _) fun v => .scalar v)
        intro lhs
        apply CheckedBudget.bind (.bind (ih _) fun v => .scalar v)
        intro rhs
        split <;> first | exact numericBinary_budget _ _ _ _ | exact checkedArithmetic_budget _ _

private theorem runSequence_budget (insideLoop : Bool) (step : α → CheckedM Flow) (indices : List α)
    (each : ∀ index, CheckedBudget (step index)) : ActionBudget (runSequence insideLoop step indices) := by
  induction indices with
  | nil => exact ActionBudget.pure (Except.ok (ε := RuntimeError) Flow.go)
  | cons head tail ih =>
    have shape : runSequence insideLoop step (head :: tail) =
        ((step head).run >>= fun outcome => match outcome with
        | .error error => pure (.error error)
        | .ok flow => if flow.advance insideLoop then runSequence insideLoop step tail else pure (.ok flow)) := by
      funext before
      unfold runSequence
      change _ = ((step head).run before).bind fun (result, after) =>
        (match result with
        | .error error => (pure (Except.error error) : M (Except RuntimeError Flow))
        | .ok flow => if flow.advance insideLoop then runSequence insideLoop step tail else pure (.ok flow)) after
      cases ran : (step head).run before with
      | none => rfl
      | some result =>
        rcases result with ⟨outcome, after⟩
        cases outcome with
        | error => rfl
        | ok flow => cases condition : flow.advance insideLoop <;> simp [condition, Pure.pure, StateT.pure]
    rw [shape]
    apply ActionBudget.bind (each head)
    intro outcome
    cases outcome with
    | error error => exact ActionBudget.pure (Except.error (ε := RuntimeError) error)
    | ok flow =>
      change ActionBudget (if flow.advance insideLoop then runSequence insideLoop step tail else pure (.ok flow))
      split
      · exact ih
      · exact ActionBudget.pure (Except.ok (ε := RuntimeError) flow)

private theorem withScope_budget (locals : List (String × Val)) (budget : ActionBudget body) :
    ActionBudget (withScope locals body) := by
  have length : ActionBudget (do let before ← get; pure before.env.length : M Nat) :=
    ActionBudget.frame (fun before => some before.env.length) id (fun _ => id)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have shape : withScope locals body = (do
      let n ← (do let before ← get; pure before.env.length : M Nat)
      modify fun s => {s with env := locals ++ s.env}
      let flow ← body
      modify fun s => {s with env := s.env.drop (s.env.length - n)}
      pure flow) := by
    funext before
    rfl
  rw [shape]
  apply ActionBudget.bind length
  intro n
  exact .bind (.modify (fun s => {s with env := locals ++ s.env}) (fun _ => rfl) (fun _ _ => rfl))
    fun _ => .bind budget fun result =>
      .bind (.modify (fun s => {s with env := s.env.drop (s.env.length - n)}) (fun _ => rfl) (fun _ _ => rfl))
        fun _ => .pure result

private theorem checkedScope_budget (locals : List (String × Val)) (budget : CheckedBudget body) :
    CheckedBudget (checkedScope locals body) := withScope_budget locals budget

private theorem evalDeclaration_budget (p : Array Row) (name : String) (rhs : Nat) :
    CheckedBudget (evalDeclaration p name rhs) := by
  apply CheckedBudget.bind (evalExpr_budget p 32 rhs)
  intro value
  exact .bind (.lift (ActionBudget.modify (fun s => {s with env := (name, value) :: s.env})
    (fun _ => rfl) (fun _ _ => rfl))) fun _ => .pure Flow.go

private theorem evalAssignment_budget (p : Array Row) (name : String) (rhs : Nat) :
    CheckedBudget (evalAssignment p name rhs) := by
  apply CheckedBudget.bind (evalExpr_budget p 32 rhs)
  intro value
  have stored : CheckedBudget (storeLocal name value) :=
    ActionBudget.frame (fun before => assignLocal name value before.env) (fun _ => Except.ok (ε := RuntimeError) ())
      (fun env before => {before with env := env}) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact .bind stored fun _ => .pure Flow.go

private theorem runLoop_budget (step : α → CheckedM Flow) (indices : List α)
    (each : ∀ index, CheckedBudget (step index)) : CheckedBudget (runLoop step indices) := by
  unfold runLoop
  exact CheckedBudget.bind (runSequence_budget true step indices each) fun _ => .pure _

private theorem evalFor_budget (p : Array Row) (name : String) (site : Span) (rhs : Nat)
    (bodyBudget : CheckedBudget body) : CheckedBudget (evalFor p name site rhs body) := by
  unfold evalFor
  apply CheckedBudget.bind (evalExpr_budget p 32 rhs)
  intro value
  split
  · apply runLoop_budget
    rintro ⟨item, index⟩
    exact .bind .tick fun _ => .bind (.emit _) fun _ => checkedScope_budget [(name, .scalar item)] bodyBudget
  · exact .reject

private theorem evalWhile_budget (p : Array Row) (site : Span) (cond lim : Nat)
    (bodyBudget : CheckedBudget body) : CheckedBudget (evalWhile p site cond lim body) := by
  unfold evalWhile
  apply CheckedBudget.bind (.bind (evalExpr_budget p 32 lim) fun v => .scalar v)
  intro value
  split
  · apply CheckedBudget.bind (.require _)
    intro _
    apply runLoop_budget
    intro index
    unfold whileIteration
    apply CheckedBudget.bind (.bind (evalExpr_budget p 32 cond) fun v => .scalar v)
    intro observed
    split
    · unfold whileContinue
      split
      · exact .pure _
      · split
        · exact .pure _
        · exact .bind (.require _) fun _ => .bind (.emit _) fun _ => checkedScope_budget [] bodyBudget
    · exact .reject
  · exact .reject

private theorem evalStatement_budget (p : Array Row) (evalBlock : List Nat → CheckedM Flow)
    (index : Nat) (blockBudget : ∀ body, CheckedBudget (evalBlock body)) : CheckedBudget (evalStatement p evalBlock index) := by
  unfold evalStatement
  apply CheckedBudget.bind (.option _)
  intro row
  apply CheckedBudget.bind .tick
  intro _
  unfold evalStatementBody
  split <;> first
    | exact .reject
    | exact evalDeclaration_budget _ _ _
    | exact evalAssignment_budget _ _ _
    | exact .bind (evalExpr_budget _ _ _) (fun _ => .pure _)
    | exact .bind (.emit _) (fun _ => .pure _)
    | exact evalFor_budget _ _ _ _ (blockBudget _)
    | exact evalWhile_budget _ _ _ _ (blockBudget _)

private theorem evalStatements_budget (p : Array Row) (fuel : Nat) (keys : List Nat) :
    CheckedBudget (evalStatements p fuel keys) := by
  induction fuel generalizing keys with
  | zero => exact .reject
  | succ fuel ih =>
    rw [evalStatements]
    exact runSequence_budget false _ keys (fun index => evalStatement_budget p _ index ih)

private theorem runWorker_budget (p : Array Row) (parts : ModuleParts) (site : Span) (argument : Option Val) :
    CheckedBudget (runWorker p parts site argument) := by
  have locals : CheckedBudget (workerLocals parts.signature argument) := by
    unfold workerLocals
    split <;> first | exact .pure _ | exact .reject
  unfold runWorker
  apply CheckedBudget.bind locals
  intro frame
  apply CheckedBudget.bind (.emit _)
  intro _
  apply CheckedBudget.catch
  · apply CheckedBudget.bind (checkedScope_budget frame (evalStatements_budget p 32 parts.fn.children))
    intro flow
    cases flow <;> first
      | exact .reject
      | exact .throw _
      | exact .bind (.emit _) (fun _ => .pure _)
  · intro error
    exact .bind (.emit _) (fun _ => .throw error)

private theorem runTasks_budget (worker : Worker) (site : Span) (indices : List Nat)
    (each : ∀ index, CheckedBudget (worker index)) : ActionBudget (runTasks worker site indices) := by
  induction indices with
  | nil => exact ActionBudget.pure (Except.ok (ε := RuntimeError) ([] : List RecordFields))
  | cons index remaining ih =>
    let takeTrace : M (List Event) := fun before => some (before.events, {before with events := []})
    let finish (previous completion : List Event) : M _root_.Unit :=
      modify fun after => recordTask site index {after with events := previous} after completion
    let resume (events : List Event) (result : Except RuntimeError RecordFields) :
        M (Except RuntimeError (List RecordFields)) := do
      match result with
      | .ok fields =>
        finish events [.taskSuccess site index]
        let rest ← runTasks worker site remaining
        return rest.map (fields :: ·)
      | .error error =>
        let failure := error.diagnostic
        finish events [.taskFailed site index failure.code, .parallelAborted site remaining]
        return .error (.diagnosed failure)
    have shape : runTasks worker site (index :: remaining) =
        (takeTrace >>= fun events => (worker index).run >>= resume events) := by
      funext before
      simp only [runTasks, takeTrace, Bind.bind, StateT.bind, Option.bind_some]
      cases executed : (worker index).run {before with events := []} with
      | none => rfl
      | some result =>
        rcases result with ⟨observed, after⟩
        cases observed with
        | error => rfl
        | ok fields =>
          simp only [resume, finish, Bind.bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, Option.bind_some, Pure.pure, StateT.pure]
          rfl
    have saved : ActionBudget takeTrace :=
      ActionBudget.frame (fun before => some before.events) id (fun _ before => {before with events := []})
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    have retained (previous completion : List Event) : ActionBudget (finish previous completion) :=
      ActionBudget.modify (fun after => recordTask site index {after with events := previous} after completion)
        (fun _ => rfl) (fun _ _ => rfl)
    rw [shape]
    apply ActionBudget.bind saved
    intro events
    apply ActionBudget.bind (each index)
    intro outcome
    cases outcome with
    | error => exact ActionBudget.bind (retained _ _) fun _ => ActionBudget.pure _
    | ok => exact ActionBudget.bind (retained _ _) fun _ => ActionBudget.bind ih fun _ => ActionBudget.pure _

private theorem runCollection_budget (p : Array Row) (parts : ModuleParts) (plan : Collection) (site : Span) :
    CheckedBudget (runCollection p parts plan site) := by
  unfold runCollection
  apply CheckedBudget.bind (.emit _)
  intro _
  apply CheckedBudget.catch
  · apply CheckedBudget.bind .tick
    intro _
    apply CheckedBudget.bind .tick
    intro _
    apply CheckedBudget.bind .tick
    intro _
    apply CheckedBudget.bind .tick
    intro _
    apply CheckedBudget.bind (.emit _)
    intro _
    apply CheckedBudget.bind (runTasks_budget _ _ _ ?_)
    · intro items
      exact .bind .tick fun _ => .bind .tick fun _ => .bind (.emit _) fun _ => .pure _
    · intro index
      apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind .tick
      intro _
      apply CheckedBudget.bind (runWorker_budget _ _ _ _)
      intro value
      split
      · exact .bind (.require _) (fun _ => .pure _)
      · exact .reject
  · intro error
    exact .bind (.emit _) (fun _ => .throw error)

private theorem callEntry_budget (budget : CheckedBudget action) : CheckedBudget (callEntry action) :=
  .bind .tick fun _ => .bind .tick fun _ => budget

private theorem checkedModuleAction_budget (p : Array Row) (parts : ModuleParts) (call : Row) (types : TypeEnv)
    (admitted : checkedModuleAction p parts call types = some action) : CheckedBudget action := by
  cases route : parts.collection with
  | none =>
    unfold checkedModuleAction at admitted
    rw [route] at admitted
    obtain ⟨_, rest⟩ := passedGuard admitted
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp rest
    cases chosen
    apply callEntry_budget
    have argument : CheckedBudget (call.children.head?.mapM (evalExpr p 32)) := by
      cases call.children.head? with
      | none => exact .pure none
      | some key => exact .bind (evalExpr_budget p 32 key) fun _ => .pure _
    exact .bind argument fun _ => runWorker_budget _ _ _ _
  | some plan =>
    unfold checkedModuleAction at admitted
    rw [route] at admitted
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp admitted
    obtain ⟨_, rest⟩ := passedGuard rest
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp rest
    cases chosen
    exact callEntry_budget (runCollection_budget _ _ _ _)

private theorem bindOutput_budget (site : Span) (budget : CheckedBudget action) : CheckedBudget (bindOutput action site) :=
  .bind budget fun value => .bind (.emit _) fun _ => .pure value

private def prepareProgram (limits : Limits) (rows : List Row) (request : InputRequest) :
    Option (CheckedM Val × VM) := do
  guard (limits == profileLimits && decide (rows.length ≤ maxRows))
  let p := rows.toArray
  let parts ← moduleParts p
  let initial ← checkedInputs limits parts.inputs request
  let [c] := parts.binding.children | none
  let call ← p[c]?
  let types := parts.inputs.map fun name => (name, Ty.rational, false)
  let action ← checkedModuleAction p parts call types
  guard (workerCodeReady p call.children parts.fn.children)
  return (bindOutput action parts.binding.site, {env := initial, records := parts.records})

private def runProgramAt (limits : Limits) (rows : List Row) (request : InputRequest) (prior : Nat) :
    Option (Except RuntimeError Val × VM) := do
  if prior > 4096 then none else
    let (action, before) ← prepareProgram limits rows request
    action.run (before.addSteps prior)

private def runProgram (limits : Limits) (rows : List Row) (request : InputRequest) :
    Option (Except RuntimeError Val × VM) := do
  let (action, before) ← prepareProgram limits rows request
  action.run before

private theorem prepareProgram_entry (limits : Limits) (rows : List Row) (request : InputRequest)
    (prepared : prepareProgram limits rows request = some (entry, before)) :
    ∃ parts initial key call action,
      moduleParts rows.toArray = some parts ∧
      checkedInputs limits parts.inputs request = some initial ∧
      parts.binding.children = [key] ∧ rows.toArray[key]? = some call ∧
      checkedModuleAction rows.toArray parts call (parts.inputs.map fun name => (name, .rational, false)) =
        some action ∧ workerCodeReady rows.toArray call.children parts.fn.children = true ∧
      entry = bindOutput action parts.binding.site ∧ before = {env := initial, records := parts.records} := by
  unfold prepareProgram at prepared
  obtain ⟨_, prepared⟩ := passedGuard prepared
  obtain ⟨parts, read, prepared⟩ := Option.bind_eq_some_iff.mp prepared
  obtain ⟨initial, inputCheck, prepared⟩ := Option.bind_eq_some_iff.mp prepared
  split at prepared
  next key keys =>
    obtain ⟨call, callSource, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨action, selected, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨code, observed⟩ := passedGuard prepared
    have pair := Option.some.inj observed
    rcases Prod.mk.inj pair with ⟨rfl, rfl⟩
    exact ⟨parts, initial, key, call, action, read, inputCheck, keys, callSource, selected, code, rfl, rfl⟩
  next => contradiction

private theorem prepareProgram_budget (limits : Limits) (rows : List Row) (request : InputRequest)
    (prepared : prepareProgram limits rows request = some (action, before)) :
    CheckedBudget action ∧ before.steps = 0 := by
  obtain ⟨parts, _, _, call, checked, _, _, _, _, selected, _, rfl, rfl⟩ :=
    prepareProgram_entry limits rows request prepared
  exact ⟨bindOutput_budget parts.binding.site (checkedModuleAction_budget _ parts call _ selected), rfl⟩

private theorem runProgram_entry (limits : Limits) (rows : List Row) (request : InputRequest)
    (ran : runProgram limits rows request = some (result, after)) :
    ∃ parts initial key call action,
      moduleParts rows.toArray = some parts ∧
      checkedInputs limits parts.inputs request = some initial ∧
      parts.binding.children = [key] ∧ rows.toArray[key]? = some call ∧
      checkedModuleAction rows.toArray parts call (parts.inputs.map fun name => (name, .rational, false)) =
        some action ∧ workerCodeReady rows.toArray call.children parts.fn.children = true ∧
      (bindOutput action parts.binding.site).run {env := initial, records := parts.records} =
        some (result, after) := by
  unfold runProgram at ran
  obtain ⟨⟨entry, before⟩, prepared, executed⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨parts, initial, key, call, action, read, inputCheck, keys, callSource, selected, code, rfl, rfl⟩ :=
    prepareProgram_entry limits rows request prepared
  exact ⟨parts, initial, key, call, action, read, inputCheck, keys, callSource, selected, code, executed⟩

private theorem runProgram_checked_typed (limits : Limits) (rows : List Row) (request : InputRequest)
    (result : Except RuntimeError Val) (after : VM) (ran : runProgram limits rows request = some (result, after)) :
    ∃ parts : ModuleParts, moduleParts rows.toArray = some parts ∧
      ScopedResult (parts.inputs.map fun name => (name, .rational, false))
        (fun value => value.HasType parts.resultType) result after := by
  obtain ⟨parts, initial, key, call, action, read, inputCheck, keys, callSource, prepared, _, executed⟩ :=
    runProgram_entry limits rows request ran
  have typed := checkedModuleAction_typed rows.toArray parts call key _ action
    (moduleParts_locations _ _ read) keys callSource prepared
  exact ⟨parts, read, bindOutput_typed _ typed _ _ _ (checkedInputs_typed _ _ _ _ inputCheck) executed⟩

private theorem evalCallArgument_matches_schemas (p : Array Row) (key : Option Nat) :
    SchemaExecution schemas (key.mapM (evalExpr p 32)) (ArgumentMatchesSchemas schemas) := by
  cases key with
  | none => exact .pure (by simp [ArgumentMatchesSchemas])
  | some index =>
    apply FramedExecution.bind (output := ArgumentMatchesSchemas schemas)
      (evalExpr_matches_schemas p 32 index schemas)
    intro value matchesValue
    exact .pure (by simpa [ArgumentMatchesSchemas] using matchesValue)

private theorem checkedModuleAction_matches_schemas (p : Array Row) (parts : ModuleParts)
    (call : Row) (types : TypeEnv) (located : ModuleLocations p parts)
    (admitted : checkedModuleAction p parts call types = some action) :
    SchemaExecution parts.records action (Val.MatchesSchemas parts.records) := by
  cases route : parts.collection with
  | none =>
    have serial : (do
        guard (call.op == .call parts.signature.name)
        let _ ← checkRowIn p parts.signature parts.records 32 types (p.size - 1) none false
        pure (callEntry (do
          let argument ← call.children.head?.mapM (evalExpr p 32)
          runWorker p parts call.site argument))) = some action := by
      simpa [checkedModuleAction, route] using admitted
    obtain ⟨_, checked⟩ := passedGuard serial
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp checked
    have selected := Option.some.inj chosen
    subst action
    unfold callEntry
    apply SchemaExecution.before (property := Val.MatchesSchemas parts.records) .tick_run
    apply SchemaExecution.before (property := Val.MatchesSchemas parts.records) .tick_run
    exact FramedExecution.bind (output := Val.MatchesSchemas parts.records)
      (evalCallArgument_matches_schemas p _) fun argument shape =>
        runWorker_matches_schemas p parts call.site argument shape
  | some plan =>
    have parallel : (do
        let root ← p.back?
        guard (root.ty == .stmt && parts.binding.ty == .stmt && call.children.isEmpty &&
          call.op == .call plan.name && call.ty == .recordArray plan.recordName)
        let _ ← checkRowIn p parts.signature parts.records 32 types parts.fnIndex none false
        pure (callEntry (runCollection p parts plan call.site))) = some action := by
      simpa [checkedModuleAction, route] using admitted
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp parallel
    obtain ⟨_, checked⟩ := passedGuard rest
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨fields, schema⟩ := located.resultSchema plan.recordName (located.collection plan route).2
    have selected := Option.some.inj chosen
    subst action
    unfold callEntry
    exact SchemaExecution.before .tick_run
      (SchemaExecution.before .tick_run (runCollection_matches_schemas p parts plan call.site fields schema))

private theorem checkedInputs_match_schemas (limits : Limits) (names : List String) (request : InputRequest)
    (accepted : checkedInputs limits names request = some values) :
    FrameSchemas schemas {env := values, records := schemas} := by
  unfold checkedInputs at accepted
  split at accepted
  · have mapped := Option.some.inj accepted
    subst values
    refine ⟨rfl, ?_⟩
    intro binding occurs
    obtain ⟨⟨name, value⟩, _, rfl⟩ := List.mem_map.mp occurs
    trivial
  · contradiction

private theorem runProgram_matches_schemas (limits : Limits) (rows : List Row) (request : InputRequest)
    (ran : runProgram limits rows request = some (result, after)) :
    ∃ parts : ModuleParts, moduleParts rows.toArray = some parts ∧
      FrameResult (FrameSchemas parts.records) (Val.MatchesSchemas parts.records) result after := by
  obtain ⟨parts, initial, key, call, action, read, inputCheck, keys, callSource, prepared, _, executed⟩ :=
    runProgram_entry limits rows request ran
  have typed := checkedModuleAction_matches_schemas _ _ _ _ (moduleParts_locations _ _ read) prepared
  have output : SchemaExecution parts.records (bindOutput action parts.binding.site)
      (Val.MatchesSchemas parts.records) := by
    unfold bindOutput
    exact FramedExecution.bind (output := Val.MatchesSchemas parts.records) typed fun _ shape =>
      SchemaExecution.before (.emit _) (.pure shape)
  exact ⟨parts, read, output _ _ _ (checkedInputs_match_schemas _ _ _ inputCheck) executed⟩

def executeDetailed (limits : Limits) (rows : List Row) (request : InputRequest) : Option Execution :=
  (runProgram limits rows request).map observeExecution

/-- Replay with a prior charge against the checker's 4,096-step budget.
    The charge changes neither the input frame nor the initial trace. -/
def executeDetailedAt (limits : Limits) (rows : List Row) (request : InputRequest) (prior : Nat) : Option Execution :=
  (runProgramAt limits rows request prior).map observeExecution

/-- An admitted observation, including a diagnosed failure, fits the step budget. -/
theorem executeDetailed_steps_bounded (limits : Limits) (rows : List Row) (request : InputRequest)
    (executed : executeDetailed limits rows request = some execution) : execution.steps ≤ 4096 := by
  obtain ⟨⟨result, after⟩, ran, observed⟩ := Option.map_eq_some_iff.mp executed
  unfold runProgram at ran
  obtain ⟨⟨action, before⟩, prepared, finished⟩ := Option.bind_eq_some_iff.mp ran
  have ⟨budget, initial⟩ := prepareProgram_budget limits rows request prepared
  have within : before.steps ≤ 4096 := by simp [initial]
  subst execution
  exact (budget.bounds before result after within finished).2

/-- Starting with prior steps retains the full result and ordered trace
    exactly when the zero-charge execution and the prior charge fit together.
    A checker rejection has no execution record at either budget. -/
theorem executeDetailedAt_exact (limits : Limits) (rows : List Row) (request : InputRequest) (prior : Nat) :
    executeDetailedAt limits rows request prior = (executeDetailed limits rows request).bind fun execution =>
      if execution.steps + prior ≤ 4096 then some {execution with steps := execution.steps + prior} else none := by
  by_cases within : prior ≤ 4096
  · have affordable : ¬ 4096 < prior := by omega
    unfold executeDetailedAt executeDetailed runProgramAt runProgram
    simp only [affordable, if_false]
    cases prepared : prepareProgram limits rows request with
    | none => rfl
    | some preparation =>
      rcases preparation with ⟨action, before⟩
      have ⟨budget, initial⟩ := prepareProgram_budget limits rows request prepared
      have fits : before.steps + prior ≤ 4096 := by simpa [initial] using within
      simp only [Bind.bind, Option.bind_some]
      rw [budget.offset before prior fits]
      cases ran : action.run before with
      | none => rfl
      | some execution =>
        rcases execution with ⟨result, after⟩
        cases result <;> by_cases allowed : after.steps + prior ≤ 4096 <;>
          simp [chargeResult, observeExecution, VM.addSteps, allowed]
  · have exhausted : 4096 < prior := by omega
    unfold executeDetailedAt runProgramAt
    simp only [exhausted, if_true, Option.map_none]
    cases executeDetailed limits rows request with
    | none => rfl
    | some observed =>
      have unpaid : ¬ observed.steps + prior ≤ 4096 := by omega
      simp [unpaid]

/-- The whole-module replay applies the executable header check before
    running the worker. Both results and diagnosed failures pass that check. -/
theorem executeDetailed_whileHeadersReady (limits : Limits) (rows : List Row) (request : InputRequest)
    (execution : Execution) (ran : executeDetailed limits rows request = some execution) :
    whileHeadersReady rows.toArray = true := by
  obtain ⟨⟨_, _⟩, replayed, _⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ready, _⟩ := runProgram_entry limits rows request replayed
  exact (workerCodeReady_spec.mp ready).whileReady

/-- The bounded replay admitted the actual worker body and entry arguments
    before running either the serial worker or the ordered collection. -/
theorem executeDetailed_workerExecutable (limits : Limits) (rows : List Row) (request : InputRequest)
    (execution : Execution) (ran : executeDetailed limits rows request = some execution) :
    ∃ (workerIndex callIndex : Nat) (worker call : Row),
      rows.toArray[workerIndex]? = some worker ∧ rows.toArray[callIndex]? = some call ∧
      WorkerCodeRows rows.toArray call.children worker.children := by
  obtain ⟨⟨_, _⟩, replayed, _⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨parts, _, callIndex, call, _, located, _, _, callSource, _, ready, _⟩ :=
    runProgram_entry limits rows request replayed
  exact ⟨parts.fnIndex, callIndex, parts.fn, call, (moduleParts_locations _ _ located).worker,
    callSource, workerCodeReady_spec.mp ready⟩

/-- A successful execution of the original bounded module realizes its
    declared result type. Diagnosed failures carry no value. -/
theorem executeDetailed_result_typed (limits : Limits) (rows : List Row) (request : InputRequest)
    (execution : Execution) (value : Val)
    (ran : executeDetailed limits rows request = some execution)
    (success : execution.result = .success value) :
    ∃ ty, declaredResultType rows = some ty ∧ value.HasType ty := by
  obtain ⟨⟨result, after⟩, replayed, observed⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨parts, read, _, typed⟩ := runProgram_checked_typed limits rows request result after replayed
  subst execution
  cases result with
  | error error => simp [observeExecution] at success
  | ok actual =>
    simp [observeExecution] at success
    subst actual
    exact ⟨parts.resultType, by simp [declaredResultType, read], typed⟩

/-- A successful execution realizes the record labels of its module
    declarations, in order, for each returned record or collection item. -/
theorem executeDetailed_matches_schemas (limits : Limits) (rows : List Row) (request : InputRequest)
    (execution : Execution) (value : Val)
    (ran : executeDetailed limits rows request = some execution)
    (success : execution.result = .success value) :
    ∃ schemas, declaredRecordSchemas rows = some schemas ∧ value.MatchesSchemas schemas := by
  obtain ⟨⟨result, state⟩, replayed, observed⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨parts, read, _, matchesValue⟩ := runProgram_matches_schemas limits rows request replayed
  subst execution
  cases result with
  | error error => simp [observeExecution] at success
  | ok actual =>
    simp [observeExecution] at success
    subst actual
    exact ⟨parts.records, by simp [declaredRecordSchemas, read], matchesValue⟩

/-- Preserve the earlier success and serial while-bound result interface. -/
def executeValue (limits : Limits) (rows : List Row) (request : InputRequest) : Option (Outcome Val) := do
  let (result, state) ← runProgram limits rows request
  match result with
  | .ok value => return ⟨some value, none, state.steps, state.events⟩
  | .error (.whileLimit site) =>
    let events := state.events.map fun event => match event with
      | .callFailed span name _ => .failed span name
      | other => other
    return ⟨none, some site, state.steps, events⟩
  | .error (.diagnosed _) => none

def executeWithInputs (limits : Limits) (rows : List Row) (request : InputRequest) : Option Outcome := do
  let output ← executeValue limits rows request
  let value ← match output.value with
    | none => some none
    | some (.scalar v) => some (some v)
    | _ => none
  return ⟨value, output.whileExhausted, output.steps, output.trace⟩

/-- The closed route supplies an empty request. -/
def execute (limits : Limits) (rows : List Row) : Option Outcome :=
  executeWithInputs limits rows []

/-- Reconstruct executable rows from source operations. Accept positional
    witnesses only if the source grammar accounts for every original byte. -/
def sourceProgram (original : List UInt8) (src : List Instr) (marks : List (Span × Ty)) :
    Option (List Row) := do
  guard (src.length == marks.length)
  let rows := (src.zip marks).map fun (i,site,t) => Row.mk ⟨i,site⟩ t
  guard (layoutValid original rows)
  return rows

theorem translation_preserves (limits : Limits) (original : List UInt8) (src : List Instr)
    (marks : List (Span × Ty)) (ir : List Row)
    (h : sourceProgram original src marks = some ir) :
    (sourceProgram original src marks >>= execute limits) = execute limits ir := by rw [h]; rfl

#print axioms evalStatements_checked_typed
#print axioms evalExpr_matches_schemas
#print axioms evalStatements_matches_schemas
#print axioms runWorker_matches_schemas
#print axioms runCollection_matches_schemas
#print axioms executeDetailed_matches_schemas
#print axioms buildRecord_matches_schema
#print axioms runWorker_checked_typed
#print axioms runCollection_checked_typed
#print axioms executeDetailed_result_typed
#print axioms statements_checked_typed
#print axioms checkedExpression_result
#print axioms checkedExpr_result
#print axioms evalAssignment_checked_preserves
#print axioms integer_literal_den_one
#print axioms rationalOperator_result_typed
#print axioms RationalRows.checked_typing
#print axioms rationalRows_result_typed
#print axioms checked_numeric_result
#print axioms tick_exact
#print axioms checkedNumericProjection_progress
#print axioms projectedNumericExecution_progress
#print axioms projectedNumericExecution_typed
#print axioms evalAssignment_checked_numeric_preserves
#print axioms assignmentTarget_exact
#print axioms LocalsTyped.lookup
#print axioms LocalsTyped.append
#print axioms checkedRange_typed
#print axioms readNumeric_respects_binding
#print axioms withScope_preserves_outer_types
#print axioms evalExpr_preserves_locals
#print axioms evalAssignment_preserves_types
#print axioms storeLocal_preserves_types
#print axioms checkedInputs_typed
#print axioms runSequence_preserves
#print axioms checkRow_rejects_unscoped_loop_control
#print axioms runSequence_exact
#print axioms runSequence_terminal_after_prefix
#print axioms runSequence_diagnostic_after_prefix
#print axioms runSequence_rejection_after_prefix
#print axioms withScope_restores_suffix
#print axioms assignLocal_nearest
#print axioms assignLocal_keeps_names
#print axioms rationalRows_execution
#print axioms rationalExecutionAt_agrees
#print axioms runTasks_exact
#print axioms runTasks_preserves_trace
#print axioms runTasks_first_failure
#print axioms runTasks_checker_rejection
#print axioms runTasks_success_count
#print axioms buildRecord_preserves_fields
#print axioms mismatched_input_names_rejected
#print axioms oversized_rows_rejected
#print axioms translation_preserves
#print axioms rangeValues_length
#print axioms rangeValues_at
#print axioms checkedRange_exact

#print axioms checkedRange_none_iff
#print axioms checkedRangeProjection_progress
#print axioms projectedRangeExecution_progress

#print axioms checkedNumericGuard_progress
#print axioms projectedNumericGuard_progress
#print axioms checkedNumericWhileIteration_progress

#print axioms checkedGuard_progress
#print axioms projectedGuard_progress
#print axioms checkedWhileGuard_progress

#print axioms whileHeader_projections
#print axioms checkedWhileHeader_progress
#print axioms executeDetailed_whileHeadersReady

#print axioms workerExprReady_spec
#print axioms workerBlockReady_spec
#print axioms WorkerBlockRows.forHeader
#print axioms workerCodeReady_spec
#print axioms executeDetailed_workerExecutable
#print axioms executeDetailed_steps_bounded
#print axioms executeDetailedAt_exact

end SciCert.Language.V1.CompilerIteration
