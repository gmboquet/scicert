import SciCert.Language.V1.CompilerAffine
import SciCert.Language.V1.CompilerCalls
import SciCert.Language.V1.Complex

/-! Original-byte translation validation for closed exact complex bindings.
    Source and IR have independently recursive evaluators. Both retain static
    value kinds, which are observable in serialized complex components. -/
namespace SciCert.Language.V1.CompilerComplex
open SciCert.Language.V1.CompilerNative
abbrev Bytes := List UInt8
abbrev NExpr := CompilerNative.Expr
abbrev NIR := CompilerNative.IR
abbrev NTy := CompilerNative.Ty
abbrev NValue := CompilerNative.Value

inductive Ty where
  | scalar (type : NTy)
  | complex (component : NTy)
  deriving DecidableEq, Repr

def scalarType (t : NTy) := match t with
  | .integer | .rational | .quantity _ => true
  | _ => false

def joinTy : Ty → Ty → Option Ty
  | .scalar a,.scalar b => (typeJoin a b).map Ty.scalar
  | .complex a,.complex b => if a == b then some (.complex a) else none
  | _,_ => none

def compatible (a b : Ty) := a == b || (a == .scalar .integer && b == .scalar .rational)
def component : Ty → Option NTy
  | .scalar t | .complex t => if scalarType t then some t else none

def binaryTy (op : BinaryOp) (a b : Ty) (constant : Option Int := none) : Option Ty := do
  if let (.scalar l,.scalar r) := (a,b) then
    let t ← if op == .power then powerType l r constant
      else inferIn [(ascii "x",l),(ascii "y",r)] (.binary op (.name (ascii "x")) (.name (ascii "y")))
    return .scalar t
  let l ← component a
  let r ← component b
  let output ← match op with
    | .add | .sub | .eq | .ne => typeJoin l r
    | .mul | .div => inferIn [(ascii "x",l),(ascii "y",r)] (.binary op (.name (ascii "x")) (.name (ascii "y")))
    | _ => none
  return if op == .eq || op == .ne then .scalar .boolean else .complex output

inductive Op where | make | conjugate | real | imag | norm | phase deriving DecidableEq, Repr
def Op.name : Op → Bytes
  | .make => ascii "complex" | .conjugate => ascii "conjugate" | .real => ascii "real_part"
  | .imag => ascii "imag_part" | .norm => ascii "norm_squared" | .phase => ascii "same_phase"
def Op.second (op : Op) := op == .make || op == .phase

inductive Expr where
  | base (value : NExpr)
  | name (key : Bytes)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | conditional (guard yes no : Expr)
  | builtin1 (op : Op) (arg : Expr)
  | builtin2 (op : Op) (arg second : Expr)
  deriving DecidableEq, Repr

def token (op : BinaryOp) : Bytes := ascii (match op with
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .power => "^"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .and => " and " | .or => " or ")
def unaryToken (op : UnaryOp) := ascii (match op with | .plus => "+" | .minus => "-" | .not => "not ")
def encode : Expr → Bytes
  | .base e => encodeExpr e
  | .name n => n
  | .unary op a => [40] ++ unaryToken op ++ encode a ++ [41]
  | .binary op a b => [40] ++ encode a ++ token op ++ encode b ++ [41]
  | .conditional c a b => ascii "(if " ++ encode c ++ ascii " then " ++ encode a ++ ascii " else " ++ encode b ++ [41]
  | .builtin1 op a => op.name ++ [40] ++ encode a ++ [41]
  | .builtin2 op a b => op.name ++ [40] ++ encode a ++ ascii ", " ++ encode b ++ [41]
def extent (off : Nat) (e : Expr) : Span := ⟨off,off+(encode e).length⟩

inductive IR where
  | base (value : NIR)
  | name (span : Span) (type : Ty) (key : Bytes)
  | unary (span : Span) (type : Ty) (op : UnaryOp) (arg : IR)
  | binary (span : Span) (type : Ty) (op : BinaryOp) (left right : IR)
  | conditional (span : Span) (type : Ty) (guard yes no : IR)
  | builtin1 (span : Span) (type : Ty) (callee : Span) (op : Op) (arg : IR)
  | builtin2 (span : Span) (type : Ty) (callee : Span) (op : Op) (arg second : IR)
  deriving DecidableEq, Repr

def IR.type : IR → Option Ty
  | .base ir => (irType ir).map Ty.scalar
  | .name _ t _ | .unary _ t _ _ | .binary _ t _ _ _ | .conditional _ t _ _ _ | .builtin1 _ t _ _ _ | .builtin2 _ t _ _ _ _ => some t

def nativeTypes (env : List (Bytes × Ty)) := env.filterMap (fun (n,t) => match t with | .scalar v => some (n,v) | _ => none)
def baseLower (env : List (Bytes × Ty)) (ctx : Option Ty) (off : Nat) (e : NExpr) : Option NIR := do
  let _ ← inferIn (nativeTypes env) e
  let ir := translateIn (nativeTypes env) off e
  return if ctx == some (.scalar .rational) then widenToRational ir else ir

def makeTy (ctx : Option Ty) (a b : Ty) : Option Ty := do
  let .scalar l := a | none
  let .scalar r := b | none
  guard (scalarType l && scalarType r)
  let inferred ← typeJoin l r
  match ctx with
  | some (.complex target) => do
    guard (scalarType target && compatible (.scalar inferred) (.scalar target))
    return .complex target
  | _ => return .complex inferred

def opTy (op : Op) (ctx : Option Ty) (a : Ty) (b : Option Ty) : Option Ty := do
  guard (op.second == b.isSome)
  match op with
  | .make => makeTy ctx a (← b)
  | .phase =>
    let .complex x := a | none
    let .complex y ← b | none
    let _ ← typeJoin x y
    return .scalar .boolean
  | .conjugate | .real | .imag | .norm =>
    let .complex x := a | none
    match op with
    | .conjugate => return .complex x
    | .real | .imag => return .scalar x
    | .norm => do
      let .complex t ← binaryTy .mul a a | none
      return .scalar t
    | _ => none

def unaryTy (op : UnaryOp) (ty : Ty) : Option Ty := match ty with
  | .complex _ => if op == .plus || op == .minus then some ty else none
  | .scalar t => (inferIn [(ascii "x",t)] (.unary op (.name (ascii "x")))).map Ty.scalar

def Expr.callsClear (names : List Bytes) : Expr → Bool
  | .base e => e.callsClear names
  | .name _ => true
  | .unary _ a => a.callsClear names
  | .binary _ a b => a.callsClear names && b.callsClear names
  | .conditional c a b => c.callsClear names && a.callsClear names && b.callsClear names
  | .builtin1 op a => !(names.contains op.name) && a.callsClear names
  | .builtin2 op a b => !(names.contains op.name) && a.callsClear names && b.callsClear names

def lower (env : List (Bytes × Ty)) (ctx : Option Ty) (off : Nat) : Expr → Option IR
  | .base e => do
    guard (e.callsClear (env.map Prod.fst))
    return .base (← baseLower env ctx off e)
  | .name n => return .name ⟨off,off+n.length⟩ (← env.lookup n) n
  | e@(.unary op a) => do
    let ir ← lower env none (off+1+(unaryToken op).length) a
    let ty ← ir.type
    let output ← unaryTy op ty
    return .unary (extent off e) output op ir
  | e@(.binary op a b) => do
    let l ← lower env none (off+1) a
    let r ← lower env none (off+1+(encode a).length+(token op).length) b
    let constant := match b with | .base n => constantInteger n | _ => none
    let ty ← binaryTy op (← l.type) (← r.type) constant
    return .binary (extent off e) ty op l r
  | e@(.conditional c a b) => do
    let g ← lower env none (off+4) c
    guard (g.type == some (.scalar .boolean))
    let l ← lower env ctx (off+4+(encode c).length+6) a
    let r ← lower env (ctx.or l.type) (off+4+(encode c).length+6+(encode a).length+6) b
    let ty ← joinTy (← l.type) (← r.type)
    return .conditional (extent off e) ty g l r
  | e@(.builtin1 op a) => do
    guard (!op.second && (env.lookup op.name).isNone)
    let first ← lower env none (off+op.name.length+1) a
    let ty ← opTy op ctx (← first.type) none
    return .builtin1 (extent off e) ty ⟨off,off+op.name.length⟩ op first
  | e@(.builtin2 op a b) => do
    guard (op.second && (env.lookup op.name).isNone)
    let argCtx := if op == .make then ctx.bind (fun t => match t with | .complex x => some (.scalar x) | _ => none) else none
    let first ← lower env argCtx (off+op.name.length+1) a
    let second ← lower env argCtx (off+op.name.length+1+(encode a).length+2) b
    let ty ← opTy op ctx (← first.type) second.type
    return .builtin2 (extent off e) ty ⟨off,off+op.name.length⟩ op first second

inductive Annotation where
  | scalar (value : CompilerNative.Annotation)
  | complex (component : CompilerNative.Annotation)
  deriving DecidableEq, Repr

def Annotation.bytes : Annotation → Bytes
  | .scalar a => a.bytes | .complex a => ascii "Complex<" ++ a.bytes ++ [62]
def Annotation.namesClear (names : List Bytes) : Annotation → Bool
  | .scalar a => a.namesClear names
  | .complex a => !(names.contains (ascii "Complex")) && a.namesClear names

def Annotation.type : Annotation → Option Ty
  | .scalar a => a.resolved.map Ty.scalar
  | .complex a => do let t ← a.resolved; guard (scalarType t); return .complex t
structure Decl where
  name : Bytes
  value : Expr
  annotation : Option Annotation
  deriving DecidableEq, Repr

def Decl.prefix (d : Decl) := ascii "let " ++ d.name ++ (d.annotation.map (fun a => ascii ": " ++ a.bytes)).getD [] ++ ascii " = "
def Decl.bytes (d : Decl) := d.prefix ++ encode d.value ++ [59]
structure IRDecl where
  name : Bytes
  span : Span
  type : Ty
  value : IR
  annotation : Option (Span × Annotation × Ty)
  deriving DecidableEq, Repr

def lowerDecls (env : List (Bytes × Ty)) (off : Nat) : List Decl → Option (List IRDecl)
  | [] => some []
  | d::ds => do
    guard (moduleBindingName d.name && (env.lookup d.name).isNone)
    let ctx ← match d.annotation with | none => some none | some a => a.type.map some
    let ir ← lower env ctx (off+d.prefix.length) d.value
    let inferred ← ir.type
    let ty := ctx.getD inferred
    guard (compatible inferred ty)
    let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
    let rest ← lowerDecls ((d.name,ty)::env) (off+d.bytes.length+1) ds
    return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,ir,mark⟩::rest

inductive Value where
  | scalar (value : NValue)
  | complex (real imag : Rat)
  deriving DecidableEq, Repr
structure Typed where
  type : Ty
  value : Value
  deriving DecidableEq, Repr
abbrev Env := List (Bytes × Typed)
def envTypes (env : Env) := env.map (fun (n,v) => (n,v.type))
def nativeValues (env : Env) := env.filterMap (fun (n,v) => match v.value with | .scalar x => some (n,x) | _ => none)
def number (x : NValue) : Option Rat := match x with | .number n | .quantity n _ => some n | _ => none
def pack (t : NTy) (v : Rat) : NValue := match t with | .quantity d => .quantity v d | _ => .number v

def bound (lim : Limits) (s : Span) (v : Typed) : EvalM Typed := do
  match v.value with
  | .scalar x => let _ ← bounded lim s x; pure v
  | .complex r i =>
    if lim.maxElements < 2 then fail .resourceLimit s else pure ()
    let _ ← bounded lim s (.number r)
    let _ ← bounded lim s (.number i)
    pure v

def ratOp (lim : Limits) (s : Span) (op : BinaryOp) (a b : Rat) : EvalM Rat := do
  let v ← liftValue lim s (binaryValue lim op (.number a) (.number b))
  match v with | .number r => pure r | _ => fail .numericType s

def parts (v : Typed) : Option (NTy × Rat × Rat) := do
  let ty ← component v.type
  match v.value with
  | .complex r i => return (ty,r,i)
  | .scalar n => return (ty,← number n,0)

/-- Mathematical results use the shared exact complex denotation. Intermediate
    rational operations are still checked in the interpreter's actual order. -/
def componentDimension (t : NTy) : SciCert.Dimension := match t with
  | .quantity d => CompilerAffine.dimension d
  | _ => {}

def complexBinary (lim : Limits) (s : Span) (ty : Ty) (op : BinaryOp) (a b : Typed) : EvalM Typed := do
  if let (.scalar av,.scalar bv) := (a.value,b.value) then
    if op == .and || op == .or then
      match bv with | .boolean _ => return ⟨ty,.scalar bv⟩ | _ => fail .conditionType s
    let v ← liftValue lim s (binaryValue lim op av bv)
    return ⟨ty,.scalar v⟩
  let some (leftType,ar,ai) := parts a | fail .numericType s
  let some (rightType,br,bi) := parts b | fail .numericType s
  if op == .eq || op == .ne then
    let same := ar == br && ai == bi
    return ⟨ty,.scalar (.boolean (if op == .eq then same else !same))⟩
  let av : ExactComplex.Value (componentDimension leftType) := ⟨ar,ai⟩
  let bv : ExactComplex.Value (componentDimension rightType) := ⟨br,bi⟩
  let (r,i) ← match op with
  | .add | .sub => do
      let r ← ratOp lim s op ar br
      let i ← ratOp lim s op ai bi
      pure (r,i)
  | .mul => do
      let rr ← ratOp lim s .mul ar br
      let ii ← ratOp lim s .mul ai bi
      let _ ← ratOp lim s .sub rr ii
      let ri ← ratOp lim s .mul ar bi
      let ir ← ratOp lim s .mul ai br
      let _ ← ratOp lim s .add ri ir
      let product := ExactComplex.multiply av bv
      pure (product.real,product.imag)
  | .div => do
      let rr ← ratOp lim s .mul br br
      let ii ← ratOp lim s .mul bi bi
      let den ← ratOp lim s .add rr ii
      if den == 0 then fail .divisionByZero s else pure ()
      let rr ← ratOp lim s .mul ar br
      let ii ← ratOp lim s .mul ai bi
      let num ← ratOp lim s .add rr ii
      let _ ← ratOp lim s .div num den
      let ir ← ratOp lim s .mul ai br
      let ri ← ratOp lim s .mul ar bi
      let num ← ratOp lim s .sub ir ri
      let _ ← ratOp lim s .div num den
      let q := ExactComplex.quotient av bv
      pure (q.real,q.imag)
  | _ => fail .numericType s
  bound lim s ⟨ty,.complex r i⟩

def builtinValue (lim : Limits) (s : Span) (ty : Ty) (op : Op) (a : Typed) (b : Option Typed) : EvalM Typed := do
  let some (leftType,r,i) := parts a | fail .numericType s
  let av : ExactComplex.Value (componentDimension leftType) := ⟨r,i⟩
  match op with
  | .make =>
    let some b := b | fail .numericType s
    let some v := number (match b.value with | .scalar n => n | _ => .boolean false) | fail .numericType s
    bound lim s ⟨ty,.complex r v⟩
  | .conjugate => let c := ExactComplex.conjugate av; bound lim s ⟨ty,.complex c.real c.imag⟩
  | .real | .imag =>
    let .scalar t := ty | fail .numericType s
    bound lim s ⟨ty,.scalar (pack t (if op == .real then r else i))⟩
  | .norm =>
    let rr ← ratOp lim s .mul r r
    let ii ← ratOp lim s .mul i i
    let _ ← ratOp lim s .add rr ii
    let .scalar t := ty | fail .numericType s
    bound lim s ⟨ty,.scalar (pack t (ExactComplex.normSquared av))⟩
  | .phase =>
    let some b := b | fail .numericType s
    let some (_,br,bi) := parts b | fail .numericType s
    if (r == 0 && i == 0) || (br == 0 && bi == 0) then fail .phaseUndefined s else pure ()
    let left ← ratOp lim s .mul r bi
    let right ← ratOp lim s .mul i br
    let _ ← ratOp lim s .sub left right
    let left ← ratOp lim s .mul r br
    let right ← ratOp lim s .mul i bi
    let _ ← ratOp lim s .add left right
    let some answer := ExactComplex.samePhase? av (⟨br,bi⟩ : ExactComplex.Value (componentDimension leftType)) | fail .phaseUndefined s
    pure ⟨ty,.scalar (.boolean answer)⟩

def sourceType (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) := (lower (envTypes env) ctx off e).bind IR.type

def evalSource (env : Env) (lim : Limits) (ctx : Option Ty) (off depth : Nat) : Expr → EvalM Typed
  | .base e => do
    let some ir := baseLower (envTypes env) ctx off e | fail .numericType (sourceSpan off e)
    let some t := irType ir | fail .numericType (sourceSpan off e)
    let value ← evalSourceIn (nativeValues env) lim off depth e
    pure ⟨.scalar t,.scalar value⟩
  | e@(.name n) => do
    startNode lim (extent off e) depth
    let some value := env.lookup n | fail .numericType (extent off e)
    bound lim (extent off e) value
  | e@(.unary op a) => do
    let s := extent off e
    startNode lim s depth
    let value ← evalSource env lim none (off+1+(unaryToken op).length) (depth+1) a
    match value.value with
    | .scalar n => do
      let v ← liftValue lim s (unaryValue op n)
      pure ⟨value.type,.scalar v⟩
    | .complex r i => bound lim s ⟨value.type,.complex (if op == .minus then -r else r) (if op == .minus then -i else i)⟩
  | e@(.binary op a b) => do
    let s := extent off e
    startNode lim s depth
    let left ← evalSource env lim none (off+1) (depth+1) a
    if (op == .and && left.value == .scalar (.boolean false)) ||
        (op == .or && left.value == .scalar (.boolean true)) then return left
    let right ← evalSource env lim none (off+1+(encode a).length+(token op).length) (depth+1) b
    let constant := match b with | .base n => constantInteger n | _ => none
    let some ty := binaryTy op left.type right.type constant | fail .numericType s
    complexBinary lim s ty op left right
  | e@(.conditional c a b) => do
    let s := extent off e
    startNode lim s depth
    let guard ← evalSource env lim none (off+4) (depth+1) c
    let .scalar (.boolean choice) := guard.value | fail .conditionType s
    emit lim (.branch s choice)
    let value ← if choice then evalSource env lim ctx (off+4+(encode c).length+6) (depth+1) a
      else evalSource env lim (ctx.or (sourceType env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
    let some ty := sourceType env ctx off e | fail .numericType s
    bound lim s {value with type:=ty}
  | e@(.builtin1 op a) => do
    let s := extent off e
    startNode lim s depth
    startNode lim ⟨off,off+op.name.length⟩ (depth+1)
    let first ← evalSource env lim none (off+op.name.length+1) (depth+1) a
    CompilerCalls.enter lim s
    let some ty := opTy op ctx first.type none | fail .numericType s
    builtinValue lim s ty op first none
  | e@(.builtin2 op a b) => do
    let s := extent off e
    startNode lim s depth
    startNode lim ⟨off,off+op.name.length⟩ (depth+1)
    let argCtx := if op == .make then ctx.bind (fun t => match t with | .complex x => some (.scalar x) | _ => none) else none
    let first ← evalSource env lim argCtx (off+op.name.length+1) (depth+1) a
    let second ← evalSource env lim argCtx (off+op.name.length+1+(encode a).length+2) (depth+1) b
    CompilerCalls.enter lim s
    let some ty := opTy op ctx first.type (some second.type) | fail .numericType s
    builtinValue lim s ty op first (some second)

def evalIR (env : Env) (lim : Limits) (depth : Nat) : IR → EvalM Typed
  | .base ir => do
    let some t := irType ir | fail .numericType (irSpan ir)
    let value ← evalIRIn (nativeValues env) lim depth ir
    pure ⟨.scalar t,.scalar value⟩
  | .name s _ n => do
    startNode lim s depth
    let some value := env.lookup n | fail .numericType s
    bound lim s value
  | .unary s t op a => do
    startNode lim s depth
    let value ← evalIR env lim (depth+1) a
    match value.value with
    | .scalar n => do
      let v ← liftValue lim s (unaryValue op n)
      pure ⟨t,.scalar v⟩
    | .complex r i => bound lim s ⟨t,.complex (if op == .minus then -r else r) (if op == .minus then -i else i)⟩
  | .binary s t op a b => do
    startNode lim s depth
    let left ← evalIR env lim (depth+1) a
    if (op == .and && left.value == .scalar (.boolean false)) ||
        (op == .or && left.value == .scalar (.boolean true)) then return left
    let right ← evalIR env lim (depth+1) b
    complexBinary lim s t op left right
  | .conditional s t c a b => do
    startNode lim s depth
    let guard ← evalIR env lim (depth+1) c
    let .scalar (.boolean choice) := guard.value | fail .conditionType s
    emit lim (.branch s choice)
    let value ← if choice then evalIR env lim (depth+1) a else evalIR env lim (depth+1) b
    bound lim s {value with type:=t}
  | .builtin1 s t callee op a => do
    startNode lim s depth
    startNode lim callee (depth+1)
    let first ← evalIR env lim (depth+1) a
    CompilerCalls.enter lim s
    builtinValue lim s t op first none
  | .builtin2 s t callee op a b => do
    startNode lim s depth
    startNode lim callee (depth+1)
    let first ← evalIR env lim (depth+1) a
    let second ← evalIR env lim (depth+1) b
    CompilerCalls.enter lim s
    builtinValue lim s t op first (some second)

def sourceDecls (env : Env) (lim : Limits) (off : Nat) : List Decl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let ctx := d.annotation.bind Annotation.type
    let value ← evalSource env lim ctx (off+d.prefix.length) 0 d.value
    let boundType := ctx.getD value.type
    emit lim (.binding ⟨off,off+d.bytes.length⟩)
    sourceDecls ((d.name,{value with type:=boundType})::env) lim (off+d.bytes.length+1) ds

def irDecls (env : Env) (lim : Limits) : List IRDecl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let value ← evalIR env lim 0 d.value
    emit lim (.binding d.span)
    irDecls ((d.name,{value with type:=d.type})::env) lim ds

structure Outcome where
  status : Status
  code : Option Code
  value : Option Typed
  steps : Nat
  trace : List Event
  failureSpan : Option Span
  deriving DecidableEq, Repr

def outcome (action : EvalM Typed) : Outcome :=
  let (result,state) := action {}
  match result with
  | .ok v => ⟨.success,none,some v,state.steps,state.trace,none⟩
  | .error f => ⟨if f.code == .resourceLimit then .resource else .failure,some f.code,none,state.steps,state.trace,some f.span⟩

/-- The observable wire components must carry the same scalar/quantity kinds,
    dimensions and values as the typed result; a parent tag cannot hide a forged
    component envelope. Numeric Integer/Rational distinctions are retained in
    `Typed.type`, which is checked separately by source/IR replay. -/
def serializedComponents (v : Option Typed) (real imag : Option NValue) : Bool :=
  match v with
  | some ⟨.complex t,.complex r i⟩ => real == some (pack t r) && imag == some (pack t i)
  | _ => real.isNone && imag.isNone

theorem product_dimension_agrees (a b : CompilerNative.Dimension) :
    CompilerAffine.dimension (a.add b) = (CompilerAffine.dimension a).product (CompilerAffine.dimension b) := rfl

theorem quotient_dimension_agrees (a b : CompilerNative.Dimension) :
    CompilerAffine.dimension (a.sub b) = ExactComplex.quotientDimension (CompilerAffine.dimension a) (CompilerAffine.dimension b) := rfl

#print axioms product_dimension_agrees
#print axioms quotient_dimension_agrees
end SciCert.Language.V1.CompilerComplex
