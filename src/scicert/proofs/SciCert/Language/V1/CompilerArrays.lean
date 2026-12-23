import SciCert.Language.V1.ArrayMeaning

/-! Original-byte array lowering and independent bounded source/IR execution. -/
namespace SciCert.Language.V1.CompilerArrays
open SciCert.Language.V1.CompilerNative
abbrev C := CompilerComplex.Ty
abbrev Bytes := List UInt8

inductive Ty where
  | atom (type : C)
  | array (element : C) (shape : Option (List Nat))
  deriving DecidableEq, Repr

def compatible : Ty → Ty → Bool
  | .atom a,.atom b => CompilerComplex.compatible a b
  | .array a sa,.array b sb => CompilerComplex.compatible a b &&
      (sa == sb || (sb.isNone && (sa.isNone || sa.any (fun s => s.length == 1))))
  | _,_ => false

def join (a b : Ty) : Option Ty :=
  if compatible a b then some b else if compatible b a then some a else
  match a,b with
  | .array a sa,.array b sb => if sa == sb then (CompilerComplex.joinTy a b).map (fun t => .array t sa) else none
  | _,_ => none

def element : Ty → Option Ty
  | .array t _ => some (.atom t)
  | _ => none

def indexType (t : Ty) (count : Nat) : Option Ty := match t with
  | .array a none => if count == 1 then some (.atom a) else none
  | .array a (some ds) => if count > ds.length then none else
      match ds.drop count with | [] => some (.atom a) | rest => some (.array a (some rest))
  | _ => none

inductive Op where
  | range | len | sum | mean | min | max | abs
  | complex (op : CompilerComplex.Op)
  deriving DecidableEq, Repr

def Op.name : Op → Bytes
  | .range => ascii "range" | .len => ascii "len" | .sum => ascii "sum" | .mean => ascii "mean"
  | .min => ascii "min" | .max => ascii "max" | .abs => ascii "abs" | .complex op => op.name

def arithmeticType (op : BinaryOp) (a b : Ty) (constant : Option Int) : Option Ty := do
  if (op == .eq || op == .ne) && (join a b).isSome then return .atom (.scalar .boolean)
  let .atom a := a | none
  let .atom b := b | none
  return .atom (← CompilerComplex.binaryTy op a b constant)

def opType (op : Op) (ctx : Option Ty) (ts : List Ty) : Option Ty := do
  match op,ts with
  | .range,args =>
    guard (1 ≤ args.length && args.length ≤ 3 && args.all (· == .atom (.scalar .integer)))
    return .array (.scalar .integer) none
  | .len,[.array _ _] => return .atom (.scalar .integer)
  | .abs,[.atom (.scalar t)] =>
    guard (CompilerComplex.scalarType t)
    return .atom (.scalar t)
  | .complex op,args =>
    let as_ ← args.mapM (fun t => match t with | .atom a => some a | _ => none)
    guard (as_.length == (if op.second then 2 else 1))
    let a ← as_.head?
    let ctx := ctx.bind (fun t => match t with | .atom a => some a | _ => none)
    return .atom (← CompilerComplex.opTy op ctx a as_[1]?)
  | _,[.array a shape] =>
    guard (shape.isNone || shape.any (fun ds => ds.length == 1))
    match op,a with
    | .mean,.scalar (.point d o) | .min,.scalar (.point d o) | .max,.scalar (.point d o) => return .atom (.scalar (.point d o))
    | .sum,.complex _ => return .atom a
    | .mean,.complex _ => return .atom (← CompilerComplex.binaryTy .div a (.scalar .integer))
    | _,.scalar t =>
      guard (CompilerComplex.scalarType t)
      guard (op == .sum || op == .mean || op == .min || op == .max)
      return .atom (.scalar (if op == .mean && t == .integer then .rational else t))
    | _,_ => none
  | _,_ => none

inductive Expr where
  | base (value : CompilerComplex.Expr)
  | name (key : Bytes)
  | array (items : List Expr)
  | index (value : Expr) (indices : List Expr)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | conditional (guard yes no : Expr)
  | builtin (op : Op) (args : List Expr)


mutual
  def exprDecEq (a b : Expr) : Decidable (a = b) :=
    match a,b with
    | .base a0, .base b0 =>
      decidable_of_iff (a0 = b0) (by simp)
    | .name a0, .name b0 =>
      decidable_of_iff (a0 = b0) (by simp)
    | .array a0, .array b0 =>
      letI := exprDecEqList a0 b0
      decidable_of_iff (a0 = b0) (by simp)
    | .index a0 a1, .index b0 b1 =>
      letI := exprDecEq a0 b0
      letI := exprDecEqList a1 b1
      decidable_of_iff (a0 = b0 ∧ a1 = b1) (by simp)
    | .unary a0 a1, .unary b0 b1 =>
      letI := exprDecEq a1 b1
      decidable_of_iff (a0 = b0 ∧ a1 = b1) (by simp)
    | .binary a0 a1 a2, .binary b0 b1 b2 =>
      letI := exprDecEq a1 b1
      letI := exprDecEq a2 b2
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp)
    | .conditional a0 a1 a2, .conditional b0 b1 b2 =>
      letI := exprDecEq a0 b0
      letI := exprDecEq a1 b1
      letI := exprDecEq a2 b2
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp)
    | .builtin a0 a1, .builtin b0 b1 =>
      letI := exprDecEqList a1 b1
      decidable_of_iff (a0 = b0 ∧ a1 = b1) (by simp)
    | .base _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .name _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .name _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
  termination_by structural a
  def exprDecEqList (xs ys : List Expr) : Decidable (xs = ys) :=
    match xs,ys with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := exprDecEq x y
      letI := exprDecEqList xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural xs
end
instance : DecidableEq Expr := exprDecEq

def comma (xs : List Bytes) := List.flatten (xs.intersperse (ascii ", "))
mutual
  def encode (e : Expr) : Bytes := match e with
    | .base e => CompilerComplex.encode e
    | .name n => n
    | .array xs => [91] ++ comma (encodeList xs) ++ [93]
    | .index a is => encode a ++ [91] ++ comma (encodeList is) ++ [93]
    | .unary op a => [40] ++ CompilerComplex.unaryToken op ++ encode a ++ [41]
    | .binary op a b => [40] ++ encode a ++ CompilerComplex.token op ++ encode b ++ [41]
    | .conditional c a b => ascii "(if " ++ encode c ++ ascii " then " ++ encode a ++ ascii " else " ++ encode b ++ [41]
    | .builtin op args => op.name ++ [40] ++ comma (encodeList args) ++ [41]
  termination_by structural e
  def encodeList (xs : List Expr) : List Bytes := match xs with
    | [] => []
    | x::xs => encode x :: encodeList xs
  termination_by structural xs
end

def extent (off : Nat) (e : Expr) : Span := ⟨off,off+(encode e).length⟩
inductive IR where
  | base (value : CompilerComplex.IR)
  | name (span : Span) (type : Ty) (key : Bytes)
  | array (span : Span) (type : Ty) (items : List IR)
  | index (span : Span) (type : Ty) (value : IR) (indices : List IR)
  | unary (span : Span) (type : Ty) (op : UnaryOp) (arg : IR)
  | binary (span : Span) (type : Ty) (op : BinaryOp) (left right : IR)
  | conditional (span : Span) (type : Ty) (guard yes no : IR)
  | builtin (span : Span) (type : Ty) (callee : Span) (op : Op) (args : List IR)


mutual
  def iRDecEq (a b : IR) : Decidable (a = b) :=
    match a,b with
    | .base a0, .base b0 =>
      decidable_of_iff (a0 = b0) (by simp)
    | .name a0 a1 a2, .name b0 b1 b2 =>
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp)
    | .array a0 a1 a2, .array b0 b1 b2 =>
      letI := iRDecEqList a2 b2
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp)
    | .index a0 a1 a2 a3, .index b0 b1 b2 b3 =>
      letI := iRDecEq a2 b2
      letI := iRDecEqList a3 b3
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) (by simp)
    | .unary a0 a1 a2 a3, .unary b0 b1 b2 b3 =>
      letI := iRDecEq a3 b3
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) (by simp)
    | .binary a0 a1 a2 a3 a4, .binary b0 b1 b2 b3 b4 =>
      letI := iRDecEq a3 b3
      letI := iRDecEq a4 b4
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) (by simp)
    | .conditional a0 a1 a2 a3 a4, .conditional b0 b1 b2 b3 b4 =>
      letI := iRDecEq a2 b2
      letI := iRDecEq a3 b3
      letI := iRDecEq a4 b4
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) (by simp)
    | .builtin a0 a1 a2 a3 a4, .builtin b0 b1 b2 b3 b4 =>
      letI := iRDecEqList a4 b4
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) (by simp)
    | .base _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .name _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .name _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
  termination_by structural a
  def iRDecEqList (xs ys : List IR) : Decidable (xs = ys) :=
    match xs,ys with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := iRDecEq x y
      letI := iRDecEqList xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural xs
end
instance : DecidableEq IR := iRDecEq

def IR.type : IR → Option Ty
  | .base ir => ir.type.map Ty.atom
  | .name _ t _ | .array _ t _ | .index _ t _ _ | .unary _ t _ _ | .binary _ t _ _ _ | .conditional _ t _ _ _ | .builtin _ t _ _ _ => some t

def IR.span : IR → Span
  | .base ir => match ir with
    | .base ir => irSpan ir
    | .name s _ _ | .unary s _ _ _ | .binary s _ _ _ _ | .conditional s _ _ _ _ | .builtin1 s _ _ _ _ | .builtin2 s _ _ _ _ _ => s
  | .name s _ _ | .array s _ _ | .index s _ _ _ | .unary s _ _ _ | .binary s _ _ _ _ | .conditional s _ _ _ _ | .builtin s _ _ _ _ => s

def baseTypes (env : List (Bytes × Ty)) := env.filterMap (fun (n,t) => match t with | .atom v => some (n,v) | _ => none)
def baseContext (ctx : Option Ty) := ctx.bind (fun t => match t with | .atom a => some a | _ => none)
def childOffsets (off : Nat) (xs : List Expr) : List (Nat × Expr) := match xs with
  | [] => []
  | x::rest => (off,x)::childOffsets (off+(encode x).length+2) rest

def arrayType (ctx : Option Ty) (items : List Ty) : Option Ty := do
  let t ← match items with
    | [] => ctx.bind element
    | t::ts => ts.foldlM join t
  match t with
  | .atom a => return .array a (some [items.length])
  | .array a (some ds) => return .array a (some (items.length::ds))
  | _ => none

mutual
  def Expr.callsClear (names : List Bytes) (e : Expr) : Bool := match e with
    | .base e => e.callsClear names
    | .name _ => true
    | .array xs => callsListClear names xs
    | .index a xs => a.callsClear names && callsListClear names xs
    | .unary _ a => a.callsClear names
    | .binary _ a b => a.callsClear names && b.callsClear names
    | .conditional c a b => c.callsClear names && a.callsClear names && b.callsClear names
    | .builtin op xs => !(names.contains op.name) && callsListClear names xs
  termination_by structural e
  def callsListClear (names : List Bytes) (xs : List Expr) : Bool := match xs with
    | [] => true | x::xs => x.callsClear names && callsListClear names xs
  termination_by structural xs
end

/-- Fuel bounds validator work. Admitted expression trees contain at most 512
    nodes, so 1024 exceeds every admitted path. Kernel replay still must equal
    the actual interpreter outcome; fuel cannot invent a successful result. -/
def lower (fuel : Nat) (env : List (Bytes × Ty)) (ctx : Option Ty) (off : Nat) (e : Expr) : Option IR := do
  match fuel with
  | 0 => none
  | fuel+1 =>
    match e with
    | .base e =>
      guard (e.callsClear (env.map Prod.fst))
      return .base (← CompilerComplex.lower (baseTypes env) (baseContext ctx) off e)
    | .name n => return .name (extent off e) (← env.lookup n) n
    | .array xs =>
      let childCtx := ctx.bind element
      let ir ← (childOffsets (off+1) xs).mapM (fun (offset,x) => lower fuel env childCtx offset x)
      return .array (extent off e) (← arrayType ctx (← ir.mapM IR.type)) ir
    | .index a is =>
      guard (!is.isEmpty)
      let ir ← lower fuel env none off a
      let indices ← (childOffsets (off+(encode a).length+1) is).mapM (fun (offset,x) => lower fuel env none offset x)
      guard (indices.all (fun i => i.type == some (.atom (.scalar .integer))))
      return .index (extent off e) (← indexType (← ir.type) is.length) ir indices
    | .unary op a =>
      let ir ← lower fuel env none (off+1+(CompilerComplex.unaryToken op).length) a
      let .atom t ← ir.type | none
      return .unary (extent off e) (.atom (← CompilerComplex.unaryTy op t)) op ir
    | .binary op a b =>
      let l ← lower fuel env none (off+1) a
      let r ← lower fuel env none (off+1+(encode a).length+(CompilerComplex.token op).length) b
      let constant := match b with | .base (.base n) => constantInteger n | _ => none
      return .binary (extent off e) (← arithmeticType op (← l.type) (← r.type) constant) op l r
    | .conditional c a b =>
      let g ← lower fuel env none (off+4) c
      guard (g.type == some (.atom (.scalar .boolean)))
      let l ← lower fuel env ctx (off+4+(encode c).length+6) a
      let r ← lower fuel env (ctx.or l.type) (off+4+(encode c).length+6+(encode a).length+6) b
      return .conditional (extent off e) (← join (← l.type) (← r.type)) g l r
    | .builtin op args =>
      guard ((env.lookup op.name).isNone)
      let childCtx := match op,ctx with
        | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t))
        | _,_ => none
      let ir ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => lower fuel env childCtx offset x)
      return .builtin (extent off e) (← opType op ctx (← ir.mapM IR.type)) ⟨off,off+op.name.length⟩ op ir

inductive Annotation where
  | atom (value : CompilerComplex.Annotation)
  | array (element : CompilerComplex.Annotation) (shape : List Nat)
  deriving DecidableEq, Repr

def Annotation.bytes : Annotation → Bytes
  | .atom a => a.bytes
  | .array a ds => ascii "Array<" ++ a.bytes ++
    (if ds.length ≤ 1 then List.flatten (ds.map (fun n => ascii "," ++ ascii (toString n)))
     else ascii ",[" ++ List.flatten ((ds.map (fun n => ascii (toString n))).intersperse [44]) ++ [93]) ++ [62]
def Annotation.namesClear (names : List Bytes) : Annotation → Bool
  | .atom a => a.namesClear names
  | .array a _ => !(names.contains (ascii "Array")) && a.namesClear names

def Annotation.type : Annotation → Option Ty
  | .atom a => a.type.map Ty.atom
  | .array a ds => return .array (← a.type) (if ds.isEmpty then none else some ds)
structure Decl where
  name : Bytes
  value : Expr
  annotation : Option Annotation
  deriving DecidableEq

def Decl.prefix (d : Decl) := ascii "let " ++ d.name ++ (d.annotation.map (fun a => ascii ": " ++ a.bytes)).getD [] ++ ascii " = "
def Decl.bytes (d : Decl) := d.prefix ++ encode d.value ++ [59]
structure IRDecl where
  name : Bytes
  span : Span
  type : Ty
  value : IR
  annotation : Option (Span × Annotation × Ty)
  deriving DecidableEq

def lowerDecls (env : List (Bytes × Ty)) (off : Nat) : List Decl → Option (List IRDecl)
  | [] => some []
  | d::ds => do
    guard (moduleBindingName d.name && (env.lookup d.name).isNone)
    let ctx ← match d.annotation with | none => some none | some a => a.type.map some
    let ir ← lower 1024 env ctx (off+d.prefix.length) d.value
    let inferred ← ir.type
    let ty := ctx.getD inferred
    guard (compatible inferred ty)
    let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
    let rest ← lowerDecls ((d.name,ty)::env) (off+d.bytes.length+1) ds
    return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,ir,mark⟩::rest

inductive Value where
  | atom (value : CompilerComplex.Value)
  | array (items : List Value)

mutual
  def valueDecEq (a b : Value) : Decidable (a = b) :=
    match a,b with
    | .atom a,.atom b => decidable_of_iff (a = b) (by simp)
    | .array a,.array b =>
      letI := valueListDecEq a b
      decidable_of_iff (a = b) (by simp)
    | .atom _,.array _ => isFalse (fun h => Value.noConfusion h)
    | .array _,.atom _ => isFalse (fun h => Value.noConfusion h)
  termination_by structural a
  def valueListDecEq (a b : List Value) : Decidable (a = b) :=
    match a,b with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := valueDecEq x y
      letI := valueListDecEq xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural a
end
instance : DecidableEq Value := valueDecEq
structure Typed where
  type : Ty
  value : Value
  deriving DecidableEq
abbrev Env := List (Bytes × Typed)
def envTypes (env : Env) := env.map (fun (n,v) => (n,v.type))
def baseValues (env : Env) := env.filterMap (fun (n,v) => match v.type,v.value with
  | .atom t,.atom a => some (n,(⟨t,a⟩ : CompilerComplex.Typed)) | _,_ => none)
def childType (t : Ty) : Ty := match t with
  | .array a (some (_::b::ds)) => .array a (some (b::ds))
  | .array a _ => .atom a
  | t => t

def consume (fuel : Nat) (lim : Limits) (depth remaining : Nat) (t : Ty) (v : Value) : Except Code Nat := do
  if depth > lim.maxDepth then throw .resourceLimit
  match fuel with
  | 0 => throw .resourceLimit
  | fuel+1 => match t,v with
    | .atom (.scalar _),.atom (.scalar n) =>
      let width := match n with
        | .number q => ratBits q | .quantity q _ | .point q _ _ => ratBits q | _ => 0
      let extra := match n with | .quantity .. | .point .. => 1 | _ => 0
      if width > lim.maxBits || depth+extra > lim.maxDepth then throw .resourceLimit else pure remaining
    | .atom (.complex c),.atom (.complex r i) =>
      let extra := if let .quantity _ := c then 2 else 1
      if remaining < 2 || ratBits r > lim.maxBits || ratBits i > lim.maxBits || depth+extra > lim.maxDepth
        then throw .resourceLimit else pure (remaining-2)
    | .array ..,.array xs =>
      if xs.length > remaining then throw .resourceLimit
      xs.foldlM (fun budget x => consume fuel lim (depth+1) budget (childType t) x) (remaining-xs.length)
    | _,_ => throw .numericType

def bound (lim : Limits) (s : Span) (v : Typed) : EvalM Typed :=
  match consume 1024 lim 0 lim.maxElements v.type v.value with
  | .ok _ => pure v | .error code => fail code s

def atom (s : Span) (v : Typed) : EvalM CompilerComplex.Typed := match v.type,v.value with
  | .atom t,.atom a => pure ⟨t,a⟩ | _,_ => fail .numericType s

def binary (lim : Limits) (s : Span) (t : Ty) (op : BinaryOp) (a b : Typed) : EvalM Typed := do
  if let (.atom ty,.atom _,.atom _) := (t,a.value,b.value) then
    let left ← atom s a
    let right ← atom s b
    let value ← CompilerComplex.complexBinary lim s ty op left right
    return ← bound lim s ⟨t,.atom value.value⟩
  if op == .eq || op == .ne then
    let same := a.value == b.value
    return ⟨t,.atom (.scalar (.boolean (if op == .eq then same else !same)))⟩
  fail .numericType s

def zero (t : C) : Value := match t with
  | .scalar t => .atom (.scalar (CompilerComplex.pack t 0))
  | .complex _ => .atom (.complex 0 0)

def reduction (lim : Limits) (s : Span) (op : Op) (t : C) (out : Ty) (xs : List Value) : EvalM Typed := do
  if xs.isEmpty then
    if op == .sum then return ← bound lim s ⟨out,zero t⟩
    else fail .emptyReduction s
  let some first := xs.head? | fail .emptyReduction s
  if op == .mean then
    if let .atom (.scalar (.point reference d o)) := first then
      let offset ← xs.foldlM (fun offset x => do
        CompilerCalls.tick lim s
        let .atom (.scalar p) := x | fail .numericType s
        let diff ← liftValue lim s (binaryValue lim .sub p (.point reference d o))
        let .quantity q _ := diff | fail .numericType s
        CompilerComplex.ratOp lim s .add offset q) 0
      let value ← liftValue lim s (binaryValue lim .add (.point reference d o) (.quantity (offset / (xs.length : Rat)) d))
      return ← bound lim s ⟨out,.atom (.scalar value)⟩
  let result ← xs.tail.foldlM (fun acc x => do
    CompilerCalls.tick lim s
    if op == .min || op == .max then
      let compared ← binary lim s (.atom (.scalar .boolean)) (if op == .min then .lt else .gt) ⟨.atom t,x⟩ ⟨.atom t,acc⟩
      match compared.value with
      | .atom (.scalar (.boolean choose)) => pure (if choose then x else acc)
      | _ => fail .numericType s
    else
      let sum ← binary lim s (.atom t) .add ⟨.atom t,acc⟩ ⟨.atom t,x⟩
      pure sum.value) first
  if op == .mean then
    binary lim s out .div ⟨.atom t,result⟩ ⟨.atom (.scalar .integer),.atom (.scalar (.number (xs.length : Rat)))⟩
  else bound lim s ⟨out,result⟩

def integerValue (s : Span) (v : Typed) : EvalM Int := match v.value with
  | .atom (.scalar (.number q)) => if q.den == 1 then pure q.num else fail .numericType s
  | _ => fail .numericType s

def builtin (lim : Limits) (s : Span) (t : Ty) (op : Op) (args : List Typed) : EvalM Typed := do
  match op,args with
  | .range,args =>
    let ints ← args.mapM (integerValue s)
    let (start,stop,step) ← match ints with
      | [stop] => pure (0,stop,1) | [start,stop] => pure (start,stop,1)
      | [start,stop,step] => pure (start,stop,step) | _ => fail .numericType s
    if step == 0 then fail .invalidRange s else pure ()
    let n := if step > 0 then ((stop-start+step-1)/step).toNat else ((start-stop-step-1)/(-step)).toNat
    if n > lim.maxElements then fail .resourceLimit s else pure ()
    let xs := (List.range n).map (fun i => Value.atom (.scalar (.number ((start+(i : Int)*step : Int) : Rat))))
    bound lim s ⟨t,.array xs⟩
  | .len,[v] => match v.value with
    | .array xs => bound lim s ⟨t,.atom (.scalar (.number (xs.length : Rat)))⟩
    | _ => fail .numericType s
  | .abs,[v] =>
    let value ← atom s v
    let .scalar n := value.value | fail .numericType s
    let some q := CompilerComplex.number n | fail .numericType s
    let .atom (.scalar ty) := t | fail .numericType s
    bound lim s ⟨t,.atom (.scalar (CompilerComplex.pack ty (abs q)))⟩
  | .complex op,args =>
    let as_ ← args.mapM (atom s)
    let some a := as_.head? | fail .numericType s
    let .atom ty := t | fail .numericType s
    let value ← CompilerComplex.builtinValue lim s ty op a as_[1]?
    bound lim s ⟨t,.atom value.value⟩
  | _,[v] => match v.type,v.value with
    | .array c _,.array xs => reduction lim s op c t xs
    | _,_ => fail .numericType s
  | _,_ => fail .numericType s

def select (s : Span) (v : Value) (index : Int) : EvalM Value := match v with
  | .array xs => if index < 0 then fail .indexBounds s else
      match xs[index.toNat]? with | some x => pure x | none => fail .indexBounds s
  | _ => fail .indexBounds s

def sourceType (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) := (lower 1024 (envTypes env) ctx off e).bind IR.type

def evalSource (fuel : Nat) (env : Env) (lim : Limits) (ctx : Option Ty) (off depth : Nat) (e : Expr) : EvalM Typed := do
  match fuel with
  | 0 => fail .resourceLimit (extent off e)
  | fuel+1 =>
    let s := extent off e
    let some ty := sourceType env ctx off e | fail .numericType s
    match e with
    | .base e =>
      let v ← CompilerComplex.evalSource (baseValues env) lim (baseContext ctx) off depth e
      bound lim s ⟨ty,.atom v.value⟩
    | .name n =>
      startNode lim s depth
      let some v := env.lookup n | fail .numericType s
      bound lim s v
    | .array xs =>
      startNode lim s depth
      if xs.length > lim.maxElements then fail .resourceLimit s else pure ()
      let vs ← (childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel env lim (ctx.bind element) offset (depth+1) x)
      bound lim s ⟨ty,.array (vs.map Typed.value)⟩
    | .index a is =>
      startNode lim s depth
      let v ← evalSource fuel env lim none off (depth+1) a
      let result ← (childOffsets (off+(encode a).length+1) is).foldlM (fun value (offset,x) => do
        let i ← evalSource fuel env lim none offset (depth+1) x
        select (extent offset x) value (← integerValue (extent offset x) i)) v.value
      bound lim s ⟨ty,result⟩
    | .unary op a =>
      startNode lim s depth
      let v ← evalSource fuel env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
      let v ← atom s v
      let value ← match v.value with
        | .scalar n => do let n ← liftValue lim s (unaryValue op n); pure (.scalar n)
        | .complex r i => pure (.complex (if op == .minus then -r else r) (if op == .minus then -i else i))
      bound lim s ⟨ty,.atom value⟩
    | .binary op a b =>
      startNode lim s depth
      let l ← evalSource fuel env lim none (off+1) (depth+1) a
      if (op == .and && l.value == .atom (.scalar (.boolean false))) || (op == .or && l.value == .atom (.scalar (.boolean true))) then return l
      let r ← evalSource fuel env lim none (off+1+(encode a).length+(CompilerComplex.token op).length) (depth+1) b
      binary lim s ty op l r
    | .conditional c a b =>
      startNode lim s depth
      let g ← evalSource fuel env lim none (off+4) (depth+1) c
      let .atom (.scalar (.boolean choice)) := g.value | fail .conditionType s
      emit lim (.branch s choice)
      let value ← if choice then evalSource fuel env lim ctx (off+4+(encode c).length+6) (depth+1) a
        else evalSource fuel env lim (ctx.or (sourceType env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
      bound lim s {value with type:=ty}
    | .builtin op args =>
      startNode lim s depth
      startNode lim ⟨off,off+op.name.length⟩ (depth+1)
      let childCtx := match op,ctx with
        | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t))
        | _,_ => none
      let vs ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel env lim childCtx offset (depth+1) x)
      CompilerCalls.enter lim s
      builtin lim s ty op vs

def evalIR (fuel : Nat) (env : Env) (lim : Limits) (depth : Nat) (ir : IR) : EvalM Typed := do
  match fuel with
  | 0 => fail .resourceLimit ir.span
  | fuel+1 =>
    let s := ir.span
    let some ty := ir.type | fail .numericType s
    match ir with
    | .base ir =>
      let v ← CompilerComplex.evalIR (baseValues env) lim depth ir
      bound lim s ⟨ty,.atom v.value⟩
    | .name _ _ n =>
      startNode lim s depth
      let some v := env.lookup n | fail .numericType s
      bound lim s v
    | .array _ _ xs =>
      startNode lim s depth
      if xs.length > lim.maxElements then fail .resourceLimit s else pure ()
      let vs ← xs.mapM (evalIR fuel env lim (depth+1))
      bound lim s ⟨ty,.array (vs.map Typed.value)⟩
    | .index _ _ a is =>
      startNode lim s depth
      let v ← evalIR fuel env lim (depth+1) a
      let result ← is.foldlM (fun value x => do
        let i ← evalIR fuel env lim (depth+1) x
        select x.span value (← integerValue x.span i)) v.value
      bound lim s ⟨ty,result⟩
    | .unary _ _ op a =>
      startNode lim s depth
      let v ← evalIR fuel env lim (depth+1) a
      let v ← atom s v
      let value ← match v.value with
        | .scalar n => do let n ← liftValue lim s (unaryValue op n); pure (.scalar n)
        | .complex r i => pure (.complex (if op == .minus then -r else r) (if op == .minus then -i else i))
      bound lim s ⟨ty,.atom value⟩
    | .binary _ _ op a b =>
      startNode lim s depth
      let l ← evalIR fuel env lim (depth+1) a
      if (op == .and && l.value == .atom (.scalar (.boolean false))) || (op == .or && l.value == .atom (.scalar (.boolean true))) then return l
      let r ← evalIR fuel env lim (depth+1) b
      binary lim s ty op l r
    | .conditional _ _ c a b =>
      startNode lim s depth
      let g ← evalIR fuel env lim (depth+1) c
      let .atom (.scalar (.boolean choice)) := g.value | fail .conditionType s
      emit lim (.branch s choice)
      let v ← if choice then evalIR fuel env lim (depth+1) a else evalIR fuel env lim (depth+1) b
      bound lim s {v with type:=ty}
    | .builtin _ _ callee op args =>
      startNode lim s depth
      startNode lim callee (depth+1)
      let vs ← args.mapM (evalIR fuel env lim (depth+1))
      CompilerCalls.enter lim s
      builtin lim s ty op vs

def sourceDecls (env : Env) (lim : Limits) (off : Nat) : List Decl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let ctx := d.annotation.bind Annotation.type
    let v ← evalSource 1024 env lim ctx (off+d.prefix.length) 0 d.value
    emit lim (.binding ⟨off,off+d.bytes.length⟩)
    sourceDecls ((d.name,{v with type:=ctx.getD v.type})::env) lim (off+d.bytes.length+1) ds

def irDecls (env : Env) (lim : Limits) : List IRDecl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let v ← evalIR 1024 env lim 0 d.value
    emit lim (.binding d.span)
    irDecls ((d.name,{v with type:=d.type})::env) lim ds

structure Outcome where
  status : Status
  code : Option Code
  value : Option Typed
  steps : Nat
  trace : List Event
  failureSpan : Option Span
  deriving DecidableEq

def outcome (act : EvalM Typed) : Outcome :=
  let (result,state) := act {}
  match result with
  | .ok v => ⟨.success,none,some v,state.steps,state.trace,none⟩
  | .error f => ⟨if f.code == .resourceLimit then .resource else .failure,some f.code,none,state.steps,state.trace,some f.span⟩

inductive Wire where
  | scalar (value : CompilerNative.Value)
  | complex (component : CompilerNative.Ty) (real imag : CompilerNative.Value)
  | array (items : List Wire)

mutual
  def wireDecEq (a b : Wire) : Decidable (a = b) :=
    match a,b with
    | .scalar a,.scalar b => decidable_of_iff (a = b) (by simp)
    | .complex a b c,.complex x y z => decidable_of_iff (a = x ∧ b = y ∧ c = z) (by simp)
    | .array a,.array b =>
      letI := wireListDecEq a b
      decidable_of_iff (a = b) (by simp)
    | .scalar _,.complex .. | .scalar _,.array _ | .complex ..,.scalar _ | .complex ..,.array _ | .array _,.scalar _ | .array _,.complex .. => isFalse (by intro h; cases h)
  termination_by structural a
  def wireListDecEq (a b : List Wire) : Decidable (a = b) :=
    match a,b with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := wireDecEq x y
      letI := wireListDecEq xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural a
end
instance : DecidableEq Wire := wireDecEq

def wireOf (fuel : Nat) (t : Ty) (v : Value) : Option Wire := do
  match fuel with
  | 0 => none
  | fuel+1 => match t,v with
    | .atom (.scalar _),.atom (.scalar n) => return .scalar n
    | .atom (.complex c),.atom (.complex r i) => return .complex c (CompilerComplex.pack c r) (CompilerComplex.pack c i)
    | .array ..,.array xs => return .array (← xs.mapM (wireOf fuel (childType t)))
    | _,_ => none

def serialized (v : Option Typed) := v.bind (fun v => wireOf 1024 v.type v.value)

end SciCert.Language.V1.CompilerArrays
