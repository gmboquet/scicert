import SciCert.Language.V1.CompilerArrays

/-! Original-byte pure function graphs, including shared bounded recursive groups.
    Function-free subtrees reuse the admitted exact array/scalar semantics. -/
namespace SciCert.Language.V1.CompilerFunctions
open SciCert.Language.V1.CompilerNative
abbrev Bytes := List UInt8
abbrev Ty := CompilerArrays.Ty
abbrev Typed := CompilerArrays.Typed
abbrev Env := CompilerArrays.Env
abbrev Annotation := CompilerArrays.Annotation

structure Signature where
  name : Bytes
  params : List (Bytes × Ty)
  result : Ty
  deriving DecidableEq

inductive Expr where
  | base (value : CompilerArrays.Expr)
  | affine (op : PointOp) (arg : Expr)
  | array (items : List Expr)
  | index (value : Expr) (indices : List Expr)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | conditional (guard yes no : Expr)
  | builtin (op : CompilerArrays.Op) (args : List Expr)
  | invoke (name : Bytes) (labels : List (Option Bytes)) (args : List Expr)

mutual
  def exprDecEq (a b : Expr) : Decidable (a = b) :=
    match a,b with
    | .base a0, .base b0 =>
      decidable_of_iff (a0 = b0) (by simp)
    | .affine a0 a1, .affine b0 b1 =>
      letI := exprDecEq a1 b1
      decidable_of_iff (a0 = b0 ∧ a1 = b1) (by simp)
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
    | .invoke a0 a1 a2, .invoke b0 b1 b2 =>
      letI := exprDecEqList a2 b2
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp)
    | .base _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .base _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .affine _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .array _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .index _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .unary _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .binary _ _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
    | .conditional _ _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .builtin _ _, .invoke _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .base _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .affine _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .array _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .index _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .unary _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .binary _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .conditional _ _ _ => isFalse (fun h => Expr.noConfusion h)
    | .invoke _ _ _, .builtin _ _ => isFalse (fun h => Expr.noConfusion h)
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

mutual
  def encode (e : Expr) : Bytes := match e with
    | .base e => CompilerArrays.encode e
    | .affine op a => op.name ++ [40] ++ encode a ++ op.trailing
    | .array xs => [91] ++ CompilerArrays.comma (encodeList xs) ++ [93]
    | .index a is => encode a ++ [91] ++ CompilerArrays.comma (encodeList is) ++ [93]
    | .unary op a => [40] ++ CompilerComplex.unaryToken op ++ encode a ++ [41]
    | .binary op a b => [40] ++ encode a ++ CompilerComplex.token op ++ encode b ++ [41]
    | .conditional c a b => ascii "(if " ++ encode c ++ ascii " then " ++ encode a ++ ascii " else " ++ encode b ++ [41]
    | .builtin op args => op.name ++ [40] ++ CompilerArrays.comma (encodeList args) ++ [41]
    | .invoke name labels args => name ++ [40] ++ CompilerArrays.comma (encodeArgs labels args) ++ [41]
  termination_by structural e
  def encodeList (xs : List Expr) : List Bytes := match xs with
    | [] => [] | x::xs => encode x :: encodeList xs
  termination_by structural xs
  def encodeArgs (labels : List (Option Bytes)) (args : List Expr) : List Bytes := match args with
    | [] => []
    | a::args => (((labels.head?.getD none).map (fun n => n ++ [61])).getD [] ++ encode a)::encodeArgs labels.tail args
  termination_by structural args
end

def extent (off : Nat) (e : Expr) : Span := ⟨off,off+(encode e).length⟩
def childOffsets (off : Nat) : List Expr → List (Nat × Expr)
  | [] => [] | x::xs => (off,x)::childOffsets (off+(encode x).length+2) xs

def argumentOffsets (off : Nat) (labels : List (Option Bytes)) (args : List Expr) : List (Nat × Expr) := match args with
  | [] => []
  | a::args =>
    let leading := ((labels.head?.getD none).map (fun n => n.length+1)).getD 0
    (off+leading,a)::argumentOffsets (off+leading+(encode a).length+2) labels.tail args

def argumentSpans (off : Nat) (labels : List (Option Bytes)) (args : List Expr) : List Span := match args with
  | [] => []
  | a::args =>
    let leading := ((labels.head?.getD none).map (fun n => n.length+1)).getD 0
    ⟨off,off+leading+(encode a).length⟩::argumentSpans (off+leading+(encode a).length+2) labels.tail args

inductive IR where
  | base (value : CompilerArrays.IR)
  | affine (span : Span) (type : Ty) (op : PointOp) (sites : CallSites) (arg : IR)
  | array (span : Span) (type : Ty) (items : List IR)
  | index (span : Span) (type : Ty) (value : IR) (indices : List IR)
  | unary (span : Span) (type : Ty) (op : UnaryOp) (arg : IR)
  | binary (span : Span) (type : Ty) (op : BinaryOp) (left right : IR)
  | conditional (span : Span) (type : Ty) (guard yes no : IR)
  | builtin (span : Span) (type : Ty) (callee : Span) (op : CompilerArrays.Op) (args : List IR)
  | invoke (span : Span) (type : Ty) (callee : Span) (signature : Signature) (labels : List (Option Bytes)) (argumentSpans : List Span) (args : List IR)

mutual
  def iRDecEq (a b : IR) : Decidable (a = b) :=
    match a,b with
    | .base a0, .base b0 =>
      decidable_of_iff (a0 = b0) (by simp)
    | .affine a0 a1 a2 a3 a4, .affine b0 b1 b2 b3 b4 =>
      letI := iRDecEq a4 b4
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) (by simp)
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
    | .invoke a0 a1 a2 a3 a4 a5 a6, .invoke b0 b1 b2 b3 b4 b5 b6 =>
      letI := iRDecEqList a6 b6
      decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6) (by simp)
    | .base _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .base _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .affine _ _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .array _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .index _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .unary _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .binary _ _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .conditional _ _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .builtin _ _ _ _ _, .invoke _ _ _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .base _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .affine _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .array _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .index _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .unary _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .binary _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .conditional _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
    | .invoke _ _ _ _ _ _ _, .builtin _ _ _ _ _ => isFalse (fun h => IR.noConfusion h)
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
  | .base ir => ir.type
  | .affine _ t _ _ _ | .array _ t _ | .index _ t _ _ | .unary _ t _ _ | .binary _ t _ _ _ | .conditional _ t _ _ _ | .builtin _ t _ _ _ | .invoke _ t _ _ _ _ _ => some t

def IR.span : IR → Span
  | .base ir => ir.span
  | .affine s _ _ _ _ | .array s _ _ | .index s _ _ _ | .unary s _ _ _ | .binary s _ _ _ _ | .conditional s _ _ _ _ | .builtin s _ _ _ _ | .invoke s _ _ _ _ _ _ => s

def positions (names : List Bytes) (pos : Nat) (named : Bool) (used : List Nat) :
    List (Option Bytes) → Option (List Nat)
  | [] => some []
  | label::labels => do
    let index ← match label with
      | none => if named || pos ≥ names.length then none else some pos
      | some name => names.idxOf? name
    guard (!(used.contains index))
    let rest ← positions names (pos+1) (named || label.isSome) (index::used) labels
    return index::rest

mutual
  def Expr.callsClear (names : List Bytes) (e : Expr) : Bool := match e with
    | .base a => a.callsClear names
    | .affine op a => !(names.contains op.name) && a.callsClear names
    | .array xs => callsListClear names xs
    | .index a xs => a.callsClear names && callsListClear names xs
    | .unary _ a => a.callsClear names
    | .binary _ a b => a.callsClear names && b.callsClear names
    | .conditional c a b => c.callsClear names && a.callsClear names && b.callsClear names
    | .builtin op xs => !(names.contains op.name) && callsListClear names xs
    | .invoke name _ xs => !(names.contains name) && callsListClear names xs
  termination_by structural e
  def callsListClear (names : List Bytes) (xs : List Expr) : Bool := match xs with
    | [] => true | x::xs => x.callsClear names && callsListClear names xs
  termination_by structural xs
end

def scopeCheckedBase (names : List Bytes) (e : CompilerArrays.Expr)
    (translation : Option CompilerArrays.IR) : Option IR := do
  guard (e.callsClear names)
  return .base (← translation)

def lower (fuel : Nat) (signatures : List Signature) (env : List (Bytes × Ty)) (ctx : Option Ty) (off : Nat) (e : Expr) : Option IR := do
  match fuel with
  | 0 => none
  | fuel+1 =>
    match e with
    | .base e => scopeCheckedBase (env.map Prod.fst) e (CompilerArrays.lower 1024 env ctx off e)
    | .affine op a =>
      guard ((env.lookup op.name).isNone)
      let ir ← lower fuel signatures env none (off+op.name.length+1) a
      let .atom (.scalar t) ← ir.type | none
      let output ← inferIn [(ascii "value",t)] (.affine op (.name (ascii "value")))
      return .affine (extent off e) (.atom (.scalar output)) op (op.sites off (encode a).length) ir
    | .array xs =>
      let ir ← (childOffsets (off+1) xs).mapM (fun (offset,x) => lower fuel signatures env (ctx.bind CompilerArrays.element) offset x)
      return .array (extent off e) (← CompilerArrays.arrayType ctx (← ir.mapM IR.type)) ir
    | .index a is =>
      guard (!is.isEmpty)
      let ir ← lower fuel signatures env none off a
      let indices ← (childOffsets (off+(encode a).length+1) is).mapM (fun (offset,x) => lower fuel signatures env none offset x)
      guard (indices.all (fun i => i.type == some (.atom (.scalar .integer))))
      return .index (extent off e) (← CompilerArrays.indexType (← ir.type) is.length) ir indices
    | .unary op a =>
      let ir ← lower fuel signatures env none (off+1+(CompilerComplex.unaryToken op).length) a
      let .atom t ← ir.type | none
      return .unary (extent off e) (.atom (← CompilerComplex.unaryTy op t)) op ir
    | .binary op a b =>
      let l ← lower fuel signatures env none (off+1) a
      let r ← lower fuel signatures env none (off+1+(encode a).length+(CompilerComplex.token op).length) b
      let constant := match b with | .base (.base (.base n)) => constantInteger n | _ => none
      return .binary (extent off e) (← CompilerArrays.arithmeticType op (← l.type) (← r.type) constant) op l r
    | .conditional c a b =>
      let g ← lower fuel signatures env none (off+4) c
      guard (g.type == some (.atom (.scalar .boolean)))
      let l ← lower fuel signatures env ctx (off+4+(encode c).length+6) a
      let r ← lower fuel signatures env (ctx.or l.type) (off+4+(encode c).length+6+(encode a).length+6) b
      return .conditional (extent off e) (← CompilerArrays.join (← l.type) (← r.type)) g l r
    | .builtin op args =>
      guard ((env.lookup op.name).isNone)
      let childCtx := match op,ctx with
        | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t))
        | _,_ => none
      let ir ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => lower fuel signatures env childCtx offset x)
      return .builtin (extent off e) (← CompilerArrays.opType op ctx (← ir.mapM IR.type)) ⟨off,off+op.name.length⟩ op ir
    | .invoke name labels args =>
      guard ((env.lookup name).isNone && labels.length == args.length)
      let sig ← signatures.find? (fun f => f.name == name)
      guard (args.length == sig.params.length)
      let order ← positions (sig.params.map Prod.fst) 0 false [] labels
      let actuals := (argumentOffsets (off+name.length+1) labels args).zip order
      let ir ← actuals.mapM (fun ((offset,x),index) => do
        let expected := (← sig.params[index]?).2
        let value ← lower fuel signatures env (some expected) offset x
        guard (CompilerArrays.compatible (← value.type) expected)
        pure value)
      return .invoke (extent off e) sig.result ⟨off,off+name.length⟩ sig labels (argumentSpans (off+name.length+1) labels args) ir

/-- Whole-environment call scope is checked before delegation drops any
    array or complex bindings. Arbitrary projected translations cannot bypass it. -/
theorem shadowed_delegation_never_lowers (env : List (Bytes × Ty)) (e : CompilerArrays.Expr)
    (translation : Option CompilerArrays.IR) (blocked : e.callsClear (env.map Prod.fst) = false) :
    scopeCheckedBase (env.map Prod.fst) e translation = none := by
  simp [scopeCheckedBase,blocked,guard]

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

def lowerDecls (signatures : List Signature) (env : List (Bytes × Ty)) (off : Nat) : List Decl → Option (List IRDecl)
  | [] => some []
  | d::ds => do
    guard (localBindingName d.name && (env.lookup d.name).isNone)
    let ctx ← match d.annotation with | none => some none | some a => a.type.map some
    let ir ← lower 1024 signatures env ctx (off+d.prefix.length) d.value
    let inferred ← ir.type
    let ty := ctx.getD inferred
    guard (CompilerArrays.compatible inferred ty)
    let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
    let rest ← lowerDecls signatures ((d.name,ty)::env) (off+d.bytes.length+1) ds
    return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,ir,mark⟩::rest

structure Param where
  name : Bytes
  annotation : Annotation
  deriving DecidableEq

def Param.bytes (p : Param) := p.name ++ ascii ": " ++ p.annotation.bytes
structure Fn where
  name : Bytes
  params : List Param
  result : Annotation
  limit : Option Nat
  locals : List Decl
  ret : Expr
  deriving DecidableEq

def Decl.namespaceClear (names bound : List Bytes) (d : Decl) : Bool :=
  let visible := unshadowedNames names bound
  d.annotation.all (fun a => a.namesClear visible) && d.value.callsClear visible

def namespaceBodyClear (names : List Bytes) : List Bytes → List Decl → Bool
  | _,[] => true
  | bound,d::ds => d.namespaceClear names bound && namespaceBodyClear names (d.name::bound) ds

def Fn.namespaceClear (names : List Bytes) (f : Fn) : Bool :=
  let params := f.params.map Param.name
  f.params.all (fun p => p.annotation.namesClear names) &&
    f.result.namesClear (unshadowedNames names params) && namespaceBodyClear names params f.locals &&
    f.ret.callsClear (unshadowedNames names (params ++ f.locals.map Decl.name))

def Fn.head (f : Fn) := ascii "fn " ++ f.name ++ [40] ++ CompilerArrays.comma (f.params.map Param.bytes) ++ ascii ") -> "
def Fn.limitBytes (f : Fn) := (f.limit.map (fun n => ascii " limit(" ++ ascii (toString n) ++ [41])).getD []
def Fn.prefix (f : Fn) := f.head ++ f.result.bytes ++ f.limitBytes ++ ascii " { "
def Fn.bytes (f : Fn) := f.prefix ++ f.locals.flatMap (fun d => d.bytes ++ [32]) ++ ascii "return " ++ encode f.ret ++ ascii "; }"
def Fn.signature (f : Fn) : Option Signature := do
  guard (moduleBindingName f.name && (f.params.map Param.name).Nodup && f.params.all (fun p => CompilerLinked.identifier p.name))
  guard (f.limit.all (· ≤ 65536))
  let ps ← f.params.mapM (fun p => do pure (p.name,← p.annotation.type))
  return ⟨f.name,ps,← f.result.type⟩
structure IRParam where
  name : Bytes
  span : Span
  annSpan : Span
  annotation : Annotation
  type : Ty
  deriving DecidableEq
structure IRFn where
  name : Bytes
  span : Span
  params : List IRParam
  resultSpan : Span
  resultAnn : Annotation
  result : Ty
  limit : Option (Span × Nat)
  locals : List IRDecl
  retSpan : Span
  ret : IR
  group : List Bytes
  recursive : Bool
  deriving DecidableEq

def paramsAt (off : Nat) : List Param → Option (List IRParam)
  | [] => some []
  | p::ps => do
    let ty ← p.annotation.type
    let stop := off+p.bytes.length
    let rest ← paramsAt (stop+2) ps
    return ⟨p.name,⟨off,stop⟩,⟨off+p.name.length+2,stop⟩,p.annotation,ty⟩::rest

mutual
  def calls (e : Expr) : List Bytes := match e with
    | .base _ => []
    | .affine _ a => calls a
    | .array xs => callsList xs
    | .index a is => calls a ++ callsList is
    | .unary _ a => calls a
    | .binary _ a b => calls a ++ calls b
    | .conditional c a b => calls c ++ calls a ++ calls b
    | .builtin _ xs => callsList xs
    | .invoke n _ xs => n :: callsList xs
  termination_by structural e
  def callsList (xs : List Expr) : List Bytes := match xs with
    | [] => [] | x::xs => calls x ++ callsList xs
  termination_by structural xs
end

def Fn.calls (f : Fn) := f.locals.flatMap (fun d => CompilerFunctions.calls d.value) ++ CompilerFunctions.calls f.ret

def reaches (fuel : Nat) (fs : List Fn) (a b : Bytes) : Bool :=
  a == b || match fuel with
  | 0 => false
  | fuel+1 => (fs.find? (fun f => f.name == a)).any (fun f => f.calls.any (fun next => reaches fuel fs next b))
def group (fs : List Fn) (name : Bytes) := (fs.filter (fun f => reaches fs.length fs name f.name && reaches fs.length fs f.name name)).map Fn.name
def isRecursive (fs : List Fn) (f : Fn) := f.calls.any (fun next => reaches fs.length fs next f.name)

def bodyAt (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    let ir ← lower 1024 sigs env (some result) (off+7) ret
    guard (CompilerArrays.compatible (← ir.type) result)
    return ([],⟨off,off+7+(encode ret).length+1⟩,ir)
  | d::ds => do
    let irs ← lowerDecls sigs env off [d]
    let some ir := irs.head? | none
    let (rest,span,ret) ← bodyAt sigs ((d.name,ir.type)::env) (off+d.bytes.length+1) result ret ds
    return (ir::rest,span,ret)

def lowerFn (fs : List Fn) (sigs : List Signature) (off : Nat) (f : Fn) : Option IRFn := do
  let sig ← f.signature
  guard (!(isRecursive fs f) || f.limit.isSome)
  let params ← paramsAt (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt sigs sig.params (off+f.prefix.length) sig.result f.ret f.locals
  let resultStart := off+f.head.length
  let limitStart := resultStart+f.result.bytes.length+7
  let lim := f.limit.map (fun n => (⟨limitStart,limitStart+(ascii (toString n)).length⟩,n))
  return ⟨f.name,⟨off,off+f.bytes.length⟩,params,⟨resultStart,resultStart+f.result.bytes.length⟩,f.result,sig.result,lim,locals,retSpan,ret,group fs f.name,isRecursive fs f⟩

def fnOffsets (off : Nat) : List Fn → List (Nat × Fn)
  | [] => [] | f::fs => (off,f)::fnOffsets (off+f.bytes.length+1) fs
structure Program where
  functions : List IRFn
  declarations : List IRDecl
  deriving DecidableEq

def lowerProgram (off : Nat) (fs : List Fn) (ds : List Decl) : Option Program := do
  guard ((fs.map Fn.name).Nodup)
  guard ((fs.map Fn.name ++ ds.map Decl.name).all moduleBindingName)
  let sigs ← fs.mapM Fn.signature
  let funcs ← (fnOffsets off fs).mapM (fun (offset,f) => lowerFn fs sigs offset f)
  let start := off+(fs.map Fn.bytes).foldl (fun n b => n+b.length+1) 0
  let globals ← lowerDecls sigs [] start ds
  guard (globals.all (fun d => !(sigs.any (fun f => f.name == d.name))))
  return ⟨funcs,globals⟩

structure State where
  runtime : EvalState := {}
  groups : List (List Bytes × Nat) := []
  validatorExhausted : Bool := false
  deriving DecidableEq
abbrev M (α : Type) := State → (Except Failure α) × State

def mpure (a : α) : M α := fun st => (.ok a,st)
def mbind (act : M α) (next : α → M β) : M β := fun st =>
  match act st with | (.error f,st) => (.error f,st) | (.ok a,st) => next a st
instance : Monad M where
  pure := mpure
  bind := mbind

def lift (act : EvalM α) : M α := fun st =>
  let (value,next) := act st.runtime
  (value,{st with runtime:=next})
def failure (code : Code) (s : Span) : M α := lift (fail code s)
def exhausted (s : Span) : M α := fun st => (.error ⟨.resourceLimit,s⟩,{st with validatorExhausted:=true})
def getFuel (key : List Bytes) : M (Option Nat) := fun st => (.ok (st.groups.lookup key),st)
def setFuel (key : List Bytes) (value : Nat) : M _root_.Unit := fun st =>
  (.ok (),{st with groups:=(key,value)::st.groups.filter (fun pair => pair.1 != key)})
def removeFuel (key : List Bytes) : M _root_.Unit := fun st =>
  (.ok (),{st with groups:=st.groups.filter (fun pair => pair.1 != key)})
def cleanup (key : List Bytes) (own : Bool) (act : M α) : M α := fun st =>
  let (result,after) := act st
  (result,if own then {after with groups:=after.groups.filter (fun pair => pair.1 != key)} else after)
def protect (lim : Limits) (s : Span) (name : Bytes) (act : M Typed) : M Typed := fun st =>
  let (result,after) := act st
  match result with
  | .ok value => (.ok value,after)
  | .error f => (do lift (emit lim (.callFailed s name f.code)); failure f.code f.span) after

def arrange (params : List (Bytes × Ty)) (labels : List (Option Bytes)) (args : List Typed) : Option Env := do
  guard (labels.length == args.length && args.length == params.length)
  let order ← positions (params.map Prod.fst) 0 false [] labels
  (order.zip args).mapM (fun (index,value) => do
    let (name,ty) ← params[index]?
    guard (CompilerArrays.compatible value.type ty)
    return (name,{value with type:=ty}))

def unary (lim : Limits) (s : Span) (ty : Ty) (op : UnaryOp) (v : Typed) : M Typed := do
  let v ← lift (CompilerArrays.atom s v)
  let value ← match v.value with
    | .scalar n => do let n ← lift (liftValue lim s (unaryValue op n)); pure (.scalar n)
    | .complex r i => pure (.complex (if op == .minus then -r else r) (if op == .minus then -i else i))
  lift (CompilerArrays.bound lim s ⟨ty,.atom value⟩)

def sourceType (signatures : List Signature) (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) :=
  (lower 1024 signatures (CompilerArrays.envTypes env) ctx off e).bind IR.type

def srcLimit (lim : Limits) (depth : Nat) (off : Nat) (f : Fn) : M Nat := do
  let some n := f.limit | failure .resourceLimit ⟨off,off+f.bytes.length⟩
  let begin := off+f.head.length+f.result.bytes.length+7
  let s : Span := ⟨begin,begin+(ascii (toString n)).length⟩
  lift (startNode lim s (depth+1))
  let _ ← lift (CompilerArrays.bound lim s ⟨.atom (.scalar .integer),.atom (.scalar (.number (n : Rat)))⟩)
  return n

def irLimit (lim : Limits) (depth : Nat) (f : IRFn) : M Nat := do
  let some (s,n) := f.limit | failure .resourceLimit f.span
  lift (startNode lim s (depth+1))
  let _ ← lift (CompilerArrays.bound lim s ⟨.atom (.scalar .integer),.atom (.scalar (.number (n : Rat)))⟩)
  return n

/-- A recursive group is initialized once by its entering function. Nested and
    sibling calls consume that same budget, even if another member declares a
    larger limit. Cleanup never replenishes an enclosing active group. -/
def enterGroup (lim : Limits) (call : Span) (key : List Bytes) (limited : Bool) (allocate : M Nat) : M Bool := do
  if !limited then return false
  let previous ← getFuel key
  let own := previous.isNone
  let count ← match previous with | some n => pure n | none => allocate
  if count == 0 then
    if own then removeFuel key else pure ()
    failure .resourceLimit call
  else
    setFuel key (count-1)
    pure own

mutual
  def evalSource (fuel : Nat) (fs : List (Nat × Fn)) (signatures : List Signature) (env : Env) (lim : Limits) (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => exhausted (extent off e)
    | fuel+1 =>
      let s := extent off e
      let some ty := sourceType signatures env ctx off e | failure .numericType s
      match e with
      | .base e => lift (CompilerArrays.evalSource 1024 env lim ctx off depth e)
      | .affine op a =>
        let sites := op.sites off (encode a).length
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel fs signatures env lim none (off+op.name.length+1) (depth+1) a
        let value ← lift (CompilerArrays.atom s value)
        let .scalar scalar := value.value | failure .numericType s
        lift (readPointStrings lim (depth+1) op.strings sites.strings)
        let answer ← lift (finishPoint lim s op scalar)
        lift (CompilerArrays.bound lim s ⟨ty,.atom (.scalar answer)⟩)
      | .array xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let vs ← (childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel fs signatures env lim (ctx.bind CompilerArrays.element) offset (depth+1) x)
        lift (CompilerArrays.bound lim s ⟨ty,.array (vs.map CompilerArrays.Typed.value)⟩)
      | .index a is =>
        lift (startNode lim s depth)
        let v ← evalSource fuel fs signatures env lim none off (depth+1) a
        let result ← (childOffsets (off+(encode a).length+1) is).foldlM (fun value (offset,x) => do
          let i ← evalSource fuel fs signatures env lim none offset (depth+1) x
          let index ← lift (CompilerArrays.integerValue (extent offset x) i)
          lift (CompilerArrays.select (extent offset x) value index)) v.value
        lift (CompilerArrays.bound lim s ⟨ty,result⟩)
      | .unary op a =>
        lift (startNode lim s depth)
        let v ← evalSource fuel fs signatures env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        unary lim s ty op v
      | .binary op a b =>
        lift (startNode lim s depth)
        let left ← evalSource fuel fs signatures env lim none (off+1) (depth+1) a
        if (op == .and && left.value == .atom (.scalar (.boolean false))) || (op == .or && left.value == .atom (.scalar (.boolean true))) then return left
        let right ← evalSource fuel fs signatures env lim none (off+1+(encode a).length+(CompilerComplex.token op).length) (depth+1) b
        lift (CompilerArrays.binary lim s ty op left right)
      | .conditional c a b =>
        lift (startNode lim s depth)
        let guard ← evalSource fuel fs signatures env lim none (off+4) (depth+1) c
        let .atom (.scalar (.boolean choice)) := guard.value | failure .conditionType s
        lift (emit lim (.branch s choice))
        let v ← if choice then evalSource fuel fs signatures env lim ctx (off+4+(encode c).length+6) (depth+1) a
          else evalSource fuel fs signatures env lim (ctx.or (sourceType signatures env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
        lift (CompilerArrays.bound lim s {v with type:=ty})
      | .builtin op args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t)) | _,_ => none
        let vs ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel fs signatures env lim childCtx offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        lift (CompilerArrays.builtin lim s ty op vs)
      | .invoke name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some sig := signatures.find? (fun f => f.name == name) | failure .numericType s
        let some order := positions (sig.params.map Prod.fst) 0 false [] labels | failure .numericType s
        let vs ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel fs signatures env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels vs | failure .numericType s
        callSource fuel fs signatures lim s depth name bindings
  termination_by structural fuel

  def bodySource (fuel : Nat) (fs : List (Nat × Fn)) (signatures : List Signature) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim ⟨off,off+7+(encode ret).length+1⟩)
        let value ← evalSource fuel fs signatures env lim (some result) (off+7) (depth+1) ret
        lift (CompilerArrays.bound lim ⟨off,off+7+(encode ret).length+1⟩ {value with type:=result})
      | d::ds =>
        lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind CompilerArrays.Annotation.type
        let value ← evalSource fuel fs signatures env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel fs signatures ((d.name,{value with type:=ctx.getD value.type})::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (fs : List (Nat × Fn)) (signatures : List Signature) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some (off,f) := fs.find? (fun (_,f) => f.name == name) | failure .numericType call
      -- Source positions are passed by the source program runner through the
      -- source function table's original module prefix, never caller locals.
      let sourceStart := off
      let some sig := f.signature | failure .numericType call
      let originals := fs.map Prod.snd
      let key := group originals name
      let own ← enterGroup lim call key (isRecursive originals f || f.limit.isSome) (srcLimit lim depth sourceStart f)
      cleanup key own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodySource fuel fs signatures env lim depth (sourceStart+f.prefix.length) sig.result f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
end

mutual
  def evalIR (fuel : Nat) (fs : List IRFn) (env : Env) (lim : Limits) (depth : Nat) (ir : IR) : M Typed := do
    match fuel with
    | 0 => exhausted ir.span
    | fuel+1 =>
      let s := ir.span
      let some ty := ir.type | failure .numericType s
      match ir with
      | .base ir => lift (CompilerArrays.evalIR 1024 env lim depth ir)
      | .affine _ _ op sites arg =>
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalIR fuel fs env lim (depth+1) arg
        let value ← lift (CompilerArrays.atom s value)
        let .scalar scalar := value.value | failure .numericType s
        lift (readPointStrings lim (depth+1) op.strings sites.strings)
        let answer ← lift (finishPoint lim s op scalar)
        lift (CompilerArrays.bound lim s ⟨ty,.atom (.scalar answer)⟩)
      | .array _ _ xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let vs ← xs.mapM (evalIR fuel fs env lim (depth+1))
        lift (CompilerArrays.bound lim s ⟨ty,.array (vs.map CompilerArrays.Typed.value)⟩)
      | .index _ _ a is =>
        lift (startNode lim s depth)
        let v ← evalIR fuel fs env lim (depth+1) a
        let result ← is.foldlM (fun value x => do
          let i ← evalIR fuel fs env lim (depth+1) x
          let index ← lift (CompilerArrays.integerValue x.span i)
          lift (CompilerArrays.select x.span value index)) v.value
        lift (CompilerArrays.bound lim s ⟨ty,result⟩)
      | .unary _ _ op a =>
        lift (startNode lim s depth)
        unary lim s ty op (← evalIR fuel fs env lim (depth+1) a)
      | .binary _ _ op a b =>
        lift (startNode lim s depth)
        let left ← evalIR fuel fs env lim (depth+1) a
        if (op == .and && left.value == .atom (.scalar (.boolean false))) || (op == .or && left.value == .atom (.scalar (.boolean true))) then return left
        let right ← evalIR fuel fs env lim (depth+1) b
        lift (CompilerArrays.binary lim s ty op left right)
      | .conditional _ _ c a b =>
        lift (startNode lim s depth)
        let guard ← evalIR fuel fs env lim (depth+1) c
        let .atom (.scalar (.boolean choice)) := guard.value | failure .conditionType s
        lift (emit lim (.branch s choice))
        let v ← if choice then evalIR fuel fs env lim (depth+1) a else evalIR fuel fs env lim (depth+1) b
        lift (CompilerArrays.bound lim s {v with type:=ty})
      | .builtin _ _ callee op args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let vs ← args.mapM (evalIR fuel fs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (CompilerArrays.builtin lim s ty op vs)
      | .invoke _ _ callee sig labels _ args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let vs ← args.mapM (evalIR fuel fs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels vs | failure .numericType s
        callIR fuel fs lim s depth sig.name bindings
  termination_by structural fuel

  def bodyIR (fuel : Nat) (fs : List IRFn) (env : Env) (lim : Limits) (depth : Nat) (result : Ty) (retSpan : Span) (ret : IR) (locals : List IRDecl) : M Typed := do
    match fuel with
    | 0 => exhausted retSpan
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim retSpan)
        let value ← evalIR fuel fs env lim (depth+1) ret
        lift (CompilerArrays.bound lim retSpan {value with type:=result})
      | d::ds =>
        lift (CompilerCalls.tick lim d.span)
        let value ← evalIR fuel fs env lim (depth+1) d.value
        bodyIR fuel fs ((d.name,{value with type:=d.type})::env) lim depth result retSpan ret ds
  termination_by structural fuel

  def callIR (fuel : Nat) (fs : List IRFn) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some f := fs.find? (fun f => f.name == name) | failure .numericType call
      let own ← enterGroup lim call f.group (f.recursive || f.limit.isSome) (irLimit lim depth f)
      cleanup f.group own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodyIR fuel fs env lim depth f.result f.retSpan f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
end

def sourceDecls (fs : List (Nat × Fn)) (sigs : List Signature) (env : Env) (lim : Limits) (off : Nat) : List Decl → M Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => failure .numericType ⟨0,0⟩
  | d::ds => do
    let ctx := d.annotation.bind CompilerArrays.Annotation.type
    let v ← evalSource 16384 fs sigs env lim ctx (off+d.prefix.length) 0 d.value
    lift (emit lim (.binding ⟨off,off+d.bytes.length⟩))
    sourceDecls fs sigs ((d.name,{v with type:=ctx.getD v.type})::env) lim (off+d.bytes.length+1) ds

def irDecls (fs : List IRFn) (env : Env) (lim : Limits) : List IRDecl → M Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => failure .numericType ⟨0,0⟩
  | d::ds => do
    let v ← evalIR 16384 fs env lim 0 d.value
    lift (emit lim (.binding d.span))
    irDecls fs ((d.name,{v with type:=d.type})::env) lim ds

structure Outcome where
  validatorValid : Bool
  status : Status
  code : Option Code
  value : Option Typed
  steps : Nat
  trace : List Event
  failureSpan : Option Span
  deriving DecidableEq

def outcome (act : M Typed) : Outcome :=
  let (result,state) := act {}
  match result with
  | .ok v => ⟨!state.validatorExhausted,.success,none,some v,state.runtime.steps,state.runtime.trace,none⟩
  | .error f => ⟨!state.validatorExhausted,if f.code == .resourceLimit then .resource else .failure,some f.code,none,state.runtime.steps,state.runtime.trace,some f.span⟩

def sourceProgram (lim : Limits) (off : Nat) (fs : List Fn) (ds : List Decl) : M Typed := do
  let some sigs := fs.mapM Fn.signature | failure .numericType ⟨off,off⟩
  let start := off+(fs.map Fn.bytes).foldl (fun n b => n+b.length+1) 0
  sourceDecls (fnOffsets off fs) sigs [] lim start ds

def irProgram (lim : Limits) (p : Program) := irDecls p.functions [] lim p.declarations

/-- Internal validator exhaustion cannot be certified as a language resource
    outcome: every accepted input also proves `validatorValid = true`. -/
theorem validator_exhaustion_is_distinct (s : Span) :
    (outcome (exhausted s : M Typed)).validatorValid = false := rfl

/-- Even an arbitrary replacement initializer cannot renew an active group. -/
theorem active_group_cannot_renew (lim : Limits) (s : Span) (key : List Bytes)
    (remaining : Nat) (allocate : M Nat) :
    enterGroup lim s key true allocate {groups := [(key,remaining+1)]} =
      (.ok false,{groups := [(key,remaining)]}) := by
  simp [enterGroup, Bind.bind, Pure.pure, getFuel, setFuel, mbind, mpure]

#print axioms shadowed_delegation_never_lowers
#print axioms validator_exhaustion_is_distinct
#print axioms active_group_cannot_renew

end SciCert.Language.V1.CompilerFunctions
