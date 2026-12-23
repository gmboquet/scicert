import SciCert.Language.V1.CompilerRecordInputs

/-! Source-bound concrete-record function signatures and immutable bodies.
    This layer checks translation only; execution/call replay is a separate gate. -/
namespace SciCert.Language.V1.CompilerRecordFunctions
open SciCert.Language.V1.CompilerNative
open CompilerRecords
abbrev Bytes := List UInt8
abbrev Ty := CompilerRecords.Ty
abbrev Annotation := CompilerRecords.Annotation

structure Signature where
  name : Bytes
  params : List (Bytes × Ty)
  result : Ty
  deriving DecidableEq

inductive Expr where
  | base (value : CompilerArrays.Expr)
  | name (name : Bytes)
  | invoke (name : Bytes) (labels : List (Option Bytes)) (args : List Expr)
  | construct (name : Bytes) (labels : List (Option Bytes)) (args : List Expr)
  | field (value : Expr) (name : Bytes)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | conditional (condition yes no : Expr)
  | array (items : List Expr)
  | index (value : Expr) (indices : List Expr)
  | builtin (op : CompilerArrays.Op) (args : List Expr)
  | affine (op : PointOp) (arg : Expr)

mutual
  def encode (e : Expr) : Bytes := match e with
    | .base a => CompilerArrays.encode a
    | .name n => n
    | .invoke n labels args => n ++ [40] ++ CompilerArrays.comma (encodeArgs labels args) ++ [41]
    | .construct n labels args => n ++ [40] ++ CompilerArrays.comma (encodeArgs labels args) ++ [41]
    | .field a n => encode a ++ [46] ++ n
    | .unary op a => [40] ++ CompilerComplex.unaryToken op ++ encode a ++ [41]
    | .binary op a b => [40] ++ encode a ++ CompilerComplex.token op ++ encode b ++ [41]
    | .conditional c a b => ascii "(if " ++ encode c ++ ascii " then " ++ encode a ++ ascii " else " ++ encode b ++ [41]
    | .array xs => [91] ++ CompilerArrays.comma (encodeList xs) ++ [93]
    | .index a xs => encode a ++ [91] ++ CompilerArrays.comma (encodeList xs) ++ [93]
    | .builtin op xs => op.name ++ [40] ++ CompilerArrays.comma (encodeList xs) ++ [41]
    | .affine op a => op.name ++ [40] ++ encode a ++ op.trailing
  termination_by structural e
  def encodeList (xs : List Expr) : List Bytes := match xs with
    | [] => [] | x::xs => encode x :: encodeList xs
  termination_by structural xs
  def encodeArgs (labels : List (Option Bytes)) (xs : List Expr) : List Bytes := match xs with
    | [] => []
    | x::xs => (((labels.head?.getD none).map (fun n => n ++ [61])).getD [] ++ encode x)::encodeArgs labels.tail xs
  termination_by structural xs
end

def extent (off : Nat) (e : Expr) : Span := ⟨off,off+(encode e).length⟩
def childOffsets (off : Nat) : List Expr → List (Nat × Expr)
  | [] => [] | x::xs => (off,x)::childOffsets (off+(encode x).length+2) xs

def argumentOffsets (off : Nat) (labels : List (Option Bytes)) (xs : List Expr) : List (Nat × Expr) := match xs with
  | [] => []
  | x::xs =>
    let leading := ((labels.head?.getD none).map (fun n => n.length+1)).getD 0
    (off+leading,x)::argumentOffsets (off+leading+(encode x).length+2) labels.tail xs

def argumentSpans (off : Nat) (labels : List (Option Bytes)) (xs : List Expr) : List Span := match xs with
  | [] => []
  | x::xs =>
    let leading := ((labels.head?.getD none).map (fun n => n.length+1)).getD 0
    ⟨off,off+leading+(encode x).length⟩::argumentSpans (off+leading+(encode x).length+2) labels.tail xs

/-- Each node retains its exact type and source extent. Operation metadata is
    nonrecursive; ordered children form the independently evaluated IR tree. -/
inductive Operation where
  | invoke (callee : Span) (signature : Signature) (labels : List (Option Bytes)) (spans : List Span)
  | base (value : CompilerArrays.IR)
  | name (name : Bytes)
  | construct (name : Bytes) (callee : Span) (labels : List (Option Bytes)) (spans : List Span) (positions : List Nat) (fields : List (Bytes × Ty)) (result : Ty) (effects : List Bytes)
  | field (name : Bytes) (index : Nat)
  | unary (op : UnaryOp)
  | binary (op : BinaryOp)
  | conditional
  | array
  | index
  | builtin (op : CompilerArrays.Op) (callee : Span)
  | affine (op : PointOp) (sites : CallSites)
  deriving DecidableEq

inductive IR where
  | node (span : Span) (type : Ty) (op : Operation) (children : List IR)

mutual
  def irDecEq (a b : IR) : Decidable (a = b) := match a,b with
    | .node s t op xs,.node u v other ys =>
      letI := irListDecEq xs ys
      decidable_of_iff (s = u ∧ t = v ∧ op = other ∧ xs = ys) (by simp)
  termination_by structural a
  def irListDecEq (xs ys : List IR) : Decidable (xs = ys) := match xs,ys with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := irDecEq x y
      letI := irListDecEq xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural xs
end
instance : DecidableEq IR := irDecEq

def IR.type : IR → Ty | .node _ t _ _ => t
def IR.span : IR → Span | .node s _ _ _ => s

def callSignature (signatures : List Signature) (env : List (Bytes × Ty)) (name : Bytes) : Option Signature :=
  if (env.lookup name).isSome then none else signatures.find? (fun f => f.name == name)

theorem shadowed_function_never_lowers (sigs : List Signature) (env : List (Bytes × Ty))
    (name : Bytes) (present : (env.lookup name).isSome = true) : callSignature sigs env name = none := by
  simp [callSignature,present]

theorem unknown_function_never_lowers (env : List (Bytes × Ty)) (name : Bytes) :
    callSignature [] env name = none := by simp [callSignature]

def lower (fuel : Nat) (schemas : List Schema) (signatures : List Signature) (env : List (Bytes × Ty))
    (ctx : Option Ty) (off : Nat) (e : Expr) : Option IR := do
  match fuel with
  | 0 => none
  | fuel+1 =>
    let s := extent off e
    match e with
    | .base a =>
      guard (a.callsClear (env.map Prod.fst))
      let ir ← CompilerArrays.lower 1024 (baseTypes env) (baseContext ctx) off a
      return .node s (.base (← ir.type)) (.base ir) []
    | .invoke name labels args =>
      guard (labels.length == args.length && labels.all (fun n => n.all bindingIdentifier))
      let sig ← callSignature signatures env name
      guard (args.length == sig.params.length)
      let order ← positions (sig.params.map Prod.fst) 0 false [] labels
      let ir ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) => do
        let (_,expected) ← sig.params[index]?
        let value ← lower fuel schemas signatures env (some expected) offset x
        guard (compatible value.type expected)
        return value)
      return .node s sig.result (.invoke ⟨off,off+name.length⟩ sig labels (argumentSpans (off+name.length+1) labels args)) ir
    | .name n => return .node s (← env.lookup n) (.name n) []
    | .construct name labels args =>
      guard ((env.lookup name).isNone && labels.length == args.length && labels.all (fun n => n.all bindingIdentifier))
      let schema ← schemaAt schemas name
      let fields ← fieldTypes schema
      guard (args.length == fields.length)
      let order ← positions (fields.map Prod.fst) 0 false [] labels
      let ir ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
        let (_,expected) ← fields[index]?
        let value ← lower fuel schemas signatures env (some expected) offset a
        guard (compatible value.type expected)
        return value)
      return .node s (.record name) (.construct name ⟨off,off+name.length⟩ labels (argumentSpans (off+name.length+1) labels args) order fields (.record name) [ascii "pure"]) ir
    | .field a name =>
      let ir ← lower fuel schemas signatures env none off a
      let (index,ty) ← fieldAt schemas ir.type name
      return .node s ty (.field name index) [ir]
    | .unary op a =>
      let ir ← lower fuel schemas signatures env none (off+1+(CompilerComplex.unaryToken op).length) a
      let .base (.atom ty) := ir.type | none
      let result ← CompilerComplex.unaryTy op ty
      return .node s (.base (.atom result)) (.unary op) [ir]
    | .binary op a b =>
      let l ← lower fuel schemas signatures env none (off+1) a
      let r ← lower fuel schemas signatures env none (off+1+(encode a).length+(CompilerComplex.token op).length) b
      let constant := match e with
        | .binary _ _ (.base (.base (.base n))) => constantInteger n | _ => none
      let output ← match l.type,r.type with
        | .string,.string =>
          if op == .eq || op == .ne then some (Ty.base (.atom (.scalar .boolean))) else none
        | .record a,.record b =>
          if a == b && (op == .eq || op == .ne) then some (Ty.base (.atom (.scalar .boolean))) else none
        | .recordArray a sa,.recordArray b sb =>
          if (join (.recordArray a sa) (.recordArray b sb)).isSome && (op == .eq || op == .ne)
          then some (Ty.base (.atom (.scalar .boolean))) else none
        | .base a,.base b => (CompilerArrays.arithmeticType op a b constant).map Ty.base
        | _,_ => none
      return .node s output (.binary op) [l,r]
    | .conditional c a b =>
      let g ← lower fuel schemas signatures env none (off+4) c
      guard (g.type == .base (.atom (.scalar .boolean)))
      let l ← lower fuel schemas signatures env ctx (off+4+(encode c).length+6) a
      let r ← lower fuel schemas signatures env (ctx.or (some l.type)) (off+4+(encode c).length+6+(encode a).length+6) b
      return .node s (← join l.type r.type) .conditional [g,l,r]
    | .array xs =>
      let childCtx := elementContext ctx
      let ir ← (childOffsets (off+1) xs).mapM (fun (offset,x) => lower fuel schemas signatures env childCtx offset x)
      return .node s (← arrayType ctx (ir.map IR.type)) .array ir
    | .index a xs =>
      guard (!xs.isEmpty)
      let ir ← lower fuel schemas signatures env none off a
      let indices ← (childOffsets (off+(encode a).length+1) xs).mapM (fun (offset,x) => lower fuel schemas signatures env none offset x)
      guard (indices.all (fun x => x.type == .base (.atom (.scalar .integer))))
      return .node s (← indexType ir.type xs.length) .index (ir::indices)
    | .builtin op args =>
      guard ((env.lookup op.name).isNone)
      let childCtx := match op,ctx with
        | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
        | _,_ => none
      let ir ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => lower fuel schemas signatures env childCtx offset x)
      let output ← match op,ir.map IR.type with
        | .len,[.string] | .len,[.recordArray _ _] => some (Ty.base (.atom (.scalar .integer)))
        | _,_ => do pure (Ty.base (← CompilerArrays.opType op (baseContext ctx) (← ir.mapM (fun x => baseType x.type))))
      return .node s output (.builtin op ⟨off,off+op.name.length⟩) ir
    | .affine op a =>
      guard ((env.lookup op.name).isNone)
      let ir ← lower fuel schemas signatures env none (off+op.name.length+1) a
      let .base (.atom (.scalar ty)) := ir.type | none
      let output ← inferIn [(ascii "value",ty)] (.affine op (.name (ascii "value")))
      return .node s (.base (.atom (.scalar output))) (.affine op (op.sites off (encode a).length)) [ir]

structure Decl where
  name : Bytes
  value : Expr
  annotation : Option Annotation

def Decl.prefix (d : Decl) := ascii "let " ++ d.name ++ (d.annotation.map (fun a => ascii ": " ++ a.bytes)).getD [] ++ ascii " = "
def Decl.bytes (d : Decl) := d.prefix ++ encode d.value ++ [59]
structure IRDecl where
  name : Bytes
  span : Span
  type : Ty
  value : IR
  annotation : Option (Span × Annotation × Ty)
  deriving DecidableEq

def lowerDecls (schemas : List Schema) (signatures : List Signature) (env : List (Bytes × Ty)) (off : Nat) : List Decl → Option (List IRDecl)
  | [] => some []
  | d::ds => do
    guard (localBindingName d.name && (env.lookup d.name).isNone)
    let ctx ← match d.annotation with | none => some none | some a => a.type.map some
    let ir ← lower 1024 schemas signatures env ctx (off+d.prefix.length) d.value
    let inferred := ir.type
    let ty := ctx.getD inferred
    guard (CompilerRecords.compatible inferred ty && typeValid schemas ty)
    let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
    let rest ← lowerDecls schemas signatures ((d.name,ty)::env) (off+d.bytes.length+1) ds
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

def Fn.head (f : Fn) := ascii "fn " ++ f.name ++ [40] ++ CompilerArrays.comma (f.params.map Param.bytes) ++ ascii ") -> "
def Fn.limitBytes (f : Fn) := (f.limit.map (fun n => ascii " limit(" ++ ascii (toString n) ++ [41])).getD []
def Fn.prefix (f : Fn) := f.head ++ f.result.bytes ++ f.limitBytes ++ ascii " { "
def Fn.bytes (f : Fn) := f.prefix ++ f.locals.flatMap (fun d => d.bytes ++ [32]) ++ ascii "return " ++ encode f.ret ++ ascii "; }"
def Fn.signature (f : Fn) : Option Signature := do
  guard (moduleBindingName f.name && (f.params.map Param.name).Nodup && f.params.all (fun p => localBindingName p.name))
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
    | .base _ | .name _ => []
    | .construct _ _ xs => callsList xs
    | .field a _ => calls a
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

def Fn.calls (f : Fn) := f.locals.flatMap (fun d => CompilerRecordFunctions.calls d.value) ++ CompilerRecordFunctions.calls f.ret

def reaches (fuel : Nat) (fs : List Fn) (a b : Bytes) : Bool :=
  a == b || match fuel with
  | 0 => false
  | fuel+1 => (fs.find? (fun f => f.name == a)).any (fun f => f.calls.any (fun next => reaches fuel fs next b))
def group (fs : List Fn) (name : Bytes) := (fs.filter (fun f => reaches fs.length fs name f.name && reaches fs.length fs f.name name)).map Fn.name
def isRecursive (fs : List Fn) (f : Fn) := f.calls.any (fun next => reaches fs.length fs next f.name)

def bodyAt (schemas : List Schema) (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    let ir ← lower 1024 schemas sigs env (some result) (off+7) ret
    guard (CompilerRecords.compatible ir.type result)
    return ([],⟨off,off+7+(encode ret).length+1⟩,ir)
  | d::ds => do
    let irs ← lowerDecls schemas sigs env off [d]
    let some ir := irs.head? | none
    let (rest,span,ret) ← bodyAt schemas sigs ((d.name,ir.type)::env) (off+d.bytes.length+1) result ret ds
    return (ir::rest,span,ret)

def lowerFn (schemas : List Schema) (fs : List Fn) (sigs : List Signature) (off : Nat) (f : Fn) : Option IRFn := do
  let sig ← f.signature
  guard (sig.params.all (fun p => typeValid schemas p.2) && typeValid schemas sig.result)
  guard (!(isRecursive fs f) || f.limit.isSome)
  -- Type annotations resolve in the source type namespace; value parameters
  -- may share those names. Callee shadowing is checked separately by `lower`.
  let params ← paramsAt (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt schemas sigs sig.params (off+f.prefix.length) sig.result f.ret f.locals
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

structure Translation where
  schemas : List IRSchema
  inputs : List CompilerRecordInputs.IRInput
  program : Program
  deriving DecidableEq

def lowerProgram (off : Nat) (schemas : List Schema) (inputs : List CompilerRecordInputs.Input)
    (fs : List Fn) (ds : List Decl) : Option Translation := do
  guard (schemasValid schemas && !fs.isEmpty && fs.length ≤ 16 && inputs.length ≤ 16 &&
    !ds.isEmpty && ds.length ≤ 32 && ds.getLast?.any (fun d => d.name == ascii "result") &&
    ds.dropLast.all (fun d => d.name != ascii "result"))
  let names := schemas.map Schema.name ++ inputs.map CompilerRecordInputs.Input.name ++ fs.map Fn.name ++ ds.map Decl.name
  guard (names.Nodup && (inputs.map CompilerRecordInputs.Input.name ++ fs.map Fn.name ++ ds.map Decl.name).all moduleBindingName)
  let ss ← lowerSchemas off schemas
  let inputStart := off+(schemas.map (fun s => s.bytes.length+1)).sum
  let ins ← CompilerRecordInputs.lowerInputs inputStart inputs
  let types ← CompilerRecordInputs.inputTypes schemas inputs
  let functionStart := inputStart+(CompilerRecordInputs.inputPrefix inputs).length
  let sigs ← fs.mapM Fn.signature
  let funcs ← (fnOffsets functionStart fs).mapM (fun (offset,f) => lowerFn schemas fs sigs offset f)
  let start := functionStart+(fs.map Fn.bytes).foldl (fun n b => n+b.length+1) 0
  let globals ← lowerDecls schemas sigs types start ds
  return ⟨ss,ins,⟨funcs,globals⟩⟩

#print axioms shadowed_function_never_lowers
#print axioms unknown_function_never_lowers
end SciCert.Language.V1.CompilerRecordFunctions
