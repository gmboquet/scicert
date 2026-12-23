import SciCert.Language.V1.CompilerArrays

/-! Closed, concrete source-owned record schemas. Nominal identity is distinct
    from field structure; recursive and generic schemas require separate proofs. -/
namespace SciCert.Language.V1.CompilerRecords
open SciCert.Language.V1.CompilerNative
abbrev Bytes := List UInt8

inductive Ty where
  | string
  | base (value : CompilerArrays.Ty)
  | record (name : Bytes)
  | recordArray (name : Bytes) (shape : Option (List Nat))
  deriving DecidableEq

inductive Annotation where
  | string
  | base (value : CompilerArrays.Annotation)
  | record (name : Bytes)
  | recordArray (name : Bytes) (shape : List Nat)
  deriving DecidableEq

def Annotation.bytes : Annotation → Bytes
  | .string => ascii "String"
  | .base a => a.bytes
  | .record n => n
  | .recordArray n ds => ascii "Array<" ++ n ++
    (if ds.length ≤ 1 then List.flatten (ds.map (fun n => ascii "," ++ ascii (toString n)))
     else ascii ",[" ++ List.flatten ((ds.map (fun n => ascii (toString n))).intersperse [44]) ++ [93]) ++ [62]

def Annotation.type : Annotation → Option Ty
  | .string => some .string
  | .base a => do
    if let .array _ shape := a then
      guard (shape.length ≤ 8 && shape.all (fun n => n ≤ 65536) && shape.prod ≤ 65536)
    return .base (← a.type)
  | .record n => return .record n
  | .recordArray n ds => do
    guard (ds.length ≤ 8 && ds.all (fun n => n ≤ 65536) && ds.prod ≤ 65536)
    return .recordArray n (if ds.isEmpty then none else some ds)

structure Field where
  name : Bytes
  annotation : Annotation
  deriving DecidableEq

def Field.bytes (f : Field) := f.name ++ ascii ": " ++ f.annotation.bytes ++ [59]
structure Schema where
  name : Bytes
  fields : List Field
  deriving DecidableEq

def Schema.bytes (s : Schema) := ascii "record " ++ s.name ++ ascii " { " ++
  List.flatten (s.fields.map (fun f => f.bytes ++ [32])) ++ [125]

structure IRField where
  name : Bytes
  span : Span
  annotationSpan : Span
  annotation : Annotation
  type : Ty
  deriving DecidableEq
structure IRSchema where
  name : Bytes
  span : Span
  fields : List IRField
  result : Ty
  effects : List Bytes
  deriving DecidableEq

def lowerFields (off : Nat) : List Field → Option (List IRField)
  | [] => some []
  | f::fs => do
    let annotationStart := off+f.name.length+2
    let ty ← f.annotation.type
    let rest ← lowerFields (off+f.bytes.length+1) fs
    return ⟨f.name,⟨off,off+f.bytes.length-1⟩,⟨annotationStart,annotationStart+f.annotation.bytes.length⟩,f.annotation,ty⟩::rest

def lowerSchemas (off : Nat) : List Schema → Option (List IRSchema)
  | [] => some []
  | schema::rest => do
    let fields ← lowerFields (off+7+schema.name.length+3) schema.fields
    let next ← lowerSchemas (off+schema.bytes.length+1) rest
    return ⟨schema.name,⟨off,off+schema.bytes.length⟩,fields,.record schema.name,[ascii "pure"]⟩::next

def schemaAt (schemas : List Schema) (name : Bytes) := schemas.find? (fun s => s.name == name)
def fieldTypes (s : Schema) : Option (List (Bytes × Ty)) :=
  s.fields.mapM (fun f => do return (f.name,← f.annotation.type))

/-- Preserve every nested field in the compiler's exported nominal type.
    Paths retain field order and empty record nodes as well as leaf types. -/
def expandedLayout (schemas : List Schema) : Nat → List Bytes → Ty → Option (List (List Bytes × Ty))
  | 0,_,_ => none
  | fuel+1,path,ty => match ty with
    | .base _ | .string => some []
    | .record name | .recordArray name _ => do
      let schema ← schemaAt schemas name
      let fields ← fieldTypes schema
      let rows ← fields.mapM (fun (name,ty) => do
        let location := path ++ [name]
        let rest ← expandedLayout schemas fuel location ty
        return (location,ty)::rest)
      return rows.flatten

/-- A malformed exported layout produces an impossible nominal type. The
    ordinary source-to-IR comparison then rejects the entire candidate. -/
def checkedRecordType (schemas : List Schema) (name : Bytes) (observed : List (List Bytes × Ty)) : Ty :=
  if expandedLayout schemas (schemas.length+1) [] (.record name) = some observed
  then .record name else .record []

def checkedRecordArrayType (schemas : List Schema) (name : Bytes) (shape : Option (List Nat))
    (observed : List (List Bytes × Ty)) : Ty :=
  if expandedLayout schemas (schemas.length+1) [] (.recordArray name shape) = some observed
  then .recordArray name shape else .record []

def visitSchema (schemas : List Schema) : Nat → List Bytes → List Bytes → Bytes → Option (List Bytes)
  | 0,_,_,_ => none
  | fuel+1,active,done_,name => do
    if done_.contains name then return done_
    guard (!(active.contains name))
    let schema ← schemaAt schemas name
    let fields ← fieldTypes schema
    let prior ← fields.foldlM (fun prior (_,ty) => match ty with
      | .base _ | .string => some prior
      | .record child | .recordArray child _ => visitSchema schemas fuel (name::active) prior child) done_
    return prior ++ [name]

def schemasValid (schemas : List Schema) : Bool :=
  !schemas.isEmpty && schemas.length ≤ 16 && (schemas.map Schema.name).Nodup &&
    schemas.all (fun schema => moduleBindingName schema.name && schema.fields.length ≤ 16 &&
      (schema.fields.map Field.name).Nodup && schema.fields.all (fun f => bindingIdentifier f.name) &&
      (visitSchema schemas (schemas.length+1) [] [] schema.name).isSome)

def compatible (a b : Ty) : Bool := match a,b with
  | .string,.string => true
  | .base a,.base b => CompilerArrays.compatible a b
  | .record a,.record b => a == b
  | .recordArray a sa,.recordArray b sb => a == b &&
      (sa == sb || (sb.isNone && (sa.isNone || sa.any (fun ds => ds.length == 1))))
  | _,_ => false

theorem nominal_identity (a b : Bytes) : compatible (.record a) (.record b) = (a == b) := rfl

inductive Expr where
  | base (value : CompilerArrays.Expr)
  | name (name : Bytes)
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

def baseType : Ty → Option CompilerArrays.Ty | .base t => some t | _ => none
def baseTypes (env : List (Bytes × Ty)) := env.filterMap (fun (n,t) => (baseType t).map (fun t => (n,t)))
def baseContext (ctx : Option Ty) := ctx.bind baseType

def positions (names : List Bytes) (pos : Nat) (named : Bool) (used : List Nat) : List (Option Bytes) → Option (List Nat)
  | [] => if used.length == names.length then some [] else none
  | label::labels => do
    let index ← match label with
      | none => if named then none else if pos < names.length then some pos else none
      | some n => names.idxOf? n
    guard (!(used.contains index))
    let rest ← positions names (pos+1) (named || label.isSome) (index::used) labels
    return index::rest

def fieldAt (schemas : List Schema) (ty : Ty) (name : Bytes) : Option (Nat × Ty) := do
  let .record owner := ty | none
  let schema ← schemaAt schemas owner
  let fields ← fieldTypes schema
  let index ← (fields.map Prod.fst).idxOf? name
  return (index,← fields.lookup name)

theorem absent_field (schemas : List Schema) (owner name : Bytes)
    (missing : schemaAt schemas owner = none) : fieldAt schemas (.record owner) name = none := by
  simp [fieldAt,missing]

#print axioms nominal_identity
#print axioms absent_field

def join (a b : Ty) : Option Ty := match a,b with
  | .string,.string => some .string
  | .base a,.base b => (CompilerArrays.join a b).map Ty.base
  | .record a,.record b => if a == b then some (.record a) else none
  | .recordArray a sa,.recordArray b sb =>
    if compatible (.recordArray a sa) (.recordArray b sb) then some (.recordArray b sb)
    else if compatible (.recordArray b sb) (.recordArray a sa) then some (.recordArray a sa) else none
  | _,_ => none

def elementContext (ctx : Option Ty) : Option Ty := ctx.bind (fun t => match t with
  | .recordArray name _ => some (.record name)
  | .base t => (CompilerArrays.element t).map Ty.base
  | _ => none)

def arrayType (ctx : Option Ty) (items : List Ty) : Option Ty := do
  let item ← match items with
    | [] => elementContext ctx
    | x::xs => xs.foldlM join x
  match item with
  | .record name => return .recordArray name (some [items.length])
  | .recordArray name (some ds) => return .recordArray name (some (items.length::ds))
  | .base _ => return .base (← CompilerArrays.arrayType (baseContext ctx) (← items.mapM baseType))
  | _ => none

def indexType (ty : Ty) (count : Nat) : Option Ty := match ty with
  | .base t => (CompilerArrays.indexType t count).map Ty.base
  | .recordArray name none => if count == 1 then some (.record name) else none
  | .recordArray name (some ds) => if count > ds.length then none else
    match ds.drop count with | [] => some (.record name) | rest => some (.recordArray name (some rest))
  | _ => none

def childType (ty : Ty) : Ty := (indexType ty 1).getD ty

def lower (fuel : Nat) (schemas : List Schema) (env : List (Bytes × Ty))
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
    | .name n => return .node s (← env.lookup n) (.name n) []
    | .construct name labels args =>
      guard ((env.lookup name).isNone && labels.length == args.length && labels.all (fun n => n.all bindingIdentifier))
      let schema ← schemaAt schemas name
      let fields ← fieldTypes schema
      let order ← positions (fields.map Prod.fst) 0 false [] labels
      let ir ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
        let (_,expected) ← fields[index]?
        let value ← lower fuel schemas env (some expected) offset a
        guard (compatible value.type expected)
        return value)
      return .node s (.record name) (.construct name ⟨off,off+name.length⟩ labels (argumentSpans (off+name.length+1) labels args) order fields (.record name) [ascii "pure"]) ir
    | .field a name =>
      let ir ← lower fuel schemas env none off a
      let (index,ty) ← fieldAt schemas ir.type name
      return .node s ty (.field name index) [ir]
    | .unary op a =>
      let ir ← lower fuel schemas env none (off+1+(CompilerComplex.unaryToken op).length) a
      let .base (.atom ty) := ir.type | none
      let result ← CompilerComplex.unaryTy op ty
      return .node s (.base (.atom result)) (.unary op) [ir]
    | .binary op a b =>
      let l ← lower fuel schemas env none (off+1) a
      let r ← lower fuel schemas env none (off+1+(encode a).length+(CompilerComplex.token op).length) b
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
      let g ← lower fuel schemas env none (off+4) c
      guard (g.type == .base (.atom (.scalar .boolean)))
      let l ← lower fuel schemas env ctx (off+4+(encode c).length+6) a
      let r ← lower fuel schemas env (ctx.or (some l.type)) (off+4+(encode c).length+6+(encode a).length+6) b
      return .node s (← join l.type r.type) .conditional [g,l,r]
    | .array xs =>
      let childCtx := elementContext ctx
      let ir ← (childOffsets (off+1) xs).mapM (fun (offset,x) => lower fuel schemas env childCtx offset x)
      return .node s (← arrayType ctx (ir.map IR.type)) .array ir
    | .index a xs =>
      guard (!xs.isEmpty)
      let ir ← lower fuel schemas env none off a
      let indices ← (childOffsets (off+(encode a).length+1) xs).mapM (fun (offset,x) => lower fuel schemas env none offset x)
      guard (indices.all (fun x => x.type == .base (.atom (.scalar .integer))))
      return .node s (← indexType ir.type xs.length) .index (ir::indices)
    | .builtin op args =>
      guard ((env.lookup op.name).isNone)
      let childCtx := match op,ctx with
        | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
        | _,_ => none
      let ir ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => lower fuel schemas env childCtx offset x)
      let output ← match op,ir.map IR.type with
        | .len,[.string] | .len,[.recordArray _ _] => some (Ty.base (.atom (.scalar .integer)))
        | _,_ => do pure (Ty.base (← CompilerArrays.opType op (baseContext ctx) (← ir.mapM (fun x => baseType x.type))))
      return .node s output (.builtin op ⟨off,off+op.name.length⟩) ir
    | .affine op a =>
      guard ((env.lookup op.name).isNone)
      let ir ← lower fuel schemas env none (off+op.name.length+1) a
      let .base (.atom (.scalar ty)) := ir.type | none
      let output ← inferIn [(ascii "value",ty)] (.affine op (.name (ascii "value")))
      return .node s (.base (.atom (.scalar output))) (.affine op (op.sites off (encode a).length)) [ir]


inductive Value where
  | string (bytes : Bytes)
  | base (value : CompilerArrays.Typed)
  | record (name : Bytes) (fields : List Value)
  | array (items : List Value)

mutual
  def valueDecEq (a b : Value) : Decidable (a = b) := match a,b with
    | .string a,.string b => decidable_of_iff (a = b) (by simp)
    | .string _,.base _ | .string _,.record .. | .string _,.array _ |
      .base _,.string _ | .record ..,.string _ | .array _,.string _ => isFalse (by intro h; cases h)
    | .base a,.base b => decidable_of_iff (a = b) (by simp)
    | .record a xs,.record b ys =>
      letI := valueListDecEq xs ys
      decidable_of_iff (a = b ∧ xs = ys) (by simp)
    | .array xs,.array ys =>
      letI := valueListDecEq xs ys
      decidable_of_iff (xs = ys) (by simp)
    | .base _,.record .. | .record ..,.base _ | .base _,.array _ | .array _,.base _ |
      .record ..,.array _ | .array _,.record .. => isFalse (by intro h; cases h)
  termination_by structural a
  def valueListDecEq (xs ys : List Value) : Decidable (xs = ys) := match xs,ys with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := valueDecEq x y
      letI := valueListDecEq xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural xs
end
instance : DecidableEq Value := valueDecEq

structure Typed where
  type : Ty
  value : Value
  deriving DecidableEq
abbrev Env := List (Bytes × Typed)
def envTypes (env : Env) := env.map (fun (n,v) => (n,v.type))
def baseValues (env : Env) : CompilerArrays.Env := env.filterMap (fun (n,v) => match v.type,v.value with
  | .base t,.base a => some (n,{a with type:=t}) | _,_ => none)

def coerce (ty : Ty) (v : Typed) : Typed := match ty,v.value with
  | .base ty,.base a => ⟨.base ty,.base {a with type:=ty}⟩
  | _,_ => ⟨ty,v.value⟩

def consume (fuel : Nat) (schemas : List Schema) (lim : Limits)
    (depth remaining : Nat) (ty : Ty) (v : Value) : Except Code Nat := do
  if depth > lim.maxDepth then throw .resourceLimit
  match fuel with
  | 0 => throw .resourceLimit
  | fuel+1 => match ty,v with
    | .string,.string bytes =>
      if bytes.length > lim.maxElements then throw .resourceLimit
      if !bytes.all (fun b => 32 ≤ b.toNat && b.toNat ≤ 126) then throw .numericType
      return remaining
    | .base t,.base a => CompilerArrays.consume fuel lim depth remaining t a.value
    | .recordArray _ _,.array values =>
      if values.length > remaining then throw .resourceLimit
      values.foldlM (fun budget value => consume fuel schemas lim (depth+1) budget (childType ty) value) (remaining-values.length)
    | .record name,.record actual values =>
      if name != actual then throw .numericType
      let some schema := schemaAt schemas name | throw .numericType
      let some fields := fieldTypes schema | throw .numericType
      if values.length != fields.length then throw .numericType
      if depth+1 > lim.maxDepth || fields.length > remaining then throw .resourceLimit
      (fields.zip values).foldlM (fun budget ((_,t),value) =>
        consume fuel schemas lim (depth+2) budget t value) (remaining-fields.length)
    | _,_ => throw .numericType

def bound (schemas : List Schema) (lim : Limits) (s : Span) (v : Typed) : EvalM Typed :=
  match consume 1024 schemas lim 0 lim.maxElements v.type v.value with
  | .ok _ => pure v | .error code => fail code s

def baseValue (s : Span) (v : Typed) : EvalM CompilerArrays.Typed := match v.type,v.value with
  | .base t,.base a => pure {a with type:=t} | _,_ => fail .numericType s

def assemble (s : Span) (name : Bytes) (fields : List (Bytes × Ty)) (positions : List Nat)
    (args : List Typed) : EvalM Typed := do
  let values ← fields.zipIdx.mapM (fun ((_,ty),index) => do
    let some (_,actual) := positions.zipIdx.find? (fun (pos,_) => pos == index) | fail .numericType s
    let some value := args[actual]? | fail .numericType s
    return (coerce ty value).value)
  return ⟨.record name,.record name values⟩

inductive Wire where
  | string (bytes : Bytes)
  | base (value : CompilerArrays.Wire)
  | record (name : Bytes) (arguments : Option (List Bytes)) (names : List Bytes) (fields : List Wire)
  | array (items : List Wire)

mutual
  def wireDecEq (a b : Wire) : Decidable (a = b) := match a,b with
    | .string a,.string b => decidable_of_iff (a = b) (by simp)
    | .string _,.base _ | .string _,.record .. | .string _,.array _ |
      .base _,.string _ | .record ..,.string _ | .array _,.string _ => isFalse (by intro h; cases h)
    | .base a,.base b => decidable_of_iff (a = b) (by simp)
    | .record a args names xs,.record b other labels ys =>
      letI := wireListDecEq xs ys
      decidable_of_iff (a = b ∧ args = other ∧ names = labels ∧ xs = ys) (by simp)
    | .array xs,.array ys =>
      letI := wireListDecEq xs ys
      decidable_of_iff (xs = ys) (by simp)
    | .base _,.record .. | .record ..,.base _ | .base _,.array _ | .array _,.base _ |
      .record ..,.array _ | .array _,.record .. => isFalse (by intro h; cases h)
  termination_by structural a
  def wireListDecEq (xs ys : List Wire) : Decidable (xs = ys) := match xs,ys with
    | [],[] => isTrue rfl
    | x::xs,y::ys =>
      letI := wireDecEq x y
      letI := wireListDecEq xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [],_::_ => isFalse (fun h => List.noConfusion h)
    | _::_,[] => isFalse (fun h => List.noConfusion h)
  termination_by structural xs
end
instance : DecidableEq Wire := wireDecEq

mutual
  def baseWire (value : CompilerArrays.Wire) : Wire := match value with
    | .array xs => .array (baseWireList xs)
    | value => .base value
  termination_by structural value
  def baseWireList (xs : List CompilerArrays.Wire) : List Wire := match xs with
    | [] => []
    | x::xs => baseWire x :: baseWireList xs
  termination_by structural xs
end

def wireOf (fuel : Nat) (schemas : List Schema) (ty : Ty) (v : Value) : Option Wire := do
  match fuel with
  | 0 => none
  | fuel+1 => match ty,v with
    | .string,.string bytes => return .string bytes
    | .base t,.base a => return baseWire (← CompilerArrays.wireOf fuel t a.value)
    | .recordArray _ shape,.array values =>
      guard (shape.all (fun ds => ds.head? == some values.length))
      return .array (← values.mapM (wireOf fuel schemas (childType ty)))
    | .record name,.record actual values =>
      guard (name == actual)
      let schema ← schemaAt schemas name
      let fields ← fieldTypes schema
      guard (fields.length == values.length)
      let items ← (fields.zip values).mapM (fun ((_,t),value) => wireOf fuel schemas t value)
      return .record name none (fields.map Prod.fst) items
    | _,_ => none

def serialized (schemas : List Schema) (v : Option Typed) :=
  v.bind (fun v => wireOf 1024 schemas v.type v.value)


def pack (a : CompilerArrays.Typed) : Typed := ⟨.base a.type,.base a⟩

def unaryNode (schemas : List Schema) (lim : Limits) (s : Span) (ty : Ty)
    (op : UnaryOp) (v : Typed) : EvalM Typed := do
  let .base (.atom result) := ty | fail .numericType s
  let a ← CompilerArrays.atom s (← baseValue s v)
  let value : CompilerComplex.Value ← match a.value with
    | .scalar n => do
      let answer ← liftValue lim s (CompilerNative.unaryValue op n)
      pure (.scalar answer)
    | .complex r i => pure (.complex (if op == .minus then -r else r) (if op == .minus then -i else i))
  bound schemas lim s (pack ⟨.atom result,.atom value⟩)

def binaryNode (schemas : List Schema) (lim : Limits) (s : Span) (ty : Ty)
    (op : BinaryOp) (a b : Typed) : EvalM Typed := do
  if (baseType a.type).isNone && (baseType b.type).isNone then
    if op != .eq && op != .ne then fail .numericType s else pure ()
    let same := a.value == b.value
    return ← bound schemas lim s (pack ⟨.atom (.scalar .boolean),.atom (.scalar (.boolean (if op == .eq then same else !same)))⟩)
  let .base result := ty | fail .numericType s
  let value ← CompilerArrays.binary lim s result op (← baseValue s a) (← baseValue s b)
  bound schemas lim s (pack value)

def affineNode (schemas : List Schema) (lim : Limits) (s : Span) (ty : Ty)
    (op : PointOp) (sites : CallSites) (depth : Nat) (value : Typed) : EvalM Typed := do
  let .base result := ty | fail .numericType s
  let a ← CompilerArrays.atom s (← baseValue s value)
  let .scalar scalar := a.value | fail .numericType s
  readPointStrings lim (depth+1) op.strings sites.strings
  let answer ← finishPoint lim s op scalar
  bound schemas lim s (pack ⟨result,.atom (.scalar answer)⟩)

def arrayNode (schemas : List Schema) (lim : Limits) (s : Span) (ty : Ty)
    (args : List Typed) : EvalM Typed := do
  match ty with
  | .recordArray _ _ => bound schemas lim s ⟨ty,.array (args.map Typed.value)⟩
  | .base result =>
    let values ← args.mapM (baseValue s)
    bound schemas lim s (pack ⟨result,.array (values.map CompilerArrays.Typed.value)⟩)
  | _ => fail .numericType s

def builtinNode (schemas : List Schema) (lim : Limits) (s : Span) (ty : Ty)
    (op : CompilerArrays.Op) (args : List Typed) : EvalM Typed := do
  if let (.len,[⟨.string,.string bytes⟩]) := (op,args) then
    return ← bound schemas lim s (pack ⟨.atom (.scalar .integer),.atom (.scalar (.number bytes.length))⟩)
  if let (.len,[⟨.recordArray _ _,.array xs⟩]) := (op,args) then
    return ← bound schemas lim s (pack ⟨.atom (.scalar .integer),.atom (.scalar (.number xs.length))⟩)
  let .base result := ty | fail .numericType s
  let values ← args.mapM (baseValue s)
  let answer ← CompilerArrays.builtin lim s result op values
  bound schemas lim s (pack answer)

def selectValue (s : Span) (current : Typed) (index : Int) : EvalM Typed := do
  let some ty := indexType current.type 1 | fail .indexBounds s
  let value ← match current.value with
    | .array xs =>
      if index < 0 then fail .indexBounds s else
      match xs[index.toNat]? with | some value => pure value | none => fail .indexBounds s
    | .base a => do
      let some result := baseType ty | fail .indexBounds s
      pure (Value.base ⟨result,← CompilerArrays.select s a.value index⟩)
    | _ => fail .indexBounds s
  return ⟨ty,value⟩

def booleanValue (s : Span) (v : Typed) : EvalM Bool := do
  let a ← baseValue s v
  let .atom (.scalar (.boolean answer)) := a.value | fail .conditionType s
  pure answer

def sourceType (schemas : List Schema) (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) : Option Ty :=
  (lower 1024 schemas (envTypes env) ctx off e).map IR.type

def booleanIs (answer : Bool) (v : Typed) : Bool := match v.value with
  | .base a => a.value == .atom (.scalar (.boolean answer)) | _ => false


def evalSource (fuel : Nat) (schemas : List Schema) (env : Env) (lim : Limits)
    (ctx : Option Ty) (off depth : Nat) (e : Expr) : EvalM Typed := do
  match fuel with
  | 0 => fail .resourceLimit (extent off e)
  | fuel+1 =>
    let s := extent off e
    let some ty := sourceType schemas env ctx off e | fail .numericType s
    match e with
    | .base a =>
      let answer ← CompilerArrays.evalSource 1024 (baseValues env) lim (baseContext ctx) off depth a
      bound schemas lim s (pack answer)
    | .name n =>
      startNode lim s depth
      let some value := env.lookup n | fail .numericType s
      bound schemas lim s value
    | .construct name labels args =>
      startNode lim s depth
      startNode lim ⟨off,off+name.length⟩ (depth+1)
      let some schema := schemaAt schemas name | fail .numericType s
      let some fields := fieldTypes schema | fail .numericType s
      let some order := positions (fields.map Prod.fst) 0 false [] labels | fail .numericType s
      let values ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
        let some (_,expected) := fields[index]? | fail .numericType s
        evalSource fuel schemas env lim (some expected) offset (depth+1) a)
      CompilerCalls.enter lim s
      bound schemas lim s (← assemble s name fields order values)
    | .field a name =>
      startNode lim s depth
      let value ← evalSource fuel schemas env lim none off (depth+1) a
      let .record owner values := value.value | fail .numericType s
      let some schema := schemaAt schemas owner | fail .numericType s
      let some index := (schema.fields.map Field.name).idxOf? name | fail .numericType s
      let some answer := values[index]? | fail .numericType s
      bound schemas lim s (coerce ty ⟨ty,answer⟩)
    | .unary op a =>
      startNode lim s depth
      let value ← evalSource fuel schemas env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
      unaryNode schemas lim s ty op value
    | .binary op a b =>
      startNode lim s depth
      let l ← evalSource fuel schemas env lim none (off+1) (depth+1) a
      if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
      let r ← evalSource fuel schemas env lim none (off+1+(encode a).length+(CompilerComplex.token op).length) (depth+1) b
      binaryNode schemas lim s ty op l r
    | .conditional c a b =>
      startNode lim s depth
      let choice ← booleanValue s (← evalSource fuel schemas env lim none (off+4) (depth+1) c)
      emit lim (.branch s choice)
      let value ← if choice then evalSource fuel schemas env lim ctx (off+4+(encode c).length+6) (depth+1) a
        else evalSource fuel schemas env lim (ctx.or (sourceType schemas env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
      bound schemas lim s (coerce ty value)
    | .array xs =>
      startNode lim s depth
      if xs.length > lim.maxElements then fail .resourceLimit s else pure ()
      let childCtx := elementContext ctx
      let values ← (childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel schemas env lim childCtx offset (depth+1) x)
      arrayNode schemas lim s ty values
    | .index a indices =>
      startNode lim s depth
      let value ← evalSource fuel schemas env lim none off (depth+1) a
      let result ← (childOffsets (off+(encode a).length+1) indices).foldlM (fun current (offset,x) => do
        let index ← baseValue (extent offset x) (← evalSource fuel schemas env lim none offset (depth+1) x)
        selectValue (extent offset x) current (← CompilerArrays.integerValue (extent offset x) index)) value
      bound schemas lim s (coerce ty result)
    | .builtin op args =>
      startNode lim s depth
      startNode lim ⟨off,off+op.name.length⟩ (depth+1)
      let childCtx := match op,ctx with
        | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
        | _,_ => none
      let values ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel schemas env lim childCtx offset (depth+1) x)
      CompilerCalls.enter lim s
      builtinNode schemas lim s ty op values
    | .affine op a =>
      let sites := op.sites off (encode a).length
      startNode lim s depth
      startNode lim sites.callee (depth+1)
      let value ← evalSource fuel schemas env lim none (off+op.name.length+1) (depth+1) a
      affineNode schemas lim s ty op sites depth value


def evalIR (fuel : Nat) (schemas : List Schema) (env : Env) (lim : Limits)
    (depth : Nat) (ir : IR) : EvalM Typed := do
  let .node s ty op children := ir
  match fuel with
  | 0 => fail .resourceLimit s
  | fuel+1 => match op,children with
    | .base a,[] =>
      let answer ← CompilerArrays.evalIR 1024 (baseValues env) lim depth a
      bound schemas lim s (pack answer)
    | .name n,[] =>
      startNode lim s depth
      let some value := env.lookup n | fail .numericType s
      bound schemas lim s value
    | .construct name callee _ _ order fields _ _,args =>
      startNode lim s depth
      startNode lim callee (depth+1)
      let values ← args.mapM (evalIR fuel schemas env lim (depth+1))
      CompilerCalls.enter lim s
      bound schemas lim s (← assemble s name fields order values)
    | .field _ index,[a] =>
      startNode lim s depth
      let value ← evalIR fuel schemas env lim (depth+1) a
      let .record _ values := value.value | fail .numericType s
      let some answer := values[index]? | fail .numericType s
      bound schemas lim s (coerce ty ⟨ty,answer⟩)
    | .unary op,[a] =>
      startNode lim s depth
      unaryNode schemas lim s ty op (← evalIR fuel schemas env lim (depth+1) a)
    | .binary op,[a,b] =>
      startNode lim s depth
      let l ← evalIR fuel schemas env lim (depth+1) a
      if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
      let r ← evalIR fuel schemas env lim (depth+1) b
      binaryNode schemas lim s ty op l r
    | .conditional,[c,a,b] =>
      startNode lim s depth
      let choice ← booleanValue s (← evalIR fuel schemas env lim (depth+1) c)
      emit lim (.branch s choice)
      let value ← evalIR fuel schemas env lim (depth+1) (if choice then a else b)
      bound schemas lim s (coerce ty value)
    | .array,args =>
      startNode lim s depth
      if args.length > lim.maxElements then fail .resourceLimit s else pure ()
      arrayNode schemas lim s ty (← args.mapM (evalIR fuel schemas env lim (depth+1)))
    | .index,a::indices =>
      startNode lim s depth
      let value ← evalIR fuel schemas env lim (depth+1) a
      let result ← indices.foldlM (fun current x => do
        let index ← baseValue x.span (← evalIR fuel schemas env lim (depth+1) x)
        selectValue x.span current (← CompilerArrays.integerValue x.span index)) value
      bound schemas lim s (coerce ty result)
    | .builtin op callee,args =>
      startNode lim s depth
      startNode lim callee (depth+1)
      let values ← args.mapM (evalIR fuel schemas env lim (depth+1))
      CompilerCalls.enter lim s
      builtinNode schemas lim s ty op values
    | .affine op sites,[a] =>
      startNode lim s depth
      startNode lim sites.callee (depth+1)
      let value ← evalIR fuel schemas env lim (depth+1) a
      affineNode schemas lim s ty op sites depth value
    | _,_ => fail .numericType s


structure Decl where
  name : Bytes
  value : Expr
  annotation : Option Annotation

def Decl.prefix (d : Decl) := ascii "let " ++ d.name ++
  (d.annotation.map (fun a => ascii ": " ++ a.bytes)).getD [] ++ ascii " = "
def Decl.bytes (d : Decl) := d.prefix ++ encode d.value ++ [59]

structure IRAnnotation where
  value : Annotation
  span : Span
  type : Ty
  deriving DecidableEq
structure IRDecl where
  name : Bytes
  span : Span
  type : Ty
  annotation : Option IRAnnotation
  value : IR
  deriving DecidableEq

def arrayTypeValid : CompilerArrays.Ty → Bool
  | .atom _ => true
  | .array _ none => true
  | .array _ (some shape) => !shape.isEmpty && shape.length ≤ 8 &&
      shape.all (fun n => n ≤ 65536) && shape.prod ≤ 65536

def typeValid (schemas : List Schema) : Ty → Bool
  | .string => true
  | .base t => arrayTypeValid t
  | .record name => (schemaAt schemas name).isSome
  | .recordArray name shape => (schemaAt schemas name).isSome &&
      shape.all (fun ds => !ds.isEmpty && ds.length ≤ 8 && ds.all (fun n => n ≤ 65536) && ds.prod ≤ 65536)

def arrayIRTypesValid : Nat → CompilerArrays.IR → Bool
  | 0,_ => false
  | fuel+1,e =>
    let head := e.type.all arrayTypeValid
    head && match e with
      | .base _ | .name .. => true
      | .array _ _ xs => xs.all (arrayIRTypesValid fuel)
      | .index _ _ a xs => arrayIRTypesValid fuel a && xs.all (arrayIRTypesValid fuel)
      | .unary _ _ _ a => arrayIRTypesValid fuel a
      | .binary _ _ _ a b => arrayIRTypesValid fuel a && arrayIRTypesValid fuel b
      | .conditional _ _ c a b => arrayIRTypesValid fuel c && arrayIRTypesValid fuel a && arrayIRTypesValid fuel b
      | .builtin _ _ _ _ xs => xs.all (arrayIRTypesValid fuel)

def irTypesValid (schemas : List Schema) : Nat → IR → Bool
  | 0,_ => false
  | fuel+1,.node _ ty op children =>
    typeValid schemas ty && (match op with | .base a => arrayIRTypesValid 1024 a | _ => true) &&
      children.all (irTypesValid schemas fuel)

def lowerDecls (schemas : List Schema) (env : List (Bytes × Ty)) (off : Nat) : List Decl → Option (List IRDecl)
  | [] => some []
  | d::ds => do
    guard (moduleBindingName d.name && (env.lookup d.name).isNone && (schemaAt schemas d.name).isNone)
    let annotation ← d.annotation.mapM (fun a => do
      let ty ← a.type
      guard (typeValid schemas ty)
      return (⟨a,⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,ty⟩ : IRAnnotation))
    let value ← lower 1024 schemas env (annotation.map IRAnnotation.type) (off+d.prefix.length) d.value
    guard (irTypesValid schemas 1024 value)
    let ty := (annotation.map IRAnnotation.type).getD value.type
    guard (compatible value.type ty)
    let rest ← lowerDecls schemas ((d.name,ty)::env) (off+d.bytes.length+1) ds
    return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,annotation,value⟩::rest

def lowerProgram (start : Nat) (schemas : List Schema) (declarations : List Decl) : Option (List IRSchema × List IRDecl) := do
  guard (schemasValid schemas && !declarations.isEmpty && declarations.length ≤ 32 &&
    (declarations.getLast?).any (fun d => d.name == ascii "result"))
  let schemaIR ← lowerSchemas start schemas
  let offset := start+(schemas.map (fun s => s.bytes.length+1)).sum
  let bindings ← lowerDecls schemas [] offset declarations
  return (schemaIR,bindings)

def sourceDecls (schemas : List Schema) (env : Env) (lim : Limits) (off : Nat) : List Decl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some value => pure value | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let ctx := d.annotation.bind Annotation.type
    let value ← evalSource 1024 schemas env lim ctx (off+d.prefix.length) 0 d.value
    emit lim (.binding ⟨off,off+d.bytes.length⟩)
    sourceDecls schemas ((d.name,coerce (ctx.getD value.type) value)::env) lim (off+d.bytes.length+1) ds

def irDecls (schemas : List Schema) (env : Env) (lim : Limits) : List IRDecl → EvalM Typed
  | [] => match env.lookup (ascii "result") with | some value => pure value | none => fail .numericType ⟨0,0⟩
  | d::ds => do
    let value ← evalIR 1024 schemas env lim 0 d.value
    emit lim (.binding d.span)
    irDecls schemas ((d.name,coerce d.type value)::env) lim ds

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
  | .ok value => ⟨.success,none,some value,state.steps,state.trace,none⟩
  | .error error => ⟨if error.code == .resourceLimit then .resource else .failure,some error.code,none,state.steps,state.trace,some error.span⟩

end SciCert.Language.V1.CompilerRecords
