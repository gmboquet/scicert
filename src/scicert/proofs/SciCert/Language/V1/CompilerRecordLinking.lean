import SciCert.Language.V1.CompilerRecordGlobals
import SciCert.Language.V1.CompilerModules

/-! Source-spelled nominal references lower to selected linked identities.
    Value shadowing and type lookup use separate scopes. -/
namespace SciCert.Language.V1.CompilerRecordLinking
open SciCert.Language.V1.CompilerNative
open CompilerRecords CompilerRecordFunctions
abbrev Bytes := List UInt8
abbrev Ty := CompilerRecords.Ty
abbrev Annotation := CompilerRecords.Annotation
abbrev Expr := CompilerRecordFunctions.Expr
abbrev IR := CompilerRecordFunctions.IR
abbrev Signature := CompilerRecordFunctions.Signature
abbrev Names := CompilerLinked.Names

/-- Only schema exports belong in this type namespace. Module plan validation
    must derive this mapping from selected original files before admission. -/
def typeName (names : Names) (source : Bytes) : Option Bytes := names.lookup source

def annotationType (names : Names) (a : Annotation) : Option Ty := do
  let t ← a.type
  match t with
  | .string => return .string
  | .base t => return .base t
  | .record n => return .record (← typeName names n)
  | .recordArray n shape => return .recordArray (← typeName names n) shape

def canonicalAnnotation (names : Names) (a : Annotation) : Option Annotation := do
  match a with
  | .string => return .string
  | .base t => return .base t
  | .record n => return .record (← typeName names n)
  | .recordArray n shape => return .recordArray (← typeName names n) shape

def canonicalSchema (names : Names) (s : Schema) : Option Schema := do
  let name ← typeName names s.name
  let fields ← s.fields.mapM (fun f => do return (⟨f.name,← canonicalAnnotation names f.annotation⟩ : Field))
  return ⟨name,fields⟩

def signature (types : Names) (name : Bytes) (f : CompilerRecordFunctions.Fn) : Option Signature := do
  let _ ← f.signature
  let params ← f.params.mapM (fun p => do return (p.name,← annotationType types p.annotation))
  return ⟨name,params,← annotationType types f.result⟩

def lower (fuel : Nat) (schemas : List Schema) (typeNames : Names) (signatures : List Signature) (env : List (Bytes × Ty))
    (ctx : Option Ty) (off : Nat) (e : Expr) : Option IR := do
  match fuel with
  | 0 => none
  | fuel+1 =>
    let s := extent off e
    match e with
    | .base a =>
      guard (CompilerGlobals.arrayClosed a && a.callsClear (env.map Prod.fst))
      let ir ← CompilerArrays.lower 1024 (baseTypes env) (baseContext ctx) off a
      return .node s (.base (← ir.type)) (.base ir) []
    | .invoke name labels args =>
      guard (!(CompilerModules.shadowed (env.map Prod.fst) name))
      guard (labels.length == args.length && labels.all (fun n => n.all bindingIdentifier))
      let sig ← callSignature signatures env name
      guard (args.length == sig.params.length)
      let order ← positions (sig.params.map Prod.fst) 0 false [] labels
      let ir ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) => do
        let (_,expected) ← sig.params[index]?
        let value ← lower fuel schemas typeNames signatures env (some expected) offset x
        guard (compatible value.type expected)
        return value)
      return .node s sig.result (.invoke ⟨off,off+name.length⟩ sig labels (argumentSpans (off+name.length+1) labels args)) ir
    | .name n => return .node s (← env.lookup n) (.name n) []
    | .construct name labels args =>
      guard ((env.lookup name).isNone && labels.length == args.length && labels.all (fun n => n.all bindingIdentifier))
      guard (!(CompilerModules.shadowed (env.map Prod.fst) name))
      let canonical ← typeName typeNames name
      let schema ← schemaAt schemas canonical
      let fields ← fieldTypes schema
      guard (args.length == fields.length)
      let order ← positions (fields.map Prod.fst) 0 false [] labels
      let ir ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
        let (_,expected) ← fields[index]?
        let value ← lower fuel schemas typeNames signatures env (some expected) offset a
        guard (compatible value.type expected)
        return value)
      return .node s (.record canonical) (.construct canonical ⟨off,off+name.length⟩ labels (argumentSpans (off+name.length+1) labels args) order fields (.record canonical) [ascii "pure"]) ir
    | .field a name =>
      let ir ← lower fuel schemas typeNames signatures env none off a
      let (index,ty) ← fieldAt schemas ir.type name
      return .node s ty (.field name index) [ir]
    | .unary op a =>
      let ir ← lower fuel schemas typeNames signatures env none (off+1+(CompilerComplex.unaryToken op).length) a
      let .base (.atom ty) := ir.type | none
      let result ← CompilerComplex.unaryTy op ty
      return .node s (.base (.atom result)) (.unary op) [ir]
    | .binary op a b =>
      let l ← lower fuel schemas typeNames signatures env none (off+1) a
      let r ← lower fuel schemas typeNames signatures env none (off+1+(encode a).length+(CompilerComplex.token op).length) b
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
      let g ← lower fuel schemas typeNames signatures env none (off+4) c
      guard (g.type == .base (.atom (.scalar .boolean)))
      let l ← lower fuel schemas typeNames signatures env ctx (off+4+(encode c).length+6) a
      let r ← lower fuel schemas typeNames signatures env (ctx.or (some l.type)) (off+4+(encode c).length+6+(encode a).length+6) b
      return .node s (← join l.type r.type) .conditional [g,l,r]
    | .array xs =>
      let childCtx := elementContext ctx
      let ir ← (childOffsets (off+1) xs).mapM (fun (offset,x) => lower fuel schemas typeNames signatures env childCtx offset x)
      return .node s (← arrayType ctx (ir.map CompilerRecordFunctions.IR.type)) .array ir
    | .index a xs =>
      guard (!xs.isEmpty)
      let ir ← lower fuel schemas typeNames signatures env none off a
      let indices ← (childOffsets (off+(encode a).length+1) xs).mapM (fun (offset,x) => lower fuel schemas typeNames signatures env none offset x)
      guard (indices.all (fun x => x.type == .base (.atom (.scalar .integer))))
      return .node s (← indexType ir.type xs.length) .index (ir::indices)
    | .builtin op args =>
      guard ((env.lookup op.name).isNone)
      let childCtx := match op,ctx with
        | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
        | _,_ => none
      let ir ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => lower fuel schemas typeNames signatures env childCtx offset x)
      let output ← match op,ir.map CompilerRecordFunctions.IR.type with
        | .len,[.string] | .len,[.recordArray _ _] => some (Ty.base (.atom (.scalar .integer)))
        | _,_ => do pure (Ty.base (← CompilerArrays.opType op (baseContext ctx) (← ir.mapM (fun x => baseType x.type))))
      return .node s output (.builtin op ⟨off,off+op.name.length⟩) ir
    | .affine op a =>
      guard ((env.lookup op.name).isNone)
      let ir ← lower fuel schemas typeNames signatures env none (off+op.name.length+1) a
      let .base (.atom (.scalar ty)) := ir.type | none
      let output ← inferIn [(ascii "value",ty)] (.affine op (.name (ascii "value")))
      return .node s (.base (.atom (.scalar output))) (.affine op (op.sites off (encode a).length)) [ir]

def valueName (names : Names) (bound : List Bytes) (name : Bytes) : Option Bytes :=
  if bound.contains name then some name else (CompilerModules.under names bound).lookup name

mutual
  def rename (names : Names) (bound : List Bytes) (ir : IR) : Option IR := do
    let .node s t op children := ir
    let next ← renameList names bound children
    let linked ← match op with
      | .name n => pure (.name (← valueName names bound n))
      | .invoke site sig labels spans => do
        let target ← (CompilerModules.under names bound).lookup sig.name
        pure (.invoke site {sig with name:=target} labels spans)
      | op => pure op
    return .node s t linked next
  termination_by structural ir
  def renameList (names : Names) (bound : List Bytes) (xs : List IR) : Option (List IR) := match xs with
    | [] => some []
    | x::xs => return (← rename names bound x)::(← renameList names bound xs)
  termination_by structural xs
end

/-- Equal selected identities are equal types even when source aliases differ. -/
theorem alias_identity (names : Names) (a b target : Bytes)
    (ha : typeName names a = some target) (hb : typeName names b = some target) :
    annotationType names (.record a) = annotationType names (.record b) := by
  simp [annotationType,CompilerRecords.Annotation.type,ha,hb]

/-- Linking cannot collapse two different selected nominal identities. -/
theorem distinct_identities (a b : Bytes) (different : a ≠ b) :
    CompilerRecords.compatible (.record a) (.record b) = false := by
  simp [CompilerRecords.compatible, different]

#print axioms alias_identity
#print axioms distinct_identities
abbrev Id := CompilerLinked.Id
abbrev Edge := CompilerLinked.Edge
abbrev Row := CompilerRecordGlobals.Row

structure File where
  id : Id
  edges : List Edge
  order : List Row
  schemas : List Schema
  inputs : List CompilerRecordInputs.Input
  functions : List CompilerRecordFunctions.Fn
  globals : List CompilerRecordFunctions.Decl
  selections : List (Bytes × List Bytes) := []

def File.prefix (f : File) := namedModulePrefix f.id.name f.id.version ++
  f.edges.flatMap (CompilerModules.importBytes f.selections)
def File.bytes (f : File) : Option Bytes := do
  return f.prefix ++ (← CompilerRecordGlobals.bytes f.order f.schemas f.inputs f.functions f.globals)

def File.exposes (file : File) (edge : Edge) (name : Bytes) : Bool :=
  (file.selections.lookup edge.scope).all (fun keys => keys.contains name)

def originalSites (files : List File) (originals : List (Id × Bytes)) : Bool :=
  files.length == originals.length && (files.zip originals).all (fun (file,row) =>
    file.id == row.1 && file.bytes == some row.2 &&
      CompilerModules.readSelections file.id file.edges row.2 == some file.selections)

def annotationRefs : Annotation → List Bytes
  | .base _ | .string => []
  | .record n | .recordArray n _ => [n]

/-- Constructors read a schema. Field selectors and named arguments are labels,
    never separate module references. Value reads use the lexical scope rules
    of the evaluator, while annotations refer to the type namespace. -/
mutual
  def constructors (e : Expr) : List Bytes := match e with
    | .name _ | .base _ => []
    | .field a _ | .affine _ a | .unary _ a => constructors a
    | .array xs | .builtin _ xs | .invoke _ _ xs => constructorList xs
    | .construct n _ xs => n :: constructorList xs
    | .index a xs => constructors a ++ constructorList xs
    | .binary _ a b => constructors a ++ constructors b
    | .conditional c a b => constructors c ++ constructors a ++ constructors b
  termination_by structural e
  def constructorList (xs : List Expr) : List Bytes := match xs with
    | [] => []
    | x::xs => constructors x ++ constructorList xs
  termination_by structural xs
end

def bindingTypes (d : CompilerRecordFunctions.Decl) :=
  d.annotation.toList.flatMap annotationRefs ++ constructors d.value

def File.references (file : File) (name : Bytes) : Option (List Bytes) := do
  if let some schema := file.schemas.find? (fun s => s.name == name) then
    return schema.fields.flatMap (fun field => annotationRefs field.annotation)
  if let some f := file.functions.find? (fun f => f.name == name) then
    let values := CompilerRecordGlobals.localRefs (f.params.map (·.name)) f.ret f.locals
    return values ++ annotationRefs f.result ++ f.params.flatMap (fun p => annotationRefs p.annotation) ++
      f.locals.flatMap bindingTypes ++ constructors f.ret
  let d ← file.globals.find? (fun d => d.name == name)
  return CompilerRecordGlobals.refs d.value ++ bindingTypes d

def File.selectionFile (file : File) : CompilerModules.SelectionFile :=
  let names := file.schemas.map (·.name) ++ file.inputs.map (·.name) ++
    file.functions.map (·.name) ++ file.globals.map (·.name)
  ⟨file.id,file.edges,names,file.selections,file.references⟩

structure Export where
  owner : Id
  name : Bytes
  linked : Bytes
  kind : Row
  extent : Span
  deriving DecidableEq

structure Entry where
  file : Nat
  kind : Row
  name : Bytes
  linked : Bytes
  extent : Span
  deriving DecidableEq

/-- Recover declaration roles in original order without sorting spans or
    trusting an independently supplied symbol enumeration. -/
def entries (off : Nat) : List Row → List Schema → List CompilerRecordInputs.Input →
    List CompilerRecordFunctions.Fn → List CompilerRecordFunctions.Decl → Option (List (Row × Bytes × Span))
  | [],[],[],[],[] => some []
  | .schema::rs,s::ss,ins,fs,ds => do
    return (.schema,s.name,⟨off,off+s.bytes.length⟩)::(← entries (off+s.bytes.length+1) rs ss ins fs ds)
  | .input::rs,ss,i::ins,fs,ds => do
    return (.input,i.name,⟨off,off+i.bytes.length⟩)::(← entries (off+i.bytes.length+1) rs ss ins fs ds)
  | .function::rs,ss,ins,f::fs,ds => do
    return (.function,f.name,⟨off,off+f.bytes.length⟩)::(← entries (off+f.bytes.length+1) rs ss ins fs ds)
  | .binding::rs,ss,ins,fs,d::ds => do
    return (.binding,d.name,⟨off,off+d.bytes.length⟩)::(← entries (off+d.bytes.length+1) rs ss ins fs ds)
  | _,_,_,_,_ => none

def selected (exports : List Export) (owner : Id) (name : Bytes) : Option Export :=
  exports.find? (fun e => e.owner == owner && e.name == name)

def visit (files : List File) : Nat → List Id → List Id → Id → Option (List Id)
  | 0,_,_,_ => none
  | fuel+1,active,done_,id => do
    if done_.contains id then return done_
    guard (!(active.contains id))
    let file ← files.find? (fun f => f.id == id)
    let prior ← file.edges.foldlM (fun prior edge => visit files fuel (id::active) prior edge.target) done_
    return prior ++ [id]

def ownNames (exports : List Export) (id : Id) (typesOnly : Bool) : Names :=
  (exports.filter (fun e => e.owner == id && (!typesOnly || e.kind == .schema))).map (fun e => (e.name,e.linked))

def visibleNames (exports : List Export) (file : File) (typesOnly : Bool) : Names :=
  ownNames exports file.id typesOnly ++ file.edges.flatMap (fun edge =>
    ((ownNames exports edge.target typesOnly).filter (fun pair => file.exposes edge pair.1)).map
      (fun (name,target) => (edge.scope ++ [46] ++ name,target)))

/-- All adopted symbols are justified by selected original declaration roles.
    Source SHA-256 computation remains the independent host attachment gate. -/
def plan (root : Id) (files : List File) (exports : List Export) : Option (List Entry) := do
  guard (1 ≤ files.length && files.length ≤ 16 && (files.map (fun f => (f.id.name,f.id.version))).Nodup)
  let order ← visit files (files.length+1) [] [] root
  guard (order == files.map File.id && (files.getLast?).map File.id == some root)
  guard ((exports.map Export.linked).Nodup && exports.all (fun e => bindingIdentifier e.linked))
  let locals := files.flatMap (fun f => f.functions.flatMap (fun fn => fn.params.map CompilerRecordFunctions.Param.name ++ fn.locals.map CompilerRecordFunctions.Decl.name))
  guard (exports.all (fun e => if e.owner == root then e.linked == e.name else !(locals.contains e.linked)))
  let total := files.foldl (fun n file => n + file.order.length) 0
  guard (total ≤ 80)
  let retained ← CompilerModules.retainedGraph root (files.map File.selectionFile) total
  let mut derived := []
  let mut rows : List Entry := []
  for (file,index) in files.zipIdx do
    guard (file.id.valid && file.edges.all (fun e => e.aliasName.all CompilerLinked.identifier))
    let raw ← file.bytes
    guard (raw.length ≤ 8192)
    let sourceRows ← entries file.prefix.length file.order file.schemas file.inputs file.functions file.globals
    let sourceNames := sourceRows.map (fun row => row.2.1)
    let scopes := file.edges.map CompilerLinked.Edge.scope
    guard (sourceNames.Nodup && sourceNames.all moduleBindingName && scopes.Nodup)
    guard (sourceNames.all (fun name => scopes.all (fun scope => name != scope && !((name ++ [46]).isPrefixOf scope))))
    guard (scopes.all (fun a => scopes.all (fun b => a == b || (!((a ++ [46]).isPrefixOf b) && !((b ++ [46]).isPrefixOf a)))))
    for (kind,name,span) in sourceRows do
      if !(retained.contains (file.id,name)) then continue
      let adopted ← selected exports file.id name
      guard (adopted.kind == kind && adopted.extent == span)
      derived := derived ++ [adopted]
      rows := rows ++ [⟨index,kind,name,adopted.linked,CompilerModules.tagSpan (index*CompilerModules.stride) span⟩]
    guard (((visibleNames exports file false).map Prod.fst).Nodup)
  guard (derived == exports && rows.length ≤ 80)
  guard (exports.any (fun e => e.owner == root && e.name == ascii "result" && e.kind == .binding))
  return rows

theorem selected_role_unchanged (exports : List Export) (owner : Id) (name : Bytes)
    (e : Export) (found : selected exports owner name = some e) :
    (selected exports owner name).map Export.kind = some e.kind := by rw [found]; rfl

#print axioms selected_role_unchanged

end SciCert.Language.V1.CompilerRecordLinking
