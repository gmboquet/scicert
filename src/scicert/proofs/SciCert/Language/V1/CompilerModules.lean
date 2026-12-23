import SciCert.Language.V1.CompilerInputs

/-! Original-file module closure. Source evaluation retains per-file lexical
    namespaces; linked IR uses unique adopted symbols. Virtual positions are
    injective file tags, decoded back into original-file byte coordinates. -/
namespace SciCert.Language.V1.CompilerModules
open SciCert.Language.V1.CompilerNative
open CompilerFunctions
abbrev Bytes := CompilerFunctions.Bytes
abbrev Ty := CompilerFunctions.Ty
abbrev Typed := CompilerFunctions.Typed
abbrev Env := CompilerFunctions.Env
abbrev Expr := CompilerFunctions.Expr
abbrev IR := CompilerFunctions.IR
abbrev IRDecl := CompilerFunctions.IRDecl
abbrev Id := CompilerLinked.Id
abbrev Edge := CompilerLinked.Edge
abbrev Names := CompilerLinked.Names

def stride : Nat := 8193
def tagSpan (base : Nat) (s : Span) : Span := ⟨base+s.start,base+s.stop⟩
inductive RowKind where
  | functionRow | globalRow | inputRow
  deriving DecidableEq
structure File where
  id : Id
  edges : List Edge
  order : List RowKind
  functions : List Fn
  globals : List Decl
  inputs : List CompilerInputs.Input := []
  selections : List (Bytes × List Bytes) := []
  deriving DecidableEq

def File.exposes (f : File) (edge : Edge) (name : Bytes) : Bool :=
  (f.selections.lookup edge.scope).all (fun keys => keys.contains name)

def importBytes (selections : List (Bytes × List Bytes)) (edge : Edge) : Bytes :=
  match selections.lookup edge.scope with
  | none => edge.bytes
  | some names => edge.bytes.dropLast.dropLast ++ ascii " only [" ++
      CompilerArrays.comma names ++ ascii "];\n"

def File.prefix (f : File) := namedModulePrefix f.id.name f.id.version ++ f.edges.flatMap (importBytes f.selections)
def bodyBytes : List RowKind → List Fn → List Decl → List CompilerInputs.Input → Option Bytes
  | [],[],[],[] => some []
  | .functionRow::order,f::fs,ds,inputs => do
    let rest ← bodyBytes order fs ds inputs
    return f.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | .globalRow::order,fs,d::ds,inputs => do
    let rest ← bodyBytes order fs ds inputs
    return d.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | .inputRow::order,fs,ds,i::inputs => do
    let rest ← bodyBytes order fs ds inputs
    return i.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | _,_,_,_ => none

def File.bytes (f : File) : Option Bytes := do
  return f.prefix ++ (← bodyBytes f.order f.functions f.globals f.inputs)


/-- Read the list from the original import statement, without consulting the
    projected exports or the selected names supplied by the host. -/
def selectionNames : Nat → Bytes → Option (List Bytes × Bytes)
  | 0,_ => none
  | fuel+1,raw => do
    let name := raw.takeWhile (fun c => c != 44 && c != 93)
    guard (moduleBindingName name)
    match raw.drop name.length with
    | 93::59::10::rest => return ([name],rest)
    | 44::32::more =>
      let (tail,rest) ← selectionNames fuel more
      return (name::tail,rest)
    | _ => none

def readSelections (id : Id) (edges : List Edge) (original : Bytes) : Option (List (Bytes × List Bytes)) := do
  let header := namedModulePrefix id.name id.version
  guard (header.isPrefixOf original)
  let mut raw := original.drop header.length
  let mut selections : List (Bytes × List Bytes) := []
  for edge in edges do
    let stem := edge.bytes.dropLast.dropLast
    guard (stem.isPrefixOf raw)
    let after := raw.drop stem.length
    if (ascii ";\n").isPrefixOf after then
      raw := after.drop 2
    else
      let marker := ascii " only ["
      guard (marker.isPrefixOf after)
      let (keys,tail) ← selectionNames 32 (after.drop marker.length)
      selections := selections ++ [(edge.scope,keys)]
      raw := tail
  return selections

def File.readSelections (file : File) (original : Bytes) :=
  CompilerModules.readSelections file.id file.edges original

def File.matchesOriginal (file : File) (original : Bytes) : Bool :=
  file.bytes == some original && file.readSelections original == some file.selections

def originalSites (files : List File) (originals : List (Id × Bytes)) : Bool :=
  files.length == originals.length && (files.zip originals).all (fun (file,row) =>
    file.id == row.1 && file.matchesOriginal row.2)

def positionAt (raw : Bytes) (start : Nat) : Nat × Nat :=
  let prior := raw.take start
  ((prior.filter (· == 10)).length+1,(prior.reverse.takeWhile (· != 10)).length+1)

structure Locations where
  functions : List (Nat × Fn) := []
  globals : List (Nat × Decl) := []
  inputs : List (Nat × CompilerInputs.Input) := []
  entries : List (RowKind × Bytes × Span) := []

def locations (off : Nat) : List RowKind → List Fn → List Decl → List CompilerInputs.Input → Option Locations
  | [],[],[],[] => some {}
  | .functionRow::order,f::fs,ds,inputs => do
    let rest ← locations (off+f.bytes.length+1) order fs ds inputs
    return {rest with functions:=(off,f)::rest.functions,entries:=(.functionRow,f.name,⟨off,off+f.bytes.length⟩)::rest.entries}
  | .globalRow::order,fs,d::ds,inputs => do
    let rest ← locations (off+d.bytes.length+1) order fs ds inputs
    return {rest with globals:=(off,d)::rest.globals,entries:=(.globalRow,d.name,⟨off,off+d.bytes.length⟩)::rest.entries}
  | .inputRow::order,fs,ds,i::inputs => do
    let rest ← locations (off+i.bytes.length+1) order fs ds inputs
    return {rest with inputs:=(off,i)::rest.inputs,entries:=(.inputRow,i.name,⟨off,off+i.bytes.length⟩)::rest.entries}
  | _,_,_,_ => none

structure Export where
  owner : Id
  name : Bytes
  linked : Bytes
  function : Bool
  extent : Span
  input : Bool := false
  deriving DecidableEq

def exportPositions (originals : List (Id × Bytes)) (exports : List Export) : Option (List (Nat × Nat)) :=
  exports.mapM (fun e => do
    let row ← originals.find? (fun r => r.1 == e.owner)
    return positionAt row.2 e.extent.start)

def target (exports : List Export) (owner : Id) (name : Bytes) : Option Export :=
  exports.find? (fun e => decide (e.owner = owner) && e.name == name)

def visit (files : List File) : Nat → List Id → List Id → Id → Option (List Id)
  | 0,_,_,_ => none
  | fuel+1,active,done_,id => do
    if done_.any (fun old => decide (old = id)) then return done_
    guard (!(active.any (fun old => decide (old = id))))
    let file ← files.find? (fun f => decide (f.id = id))
    let prior ← file.edges.foldlM (fun prior edge => visit files fuel (id::active) prior edge.target) done_
    return prior ++ [id]

def ownScope (exports : List Export) (id : Id) : Names :=
  (exports.filter (fun e => decide (e.owner = id))).map (fun e => (e.name,e.linked))

def scope (exports : List Export) (f : File) : Names :=
  ownScope exports f.id ++ f.edges.flatMap (fun edge =>
    ((ownScope exports edge.target).filter (fun pair => f.exposes edge pair.1)).map
      (fun (name,target) => (edge.scope ++ [46] ++ name,target)))

def shadowed (bound : List Bytes) (name : Bytes) :=
  bound.any (fun key => name == key || (key ++ [46]).isPrefixOf name)
def under (names : Names) (bound : List Bytes) := names.filter (fun pair => !(shadowed bound pair.1))

abbrev Site := Id × Bytes

def File.names (f : File) : List Bytes :=
  f.functions.map Fn.name ++ f.globals.map Decl.name ++ f.inputs.map CompilerInputs.Input.name

/-- The scalar and nominal profiles share edge resolution and closure. Returning
    none from reads forbids an input or an unknown declaration as a pure leaf. -/
structure SelectionFile where
  id : Id
  edges : List Edge
  names : List Bytes
  selections : List (Bytes × List Bytes)
  reads : Bytes → Option (List Bytes)

def File.references (f : File) (name : Bytes) : Option (List Bytes) := do
  if let some fn := f.functions.find? (fun fn => fn.name == name) then
    return CompilerGlobals.localRefs (fn.params.map Param.name) fn.ret fn.locals
  let d ← f.globals.find? (fun d => d.name == name)
  return CompilerGlobals.refs d.value

/-- A public alias exposes exactly its selection. A helper reached inside the
    defining file stays local even when another alias of the file is full. -/
def SelectionFile.resolveSite (f : SelectionFile) (name : Bytes) : Option Site := do
  if f.names.contains name then return (f.id,name)
  let edge ← f.edges.find? (fun e => (e.scope ++ [46]).isPrefixOf name)
  let key := name.drop (edge.scope.length+1)
  guard ((f.selections.lookup edge.scope).all (fun keys => keys.contains key))
  return (edge.target,key)

/-- Resolve an initializer before extending the local scope. A selected
    reference to an input fails here, even if a full edge retains that input. -/
def SelectionFile.children (f : SelectionFile) (name : Bytes) : Option (List Site) := do
  (← f.reads name).mapM f.resolveSite

def closeSelection (files : List SelectionFile) : Nat → List Site → List Site → Option (List Site)
  | _, seen, [] => some seen
  | 0, _, _::_ => none
  | fuel+1, seen, head::tail => do
    let file ← files.find? (fun f => f.id == head.1)
    let next ← file.children head.2
    let visited := head :: seen
    let pending := next.foldl (fun work site =>
      if visited.contains site || work.contains site then work else site :: work) tail
    closeSelection files fuel visited pending

/-- The checked DFS order puts each dependency before its importers. Full
    reachability therefore needs one reverse pass. Only selections of full
    modules seed the worklist. Other imports contribute via lexical reads. -/
def retainedGraph (root : Id) (files : List SelectionFile) (total : Nat) : Option (List Site) := do
  let mut full := [root]
  let mut seeds : List Site := []
  for f in files.reverse do
    guard ((f.selections.map Prod.fst).Nodup)
    for (aliasName, keys) in f.selections do
      guard (!keys.isEmpty && decide keys.Nodup)
      let edge ← f.edges.find? (fun e => e.scope == aliasName)
      let dep ← files.find? (fun file => file.id == edge.target)
      guard (keys.all (fun key => dep.names.contains key))
      if full.contains f.id then
        for key in keys do
          if !(seeds.contains (dep.id,key)) then
            seeds := (dep.id,key) :: seeds
    if full.contains f.id then
      for edge in f.edges do
        if (f.selections.lookup edge.scope).isNone && !(full.contains edge.target) then
          full := edge.target :: full
  let selected ← closeSelection files total [] seeds
  return selected ++ files.flatMap (fun f =>
    if full.contains f.id then f.names.map (fun name => (f.id,name)) else [])

def retainedSites (root : Id) (files : List File) (total : Nat) : Option (List Site) :=
  retainedGraph root (files.map (fun f => ⟨f.id,f.edges,f.names,f.selections,f.references⟩)) total

structure Function where
  file : File
  start : Nat
  source : Fn
  linked : Bytes
  visible : Names
  deriving DecidableEq
structure Global where
  file : File
  start : Nat
  source : Decl
  linked : Bytes
  visible : Names
  deriving DecidableEq
structure Input where
  file : File
  source : CompilerInputs.Input
  linked : Bytes
  ir : CompilerInputs.IRInput
  deriving DecidableEq
structure Plan where
  functions : List Function
  globals : List Global
  inputs : List Input
  deriving DecidableEq

/-- Import order is the source-declared depth-first postorder, not an arbitrary
    valid topological order which could change initializer/failure observations. -/
def plan (root : Id) (files : List File) (exports : List Export) : Option Plan := do
  guard (1 ≤ files.length && files.length ≤ 16)
  guard ((files.map (fun f => (f.id.name,f.id.version))).Nodup)
  guard ((exports.map Export.linked).Nodup && exports.all (fun e => bindingIdentifier e.linked))
  let order ← visit files (files.length+1) [] [] root
  guard (order == files.map File.id && (files.getLast?).map File.id == some root)
  let localNames := files.flatMap (fun f => f.functions.flatMap (fun fn => fn.params.map Param.name ++ fn.locals.map Decl.name))
  guard (exports.all (fun e => if e.owner == root then e.linked == e.name else !(localNames.contains e.linked)))
  let total := files.foldl (fun n f => n+f.inputs.length+f.functions.length+f.globals.length) 0
  guard (1 ≤ total && total ≤ 32 && (files.flatMap File.inputs).length ≤ 16)
  let selective := files.any (fun f => !f.selections.isEmpty)
  let retained ← if selective then retainedSites root files total else some []
  let mut funcs : List Function := []
  let mut globals : List Global := []
  let mut inputs : List Input := []
  let mut derived := []
  for (file,index) in files.zipIdx do
    guard (file.id.valid && file.edges.all (fun e => e.aliasName.all CompilerLinked.identifier))
    let raw ← file.bytes
    let namespaces := file.edges.map CompilerLinked.Edge.scope
    CompilerLinked.namespaceGuard (file.functions.all (fun f => f.namespaceClear namespaces) &&
      file.globals.all (fun d => d.namespaceClear namespaces []) &&
      file.inputs.all (fun i => i.annotation.namesClear namespaces))
    guard (raw.length ≤ 8192)
    let located ← locations file.prefix.length file.order file.functions file.globals file.inputs
    let rows := located.entries
    let names := rows.map (fun row => row.2.1)
    guard (names.Nodup && names.all moduleBindingName && (file.edges.map CompilerLinked.Edge.scope).Nodup)
    guard (names.all (fun name => file.edges.all (fun edge => name != edge.scope && !(name ++ [46]).isPrefixOf edge.scope)))
    guard (file.edges.all (fun a => file.edges.all (fun b => a.scope == b.scope ||
      (!((a.scope ++ [46]).isPrefixOf b.scope) && !((b.scope ++ [46]).isPrefixOf a.scope)))))
    let keep := fun name => !selective || retained.contains (file.id,name)
    for (kind,name,span) in rows.filter (fun row => keep row.2.1) do
      let adopted ← target exports file.id name
      if selective && file.id != root then
        guard (adopted.linked == CompilerLinked.internal file.id name)
      guard (adopted.function == (kind == .functionRow) && adopted.input == (kind == .inputRow) && adopted.extent == span)
      derived := derived ++ [adopted]
    for (off,input) in located.inputs.filter (fun row => keep row.2.name) do
      let ir ← (← CompilerInputs.lowerInputs off [input]).head?
      let adopted ← target exports file.id input.name
      let tagged : CompilerInputs.IRInput := {ir with name:=adopted.linked,span:=tagSpan (index*stride) ir.span,annotationSpan:=tagSpan (index*stride) ir.annotationSpan}
      inputs := inputs ++ [⟨file,input,adopted.linked,tagged⟩]
    let visible := scope exports file
    guard ((visible.map Prod.fst).Nodup)
    funcs := funcs ++ (← (located.functions.filter (fun row => keep row.2.name)).mapM (fun (off,f) => do
      let e ← target exports file.id f.name
      return ⟨file,index*stride+off,f,e.linked,visible⟩))
    globals := globals ++ (← (located.globals.filter (fun row => keep row.2.name)).mapM (fun (off,d) => do
      let e ← target exports file.id d.name
      return ⟨file,index*stride+off,d,e.linked,visible⟩))
  guard (derived == exports)
  guard (globals.any (fun d => d.file.id == root && d.source.name == ascii "result" && d.linked == ascii "result"))
  return ⟨funcs,globals,inputs⟩

def signatures (p : Plan) (names : Names) : Option (List Signature) :=
  names.filterMap (fun (name,target) => (p.functions.find? (fun f => f.linked == target)).map (fun f => (name,f))) |>.mapM
    (fun (name,f) => do let sig ← f.source.signature; return {sig with name:=name})

def typesIn (types : List (Bytes × Ty)) (names : Names) : List (Bytes × Ty) := CompilerLinked.localEnv names types

def lookup (names : Names) (bound : List Bytes) (name : Bytes) : Option Bytes :=
  if bound.contains name then some name else (under names bound).lookup name

mutual
  def rename (names : Names) (bound : List Bytes) (ir : IR) : Option IR := do
    match ir with
    | .base (.name s t name) => return .base (.name s t (← lookup names bound name))
    | .base ir => return .base ir
    | .affine s t op sites a => return .affine s t op sites (← rename names bound a)
    | .array s t xs => return .array s t (← renameList names bound xs)
    | .index s t a xs => return .index s t (← rename names bound a) (← renameList names bound xs)
    | .unary s t op a => return .unary s t op (← rename names bound a)
    | .binary s t op a b => return .binary s t op (← rename names bound a) (← rename names bound b)
    | .conditional s t c a b => return .conditional s t (← rename names bound c) (← rename names bound a) (← rename names bound b)
    | .builtin s t site op xs => return .builtin s t site op (← renameList names bound xs)
    | .invoke s t site sig labels spans xs =>
      let target ← (under names bound).lookup sig.name
      return .invoke s t site {sig with name:=target} labels spans (← renameList names bound xs)
  termination_by structural ir
  def renameList (names : Names) (bound : List Bytes) (xs : List IR) : Option (List IR) := match xs with
    | [] => some [] | x::xs => return (← rename names bound x)::(← renameList names bound xs)
  termination_by structural xs
end

def bodyAt (p : Plan) (types : List (Bytes × Ty)) (names : Names) (locals : List (Bytes × Ty)) (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    guard (CompilerGlobals.expanded ret)
    let visible := under names (locals.map Prod.fst)
    let sigs ← signatures p visible
    let ir ← lower 1024 sigs (locals ++ typesIn types visible) (some result) (off+7) ret
    guard (CompilerArrays.compatible (← ir.type) result)
    return ([],⟨off,off+7+(encode ret).length+1⟩,← rename names (locals.map Prod.fst) ir)
  | d::ds => do
    let visible := under names (locals.map Prod.fst)
    let sigs ← signatures p visible
    let ir ← CompilerGlobals.lowerBinding sigs (locals ++ typesIn types visible) off d
    let linked ← rename names (locals.map Prod.fst) ir.value
    let (rest,span,ret) ← bodyAt p types names ((d.name,ir.type)::locals) (off+d.bytes.length+1) result ret ds
    return ({ir with value:=linked}::rest,span,ret)

def lowerFn (p : Plan) (types : List (Bytes × Ty)) (entry : Function) : Option IRFn := do
  let f := entry.source
  let sig ← f.signature
  guard ((f.params.map Param.name ++ f.locals.map Decl.name).Nodup)
  guard (!(CompilerGlobals.isRecursive entry.file.functions entry.file.globals f) || f.limit.isSome)
  let off := entry.start
  let params ← paramsAt (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt p types entry.visible sig.params (off+f.prefix.length) sig.result f.ret f.locals
  let resultStart := off+f.head.length
  let limitStart := resultStart+f.result.bytes.length+7
  let lim := f.limit.map (fun n => (⟨limitStart,limitStart+(ascii (toString n)).length⟩,n))
  let group ← (CompilerGlobals.group entry.file.functions entry.file.globals f.name).mapM (fun name => entry.visible.lookup name)
  return ⟨entry.linked,⟨off,off+f.bytes.length⟩,params,⟨resultStart,resultStart+f.result.bytes.length⟩,f.result,sig.result,lim,locals,retSpan,ret,group,CompilerGlobals.isRecursive entry.file.functions entry.file.globals f⟩

def lowerGlobal (p : Plan) (types : List (Bytes × Ty)) (entry : Global) : Option IRDecl := do
  let sigs ← signatures p entry.visible
  let ir ← CompilerGlobals.lowerBinding sigs (typesIn types entry.visible) entry.start entry.source
  return {ir with name:=entry.linked,value:=← rename entry.visible [] ir.value}

def Plan.inputTypes (p : Plan) : List (Bytes × Ty) := p.inputs.map (fun i => (i.linked,i.ir.type))

def lowerPlan (p : Plan) (files : List File) (types : List (Bytes × Ty)) : Option Program := do
  guard (files.all (fun file => CompilerGlobals.typeAcyclic file.globals))
  guard (p.globals.map Global.linked == types.map Prod.fst)
  let context := p.inputTypes ++ types
  let functions ← p.functions.mapM (lowerFn p context)
  let globals ← p.globals.mapM (lowerGlobal p context)
  guard (globals.map (fun d => (d.name,d.type)) == types)
  return ⟨functions,globals⟩

def lowerProgram (root : Id) (files : List File) (exports : List Export) (types : List (Bytes × Ty)) : Option Program := do
  let p ← plan root files exports
  guard (p.inputs.isEmpty)
  lowerPlan p files types

abbrev M := CompilerGlobals.M

def sourceType (p : Plan) (types : List (Bytes × Ty)) (names : Names) (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) : Option Ty := do
  let visible := under names (env.map Prod.fst)
  let sigs ← signatures p visible
  (← lower 1024 sigs (CompilerArrays.envTypes env ++ typesIn types visible) ctx off e).type

mutual
  def evalSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (names : Names) (env : Env) (lim : Limits) (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => CompilerGlobals.exhausted (extent off e)
    | fuel+1 =>
      let s := extent off e
      let some ty := sourceType p types names env ctx off e | CompilerGlobals.failure .numericType s
      match e with
      | .base (.name name) =>
        CompilerGlobals.lift (startNode lim s depth)
        let value ← match env.lookup name with
          | some value => pure value
          | none => do
            let some target := (under names (env.map Prod.fst)).lookup name | CompilerGlobals.failure .numericType s
            globalSource fuel p types lim s (depth+1) target
        CompilerGlobals.lift (CompilerArrays.bound lim s value)
      | .base e => CompilerGlobals.lift (CompilerArrays.evalSource 1024 env lim ctx off depth e)
      | .affine op a =>
        let sites := op.sites off (encode a).length
        CompilerGlobals.lift (startNode lim s depth)
        CompilerGlobals.lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel p types names env lim none (off+op.name.length+1) (depth+1) a
        let value ← CompilerGlobals.lift (CompilerArrays.atom s value)
        let .scalar scalar := value.value | CompilerGlobals.failure .numericType s
        CompilerGlobals.lift (readPointStrings lim (depth+1) op.strings sites.strings)
        let answer ← CompilerGlobals.lift (finishPoint lim s op scalar)
        CompilerGlobals.lift (CompilerArrays.bound lim s ⟨ty,.atom (.scalar answer)⟩)
      | .array xs =>
        CompilerGlobals.lift (startNode lim s depth)
        if xs.length > lim.maxElements then CompilerGlobals.failure .resourceLimit s else pure ()
        let vs ← (childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel p types names env lim (ctx.bind CompilerArrays.element) offset (depth+1) x)
        CompilerGlobals.lift (CompilerArrays.bound lim s ⟨ty,.array (vs.map CompilerArrays.Typed.value)⟩)
      | .index a is =>
        CompilerGlobals.lift (startNode lim s depth)
        let v ← evalSource fuel p types names env lim none off (depth+1) a
        let result ← (childOffsets (off+(encode a).length+1) is).foldlM (fun value (offset,x) => do
          let i ← evalSource fuel p types names env lim none offset (depth+1) x
          let index ← CompilerGlobals.lift (CompilerArrays.integerValue (extent offset x) i)
          CompilerGlobals.lift (CompilerArrays.select (extent offset x) value index)) v.value
        CompilerGlobals.lift (CompilerArrays.bound lim s ⟨ty,result⟩)
      | .unary op a =>
        CompilerGlobals.lift (startNode lim s depth)
        let v ← evalSource fuel p types names env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        CompilerGlobals.unary lim s ty op v
      | .binary op a b =>
        CompilerGlobals.lift (startNode lim s depth)
        let left ← evalSource fuel p types names env lim none (off+1) (depth+1) a
        if (op == .and && left.value == .atom (.scalar (.boolean false))) || (op == .or && left.value == .atom (.scalar (.boolean true))) then return left
        let right ← evalSource fuel p types names env lim none (off+1+(encode a).length+(CompilerComplex.token op).length) (depth+1) b
        CompilerGlobals.lift (CompilerArrays.binary lim s ty op left right)
      | .conditional c a b =>
        CompilerGlobals.lift (startNode lim s depth)
        let guard ← evalSource fuel p types names env lim none (off+4) (depth+1) c
        let .atom (.scalar (.boolean choice)) := guard.value | CompilerGlobals.failure .conditionType s
        CompilerGlobals.lift (emit lim (.branch s choice))
        let v ← if choice then evalSource fuel p types names env lim ctx (off+4+(encode c).length+6) (depth+1) a
          else evalSource fuel p types names env lim (ctx.or (sourceType p types names env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
        CompilerGlobals.lift (CompilerArrays.bound lim s {v with type:=ty})
      | .builtin op args =>
        CompilerGlobals.lift (startNode lim s depth)
        CompilerGlobals.lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t)) | _,_ => none
        let vs ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel p types names env lim childCtx offset (depth+1) x)
        CompilerGlobals.lift (CompilerCalls.enter lim s)
        CompilerGlobals.lift (CompilerArrays.builtin lim s ty op vs)
      | .invoke name labels args =>
        CompilerGlobals.lift (startNode lim s depth)
        CompilerGlobals.lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some sigs := signatures p (under names (env.map Prod.fst)) | CompilerGlobals.failure .numericType s
        let some sig := sigs.find? (fun f => f.name == name) | CompilerGlobals.failure .numericType s
        let some order := positions (sig.params.map Prod.fst) 0 false [] labels | CompilerGlobals.failure .numericType s
        let vs ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel p types names env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        CompilerGlobals.lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels vs | CompilerGlobals.failure .numericType s
        do
          let some target := (under names (env.map Prod.fst)).lookup name | CompilerGlobals.failure .numericType s
          callSource fuel p types lim s depth target bindings
  termination_by structural fuel

  def bodySource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (names : Names) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => CompilerGlobals.exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        CompilerGlobals.lift (CompilerCalls.tick lim ⟨off,off+7+(encode ret).length+1⟩)
        let value ← evalSource fuel p types names env lim (some result) (off+7) (depth+1) ret
        CompilerGlobals.lift (CompilerArrays.bound lim ⟨off,off+7+(encode ret).length+1⟩ {value with type:=result})
      | d::ds =>
        CompilerGlobals.lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind CompilerArrays.Annotation.type
        let value ← evalSource fuel p types names env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel p types names ((d.name,{value with type:=ctx.getD value.type})::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => CompilerGlobals.exhausted call
    | fuel+1 =>
      let some entry := p.functions.find? (fun f => f.linked == name) | CompilerGlobals.failure .numericType call
      let f := entry.source
      let some sig := f.signature | CompilerGlobals.failure .numericType call
      let originals := CompilerGlobals.group entry.file.functions entry.file.globals f.name
      let some key := originals.mapM (fun n => entry.visible.lookup n) | CompilerGlobals.failure .numericType call
      let own ← CompilerGlobals.enterGroup lim call key
        (CompilerGlobals.isRecursive entry.file.functions entry.file.globals f || f.limit.isSome)
        (CompilerGlobals.srcLimit lim depth entry.start f)
      CompilerGlobals.cleanup key own (do
        CompilerGlobals.lift (emit lim (.call call name))
        CompilerGlobals.protect lim call name (do
          let result ← bodySource fuel p types entry.visible env lim depth (entry.start+f.prefix.length) sig.result f.ret f.locals
          CompilerGlobals.lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel

  def globalSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (lim : Limits) (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => CompilerGlobals.exhausted site
    | fuel+1 => CompilerGlobals.cached name (CompilerGlobals.resolving name site (do
      let some entry := p.globals.find? (fun d => d.linked == name) | CompilerGlobals.failure .numericType site
      let d := entry.source
      let ctx := d.annotation.bind CompilerArrays.Annotation.type
      let value ← evalSource fuel p types entry.visible [] lim ctx (entry.start+d.prefix.length) depth d.value
      let some ty := types.lookup name | CompilerGlobals.failure .numericType site
      let value := {value with type:=ty}
      CompilerGlobals.lift (emit lim (.binding ⟨entry.start,entry.start+d.bytes.length⟩))
      CompilerGlobals.remember name value
      pure value))
  termination_by structural fuel
end

def sourceProgram (lim : Limits) (root : Id) (files : List File) (exports : List Export) (types : List (Bytes × Ty)) : M Typed := do
  let some p := plan root files exports | CompilerGlobals.failure .numericType ⟨0,0⟩
  let types := p.inputTypes ++ types
  let _ ← p.globals.mapM (fun d => globalSource 16384 p types lim ⟨d.start,d.start+d.source.bytes.length⟩ 0 d.linked)
  globalSource 16384 p types lim ⟨0,0⟩ 0 (ascii "result")

theorem tag_span_injective (base : Nat) (a b : Span) (equal : tagSpan base a = tagSpan base b) : a = b := by
  cases a
  cases b
  simp only [tagSpan,Span.mk.injEq] at equal ⊢
  exact ⟨Nat.add_left_cancel equal.1,Nat.add_left_cancel equal.2⟩

theorem tag_span_preserves_extent (base : Nat) (s : Span) :
    (tagSpan base s).stop - (tagSpan base s).start = s.stop - s.start := by
  simp [tagSpan,Nat.add_sub_add_left]

structure WireEvent where
  source : Bytes
  event : Event
  deriving DecidableEq

def eventSpan : Event → Span
  | .branch s _ | .binding s | .call s _ | .returned s _ | .callFailed s _ _ => s

def atSpan (s : Span) : Event → Event
  | .branch _ b => .branch s b
  | .binding _ => .binding s
  | .call _ n => .call s n
  | .returned _ n => .returned s n
  | .callFailed _ n c => .callFailed s n c

def originalSpan (files : List File) (span : Span) : Option (Bytes × Span) := do
  guard (span.start ≤ span.stop)
  let (f,index) ← files.zipIdx.find? (fun (f,index) =>
    index*stride ≤ span.start && span.stop ≤ index*stride+(f.bytes.getD []).length)
  return (f.id.hash,⟨span.start-index*stride,span.stop-index*stride⟩)

def originalEvent (files : List File) (event : Event) : Option WireEvent := do
  let (source,span) ← originalSpan files (eventSpan event)
  return ⟨source,atSpan span event⟩

def originalTrace (files : List File) (events : List Event) := events.mapM (originalEvent files)

def originalFailure (files : List File) : Option Span → Option (Option (Bytes × Span))
  | none => some none
  | some s => (originalSpan files s).map some

#print axioms tag_span_injective
#print axioms tag_span_preserves_extent

end SciCert.Language.V1.CompilerModules
