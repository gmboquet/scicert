import SciCert.Language.V1.CompilerRecordLinking

/-! Selected original record modules lower through canonical nominal identities.
    Source execution retains each defining file's lexical namespaces. -/
namespace SciCert.Language.V1.CompilerRecordModules
open SciCert.Language.V1.CompilerNative
open CompilerRecords CompilerRecordFunctions CompilerRecordLinking
abbrev Bytes := List UInt8
abbrev Ty := CompilerRecords.Ty
abbrev Typed := CompilerRecords.Typed
abbrev Env := CompilerRecords.Env
abbrev Expr := CompilerRecordFunctions.Expr
abbrev IR := CompilerRecordFunctions.IR
abbrev Fn := CompilerRecordFunctions.Fn
abbrev Decl := CompilerRecordFunctions.Decl
abbrev IRFn := CompilerRecordFunctions.IRFn
abbrev IRDecl := CompilerRecordFunctions.IRDecl
abbrev Signature := CompilerRecordFunctions.Signature
abbrev File := CompilerRecordLinking.File
abbrev Export := CompilerRecordLinking.Export
abbrev Id := CompilerLinked.Id
abbrev Names := CompilerLinked.Names
abbrev M := CompilerRecordGlobals.M
abbrev lift := @CompilerRecordGlobals.lift
abbrev failure := @CompilerRecordGlobals.failure
abbrev exhausted := @CompilerRecordGlobals.exhausted
abbrev protect := CompilerRecordGlobals.protect
abbrev cleanup := @CompilerRecordGlobals.cleanup
abbrev enterGroup := CompilerRecordGlobals.enterGroup
abbrev arrange := CompilerRecordGlobals.arrange
abbrev cached := CompilerRecordGlobals.cached
abbrev remember := CompilerRecordGlobals.remember
abbrev resolving := CompilerRecordGlobals.resolving
abbrev Outcome := CompilerRecordGlobals.Outcome
abbrev outcome := CompilerRecordGlobals.outcome

structure Function where
  file : Nat
  source : Fn
  linked : Bytes
  start : Nat

structure Global where
  file : Nat
  source : Decl
  linked : Bytes
  start : Nat

structure Input where
  file : Nat
  source : CompilerRecordInputs.Input
  linked : Bytes
  ir : CompilerRecordInputs.IRInput

structure Plan where
  files : List File
  exports : List Export
  schemas : List Schema
  schemaIR : List IRSchema
  inputs : List Input
  functions : List Function
  globals : List Global

def typeNames (p : Plan) (file : Nat) : Names :=
  ((p.files[file]?).map (fun f => visibleNames p.exports f true)).getD []
def valueNames (p : Plan) (file : Nat) : Names :=
  ((p.files[file]?).map (fun f => visibleNames p.exports f false)).getD []

def selectedPlan (root : Id) (files : List File) (exports : List Export) : Option Plan := do
  let _ ← CompilerRecordLinking.plan root files exports
  let mut schemas := []
  let mut schemaIR := []
  let mut inputs := []
  let mut functions := []
  let mut globals := []
  for (file,index) in files.zipIdx do
    let tn := visibleNames exports file true
    let located ← CompilerRecordGlobals.locations file.prefix.length file.order file.schemas file.inputs file.functions file.globals
    let base := index*CompilerModules.stride
    for (off,s) in located.schemas do
      if (selected exports file.id s.name).isNone then continue
      let canonical ← canonicalSchema tn s
      schemas := schemas ++ [canonical]
      let [original] ← lowerSchemas (base+off) [s] | none
      let fields ← original.fields.mapM (fun f => do return {f with type:=← annotationType tn f.annotation})
      schemaIR := schemaIR ++ [{original with name:=canonical.name,fields:=fields,result:=.record canonical.name}]
    for (off,i) in located.inputs do
      if (selected exports file.id i.name).isNone then continue
      let adopted ← selected exports file.id i.name
      let ty ← annotationType tn i.annotation
      let [original] ← CompilerRecordInputs.lowerInputs (base+off) [i] | none
      inputs := inputs ++ [⟨index,i,adopted.linked,{original with name:=adopted.linked,type:=ty}⟩]
    for (off,f) in located.functions do
      if (selected exports file.id f.name).isNone then continue
      let adopted ← selected exports file.id f.name
      functions := functions ++ [⟨index,f,adopted.linked,base+off⟩]
    for (off,d) in located.bindings do
      if (selected exports file.id d.name).isNone then continue
      let adopted ← selected exports file.id d.name
      globals := globals ++ [⟨index,d,adopted.linked,base+off⟩]
  guard (schemasValid schemas && inputs.length ≤ 16 && functions.length ≤ 16 && globals.length ≤ 32)
  return ⟨files,exports,schemas,schemaIR,inputs,functions,globals⟩

def signatures (p : Plan) (names : Names) : Option (List Signature) :=
  (names.filterMap (fun (name,target) => (p.functions.find? (fun f => f.linked == target)).map (fun f => (name,f)))).mapM
    (fun (name,f) => CompilerRecordLinking.signature (typeNames p f.file) name f.source)

def typesIn (types : List (Bytes × Ty)) (names : Names) := CompilerLinked.localEnv names types

def lowerBinding (p : Plan) (file : Nat) (types : List (Bytes × Ty)) (locals : List (Bytes × Ty))
    (off : Nat) (d : Decl) : Option IRDecl := do
  guard (localBindingName d.name && CompilerRecordGlobals.expanded d.value)
  let names := valueNames p file
  let visible := CompilerModules.under names (locals.map Prod.fst)
  let sigs ← signatures p visible
  let ctx ← match d.annotation with | none => some none | some a => (annotationType (typeNames p file) a).map some
  let ir ← CompilerRecordLinking.lower 1024 p.schemas (typeNames p file) sigs (locals ++ typesIn types visible) ctx (off+d.prefix.length) d.value
  let ty := ctx.getD (CompilerRecordFunctions.IR.type ir)
  guard (compatible (CompilerRecordFunctions.IR.type ir) ty && typeValid p.schemas ty)
  let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
  return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,← CompilerRecordLinking.rename names (locals.map Prod.fst) ir,mark⟩

def bodyAt (p : Plan) (file : Nat) (types : List (Bytes × Ty)) (locals : List (Bytes × Ty))
    (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    guard (CompilerRecordGlobals.expanded ret)
    let names := valueNames p file
    let visible := CompilerModules.under names (locals.map Prod.fst)
    let sigs ← signatures p visible
    let ir ← CompilerRecordLinking.lower 1024 p.schemas (typeNames p file) sigs (locals ++ typesIn types visible) (some result) (off+7) ret
    guard (compatible (CompilerRecordFunctions.IR.type ir) result)
    return ([],⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩,← CompilerRecordLinking.rename names (locals.map Prod.fst) ir)
  | d::ds => do
    let ir ← lowerBinding p file types locals off d
    let (rest,span,ret) ← bodyAt p file types ((d.name,ir.type)::locals) (off+d.bytes.length+1) result ret ds
    return (ir::rest,span,ret)

def paramsAt (names : Names) (off : Nat) : List CompilerRecordFunctions.Param → Option (List CompilerRecordFunctions.IRParam)
  | [] => some []
  | p::ps => do
    let ty ← annotationType names p.annotation
    let stop := off+p.bytes.length
    return ⟨p.name,⟨off,stop⟩,⟨off+p.name.length+2,stop⟩,p.annotation,ty⟩::(← paramsAt names (stop+2) ps)

def lowerFn (p : Plan) (types : List (Bytes × Ty)) (entry : Function) : Option IRFn := do
  let f := entry.source
  let file ← p.files[entry.file]?
  let sig ← CompilerRecordLinking.signature (typeNames p entry.file) entry.linked f
  guard ((f.params.map CompilerRecordFunctions.Param.name ++ f.locals.map CompilerRecordFunctions.Decl.name).Nodup)
  let recursive := CompilerRecordGlobals.isRecursive file.functions file.globals f
  guard (!recursive || f.limit.isSome)
  let off := entry.start
  let params ← paramsAt (typeNames p entry.file) (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt p entry.file types sig.params (off+f.prefix.length) sig.result f.ret f.locals
  let resultStart := off+f.head.length
  let limitStart := resultStart+f.result.bytes.length+7
  let lim := f.limit.map (fun n => (⟨limitStart,limitStart+(ascii (toString n)).length⟩,n))
  let group ← (CompilerRecordGlobals.group file.functions file.globals f.name).mapM (fun n => (valueNames p entry.file).lookup n)
  return ⟨entry.linked,⟨off,off+f.bytes.length⟩,params,⟨resultStart,resultStart+f.result.bytes.length⟩,f.result,sig.result,lim,locals,retSpan,ret,group,recursive⟩

structure Translation where
  schemas : List IRSchema
  inputs : List CompilerRecordInputs.IRInput
  program : CompilerRecordFunctions.Program
  deriving DecidableEq

def lowerPlan (p : Plan) (types : List (Bytes × Ty)) : Option Translation := do
  guard (p.files.all (fun f => CompilerRecordGlobals.typeAcyclic f.globals))
  guard (p.globals.map Global.linked == types.map Prod.fst && types.all (fun (_,t) => typeValid p.schemas t))
  let context := p.inputs.map (fun i => (i.linked,i.ir.type)) ++ types
  let fs ← p.functions.mapM (lowerFn p context)
  let ds ← p.globals.mapM (fun e => do
    let ir ← lowerBinding p e.file context [] e.start e.source
    return {ir with name:=e.linked})
  guard (ds.map (fun d => (d.name,d.type)) == types)
  return ⟨p.schemaIR,p.inputs.map Input.ir,⟨fs,ds⟩⟩

def lowerProgram (root : Id) (files : List File) (exports : List Export) (types : List (Bytes × Ty)) : Option Translation := do
  lowerPlan (← selectedPlan root files exports) types

/-- Source lookup uses the defining file's namespace. Linked type identities do
    not alter the spelling or length of any original expression. -/
def sourceType (p : Plan) (types : List (Bytes × Ty)) (file : Nat)
    (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) : Option Ty := do
  let visible := CompilerModules.under (valueNames p file) (env.map Prod.fst)
  let sigs ← signatures p visible
  (CompilerRecordLinking.lower 1024 p.schemas (typeNames p file) sigs
    (envTypes env ++ typesIn types visible) ctx off e).map CompilerRecordFunctions.IR.type

def recursionGroup (p : Plan) (entry : Function) : Option (List Bytes × Bool) := do
  let file ← p.files[entry.file]?
  let key ← (CompilerRecordGlobals.group file.functions file.globals entry.source.name).mapM
    (fun name => (valueNames p entry.file).lookup name)
  return (key,CompilerRecordGlobals.isRecursive file.functions file.globals entry.source || entry.source.limit.isSome)
mutual
  def evalSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (file : Nat) (env : Env) (lim : Limits)
      (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => exhausted (CompilerRecordFunctions.extent off e)
    | fuel+1 =>
      let s := CompilerRecordFunctions.extent off e
      let some ty := sourceType p types file env ctx off e | failure .numericType s
      match e with
      | .base a =>
        let answer ← lift (CompilerArrays.evalSource 1024 (baseValues env) lim (baseContext ctx) off depth a)
        lift (bound p.schemas lim s (pack answer))
      | .name n =>
        lift (startNode lim s depth)
        let value ← match env.lookup n with
          | some value => pure value
          | none => do
            let some target := CompilerRecordLinking.valueName (valueNames p file) (env.map Prod.fst) n | failure .numericType s
            globalSource fuel p types lim s (depth+1) target
        lift (bound p.schemas lim s value)
      | .invoke name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let visible := CompilerModules.under (valueNames p file) (env.map Prod.fst)
        let some sigs := signatures p visible | failure .numericType s
        let some sig := sigs.find? (fun f => f.name == name) | failure .numericType s
        let some order := CompilerRecords.positions (sig.params.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel p types file env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels values | failure .numericType s
        let some target := visible.lookup name | failure .numericType s
        callSource fuel p types lim s depth target bindings
      | .construct name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some canonical := (typeNames p file).lookup name | failure .numericType s
        let some schema := schemaAt p.schemas canonical | failure .numericType s
        let some fields := fieldTypes schema | failure .numericType s
        let some order := positions (fields.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
          let some (_,expected) := fields[index]? | failure .numericType s
          evalSource fuel p types file env lim (some expected) offset (depth+1) a)
        lift (CompilerCalls.enter lim s)
        lift (bound p.schemas lim s (← lift (assemble s canonical fields order values)))
      | .field a name =>
        lift (startNode lim s depth)
        let value ← evalSource fuel p types file env lim none off (depth+1) a
        let .record owner values := value.value | failure .numericType s
        let some schema := schemaAt p.schemas owner | failure .numericType s
        let some index := (schema.fields.map Field.name).idxOf? name | failure .numericType s
        let some answer := values[index]? | failure .numericType s
        lift (bound p.schemas lim s (coerce ty ⟨ty,answer⟩))
      | .unary op a =>
        lift (startNode lim s depth)
        let value ← evalSource fuel p types file env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        lift (unaryNode p.schemas lim s ty op value)
      | .binary op a b =>
        lift (startNode lim s depth)
        let l ← evalSource fuel p types file env lim none (off+1) (depth+1) a
        if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
        let r ← evalSource fuel p types file env lim none (off+1+(CompilerRecordFunctions.encode a).length+(CompilerComplex.token op).length) (depth+1) b
        lift (binaryNode p.schemas lim s ty op l r)
      | .conditional c a b =>
        lift (startNode lim s depth)
        let choice ← lift (booleanValue s (← evalSource fuel p types file env lim none (off+4) (depth+1) c))
        lift (emit lim (.branch s choice))
        let value ← if choice then evalSource fuel p types file env lim ctx (off+4+(CompilerRecordFunctions.encode c).length+6) (depth+1) a
          else evalSource fuel p types file env lim (ctx.or (sourceType p types file env ctx (off+4+(CompilerRecordFunctions.encode c).length+6) a)) (off+4+(CompilerRecordFunctions.encode c).length+6+(CompilerRecordFunctions.encode a).length+6) (depth+1) b
        lift (bound p.schemas lim s (coerce ty value))
      | .array xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let childCtx := elementContext ctx
        let values ← (CompilerRecordFunctions.childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel p types file env lim childCtx offset (depth+1) x)
        lift (arrayNode p.schemas lim s ty values)
      | .index a indices =>
        lift (startNode lim s depth)
        let value ← evalSource fuel p types file env lim none off (depth+1) a
        let result ← (CompilerRecordFunctions.childOffsets (off+(CompilerRecordFunctions.encode a).length+1) indices).foldlM (fun current (offset,x) => do
          let index ← lift (baseValue (CompilerRecordFunctions.extent offset x) (← evalSource fuel p types file env lim none offset (depth+1) x))
          lift (selectValue (CompilerRecordFunctions.extent offset x) current (← lift (CompilerArrays.integerValue (CompilerRecordFunctions.extent offset x) index)))) value
        lift (bound p.schemas lim s (coerce ty result))
      | .builtin op args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with
          | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
          | _,_ => none
        let values ← (CompilerRecordFunctions.childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel p types file env lim childCtx offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        lift (builtinNode p.schemas lim s ty op values)
      | .affine op a =>
        let sites := op.sites off (CompilerRecordFunctions.encode a).length
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel p types file env lim none (off+op.name.length+1) (depth+1) a
        lift (affineNode p.schemas lim s ty op sites depth value)

  termination_by structural fuel
  def bodySource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (file : Nat) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩)
        let value ← evalSource fuel p types file env lim (some result) (off+7) (depth+1) ret
        lift (CompilerRecords.bound p.schemas lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩ (coerce result value))
      | d::ds =>
        lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind (annotationType (typeNames p file))
        let value ← evalSource fuel p types file env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel p types file ((d.name,(coerce (ctx.getD value.type) value))::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (lim : Limits)
      (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some entry := p.functions.find? (fun f => f.linked == name) | failure .numericType call
      let f := entry.source
      let some sig := CompilerRecordLinking.signature (typeNames p entry.file) name f | failure .numericType call
      let some (key,limited) := recursionGroup p entry | failure .numericType call
      let own ← enterGroup lim call key limited (CompilerRecordGlobals.srcLimit p.schemas lim depth entry.start f)
      cleanup key own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodySource fuel p types entry.file env lim depth (entry.start+f.prefix.length) sig.result f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
  def globalSource (fuel : Nat) (p : Plan) (types : List (Bytes × Ty)) (lim : Limits)
      (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => exhausted site
    | fuel+1 => cached name (resolving name site (do
      let some entry := p.globals.find? (fun d => d.linked == name) | failure .numericType site
      let d := entry.source
      let ctx := d.annotation.bind (annotationType (typeNames p entry.file))
      let value ← evalSource fuel p types entry.file [] lim ctx (entry.start+d.prefix.length) depth d.value
      let some ty := types.lookup name | failure .numericType site
      let value := coerce ty value
      lift (emit lim (.binding ⟨entry.start,entry.start+d.bytes.length⟩))
      remember name value
      pure value))
  termination_by structural fuel
end

/-- These declarations describe the canonical request environment only. The
    original qualified annotations and their spans remain in `Input.source`
    and `Input.ir`; a public original-JSON adapter is a separate obligation. -/
def requestInputs (p : Plan) : Option (List CompilerRecordInputs.Input) :=
  p.inputs.mapM (fun i => do
    return ⟨i.linked,← canonicalAnnotation (typeNames p i.file) i.source.annotation⟩)

def sourceProgram (p : Plan) (types : List (Bytes × Ty)) (lim : Limits) (request : Env) : M Typed := do
  let some inputs := requestInputs p | failure .numericType ⟨0,0⟩
  let some values := CompilerRecordInputs.checkedRequest p.schemas lim inputs request | failure .numericType ⟨0,0⟩
  let allTypes := p.inputs.map (fun i => (i.linked,i.ir.type)) ++ types
  let _ ← values.mapM (fun (n,v) => remember n v)
  let _ ← p.globals.mapM (fun e => globalSource 16384 p allTypes lim ⟨e.start,e.start+e.source.bytes.length⟩ 0 e.linked)
  globalSource 16384 p allTypes lim ⟨0,0⟩ 0 (ascii "result")

def sourceExecution (root : Id) (files : List File) (exports : List Export)
    (types : List (Bytes × Ty)) (lim : Limits) (request : Env) : Option Outcome := do
  let p ← selectedPlan root files exports
  let _ ← lowerPlan p types
  return outcome (sourceProgram p types lim request)

def irExecution (root : Id) (files : List File) (exports : List Export)
    (types : List (Bytes × Ty)) (lim : Limits) (request : Env) (target : Translation) : Option Outcome := do
  let p ← selectedPlan root files exports
  guard ((← lowerPlan p types) == target)
  let inputs ← requestInputs p
  return outcome (CompilerRecordGlobals.irProgram p.schemas lim inputs request target.program)

/-- No selected source plan means no source execution can be admitted. -/
theorem unselected_modules_do_not_execute (root : Id) (files : List File) (exports : List Export)
    (types : List (Bytes × Ty)) (lim : Limits) (request : Env)
    (missing : selectedPlan root files exports = none) :
    sourceExecution root files exports types lim request = none := by
  simp [sourceExecution,missing]

#print axioms unselected_modules_do_not_execute
end SciCert.Language.V1.CompilerRecordModules
