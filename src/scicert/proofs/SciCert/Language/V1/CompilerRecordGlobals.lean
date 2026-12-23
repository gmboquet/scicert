import SciCert.Language.V1.CompilerRecordFunctionExecution
import SciCert.Language.V1.CompilerGlobals

/-! Concrete nominal globals and lexical function frames. Source declaration
    order includes schemas and inputs; lazy reads are resolved separately. -/
namespace SciCert.Language.V1.CompilerRecordGlobals
open SciCert.Language.V1.CompilerNative
open CompilerRecords CompilerRecordFunctions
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
abbrev Program := CompilerRecordFunctions.Program
abbrev Input := CompilerRecordInputs.Input
abbrev Translation := CompilerRecordFunctions.Translation

inductive Row where
  | schema | input | function | binding
  deriving DecidableEq

structure Layout where
  schemas : List (Nat × Schema) := []
  inputs : List (Nat × Input) := []
  functions : List (Nat × Fn) := []
  bindings : List (Nat × Decl) := []

def locations (off : Nat) : List Row → List Schema → List Input → List Fn → List Decl → Option Layout
  | [],[],[],[],[] => some {}
  | .schema::order,s::ss,ins,fs,ds => do
    let rest ← locations (off+s.bytes.length+1) order ss ins fs ds
    return {rest with schemas:=(off,s)::rest.schemas}
  | .input::order,ss,i::ins,fs,ds => do
    let rest ← locations (off+i.bytes.length+1) order ss ins fs ds
    return {rest with inputs:=(off,i)::rest.inputs}
  | .function::order,ss,ins,f::fs,ds => do
    let rest ← locations (off+f.bytes.length+1) order ss ins fs ds
    return {rest with functions:=(off,f)::rest.functions}
  | .binding::order,ss,ins,fs,d::ds => do
    let rest ← locations (off+d.bytes.length+1) order ss ins fs ds
    return {rest with bindings:=(off,d)::rest.bindings}
  | _,_,_,_,_ => none

def bytes : List Row → List Schema → List Input → List Fn → List Decl → Option Bytes
  | [],[],[],[],[] => some []
  | .schema::order,s::ss,ins,fs,ds => do
    let rest ← bytes order ss ins fs ds
    return s.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | .input::order,ss,i::ins,fs,ds => do
    let rest ← bytes order ss ins fs ds
    return i.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | .function::order,ss,ins,f::fs,ds => do
    let rest ← bytes order ss ins fs ds
    return f.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | .binding::order,ss,ins,fs,d::ds => do
    let rest ← bytes order ss ins fs ds
    return d.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | _,_,_,_,_ => none

mutual
  def expanded (e : Expr) : Bool := match e with
    | .name _ => true
    | .base e => CompilerGlobals.arrayClosed e
    | .field a _ | .affine _ a | .unary _ a => expanded a
    | .array xs | .builtin _ xs | .invoke _ _ xs | .construct _ _ xs => expandedList xs
    | .index a xs => expanded a && expandedList xs
    | .binary _ a b => expanded a && expanded b
    | .conditional c a b => expanded c && expanded a && expanded b
  termination_by structural e
  def expandedList (xs : List Expr) : Bool := match xs with
    | [] => true | x::xs => expanded x && expandedList xs
  termination_by structural xs
end

mutual
  def refs (e : Expr) : List Bytes := match e with
    | .name n => [n]
    | .base _ => []
    | .field a _ | .affine _ a | .unary _ a => refs a
    | .array xs | .builtin _ xs | .construct _ _ xs => refsList xs
    | .invoke name _ xs => name :: refsList xs
    | .index a xs => refs a ++ refsList xs
    | .binary _ a b => refs a ++ refs b
    | .conditional c a b => refs c ++ refs a ++ refs b
  termination_by structural e
  def refsList (xs : List Expr) : List Bytes := match xs with
    | [] => [] | x::xs => refs x ++ refsList xs
  termination_by structural xs
end

def localRefs (bound : List Bytes) (ret : Expr) : List Decl → List Bytes
  | [] => (refs ret).filter (fun n => !(bound.contains n))
  | d::ds => (refs d.value).filter (fun n => !(bound.contains n)) ++ localRefs (d.name::bound) ret ds

def expandGlobal (fs : List Fn) (ds : List Decl) : Nat → Bytes → List Bytes
  | 0,_ => []
  | fuel+1,name =>
    if fs.any (fun f => f.name == name) then [name]
    else match ds.find? (fun d => d.name == name) with
      | none => []
      | some d => (refs d.value).flatMap (expandGlobal fs ds fuel)

def edges (fs : List Fn) (ds : List Decl) (f : Fn) : List Bytes :=
  (localRefs (f.params.map CompilerRecordFunctions.Param.name) f.ret f.locals).flatMap (expandGlobal fs ds (ds.length+1))

def reaches (fuel : Nat) (fs : List Fn) (ds : List Decl) (a b : Bytes) : Bool :=
  a == b || match fuel with
  | 0 => false
  | fuel+1 => (fs.find? (fun f => f.name == a)).any (fun f => (edges fs ds f).any (fun next => reaches fuel fs ds next b))
def group (fs : List Fn) (ds : List Decl) (name : Bytes) :=
  (fs.filter (fun f => reaches fs.length fs ds name f.name && reaches fs.length fs ds f.name name)).map CompilerRecordFunctions.Fn.name
def isRecursive (fs : List Fn) (ds : List Decl) (f : Fn) :=
  (edges fs ds f).any (fun next => reaches fs.length fs ds next f.name)

/-- Global value types must be resolvable without assuming a type for a direct
    value cycle. Function signatures break typing dependencies, as in the host
    checker; an execution cycle through a typed function remains a runtime error. -/
def typeReaches (fuel : Nat) (ds : List Decl) (a b : Bytes) : Bool :=
  a == b || match fuel with
  | 0 => false
  | fuel+1 => (ds.find? (fun d => d.name == a)).any
      (fun d => (refs d.value).any (fun next => typeReaches fuel ds next b))

def typeAcyclic (ds : List Decl) : Bool :=
  ds.all (fun d => (refs d.value).all (fun name => !(typeReaches ds.length ds name d.name)))

/-- Proposed global types must satisfy every source-derived declaration, not
    merely the functions which refer to them. Annotations and inferred kinds
    are compared with the complete independently lowered IR. -/
def lowerBinding (schemas : List Schema) (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (d : Decl) : Option IRDecl := do
  guard (localBindingName d.name && expanded d.value)
  let ctx ← match d.annotation with | none => some none | some a => a.type.map some
  let ir ← CompilerRecordFunctions.lower 1024 schemas sigs env ctx (off+d.prefix.length) d.value
  let inferred := ir.type
  let ty := ctx.getD inferred
  guard (CompilerRecords.compatible inferred ty && typeValid schemas ty)
  let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
  return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,ir,mark⟩

def bodyAt (schemas : List Schema) (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    guard (expanded ret)
    let ir ← CompilerRecordFunctions.lower 1024 schemas sigs env (some result) (off+7) ret
    guard (CompilerRecords.compatible ir.type result)
    return ([],⟨off,off+7+(encode ret).length+1⟩,ir)
  | d::ds => do
    let ir ← lowerBinding schemas sigs env off d
    let (rest,span,ret) ← bodyAt schemas sigs ((d.name,ir.type)::env) (off+d.bytes.length+1) result ret ds
    return (ir::rest,span,ret)

def lowerFn (schemas : List Schema) (fs : List Fn) (ds : List Decl) (sigs : List Signature) (globals : List (Bytes × Ty)) (off : Nat) (f : Fn) : Option IRFn := do
  let sig ← f.signature
  guard (sig.params.all (fun p => typeValid schemas p.2) && typeValid schemas sig.result)
  guard ((f.params.map CompilerRecordFunctions.Param.name ++ f.locals.map CompilerRecordFunctions.Decl.name).Nodup)
  guard (!(isRecursive fs ds f) || f.limit.isSome)
  let params ← paramsAt (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt schemas sigs (sig.params ++ globals) (off+f.prefix.length) sig.result f.ret f.locals
  let resultStart := off+f.head.length
  let limitStart := resultStart+f.result.bytes.length+7
  let lim := f.limit.map (fun n => (⟨limitStart,limitStart+(ascii (toString n)).length⟩,n))
  return ⟨f.name,⟨off,off+f.bytes.length⟩,params,⟨resultStart,resultStart+f.result.bytes.length⟩,f.result,sig.result,lim,locals,retSpan,ret,group fs ds f.name,isRecursive fs ds f⟩

def lowerProgram (off : Nat) (order : List Row) (schemas : List Schema) (inputs : List Input)
    (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty)) : Option Translation := do
  guard (schemasValid schemas && typeAcyclic ds && inputs.length ≤ 16 && fs.length ≤ 16 &&
    !ds.isEmpty && ds.length ≤ 32 && ds.any (fun d => d.name == ascii "result"))
  let names := schemas.map Schema.name ++ inputs.map CompilerRecordInputs.Input.name ++ fs.map CompilerRecordFunctions.Fn.name ++ ds.map CompilerRecordFunctions.Decl.name
  guard (names.Nodup && names.all moduleBindingName)
  guard (ds.map CompilerRecordFunctions.Decl.name == types.map Prod.fst)
  guard (types.all (fun (_,t) => typeValid schemas t))
  let layout ← locations off order schemas inputs fs ds
  let ss ← layout.schemas.mapM (fun (offset,s) => do
    let [ir] ← lowerSchemas offset [s] | none
    return ir)
  let ins ← layout.inputs.mapM (fun (offset,i) => do
    let [ir] ← CompilerRecordInputs.lowerInputs offset [i] | none
    return ir)
  let inputTypes ← CompilerRecordInputs.inputTypes schemas inputs
  let globals := inputTypes ++ types
  let sigs ← fs.mapM CompilerRecordFunctions.Fn.signature
  let funcs ← layout.functions.mapM (fun (offset,f) => lowerFn schemas fs ds sigs globals offset f)
  let code ← layout.bindings.mapM (fun (offset,d) => lowerBinding schemas sigs globals offset d)
  guard (code.map (fun d => (d.name,d.type)) == types)
  return ⟨ss,ins,⟨funcs,code⟩⟩

structure State where
  runtime : EvalState := {}
  globals : Env := []
  resolving : List Bytes := []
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

def cached (name : Bytes) (initializer : M Typed) : M Typed := fun st =>
  match st.globals.lookup name with
  | some value => (.ok value,st)
  | none => initializer st

def remember (name : Bytes) (value : Typed) : M _root_.Unit := fun st =>
  (.ok (),{st with globals:=(name,value)::st.globals.filter (fun p => p.1 != name)})

def resolving (name : Bytes) (s : Span) (act : M Typed) : M Typed := fun st =>
  if st.resolving.contains name then (.error ⟨.dependencyCycle,s⟩,st)
  else
    let (result,next) := act {st with resolving:=name::st.resolving}
    (result,{next with resolving:=next.resolving.filter (· != name)})

abbrev arrange := CompilerRecordFunctionExecution.arrange

def sourceType (schemas : List Schema) (types : List (Bytes × Ty)) (sigs : List Signature)
    (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) :=
  (CompilerRecordFunctions.lower 1024 schemas sigs (envTypes env ++ types) ctx off e).map CompilerRecordFunctions.IR.type

def srcLimit (schemas : List Schema) (lim : Limits) (depth : Nat) (off : Nat) (f : Fn) : M Nat := do
  let some n := f.limit | failure .resourceLimit ⟨off,off+f.bytes.length⟩
  let begin := off+f.head.length+f.result.bytes.length+7
  let s : Span := ⟨begin,begin+(ascii (toString n)).length⟩
  lift (startNode lim s (depth+1))
  let _ ← lift (CompilerRecords.bound schemas lim s (pack ⟨.atom (.scalar .integer),.atom (.scalar (.number (n : Rat)))⟩))
  return n

def irLimit (schemas : List Schema) (lim : Limits) (depth : Nat) (f : IRFn) : M Nat := do
  let some (s,n) := f.limit | failure .resourceLimit f.span
  lift (startNode lim s (depth+1))
  let _ ← lift (CompilerRecords.bound schemas lim s (pack ⟨.atom (.scalar .integer),.atom (.scalar (.number (n : Rat)))⟩))
  return n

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
  def evalSource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (env : Env) (lim : Limits)
      (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => exhausted (CompilerRecordFunctions.extent off e)
    | fuel+1 =>
      let s := CompilerRecordFunctions.extent off e
      let some ty := sourceType schemas types signatures env ctx off e | failure .numericType s
      match e with
      | .base a =>
        let answer ← lift (CompilerArrays.evalSource 1024 (baseValues env) lim (baseContext ctx) off depth a)
        lift (bound schemas lim s (pack answer))
      | .name n =>
        lift (startNode lim s depth)
        let value ← match env.lookup n with
          | some value => pure value
          | none => globalSource fuel schemas fs gs types signatures lim s (depth+1) n
        lift (bound schemas lim s value)
      | .invoke name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some sig := signatures.find? (fun f => f.name == name) | failure .numericType s
        let some order := CompilerRecords.positions (sig.params.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel schemas fs gs types signatures env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels values | failure .numericType s
        callSource fuel schemas fs gs types signatures lim s depth name bindings
      | .construct name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some schema := schemaAt schemas name | failure .numericType s
        let some fields := fieldTypes schema | failure .numericType s
        let some order := positions (fields.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
          let some (_,expected) := fields[index]? | failure .numericType s
          evalSource fuel schemas fs gs types signatures env lim (some expected) offset (depth+1) a)
        lift (CompilerCalls.enter lim s)
        lift (bound schemas lim s (← lift (assemble s name fields order values)))
      | .field a name =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs gs types signatures env lim none off (depth+1) a
        let .record owner values := value.value | failure .numericType s
        let some schema := schemaAt schemas owner | failure .numericType s
        let some index := (schema.fields.map Field.name).idxOf? name | failure .numericType s
        let some answer := values[index]? | failure .numericType s
        lift (bound schemas lim s (coerce ty ⟨ty,answer⟩))
      | .unary op a =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs gs types signatures env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        lift (unaryNode schemas lim s ty op value)
      | .binary op a b =>
        lift (startNode lim s depth)
        let l ← evalSource fuel schemas fs gs types signatures env lim none (off+1) (depth+1) a
        if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
        let r ← evalSource fuel schemas fs gs types signatures env lim none (off+1+(CompilerRecordFunctions.encode a).length+(CompilerComplex.token op).length) (depth+1) b
        lift (binaryNode schemas lim s ty op l r)
      | .conditional c a b =>
        lift (startNode lim s depth)
        let choice ← lift (booleanValue s (← evalSource fuel schemas fs gs types signatures env lim none (off+4) (depth+1) c))
        lift (emit lim (.branch s choice))
        let value ← if choice then evalSource fuel schemas fs gs types signatures env lim ctx (off+4+(CompilerRecordFunctions.encode c).length+6) (depth+1) a
          else evalSource fuel schemas fs gs types signatures env lim (ctx.or (sourceType schemas types signatures env ctx (off+4+(CompilerRecordFunctions.encode c).length+6) a)) (off+4+(CompilerRecordFunctions.encode c).length+6+(CompilerRecordFunctions.encode a).length+6) (depth+1) b
        lift (bound schemas lim s (coerce ty value))
      | .array xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let childCtx := elementContext ctx
        let values ← (CompilerRecordFunctions.childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel schemas fs gs types signatures env lim childCtx offset (depth+1) x)
        lift (arrayNode schemas lim s ty values)
      | .index a indices =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs gs types signatures env lim none off (depth+1) a
        let result ← (CompilerRecordFunctions.childOffsets (off+(CompilerRecordFunctions.encode a).length+1) indices).foldlM (fun current (offset,x) => do
          let index ← lift (baseValue (CompilerRecordFunctions.extent offset x) (← evalSource fuel schemas fs gs types signatures env lim none offset (depth+1) x))
          lift (selectValue (CompilerRecordFunctions.extent offset x) current (← lift (CompilerArrays.integerValue (CompilerRecordFunctions.extent offset x) index)))) value
        lift (bound schemas lim s (coerce ty result))
      | .builtin op args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with
          | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
          | _,_ => none
        let values ← (CompilerRecordFunctions.childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel schemas fs gs types signatures env lim childCtx offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        lift (builtinNode schemas lim s ty op values)
      | .affine op a =>
        let sites := op.sites off (CompilerRecordFunctions.encode a).length
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel schemas fs gs types signatures env lim none (off+op.name.length+1) (depth+1) a
        lift (affineNode schemas lim s ty op sites depth value)

  termination_by structural fuel
  def bodySource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩)
        let value ← evalSource fuel schemas fs gs types signatures env lim (some result) (off+7) (depth+1) ret
        lift (CompilerRecords.bound schemas lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩ (coerce result value))
      | d::ds =>
        lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind CompilerRecords.Annotation.type
        let value ← evalSource fuel schemas fs gs types signatures env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel schemas fs gs types signatures ((d.name,(coerce (ctx.getD value.type) value))::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some (off,f) := fs.find? (fun (_,f) => f.name == name) | failure .numericType call
      -- Source positions are passed by the source program runner through the
      -- source function table's original module prefix, never caller locals.
      let sourceStart := off
      let some sig := f.signature | failure .numericType call
      let originals := fs.map Prod.snd
      let key := group originals (gs.map Prod.snd) name
      let own ← enterGroup lim call key (isRecursive originals (gs.map Prod.snd) f || f.limit.isSome) (srcLimit schemas lim depth sourceStart f)
      cleanup key own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodySource fuel schemas fs gs types signatures env lim depth (sourceStart+f.prefix.length) sig.result f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
  def globalSource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (lim : Limits) (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => exhausted site
    | fuel+1 => cached name (resolving name site (do
      let some (off,d) := gs.find? (fun (_,d) => d.name == name) | failure .numericType site
      let ctx := d.annotation.bind CompilerRecords.Annotation.type
      let value ← evalSource fuel schemas fs gs types signatures [] lim ctx (off+d.prefix.length) depth d.value
      let some ty := types.lookup name | failure .numericType site
      let value := coerce ty value
      lift (emit lim (.binding ⟨off,off+d.bytes.length⟩))
      remember name value
      pure value))
  termination_by structural fuel

end

mutual
  def evalIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (gs : List IRDecl) (env : Env) (lim : Limits)
      (depth : Nat) (ir : IR) : M Typed := do
    let .node s ty op children := ir
    match fuel with
    | 0 => exhausted s
    | fuel+1 => match op,children with
      | .base a,[] =>
        let answer ← lift (CompilerArrays.evalIR 1024 (baseValues env) lim depth a)
        lift (bound schemas lim s (pack answer))
      | .name n,[] =>
        lift (startNode lim s depth)
        let value ← match env.lookup n with
          | some value => pure value
          | none => globalIR fuel schemas fs gs lim s (depth+1) n
        lift (bound schemas lim s value)
      | .invoke callee sig labels _,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs gs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels values | failure .numericType s
        callIR fuel schemas fs gs lim s depth sig.name bindings
      | .construct name callee _ _ order fields _ _,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs gs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (bound schemas lim s (← lift (assemble s name fields order values)))
      | .field _ index,[a] =>
        lift (startNode lim s depth)
        let value ← evalIR fuel schemas fs gs env lim (depth+1) a
        let .record _ values := value.value | failure .numericType s
        let some answer := values[index]? | failure .numericType s
        lift (bound schemas lim s (coerce ty ⟨ty,answer⟩))
      | .unary op,[a] =>
        lift (startNode lim s depth)
        lift (unaryNode schemas lim s ty op (← evalIR fuel schemas fs gs env lim (depth+1) a))
      | .binary op,[a,b] =>
        lift (startNode lim s depth)
        let l ← evalIR fuel schemas fs gs env lim (depth+1) a
        if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
        let r ← evalIR fuel schemas fs gs env lim (depth+1) b
        lift (binaryNode schemas lim s ty op l r)
      | .conditional,[c,a,b] =>
        lift (startNode lim s depth)
        let choice ← lift (booleanValue s (← evalIR fuel schemas fs gs env lim (depth+1) c))
        lift (emit lim (.branch s choice))
        let value ← evalIR fuel schemas fs gs env lim (depth+1) (if choice then a else b)
        lift (bound schemas lim s (coerce ty value))
      | .array,args =>
        lift (startNode lim s depth)
        if args.length > lim.maxElements then failure .resourceLimit s else pure ()
        lift (arrayNode schemas lim s ty (← args.mapM (evalIR fuel schemas fs gs env lim (depth+1))))
      | .index,a::indices =>
        lift (startNode lim s depth)
        let value ← evalIR fuel schemas fs gs env lim (depth+1) a
        let result ← indices.foldlM (fun current x => do
          let index ← lift (baseValue x.span (← evalIR fuel schemas fs gs env lim (depth+1) x))
          lift (selectValue x.span current (← lift (CompilerArrays.integerValue x.span index)))) value
        lift (bound schemas lim s (coerce ty result))
      | .builtin op callee,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs gs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (builtinNode schemas lim s ty op values)
      | .affine op sites,[a] =>
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalIR fuel schemas fs gs env lim (depth+1) a
        lift (affineNode schemas lim s ty op sites depth value)
      | _,_ => failure .numericType s

  termination_by structural fuel
  def bodyIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (gs : List IRDecl) (env : Env) (lim : Limits) (depth : Nat) (result : Ty) (retSpan : Span) (ret : IR) (locals : List IRDecl) : M Typed := do
    match fuel with
    | 0 => exhausted retSpan
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim retSpan)
        let value ← evalIR fuel schemas fs gs env lim (depth+1) ret
        lift (CompilerRecords.bound schemas lim retSpan (coerce result value))
      | d::ds =>
        lift (CompilerCalls.tick lim d.span)
        let value ← evalIR fuel schemas fs gs env lim (depth+1) d.value
        bodyIR fuel schemas fs gs ((d.name,(coerce d.type value))::env) lim depth result retSpan ret ds
  termination_by structural fuel

  def callIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (gs : List IRDecl) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some f := fs.find? (fun f => f.name == name) | failure .numericType call
      let own ← enterGroup lim call f.group (f.recursive || f.limit.isSome) (irLimit schemas lim depth f)
      cleanup f.group own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodyIR fuel schemas fs gs env lim depth f.result f.retSpan f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
  def globalIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (gs : List IRDecl) (lim : Limits) (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => exhausted site
    | fuel+1 => cached name (resolving name site (do
      let some d := gs.find? (fun d => d.name == name) | failure .numericType site
      let value ← evalIR fuel schemas fs gs [] lim depth d.value
      let value := coerce d.type value
      lift (emit lim (.binding d.span))
      remember name value
      pure value))
  termination_by structural fuel
end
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

def sourceProgram (schemas : List Schema) (lim : Limits) (off : Nat) (order : List Row)
    (inputs : List Input) (request : Env) (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty)) : M Typed := do
  let some values := CompilerRecordInputs.checkedRequest schemas lim inputs request | failure .numericType ⟨0,0⟩
  let some inputTypes := CompilerRecordInputs.inputTypes schemas inputs | failure .numericType ⟨0,0⟩
  let some layout := locations off order schemas inputs fs ds | failure .numericType ⟨off,off⟩
  let some sigs := fs.mapM CompilerRecordFunctions.Fn.signature | failure .numericType ⟨off,off⟩
  let _ ← values.mapM (fun (n,v) => remember n v)
  let _ ← layout.bindings.mapM (fun (offset,d) => globalSource 16384 schemas layout.functions layout.bindings (inputTypes ++ types) sigs lim ⟨offset,offset+d.bytes.length⟩ 0 d.name)
  globalSource 16384 schemas layout.functions layout.bindings (inputTypes ++ types) sigs lim ⟨off,off⟩ 0 (ascii "result")

def irProgram (schemas : List Schema) (lim : Limits) (inputs : List Input) (request : Env) (p : Program) : M Typed := do
  let some values := CompilerRecordInputs.checkedRequest schemas lim inputs request | failure .numericType ⟨0,0⟩
  let _ ← values.mapM (fun (n,v) => remember n v)
  let _ ← p.declarations.mapM (fun d => globalIR 16384 schemas p.functions p.declarations lim d.span 0 d.name)
  globalIR 16384 schemas p.functions p.declarations lim ⟨0,0⟩ 0 (ascii "result")

theorem cyclic_globals_never_lower (off : Nat) (order : List Row) (schemas : List Schema)
    (inputs : List Input) (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty))
    (cycle : typeAcyclic ds = false) :
    lowerProgram off order schemas inputs fs ds types = none := by
  simp [lowerProgram,cycle,guard]


#print axioms cyclic_globals_never_lower
/-- Cached reads do not invoke an arbitrary initializer or alter the trace,
    counters, recursive fuel, resolving set or any other global value. -/
theorem cached_global_never_reinitializes (name : Bytes) (value : Typed)
    (initializer : M Typed) (st : State) (found : st.globals.lookup name = some value) :
    cached name initializer st = (.ok value,st) := by simp [cached,found]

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


#print axioms cached_global_never_reinitializes
#print axioms validator_exhaustion_is_distinct
#print axioms active_group_cannot_renew

end SciCert.Language.V1.CompilerRecordGlobals
