import SciCert.Language.V1.CompilerFunctions

/-! Source-bound lexical globals and lazy module initialization. Global reads
    have a shared cache; function frames contain only parameters and locals.
    Names inside strict, conditional and short-circuit expressions are evaluated
    at their actual read sites. Unused branches never force a global. -/
namespace SciCert.Language.V1.CompilerGlobals
open SciCert.Language.V1.CompilerNative
open CompilerFunctions

abbrev Bytes := CompilerFunctions.Bytes
abbrev Ty := CompilerFunctions.Ty
abbrev Typed := CompilerFunctions.Typed
abbrev Env := CompilerFunctions.Env
abbrev Expr := CompilerFunctions.Expr
abbrev IR := CompilerFunctions.IR
abbrev IRDecl := CompilerFunctions.IRDecl

/-- Neither a source row nor a declaration may be dropped or duplicated. -/
def locations (off : Nat) : List Bool → List Fn → List Decl → Option (List (Nat × Fn) × List (Nat × Decl))
  | [],[],[] => some ([],[])
  | true::order,f::fs,ds => do
    let (funcs,globals) ← locations (off+f.bytes.length+1) order fs ds
    return ((off,f)::funcs,globals)
  | false::order,fs,d::ds => do
    let (funcs,globals) ← locations (off+d.bytes.length+1) order fs ds
    return (funcs,(off,d)::globals)
  | _,_,_ => none

def bytes : List Bool → List Fn → List Decl → Option Bytes
  | [],[],[] => some []
  | true::order,f::fs,ds => do
    let rest ← bytes order fs ds
    return f.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | false::order,fs,d::ds => do
    let rest ← bytes order fs ds
    return d.bytes ++ (if rest.isEmpty then [] else [10] ++ rest)
  | _,_,_ => none

/-- Closed delegated subtrees cannot hide a global read from the lazy semantics. -/
def nativeClosed : CompilerNative.Expr → Bool
  | .name _ => false
  | .number _ | .boolean _ | .quantity _ _ => true
  | .affine _ a | .unary _ a => nativeClosed a
  | .binary _ a b => nativeClosed a && nativeClosed b
  | .conditional c a b => nativeClosed c && nativeClosed a && nativeClosed b

def complexClosed : CompilerComplex.Expr → Bool
  | .base e => nativeClosed e
  | .name _ => false
  | .unary _ a | .builtin1 _ a => complexClosed a
  | .binary _ a b | .builtin2 _ a b => complexClosed a && complexClosed b
  | .conditional c a b => complexClosed c && complexClosed a && complexClosed b

mutual
  def arrayClosed (e : CompilerArrays.Expr) : Bool := match e with
    | .base e => complexClosed e
    | .name _ => false
    | .array xs | .builtin _ xs => arrayListClosed xs
    | .index a xs => arrayClosed a && arrayListClosed xs
    | .unary _ a => arrayClosed a
    | .binary _ a b => arrayClosed a && arrayClosed b
    | .conditional c a b => arrayClosed c && arrayClosed a && arrayClosed b
  termination_by structural e
  def arrayListClosed (xs : List CompilerArrays.Expr) : Bool := match xs with
    | [] => true | x::xs => arrayClosed x && arrayListClosed xs
  termination_by structural xs
end

mutual
  def expanded (e : Expr) : Bool := match e with
    | .base (.name _) => true
    | .base e => arrayClosed e
    | .affine _ a | .unary _ a => expanded a
    | .array xs | .builtin _ xs | .invoke _ _ xs => expandedList xs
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
    | .base (.name n) => [n]
    | .base _ => []
    | .affine _ a | .unary _ a => refs a
    | .array xs | .builtin _ xs => refsList xs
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
  (localRefs (f.params.map Param.name) f.ret f.locals).flatMap (expandGlobal fs ds (ds.length+1))

def reaches (fuel : Nat) (fs : List Fn) (ds : List Decl) (a b : Bytes) : Bool :=
  a == b || match fuel with
  | 0 => false
  | fuel+1 => (fs.find? (fun f => f.name == a)).any (fun f => (edges fs ds f).any (fun next => reaches fuel fs ds next b))
def group (fs : List Fn) (ds : List Decl) (name : Bytes) :=
  (fs.filter (fun f => reaches fs.length fs ds name f.name && reaches fs.length fs ds f.name name)).map Fn.name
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
def lowerBinding (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (d : Decl) : Option IRDecl := do
  guard (localBindingName d.name && expanded d.value)
  let ctx ← match d.annotation with | none => some none | some a => a.type.map some
  let ir ← lower 1024 sigs env ctx (off+d.prefix.length) d.value
  let inferred ← ir.type
  let ty := ctx.getD inferred
  guard (CompilerArrays.compatible inferred ty)
  let mark := d.annotation.map (fun a => (⟨off+4+d.name.length+2,off+4+d.name.length+2+a.bytes.length⟩,a,ty))
  return ⟨d.name,⟨off,off+d.bytes.length⟩,ty,ir,mark⟩

def bodyAt (sigs : List Signature) (env : List (Bytes × Ty)) (off : Nat) (result : Ty) (ret : Expr) : List Decl → Option (List IRDecl × Span × IR)
  | [] => do
    guard (expanded ret)
    let ir ← lower 1024 sigs env (some result) (off+7) ret
    guard (CompilerArrays.compatible (← ir.type) result)
    return ([],⟨off,off+7+(encode ret).length+1⟩,ir)
  | d::ds => do
    let ir ← lowerBinding sigs env off d
    let (rest,span,ret) ← bodyAt sigs ((d.name,ir.type)::env) (off+d.bytes.length+1) result ret ds
    return (ir::rest,span,ret)

def lowerFn (fs : List Fn) (ds : List Decl) (sigs : List Signature) (globals : List (Bytes × Ty)) (off : Nat) (f : Fn) : Option IRFn := do
  let sig ← f.signature
  guard ((f.params.map Param.name ++ f.locals.map Decl.name).Nodup)
  guard (!(isRecursive fs ds f) || f.limit.isSome)
  let params ← paramsAt (off+3+f.name.length+1) f.params
  let (locals,retSpan,ret) ← bodyAt sigs (sig.params ++ globals) (off+f.prefix.length) sig.result f.ret f.locals
  let resultStart := off+f.head.length
  let limitStart := resultStart+f.result.bytes.length+7
  let lim := f.limit.map (fun n => (⟨limitStart,limitStart+(ascii (toString n)).length⟩,n))
  return ⟨f.name,⟨off,off+f.bytes.length⟩,params,⟨resultStart,resultStart+f.result.bytes.length⟩,f.result,sig.result,lim,locals,retSpan,ret,group fs ds f.name,isRecursive fs ds f⟩

def lowerProgram (off : Nat) (order : List Bool) (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty)) : Option Program := do
  guard (typeAcyclic ds)
  guard (!ds.isEmpty && fs.length+ds.length ≤ 32)
  guard ((fs.map Fn.name ++ ds.map Decl.name).Nodup)
  guard ((fs.map Fn.name ++ ds.map Decl.name).all moduleBindingName)
  guard (ds.map Decl.name == types.map Prod.fst)
  let (sourceFns,sourceGlobals) ← locations off order fs ds
  let sigs ← fs.mapM Fn.signature
  let funcs ← sourceFns.mapM (fun (offset,f) => lowerFn fs ds sigs types offset f)
  let globals ← sourceGlobals.mapM (fun (offset,d) => lowerBinding sigs types offset d)
  guard (globals.map (fun d => (d.name,d.type)) == types)
  return ⟨funcs,globals⟩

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

def sourceType (types : List (Bytes × Ty)) (signatures : List Signature) (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) :=
  (lower 1024 signatures (CompilerArrays.envTypes env ++ types) ctx off e).bind IR.type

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
  def evalSource (fuel : Nat) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (env : Env) (lim : Limits) (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => exhausted (extent off e)
    | fuel+1 =>
      let s := extent off e
      let some ty := sourceType types signatures env ctx off e | failure .numericType s
      match e with
      | .base (.name name) =>
        lift (startNode lim s depth)
        let value ← match env.lookup name with
          | some value => pure value
          | none => globalSource fuel fs gs types signatures lim s (depth+1) name
        lift (CompilerArrays.bound lim s value)
      | .base e => lift (CompilerArrays.evalSource 1024 env lim ctx off depth e)
      | .affine op a =>
        let sites := op.sites off (encode a).length
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel fs gs types signatures env lim none (off+op.name.length+1) (depth+1) a
        let value ← lift (CompilerArrays.atom s value)
        let .scalar scalar := value.value | failure .numericType s
        lift (readPointStrings lim (depth+1) op.strings sites.strings)
        let answer ← lift (finishPoint lim s op scalar)
        lift (CompilerArrays.bound lim s ⟨ty,.atom (.scalar answer)⟩)
      | .array xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let vs ← (childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel fs gs types signatures env lim (ctx.bind CompilerArrays.element) offset (depth+1) x)
        lift (CompilerArrays.bound lim s ⟨ty,.array (vs.map CompilerArrays.Typed.value)⟩)
      | .index a is =>
        lift (startNode lim s depth)
        let v ← evalSource fuel fs gs types signatures env lim none off (depth+1) a
        let result ← (childOffsets (off+(encode a).length+1) is).foldlM (fun value (offset,x) => do
          let i ← evalSource fuel fs gs types signatures env lim none offset (depth+1) x
          let index ← lift (CompilerArrays.integerValue (extent offset x) i)
          lift (CompilerArrays.select (extent offset x) value index)) v.value
        lift (CompilerArrays.bound lim s ⟨ty,result⟩)
      | .unary op a =>
        lift (startNode lim s depth)
        let v ← evalSource fuel fs gs types signatures env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        unary lim s ty op v
      | .binary op a b =>
        lift (startNode lim s depth)
        let left ← evalSource fuel fs gs types signatures env lim none (off+1) (depth+1) a
        if (op == .and && left.value == .atom (.scalar (.boolean false))) || (op == .or && left.value == .atom (.scalar (.boolean true))) then return left
        let right ← evalSource fuel fs gs types signatures env lim none (off+1+(encode a).length+(CompilerComplex.token op).length) (depth+1) b
        lift (CompilerArrays.binary lim s ty op left right)
      | .conditional c a b =>
        lift (startNode lim s depth)
        let guard ← evalSource fuel fs gs types signatures env lim none (off+4) (depth+1) c
        let .atom (.scalar (.boolean choice)) := guard.value | failure .conditionType s
        lift (emit lim (.branch s choice))
        let v ← if choice then evalSource fuel fs gs types signatures env lim ctx (off+4+(encode c).length+6) (depth+1) a
          else evalSource fuel fs gs types signatures env lim (ctx.or (sourceType types signatures env ctx (off+4+(encode c).length+6) a)) (off+4+(encode c).length+6+(encode a).length+6) (depth+1) b
        lift (CompilerArrays.bound lim s {v with type:=ty})
      | .builtin op args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with | .complex .make,some (.atom (.complex t)) => some (.atom (.scalar t)) | _,_ => none
        let vs ← (childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel fs gs types signatures env lim childCtx offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        lift (CompilerArrays.builtin lim s ty op vs)
      | .invoke name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some sig := signatures.find? (fun f => f.name == name) | failure .numericType s
        let some order := positions (sig.params.map Prod.fst) 0 false [] labels | failure .numericType s
        let vs ← ((argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel fs gs types signatures env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels vs | failure .numericType s
        callSource fuel fs gs types signatures lim s depth name bindings
  termination_by structural fuel

  def bodySource (fuel : Nat) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim ⟨off,off+7+(encode ret).length+1⟩)
        let value ← evalSource fuel fs gs types signatures env lim (some result) (off+7) (depth+1) ret
        lift (CompilerArrays.bound lim ⟨off,off+7+(encode ret).length+1⟩ {value with type:=result})
      | d::ds =>
        lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind CompilerArrays.Annotation.type
        let value ← evalSource fuel fs gs types signatures env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel fs gs types signatures ((d.name,{value with type:=ctx.getD value.type})::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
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
      let own ← enterGroup lim call key (isRecursive originals (gs.map Prod.snd) f || f.limit.isSome) (srcLimit lim depth sourceStart f)
      cleanup key own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodySource fuel fs gs types signatures env lim depth (sourceStart+f.prefix.length) sig.result f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel

  def globalSource (fuel : Nat) (fs : List (Nat × Fn)) (gs : List (Nat × Decl)) (types : List (Bytes × Ty)) (signatures : List Signature) (lim : Limits) (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => exhausted site
    | fuel+1 => cached name (resolving name site (do
      let some (off,d) := gs.find? (fun (_,d) => d.name == name) | failure .numericType site
      let ctx := d.annotation.bind CompilerArrays.Annotation.type
      let value ← evalSource fuel fs gs types signatures [] lim ctx (off+d.prefix.length) depth d.value
      let some ty := types.lookup name | failure .numericType site
      let value := {value with type:=ty}
      lift (emit lim (.binding ⟨off,off+d.bytes.length⟩))
      remember name value
      pure value))
  termination_by structural fuel

end

mutual
  def evalIR (fuel : Nat) (fs : List IRFn) (gs : List IRDecl) (env : Env) (lim : Limits) (depth : Nat) (ir : IR) : M Typed := do
    match fuel with
    | 0 => exhausted ir.span
    | fuel+1 =>
      let s := ir.span
      let some ty := ir.type | failure .numericType s
      match ir with
      | .base (.name _ _ name) =>
        lift (startNode lim s depth)
        let value ← match env.lookup name with
          | some value => pure value
          | none => globalIR fuel fs gs lim s (depth+1) name
        lift (CompilerArrays.bound lim s value)
      | .base ir => lift (CompilerArrays.evalIR 1024 env lim depth ir)
      | .affine _ _ op sites arg =>
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalIR fuel fs gs env lim (depth+1) arg
        let value ← lift (CompilerArrays.atom s value)
        let .scalar scalar := value.value | failure .numericType s
        lift (readPointStrings lim (depth+1) op.strings sites.strings)
        let answer ← lift (finishPoint lim s op scalar)
        lift (CompilerArrays.bound lim s ⟨ty,.atom (.scalar answer)⟩)
      | .array _ _ xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let vs ← xs.mapM (evalIR fuel fs gs env lim (depth+1))
        lift (CompilerArrays.bound lim s ⟨ty,.array (vs.map CompilerArrays.Typed.value)⟩)
      | .index _ _ a is =>
        lift (startNode lim s depth)
        let v ← evalIR fuel fs gs env lim (depth+1) a
        let result ← is.foldlM (fun value x => do
          let i ← evalIR fuel fs gs env lim (depth+1) x
          let index ← lift (CompilerArrays.integerValue x.span i)
          lift (CompilerArrays.select x.span value index)) v.value
        lift (CompilerArrays.bound lim s ⟨ty,result⟩)
      | .unary _ _ op a =>
        lift (startNode lim s depth)
        unary lim s ty op (← evalIR fuel fs gs env lim (depth+1) a)
      | .binary _ _ op a b =>
        lift (startNode lim s depth)
        let left ← evalIR fuel fs gs env lim (depth+1) a
        if (op == .and && left.value == .atom (.scalar (.boolean false))) || (op == .or && left.value == .atom (.scalar (.boolean true))) then return left
        let right ← evalIR fuel fs gs env lim (depth+1) b
        lift (CompilerArrays.binary lim s ty op left right)
      | .conditional _ _ c a b =>
        lift (startNode lim s depth)
        let guard ← evalIR fuel fs gs env lim (depth+1) c
        let .atom (.scalar (.boolean choice)) := guard.value | failure .conditionType s
        lift (emit lim (.branch s choice))
        let v ← if choice then evalIR fuel fs gs env lim (depth+1) a else evalIR fuel fs gs env lim (depth+1) b
        lift (CompilerArrays.bound lim s {v with type:=ty})
      | .builtin _ _ callee op args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let vs ← args.mapM (evalIR fuel fs gs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (CompilerArrays.builtin lim s ty op vs)
      | .invoke _ _ callee sig labels _ args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let vs ← args.mapM (evalIR fuel fs gs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels vs | failure .numericType s
        callIR fuel fs gs lim s depth sig.name bindings
  termination_by structural fuel

  def bodyIR (fuel : Nat) (fs : List IRFn) (gs : List IRDecl) (env : Env) (lim : Limits) (depth : Nat) (result : Ty) (retSpan : Span) (ret : IR) (locals : List IRDecl) : M Typed := do
    match fuel with
    | 0 => exhausted retSpan
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim retSpan)
        let value ← evalIR fuel fs gs env lim (depth+1) ret
        lift (CompilerArrays.bound lim retSpan {value with type:=result})
      | d::ds =>
        lift (CompilerCalls.tick lim d.span)
        let value ← evalIR fuel fs gs env lim (depth+1) d.value
        bodyIR fuel fs gs ((d.name,{value with type:=d.type})::env) lim depth result retSpan ret ds
  termination_by structural fuel

  def callIR (fuel : Nat) (fs : List IRFn) (gs : List IRDecl) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some f := fs.find? (fun f => f.name == name) | failure .numericType call
      let own ← enterGroup lim call f.group (f.recursive || f.limit.isSome) (irLimit lim depth f)
      cleanup f.group own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodyIR fuel fs gs env lim depth f.result f.retSpan f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel

  def globalIR (fuel : Nat) (fs : List IRFn) (gs : List IRDecl) (lim : Limits) (site : Span) (depth : Nat) (name : Bytes) : M Typed := do
    match fuel with
    | 0 => exhausted site
    | fuel+1 => cached name (resolving name site (do
      let some d := gs.find? (fun d => d.name == name) | failure .numericType site
      let value ← evalIR fuel fs gs [] lim depth d.value
      let value := {value with type:=d.type}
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

def sourceProgram (lim : Limits) (off : Nat) (order : List Bool) (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty)) : M Typed := do
  let some (funcs,globals) := locations off order fs ds | failure .numericType ⟨off,off⟩
  let some sigs := fs.mapM Fn.signature | failure .numericType ⟨off,off⟩
  let _ ← globals.mapM (fun (offset,d) => globalSource 16384 funcs globals types sigs lim ⟨offset,offset+d.bytes.length⟩ 0 d.name)
  globalSource 16384 funcs globals types sigs lim ⟨off,off⟩ 0 (ascii "result")

def irProgram (lim : Limits) (p : Program) : M Typed := do
  let _ ← p.declarations.mapM (fun d => globalIR 16384 p.functions p.declarations lim d.span 0 d.name)
  globalIR 16384 p.functions p.declarations lim ⟨0,0⟩ 0 (ascii "result")

/-- An arbitrary supplied type table cannot make a direct global value cycle
    a valid translation. This is checked before any program is executed. -/
theorem cyclic_globals_never_lower (off : Nat) (order : List Bool) (fs : List Fn)
    (ds : List Decl) (types : List (Bytes × Ty)) (cycle : typeAcyclic ds = false) :
    lowerProgram off order fs ds types = none := by simp [lowerProgram,cycle,guard]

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

#print axioms cyclic_globals_never_lower
#print axioms cached_global_never_reinitializes
#print axioms validator_exhaustion_is_distinct
#print axioms active_group_cannot_renew

end SciCert.Language.V1.CompilerGlobals
