import SciCert.Language.V1.CompilerRecordFunctions
import SciCert.Language.V1.CompilerFunctions

/-! Separate source and IR execution for the concrete nominal function graph.
    Shared recursive budgets and internal validator exhaustion stay distinct. -/
namespace SciCert.Language.V1.CompilerRecordFunctionExecution
open SciCert.Language.V1.CompilerNative
open CompilerRecords CompilerRecordFunctions
abbrev Bytes := List UInt8
abbrev Ty := CompilerRecords.Ty
abbrev Typed := CompilerRecords.Typed
abbrev Env := CompilerRecords.Env
abbrev Expr := CompilerRecordFunctions.Expr
abbrev IR := CompilerRecordFunctions.IR
abbrev Fn := CompilerRecordFunctions.Fn
abbrev IRFn := CompilerRecordFunctions.IRFn
abbrev Decl := CompilerRecordFunctions.Decl
abbrev IRDecl := CompilerRecordFunctions.IRDecl
abbrev Signature := CompilerRecordFunctions.Signature
abbrev Program := CompilerRecordFunctions.Program
abbrev M := CompilerFunctions.M
abbrev lift := @CompilerFunctions.lift
abbrev failure := @CompilerFunctions.failure
abbrev exhausted := @CompilerFunctions.exhausted
abbrev enterGroup := CompilerFunctions.enterGroup
abbrev cleanup := @CompilerFunctions.cleanup

def protect (lim : Limits) (s : Span) (name : Bytes) (act : M Typed) : M Typed := fun st =>
  let (result,after) := act st
  match result with
  | .ok value => (.ok value,after)
  | .error f => (do lift (emit lim (.callFailed s name f.code)); failure f.code f.span) after

def arrange (params : List (Bytes × Ty)) (labels : List (Option Bytes)) (args : List Typed) : Option Env := do
  guard (labels.length == args.length && args.length == params.length)
  let order ← CompilerRecords.positions (params.map Prod.fst) 0 false [] labels
  (order.zip args).mapM (fun (index,value) => do
    let (name,ty) ← params[index]?
    guard (compatible value.type ty)
    return (name,coerce ty value))

def sourceType (schemas : List Schema) (signatures : List Signature) (env : Env) (ctx : Option Ty) (off : Nat) (e : Expr) :=
  (CompilerRecordFunctions.lower 1024 schemas signatures (envTypes env) ctx off e).map CompilerRecordFunctions.IR.type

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

mutual
  def evalSource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (signatures : List Signature) (env : Env) (lim : Limits)
      (ctx : Option Ty) (off depth : Nat) (e : Expr) : M Typed := do
    match fuel with
    | 0 => exhausted (CompilerRecordFunctions.extent off e)
    | fuel+1 =>
      let s := CompilerRecordFunctions.extent off e
      let some ty := sourceType schemas signatures env ctx off e | failure .numericType s
      match e with
      | .base a =>
        let answer ← lift (CompilerArrays.evalSource 1024 (baseValues env) lim (baseContext ctx) off depth a)
        lift (bound schemas lim s (pack answer))
      | .name n =>
        lift (startNode lim s depth)
        let some value := env.lookup n | failure .numericType s
        lift (bound schemas lim s value)
      | .invoke name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some sig := signatures.find? (fun f => f.name == name) | failure .numericType s
        let some order := CompilerRecords.positions (sig.params.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,x),index) =>
          evalSource fuel schemas fs signatures env lim (sig.params[index]?.map Prod.snd) offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels values | failure .numericType s
        callSource fuel schemas fs signatures lim s depth name bindings
      | .construct name labels args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+name.length⟩ (depth+1))
        let some schema := schemaAt schemas name | failure .numericType s
        let some fields := fieldTypes schema | failure .numericType s
        let some order := positions (fields.map Prod.fst) 0 false [] labels | failure .numericType s
        let values ← ((CompilerRecordFunctions.argumentOffsets (off+name.length+1) labels args).zip order).mapM (fun ((offset,a),index) => do
          let some (_,expected) := fields[index]? | failure .numericType s
          evalSource fuel schemas fs signatures env lim (some expected) offset (depth+1) a)
        lift (CompilerCalls.enter lim s)
        lift (bound schemas lim s (← lift (assemble s name fields order values)))
      | .field a name =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs signatures env lim none off (depth+1) a
        let .record owner values := value.value | failure .numericType s
        let some schema := schemaAt schemas owner | failure .numericType s
        let some index := (schema.fields.map Field.name).idxOf? name | failure .numericType s
        let some answer := values[index]? | failure .numericType s
        lift (bound schemas lim s (coerce ty ⟨ty,answer⟩))
      | .unary op a =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs signatures env lim none (off+1+(CompilerComplex.unaryToken op).length) (depth+1) a
        lift (unaryNode schemas lim s ty op value)
      | .binary op a b =>
        lift (startNode lim s depth)
        let l ← evalSource fuel schemas fs signatures env lim none (off+1) (depth+1) a
        if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
        let r ← evalSource fuel schemas fs signatures env lim none (off+1+(CompilerRecordFunctions.encode a).length+(CompilerComplex.token op).length) (depth+1) b
        lift (binaryNode schemas lim s ty op l r)
      | .conditional c a b =>
        lift (startNode lim s depth)
        let choice ← lift (booleanValue s (← evalSource fuel schemas fs signatures env lim none (off+4) (depth+1) c))
        lift (emit lim (.branch s choice))
        let value ← if choice then evalSource fuel schemas fs signatures env lim ctx (off+4+(CompilerRecordFunctions.encode c).length+6) (depth+1) a
          else evalSource fuel schemas fs signatures env lim (ctx.or (sourceType schemas signatures env ctx (off+4+(CompilerRecordFunctions.encode c).length+6) a)) (off+4+(CompilerRecordFunctions.encode c).length+6+(CompilerRecordFunctions.encode a).length+6) (depth+1) b
        lift (bound schemas lim s (coerce ty value))
      | .array xs =>
        lift (startNode lim s depth)
        if xs.length > lim.maxElements then failure .resourceLimit s else pure ()
        let childCtx := elementContext ctx
        let values ← (CompilerRecordFunctions.childOffsets (off+1) xs).mapM (fun (offset,x) => evalSource fuel schemas fs signatures env lim childCtx offset (depth+1) x)
        lift (arrayNode schemas lim s ty values)
      | .index a indices =>
        lift (startNode lim s depth)
        let value ← evalSource fuel schemas fs signatures env lim none off (depth+1) a
        let result ← (CompilerRecordFunctions.childOffsets (off+(CompilerRecordFunctions.encode a).length+1) indices).foldlM (fun current (offset,x) => do
          let index ← lift (baseValue (CompilerRecordFunctions.extent offset x) (← evalSource fuel schemas fs signatures env lim none offset (depth+1) x))
          lift (selectValue (CompilerRecordFunctions.extent offset x) current (← lift (CompilerArrays.integerValue (CompilerRecordFunctions.extent offset x) index)))) value
        lift (bound schemas lim s (coerce ty result))
      | .builtin op args =>
        lift (startNode lim s depth)
        lift (startNode lim ⟨off,off+op.name.length⟩ (depth+1))
        let childCtx := match op,ctx with
          | .complex .make,some (.base (.atom (.complex t))) => some (.base (.atom (.scalar t)))
          | _,_ => none
        let values ← (CompilerRecordFunctions.childOffsets (off+op.name.length+1) args).mapM (fun (offset,x) => evalSource fuel schemas fs signatures env lim childCtx offset (depth+1) x)
        lift (CompilerCalls.enter lim s)
        lift (builtinNode schemas lim s ty op values)
      | .affine op a =>
        let sites := op.sites off (CompilerRecordFunctions.encode a).length
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalSource fuel schemas fs signatures env lim none (off+op.name.length+1) (depth+1) a
        lift (affineNode schemas lim s ty op sites depth value)

  termination_by structural fuel
  def bodySource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (signatures : List Signature) (env : Env) (lim : Limits) (depth off : Nat) (result : Ty) (ret : Expr) (locals : List Decl) : M Typed := do
    match fuel with
    | 0 => exhausted ⟨off,off⟩
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩)
        let value ← evalSource fuel schemas fs signatures env lim (some result) (off+7) (depth+1) ret
        lift (CompilerRecords.bound schemas lim ⟨off,off+7+(CompilerRecordFunctions.encode ret).length+1⟩ (coerce result value))
      | d::ds =>
        lift (CompilerCalls.tick lim ⟨off,off+d.bytes.length⟩)
        let ctx := d.annotation.bind CompilerRecords.Annotation.type
        let value ← evalSource fuel schemas fs signatures env lim ctx (off+d.prefix.length) (depth+1) d.value
        bodySource fuel schemas fs signatures ((d.name,(coerce (ctx.getD value.type) value))::env) lim depth (off+d.bytes.length+1) result ret ds
  termination_by structural fuel

  def callSource (fuel : Nat) (schemas : List Schema) (fs : List (Nat × Fn)) (signatures : List Signature) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some (off,f) := fs.find? (fun (_,f) => f.name == name) | failure .numericType call
      -- Source positions are passed by the source program runner through the
      -- source function table's original module prefix, never caller locals.
      let sourceStart := off
      let some sig := f.signature | failure .numericType call
      let originals := fs.map Prod.snd
      let key := CompilerRecordFunctions.group originals name
      let own ← enterGroup lim call key (CompilerRecordFunctions.isRecursive originals f || f.limit.isSome) (srcLimit schemas lim depth sourceStart f)
      cleanup key own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodySource fuel schemas fs signatures env lim depth (sourceStart+f.prefix.length) sig.result f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
end

mutual
  def evalIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (env : Env) (lim : Limits)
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
        let some value := env.lookup n | failure .numericType s
        lift (bound schemas lim s value)
      | .invoke callee sig labels _,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        let some bindings := arrange sig.params labels values | failure .numericType s
        callIR fuel schemas fs lim s depth sig.name bindings
      | .construct name callee _ _ order fields _ _,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (bound schemas lim s (← lift (assemble s name fields order values)))
      | .field _ index,[a] =>
        lift (startNode lim s depth)
        let value ← evalIR fuel schemas fs env lim (depth+1) a
        let .record _ values := value.value | failure .numericType s
        let some answer := values[index]? | failure .numericType s
        lift (bound schemas lim s (coerce ty ⟨ty,answer⟩))
      | .unary op,[a] =>
        lift (startNode lim s depth)
        lift (unaryNode schemas lim s ty op (← evalIR fuel schemas fs env lim (depth+1) a))
      | .binary op,[a,b] =>
        lift (startNode lim s depth)
        let l ← evalIR fuel schemas fs env lim (depth+1) a
        if (op == .and && booleanIs false l) || (op == .or && booleanIs true l) then return l
        let r ← evalIR fuel schemas fs env lim (depth+1) b
        lift (binaryNode schemas lim s ty op l r)
      | .conditional,[c,a,b] =>
        lift (startNode lim s depth)
        let choice ← lift (booleanValue s (← evalIR fuel schemas fs env lim (depth+1) c))
        lift (emit lim (.branch s choice))
        let value ← evalIR fuel schemas fs env lim (depth+1) (if choice then a else b)
        lift (bound schemas lim s (coerce ty value))
      | .array,args =>
        lift (startNode lim s depth)
        if args.length > lim.maxElements then failure .resourceLimit s else pure ()
        lift (arrayNode schemas lim s ty (← args.mapM (evalIR fuel schemas fs env lim (depth+1))))
      | .index,a::indices =>
        lift (startNode lim s depth)
        let value ← evalIR fuel schemas fs env lim (depth+1) a
        let result ← indices.foldlM (fun current x => do
          let index ← lift (baseValue x.span (← evalIR fuel schemas fs env lim (depth+1) x))
          lift (selectValue x.span current (← lift (CompilerArrays.integerValue x.span index)))) value
        lift (bound schemas lim s (coerce ty result))
      | .builtin op callee,args =>
        lift (startNode lim s depth)
        lift (startNode lim callee (depth+1))
        let values ← args.mapM (evalIR fuel schemas fs env lim (depth+1))
        lift (CompilerCalls.enter lim s)
        lift (builtinNode schemas lim s ty op values)
      | .affine op sites,[a] =>
        lift (startNode lim s depth)
        lift (startNode lim sites.callee (depth+1))
        let value ← evalIR fuel schemas fs env lim (depth+1) a
        lift (affineNode schemas lim s ty op sites depth value)
      | _,_ => failure .numericType s

  termination_by structural fuel
  def bodyIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (env : Env) (lim : Limits) (depth : Nat) (result : Ty) (retSpan : Span) (ret : IR) (locals : List IRDecl) : M Typed := do
    match fuel with
    | 0 => exhausted retSpan
    | fuel+1 => match locals with
      | [] =>
        lift (CompilerCalls.tick lim retSpan)
        let value ← evalIR fuel schemas fs env lim (depth+1) ret
        lift (CompilerRecords.bound schemas lim retSpan (coerce result value))
      | d::ds =>
        lift (CompilerCalls.tick lim d.span)
        let value ← evalIR fuel schemas fs env lim (depth+1) d.value
        bodyIR fuel schemas fs ((d.name,(coerce d.type value))::env) lim depth result retSpan ret ds
  termination_by structural fuel

  def callIR (fuel : Nat) (schemas : List Schema) (fs : List IRFn) (lim : Limits) (call : Span) (depth : Nat) (name : Bytes) (env : Env) : M Typed := do
    match fuel with
    | 0 => exhausted call
    | fuel+1 =>
      let some f := fs.find? (fun f => f.name == name) | failure .numericType call
      let own ← enterGroup lim call f.group (f.recursive || f.limit.isSome) (irLimit schemas lim depth f)
      cleanup f.group own (do
        lift (emit lim (.call call name))
        protect lim call name (do
          let result ← bodyIR fuel schemas fs env lim depth f.result f.retSpan f.ret f.locals
          lift (emit lim (.returned call name))
          pure result))
  termination_by structural fuel
end

def sourceDecls (schemas : List Schema) (fs : List (Nat × Fn)) (sigs : List Signature) (env : Env) (lim : Limits) (off : Nat) : List Decl → M Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => failure .numericType ⟨0,0⟩
  | d::ds => do
    let ctx := d.annotation.bind CompilerRecords.Annotation.type
    let v ← evalSource 16384 schemas fs sigs env lim ctx (off+d.prefix.length) 0 d.value
    lift (emit lim (.binding ⟨off,off+d.bytes.length⟩))
    sourceDecls schemas fs sigs ((d.name,(coerce (ctx.getD v.type) v))::env) lim (off+d.bytes.length+1) ds

def irDecls (schemas : List Schema) (fs : List IRFn) (env : Env) (lim : Limits) : List IRDecl → M Typed
  | [] => match env.lookup (ascii "result") with | some v => pure v | none => failure .numericType ⟨0,0⟩
  | d::ds => do
    let v ← evalIR 16384 schemas fs env lim 0 d.value
    lift (emit lim (.binding d.span))
    irDecls schemas fs ((d.name,(coerce d.type v))::env) lim ds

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

def sourceProgram (schemas : List Schema) (lim : Limits) (off : Nat) (inputs : List CompilerRecordInputs.Input)
    (request : Env) (fs : List Fn) (ds : List Decl) : M Typed := do
  let some values := CompilerRecordInputs.checkedRequest schemas lim inputs request | failure .numericType ⟨0,0⟩
  let some sigs := fs.mapM CompilerRecordFunctions.Fn.signature | failure .numericType ⟨off,off⟩
  let start := off+(fs.map CompilerRecordFunctions.Fn.bytes).foldl (fun n b => n+b.length+1) 0
  sourceDecls schemas (CompilerRecordFunctions.fnOffsets off fs) sigs values lim start ds

def irProgram (schemas : List Schema) (lim : Limits) (inputs : List CompilerRecordInputs.Input)
    (request : Env) (p : Program) : M Typed := do
  let some values := CompilerRecordInputs.checkedRequest schemas lim inputs request | failure .numericType ⟨0,0⟩
  irDecls schemas p.functions values lim p.declarations

theorem validator_exhaustion_is_distinct (s : Span) :
    (outcome (exhausted s : M Typed)).validatorValid = false := rfl

#print axioms validator_exhaustion_is_distinct
end SciCert.Language.V1.CompilerRecordFunctionExecution
