import SciCert.Language.V1.CompilerCalls

/-! Original-byte sequential pure-function pipelines. Each call reads only
    preceding immutable results. Initialization executes every stage, including
    unused results, and keeps a single execution/resource/trace state. -/
namespace SciCert.Language.V1.CompilerPipeline
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerLinked
open SciCert.Language.V1.CompilerCalls

structure Binding where
  name : Bytes
  call : Call
  deriving DecidableEq, Repr

def Binding.prefix (b : Binding) := ascii "let " ++ b.name ++ ascii " = "
def Binding.bytes (b : Binding) := b.prefix ++ b.call.bytes ++ [59]

structure PipelineFile where
  id : Id
  edges : List Edge
  functions : List Fn
  bindings : List Binding
  deriving DecidableEq, Repr

def PipelineFile.prefix (f : PipelineFile) := namedModulePrefix f.id.name f.id.version ++ f.edges.flatMap Edge.bytes
def PipelineFile.fnBytes (f : PipelineFile) := f.functions.map Fn.bytes
def PipelineFile.bytes (f : PipelineFile) := f.prefix ++
  List.flatten ((f.fnBytes ++ f.bindings.map Binding.bytes).intersperse [10])

def bindingExports (owner : Id) (off : Nat) : List Binding → List Export
  | [] => []
  | b::bs => ⟨owner,b.name,b.name,⟨off,off+b.bytes.length⟩⟩::bindingExports owner (off+b.bytes.length+1) bs

def PipelineFile.exports (f : PipelineFile) (root : Id) : List Export :=
  let rows := definitions f.id (f.id==root) f.prefix.length f.functions
  rows.map (fun d => ⟨d.owner,d.source.name,d.target,⟨d.start,d.start+d.source.bytes.length⟩⟩) ++
    bindingExports f.id (f.prefix.length+(f.fnBytes.map (fun b => b.length+1)).sum) f.bindings

/-- Formal names affect arrangement after left-to-right argument evaluation. -/
def argsIn (env : Types) (ps : List (Bytes × Ty)) (atByte pos : Nat) (named : Bool) (used : List Bytes) :
    List Arg → Option (List IRArg)
  | [] => do guard (used.length == ps.length); return []
  | a::as => do
    let key ← match a.label with
      | some k => some k
      | none => if named then none else (ps[pos]?).map Prod.fst
    guard (!(used.contains key))
    let expected ← ps.lookup key
    let ir ← typed env (atByte+a.prefix.length) expected a.expr
    let stop := atByte+a.bytes.length
    let rest ← argsIn env ps (stop+2) (pos+1) (named || a.label.isSome) (key::used) as
    return ⟨a.label,⟨atByte,stop⟩,ir⟩::rest

structure Stage where
  source : Binding
  selected : Definition
  invocation : IRCall
  deriving DecidableEq, Repr

structure IRStage where
  name : Bytes
  invocation : IRCall
  deriving DecidableEq, Repr

def Stage.lower (s : Stage) : IRStage := ⟨s.source.name,s.invocation⟩

def stagesAt (root : PipelineFile) (defs : List Definition) (fs : List IRFn)
    (env : Types) (off : Nat) : List Binding → Option (List Stage)
  | [] => some []
  | b::bs => do
    guard (moduleBindingName b.name && (env.lookup b.name).isNone && !(defs.any (fun d => d.target == b.name)) &&
      root.edges.all (fun e => b.name != e.scope && !(b.name++[46]).isPrefixOf e.scope))
    let choices := defs.filter (fun d =>
      if d.owner == root.id then b.call.callee == d.source.name
      else root.edges.any (fun e => e.target == d.owner && b.call.callee == e.scope++[46]++d.source.name))
    let [d] := choices | none
    let f ← fs.find? (fun f => f.name == d.target)
    let start := off+b.prefix.length
    let stop := start+b.call.bytes.length
    let ps := signature f
    let args ← argsIn env ps (start+b.call.callee.length+1) 0 false [] b.call.args
    let call := (⟨⟨off,stop+1⟩,⟨start,stop⟩,⟨start,start+b.call.callee.length⟩,d.target,ps,f.result,args⟩ : IRCall)
    let rest ← stagesAt root defs fs ((b.name,f.result)::env) (off+b.bytes.length+1) bs
    return ⟨b,d,call⟩::rest

structure Prepared where
  functions : List IRFn
  stages : List Stage
  deriving DecidableEq, Repr

def prepare (files : List PipelineFile) : Option Prepared := do
  let root ← files.getLast?
  let deps := files.dropLast
  namespaceGuard (files.all (fun file => file.functions.all (fun f => f.namespaceClear (file.edges.map Edge.scope))) &&
    root.bindings.all (fun b => b.call.args.all (fun a => a.expr.callsClear (root.edges.map Edge.scope))))
  guard (1 < root.bindings.length && (root.bindings.getLast?).any (fun b => b.name == ascii "result") &&
    (root.bindings.dropLast.all (fun b => b.name != ascii "result")) &&
    files.all (fun f => f.id.valid && (f.functions.map Fn.name).Nodup) &&
    (files.map fun f => (f.id.name,f.id.version)).Nodup && deps.all (fun f => f.bindings.isEmpty && f.edges.isEmpty) &&
    root.edges.all (fun e => e.aliasName.all identifier) && (root.edges.map Edge.scope).Nodup &&
    (root.edges.map Edge.target) == deps.map PipelineFile.id)
  let defs := files.flatMap (fun f => definitions f.id (f.id==root.id) f.prefix.length f.functions)
  guard (!defs.isEmpty && (defs.map Definition.target).Nodup &&
    root.functions.all (fun f => root.edges.all (fun e => f.name != e.scope && !(f.name++[46]).isPrefixOf e.scope)))
  let fs ← defs.mapM (fun d => lowerFn d.target d.start none d.source)
  let stages ← stagesAt root defs fs [] (root.prefix.length+(root.fnBytes.map (fun b => b.length+1)).sum) root.bindings
  return ⟨fs,stages⟩

def sourceArgsIn (vs : Values) (lim : Limits) (off : Nat) : List Arg → EvalM (List (Option Bytes × Value))
  | [] => pure []
  | a::as => do
    let value ← evalSourceIn vs lim (off+a.prefix.length) 1 a.expr
    let rest ← sourceArgsIn vs lim (off+a.bytes.length+2) as
    return (a.label,value)::rest

def irArgsIn (vs : Values) (lim : Limits) : List IRArg → EvalM (List (Option Bytes × Value))
  | [] => pure []
  | a::as => do
    let value ← evalIRIn vs lim 1 a.expr
    let rest ← irArgsIn vs lim as
    return (a.label,value)::rest

/-- Sequential binding uses the same state for every stage. Failure short-circuits
    before subsequent stages; the last returned value is the result binding. -/
def sequence {α} (step : Values → α → EvalM (Bytes × Value)) (vs : Values) : List α → EvalM Value
  | [] => fail .numericType ⟨0,0⟩
  | a::as => do
    let (name,value) ← step vs a
    if as.isEmpty then pure value else sequence step ((name,value)::vs) as

theorem sequence_preserves {α β} (sourceStep : Values → α → EvalM (Bytes × Value))
    (irStep : Values → β → EvalM (Bytes × Value)) (lower : α → β)
    (h : ∀ vs a, sourceStep vs a = irStep vs (lower a)) (vs : Values) (stages : List α) :
    sequence sourceStep vs stages = sequence irStep vs (stages.map lower) := by
  induction stages generalizing vs with
  | nil => rfl
  | cons a rest ih =>
    simp only [sequence,List.map_cons,h]
    congr 1
    funext pair
    cases rest with
    | nil => rfl
    | cons x xs => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using ih ((pair.1,pair.2)::vs)

def sourceStep (lim : Limits) (vs : Values) (s : Stage) : EvalM (Bytes × Value) := do
  let b := s.source
  let c := b.call
  let start := s.invocation.bindingSpan.start+b.prefix.length
  let stop := start+c.bytes.length
  let f := s.selected.source
  let value ← invoke lim ⟨start,stop⟩ ⟨start,start+c.callee.length⟩ s.invocation.bindingSpan s.selected.target
    (sourceArgsIn vs lim (start+c.callee.length+1) c.args)
    (fun args => sourceBody lim (arrange (f.params.map Param.name) 0 args) (s.selected.start+f.prefix.length) f.ret f.locals)
  return (b.name,value)

def irStep (lim : Limits) (fs : List IRFn) (vs : Values) (s : IRStage) : EvalM (Bytes × Value) := do
  let c := s.invocation
  let some f := fs.find? (fun f => f.name == c.callee) | fail .numericType c.calleeSpan
  let value ← invoke lim c.span c.calleeSpan c.bindingSpan c.callee (irArgsIn vs lim c.args)
    (fun args => irBody lim (arrange (f.params.map IRParam.name) 0 args) f.retSpan f.ret f.locals)
  return (s.name,value)

def fromSource (lim : Limits) (p : Prepared) := declOutcome (sequence (sourceStep lim) [] p.stages)
def fromIR (lim : Limits) (fs : List IRFn) (stages : List IRStage) := declOutcome (sequence (irStep lim fs) [] stages)

#print axioms sequence_preserves
end SciCert.Language.V1.CompilerPipeline
