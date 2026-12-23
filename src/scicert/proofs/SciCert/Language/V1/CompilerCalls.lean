import SciCert.Language.V1.CompilerLinked

namespace SciCert.Language.V1.CompilerCalls
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerLinked

/-- Source functions retain whether an annotation is concrete or the declared
    generic type variable. Only the bounded identity/projection specialization
    below can resolve a variable; all existing concrete functions use `concrete`. -/
inductive SourceAnnotation where
  | concrete (ann : Annotation)
  | variable (name : Bytes)
  deriving DecidableEq, Repr

def SourceAnnotation.bytes : SourceAnnotation → Bytes
  | .concrete a => a.bytes
  | .variable n => n

/-- Generic variables remain original local identifiers, never import paths. -/
def SourceAnnotation.namesClear (names : List Bytes) : SourceAnnotation → Bool
  | .concrete a => a.namesClear names
  | .variable n => identifier n

structure Param where
  name : Bytes
  ann : SourceAnnotation
  deriving DecidableEq, Repr
def Param.bytes (p : Param) := p.name ++ ascii ": " ++ p.ann.bytes

structure Fn where
  name : Bytes
  generic : Option Bytes
  params : List Param
  result : SourceAnnotation
  locals : List SourceDecl
  ret : Expr
  deriving DecidableEq, Repr

def namespaceBodyClear (names : List Bytes) : List Bytes → List SourceDecl → Bool
  | _, [] => true
  | bound, d::ds => d.namespaceClear names bound && namespaceBodyClear names (d.name::bound) ds

def Fn.namespaceClear (names : List Bytes) (f : Fn) : Bool :=
  let params := f.params.map Param.name
  f.generic.all identifier &&
    f.params.all (fun p => p.ann.namesClear names) &&
    f.result.namesClear (unshadowedNames names params) &&
    namespaceBodyClear names params f.locals &&
    f.ret.callsClear (unshadowedNames names (params ++ f.locals.map SourceDecl.name))

def comma (xs : List Bytes) := List.flatten (xs.intersperse (ascii ", "))
def Fn.genericBytes (f : Fn) := (f.generic.map (fun n => [60] ++ n ++ ascii ": Type>")).getD []
def Fn.head (f : Fn) := ascii "fn " ++ f.name ++ f.genericBytes ++ [40] ++ comma (f.params.map Param.bytes) ++ ascii ") -> "
def Fn.prefix (f : Fn) := f.head ++ f.result.bytes ++ ascii " { "
def Fn.bytes (f : Fn) := f.prefix ++ f.locals.flatMap (fun d => d.bytes ++ [32]) ++ ascii "return " ++ encodeExpr f.ret ++ ascii "; }"

structure Arg where
  label : Option Bytes
  expr : Expr
  deriving DecidableEq, Repr
def Arg.prefix (a : Arg) := (a.label.map (fun n => n ++ [61])).getD []
def Arg.bytes (a : Arg) := a.prefix ++ encodeExpr a.expr
structure Call where
  callee : Bytes
  args : List Arg
  deriving DecidableEq, Repr
def Call.bytes (c : Call) := c.callee ++ [40] ++ comma (c.args.map Arg.bytes) ++ [41]

structure UnitFile where
  id : Id
  edges : List Edge
  functions : List Fn
  entry : Option Call
  deriving DecidableEq, Repr

def UnitFile.prefix (f : UnitFile) := namedModulePrefix f.id.name f.id.version ++ f.edges.flatMap Edge.bytes
def UnitFile.fnBytes (f : UnitFile) := f.functions.map Fn.bytes
def UnitFile.bytes (f : UnitFile) := f.prefix ++ List.flatten ((f.fnBytes ++
  (f.entry.map (fun (c : Call) => bindingPrefix ++ c.bytes ++ [59])).toList).intersperse [10])

structure IRParam where
  name : Bytes
  span : Span
  annSpan : Span
  ann : Annotation
  ty : Ty
  deriving Repr, DecidableEq
structure IRFn where
  name : Bytes
  span : Span
  params : List IRParam
  resultSpan : Span
  resultAnn : Annotation
  result : Ty
  locals : List IRDecl
  retSpan : Span
  ret : IR
  deriving Repr, DecidableEq
structure IRArg where
  label : Option Bytes
  span : Span
  expr : IR
  deriving Repr, DecidableEq
structure IRCall where
  bindingSpan : Span
  span : Span
  calleeSpan : Span
  callee : Bytes
  params : List (Bytes × Ty)
  result : Ty
  args : List IRArg
  deriving Repr, DecidableEq

/-- The sole admitted generic specialization is Integer. Concrete annotations
    remain unchanged; a variable must denote the function's declared binder. -/
def SourceAnnotation.specialized (binder : Option Bytes) (specialization : Option Ty) : SourceAnnotation → Option Annotation
  | .concrete a => some a
  | .variable n => do
    guard (binder == some n)
    let ty ← specialization
    match ty with
    | .integer => some .integer
    | _ => none

def paramsAt (binder : Option Bytes) (specialization : Option Ty) (atByte : Nat) : List Param → Option (List IRParam)
  | [] => some []
  | p :: ps => do
    let ann ← p.ann.specialized binder specialization
    let ty ← ann.resolved
    let stop := atByte + p.bytes.length
    let rest ← paramsAt binder specialization (stop+2) ps
    return ⟨p.name,⟨atByte,stop⟩,⟨atByte+p.name.length+2,stop⟩,ann,ty⟩::rest

abbrev Types := List (Bytes × Ty)
def typed (env : Types) (atByte : Nat) (expected : Ty) (e : Expr) : Option IR := do
  let actual ← inferIn env e
  if actual = expected ∨ (actual = .integer ∧ expected = .rational) then
    let ir := translateIn env atByte e
    return if expected == .rational then widenToRational ir else ir
  else none

def bodyAt (env : Types) (atByte : Nat) (result : Ty) (ret : Expr) :
    List SourceDecl → Option (List IRDecl × Span × IR)
  | [] => do
    let ir ← typed env (atByte+7) result ret
    return ([],⟨atByte,atByte+7+(encodeExpr ret).length+1⟩,ir)
  | d :: ds => do
    if localBindingName d.name && (env.lookup d.name).isNone then pure () else none
    let bound ← d.bindingType env
    let (tail,span,ir) ← bodyAt ((d.name,bound)::env) ((d.span atByte).stop+1) result ret ds
    return (d.lower env atByte bound::tail,span,ir)

def signature (f : IRFn) := f.params.map (fun p => (p.name,p.ty))

def lowerFn (name : Bytes) (atByte : Nat) (specialization : Option Ty) (f : Fn) : Option IRFn := do
  guard (moduleBindingName f.name && (f.params.map Param.name).Nodup && f.params.all (fun p => identifier p.name) &&
    f.generic.isSome == specialization.isSome)
  let boundNames := f.params.map Param.name
  guard (f.ret.callsClear boundNames && f.locals.all (fun d => d.rhs.callsClear boundNames))
  let params ← paramsAt f.generic specialization (atByte+3+f.name.length+f.genericBytes.length+1) f.params
  let resultAnn ← f.result.specialized f.generic specialization
  let result ← resultAnn.resolved
  let (locals,retSpan,ir) ← bodyAt (params.map (fun p => (p.name,p.ty))) (atByte+f.prefix.length) result f.ret f.locals
  let r := atByte+f.head.length
  return ⟨name,⟨atByte,atByte+f.bytes.length⟩,params,⟨r,r+f.result.bytes.length⟩,resultAnn,result,locals,retSpan,ir⟩

structure Definition where
  owner : Id
  source : Fn
  start : Nat
  target : Bytes
  deriving DecidableEq, Repr

def definitions (id : Id) (isRoot : Bool) (atByte : Nat) : List Fn → List Definition
  | [] => []
  | f::fs => ⟨id,f,atByte,if isRoot then f.name else internal id f.name⟩ ::
      definitions id isRoot (atByte+f.bytes.length+1) fs

def UnitFile.exports (f : UnitFile) (root : Id) : List Export :=
  let rows := definitions f.id (f.id==root) f.prefix.length f.functions
  let keys := rows.map (fun d => (⟨d.owner,d.source.name,d.target,⟨d.start,d.start+d.source.bytes.length⟩⟩ : Export))
  let off := f.prefix.length + (f.fnBytes.map (fun b => b.length+1)).sum
  keys ++ (f.entry.map (fun (c : Call) => (⟨f.id,ascii "result",ascii "result",⟨off,off+bindingPrefix.length+c.bytes.length+1⟩⟩ : Export))).toList

def argsAt (ps : List (Bytes × Ty)) (atByte pos : Nat) (named : Bool) (used : List Bytes) :
    List Arg → Option (List IRArg)
  | [] => do guard (used.length == ps.length); return []
  | a::as => do
    let key ← match a.label with
      | some k => some k
      | none => if named then none else (ps[pos]?).map Prod.fst
    guard (!(used.contains key))
    let expected ← ps.lookup key
    let ir ← typed [] (atByte+a.prefix.length) expected a.expr
    let endPos := atByte+a.bytes.length
    let rest ← argsAt ps (endPos+2) (pos+1) (named || a.label.isSome) (key::used) as
    return ⟨a.label,⟨atByte,endPos⟩,ir⟩::rest

structure Ready where
  functions : List IRFn
  invocation : IRCall
  selected : Definition
  originalCall : Call
  deriving DecidableEq, Repr

/-- Infer the sole concrete specialization from every original call argument.
    The generic source must be a one-parameter identity or a two-parameter
    projection with no locals; every argument must independently be Integer. -/
def specialization (f : Fn) (c : Call) : Option (Option Ty) := do
  match f.generic with
  | none => some none
  | some t =>
    guard (identifier t && f.result == .variable t && f.locals == [])
    match f.params, c.args with
    | [p], [a] =>
      guard (p.ann == .variable t && f.ret == .name p.name)
      let actual ← inferIn [] a.expr
      guard (actual == .integer)
      some (some .integer)
    | [p,q], [a,b] =>
      guard (p.ann == .variable t && q.ann == .variable t &&
        (f.ret == .name p.name || f.ret == .name q.name))
      let first ← inferIn [] a.expr
      let second ← inferIn [] b.expr
      guard (first == .integer && second == .integer)
      some (some .integer)
    | _, _ => none

def prepare (files : List UnitFile) : Option Ready := do
  let root ← files.getLast?
  let c ← root.entry
  let deps := files.dropLast
  namespaceGuard (files.all (fun file => file.functions.all (fun f => f.namespaceClear (file.edges.map Edge.scope))) &&
    c.args.all (fun a => a.expr.callsClear (root.edges.map Edge.scope)))
  guard (files.all (fun f => f.id.valid && (f.functions.map Fn.name).Nodup) &&
    (files.map fun f => (f.id.name,f.id.version)).Nodup && deps.all (fun f => f.entry.isNone && f.edges.isEmpty) &&
    root.edges.all (fun e => e.aliasName.all identifier) && (root.edges.map Edge.scope).Nodup &&
    (root.edges.map Edge.target) == deps.map UnitFile.id)
  let defs := files.flatMap (fun f => definitions f.id (f.id==root.id) f.prefix.length f.functions)
  guard ((defs.map Definition.target).Nodup && !(defs.any (fun d => d.target == ascii "result")) &&
    root.functions.all (fun f => root.edges.all (fun e => f.name != e.scope && !(f.name++[46]).isPrefixOf e.scope)))
  let choices := defs.filter (fun d =>
    if d.owner == root.id then c.callee == d.source.name
    else root.edges.any (fun e => e.target == d.owner && c.callee == e.scope ++ [46] ++ d.source.name))
  let [d] := choices | none
  let special ← specialization d.source c
  let fs ← defs.mapM (fun row => lowerFn row.target row.start (if row == d then special else none) row.source)
  let selected ← fs.find? (fun f => f.name == d.target)
  let start := root.prefix.length + (root.fnBytes.map (fun b => b.length+1)).sum
  let o := start + bindingPrefix.length
  let e := o+c.bytes.length
  let ps := signature selected
  let args ← argsAt ps (o+c.callee.length+1) 0 false [] c.args
  return ⟨fs,⟨⟨start,e+1⟩,⟨o,e⟩,⟨o,o+c.callee.length⟩,d.target,ps,selected.result,args⟩,d,c⟩

/-- Arguments are evaluated left-to-right. Only then are named actuals
    arranged against the registered formal names. -/
def arrange {α} (names : List Bytes) (pos : Nat) : List (Option Bytes × α) → List (Bytes × α)
  | [] => []
  | (k,v)::vs => (k.getD ((names[pos]?).getD []),v)::arrange names (pos+1) vs

def tick (lim : Limits) (s : Span) : EvalM _root_.Unit := fun st =>
  let next := {st with steps:=st.steps+1}
  if next.steps > lim.maxSteps then fail .resourceLimit s next else (.ok (),next)
def enter (lim : Limits) (s : Span) : EvalM _root_.Unit := fun st =>
  let next := {st with calls:=st.calls+1}
  if next.calls > lim.maxCalls then fail .resourceLimit s next else (.ok (),next)
def protectedBody (lim : Limits) (s : Span) (name : Bytes) (act : EvalM Value) : EvalM Value := fun st =>
  let (result,after) := act st
  match result with
  | .ok v => (.ok v,after)
  | .error f => (do emit lim (.callFailed s name f.code); fail f.code f.span) after

def invoke (lim : Limits) (call callee binding : Span) (name : Bytes)
    (args : EvalM (List (Option Bytes × Value))) (body : List (Option Bytes × Value) → EvalM Value) : EvalM Value := do
  startNode lim call 0
  startNode lim callee 1
  let vs ← args
  enter lim call
  emit lim (.call call name)
  let value ← protectedBody lim call name (do let r ← body vs; emit lim (.returned call name); pure r)
  emit lim (.binding binding)
  return value

def sourceArgs (lim : Limits) (atByte : Nat) : List Arg → EvalM (List (Option Bytes × Value))
  | [] => pure []
  | a::as => do
    let v ← evalSourceIn [] lim (atByte+a.prefix.length) 1 a.expr
    let vs ← sourceArgs lim (atByte+a.bytes.length+2) as
    return (a.label,v)::vs
def irArgs (lim : Limits) : List IRArg → EvalM (List (Option Bytes × Value))
  | [] => pure []
  | a::as => do
    let v ← evalIRIn [] lim 1 a.expr
    let vs ← irArgs lim as
    return (a.label,v)::vs

abbrev Values := List (Bytes × Value)
def sourceBody (lim : Limits) (vs : Values) (off : Nat) (ret : Expr) : List SourceDecl → EvalM Value
  | [] => do tick lim ⟨off,off+7+(encodeExpr ret).length+1⟩; evalSourceIn vs lim (off+7) 1 ret
  | d::ds => do
    tick lim (d.span off)
    let v ← evalSourceIn vs lim (d.rhsOffset off) 1 d.rhs
    sourceBody lim ((d.name,v)::vs) ((d.span off).stop+1) ret ds

def irBody (lim : Limits) (vs : Values) (retSpan : Span) (ret : IR) : List IRDecl → EvalM Value
  | [] => do tick lim retSpan; evalIRIn vs lim 1 ret
  | d::ds => do
    tick lim d.span
    let v ← evalIRIn vs lim 1 d.rhs
    irBody lim ((d.name,v)::vs) retSpan ret ds

def fromSource (lim : Limits) (p : Ready) : EvalM Value :=
  let c := p.originalCall
  let off := p.invocation.bindingSpan.start
  let start := off+bindingPrefix.length
  let stop := start+c.bytes.length
  let f := p.selected.source
  invoke lim ⟨start,stop⟩ ⟨start,start+c.callee.length⟩ ⟨off,stop+1⟩ p.selected.target
    (sourceArgs lim (start+c.callee.length+1) c.args)
    (fun vs => sourceBody lim (arrange (f.params.map Param.name) 0 vs) (p.selected.start+f.prefix.length) f.ret f.locals)

def fromIR (lim : Limits) (fs : List IRFn) (c : IRCall) : Option Outcome := do
  let f ← fs.find? (fun f => f.name == c.callee)
  return declOutcome (invoke lim c.span c.calleeSpan c.bindingSpan c.callee (irArgs lim c.args)
    (fun vs => irBody lim (arrange (f.params.map IRParam.name) 0 vs) f.retSpan f.ret f.locals))

/-- Contextual integer-to-rational widening keeps the exact value and trace. -/
theorem typed_preserves (env : Types) (vs : Values) (lim : Limits) (off depth : Nat)
    (t : Ty) (e : Expr) (ir : IR) (h : typed env off t e = some ir) :
    evalSourceIn vs lim off depth e = evalIRIn vs lim depth ir := by
  cases inferred : inferIn env e with
  | none => simp [typed,inferred] at h
  | some actual =>
    by_cases ok : actual = t ∨ (actual = .integer ∧ t = .rational)
    · simp [typed,inferred,ok] at h
      subst ir
      split <;> simp only [widening_preserves_evaluation,evalSourceIn_evalIRIn env]
    · simp [typed,inferred,ok] at h

theorem local_preserves (env : Types) (vs : Values) (lim : Limits) (off : Nat) (d : SourceDecl) (bound : Ty) :
    evalSourceIn vs lim (d.rhsOffset off) 1 d.rhs = evalIRIn vs lim 1 (d.lower env off bound).rhs := by
  unfold SourceDecl.lower
  dsimp only
  split <;> simp only [widening_preserves_evaluation,evalSourceIn_evalIRIn env]

/-- For every lexical environment and execution limit, verified body lowering
    preserves the return, failure position, statement accounting and events. -/
theorem body_preserves (locals : List SourceDecl) (env : Types) (vs : Values) (lim : Limits)
    (off : Nat) (result : Ty) (ret : Expr) (ds : List IRDecl) (s : Span) (v : IR)
    (h : bodyAt env off result ret locals = some (ds,s,v)) :
    sourceBody lim vs off ret locals = irBody lim vs s v ds := by
  induction locals generalizing env vs off ds s v with
  | nil =>
    cases t : typed env (off+7) result ret with
    | none => simp [bodyAt,t] at h
    | some ir =>
      simp [bodyAt,t] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      simp only [sourceBody,irBody,typed_preserves env vs lim (off+7) 1 result ret ir t]
  | cons d rest ih =>
    cases ok : (localBindingName d.name && (env.lookup d.name).isNone) <;> simp only [bodyAt,ok,Bool.false_eq_true,
      Bool.true_eq,if_true,if_false,Option.bind_none,Option.bind_some,reduceCtorEq] at h
    · contradiction
    · cases b : d.bindingType env with
      | none => simp [b] at h
      | some bound =>
        cases tail : bodyAt ((d.name,bound)::env) ((d.span off).stop+1) result ret rest with
        | none => simp [b,tail] at h
        | some pair =>
          rcases pair with ⟨xs,sp,rv⟩
          simp [b,tail] at h
          rcases h with ⟨rfl,rfl,rfl⟩
          simp only [sourceBody,irBody,local_preserves env vs lim off d bound]
          congr 1
          funext _
          congr 1
          funext x
          exact ih ((d.name,bound)::env) ((d.name,x)::vs) ((d.span off).stop+1) xs sp rv tail

#print axioms local_preserves
#print axioms body_preserves
#print axioms typed_preserves
end SciCert.Language.V1.CompilerCalls
