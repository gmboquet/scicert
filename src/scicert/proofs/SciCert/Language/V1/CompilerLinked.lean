import SciCert.Language.V1.CompilerNative

/-! Original source spelling, import-scoped name resolution, and typed IR with
    original-file offsets. Module hashes are host-computed from exact bytes. -/
namespace SciCert.Language.V1.CompilerLinked
open SciCert.Language.V1.CompilerNative
abbrev Bytes := List UInt8
abbrev Names := List (Bytes × Bytes)

structure Id where
  name : Bytes
  version : Bytes
  hash : Bytes -- lowercase SHA-256 hex
  deriving DecidableEq, Repr

structure Edge where
  target : Id
  aliasName : Option Bytes
  deriving DecidableEq, Repr

/-- A rejected original namespace site cannot become admissible through
    later symbol selection, type projection or execution. -/
def namespaceGuard (allowed : Bool) : Option _root_.Unit :=
  if allowed then some () else none

theorem namespace_guard_rejection (allowed : Bool) (blocked : allowed = false) :
    namespaceGuard allowed = none := by simp [namespaceGuard,blocked]

#print axioms namespace_guard_rejection

def Edge.scope (edge : Edge) := edge.aliasName.getD edge.target.name
def Edge.bytes (edge : Edge) := ascii "import " ++ edge.target.name ++ ascii " version \"" ++
  edge.target.version ++ [34] ++ (edge.aliasName.map (fun x => ascii " as " ++ x)).getD [] ++ ascii ";\n"

structure File where
  id : Id
  edges : List Edge
  decls : List SourceDecl
  deriving DecidableEq, Repr

def File.prefix (f : File) := namedModulePrefix f.id.name f.id.version ++ f.edges.flatMap Edge.bytes
def File.bytes (f : File) := f.prefix ++ encodeDecls f.decls

def internal (id : Id) (name : Bytes) := ascii "__scl_import_" ++ id.hash ++ [95] ++ name
def identifier (s : Bytes) := CompilerNative.bindingIdentifier s

def pathParts (first : Bool) : Bytes → Bool
  | [] => !first
  | c :: cs =>
    if first then identifier [c] && pathParts false cs
    else if c == 46 then pathParts true cs
    else (identifier [c] || (48 ≤ c && c ≤ 57)) && pathParts false cs

def Id.valid (id : Id) :=
  sourceHeader id.name id.version &&
  id.hash.length == 64 && id.hash.all (fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))

structure Slot where
  owner : Id
  decl : SourceDecl
  atByte : Nat
  linkedName : Bytes
  visible : Names
  deriving Repr, DecidableEq

structure Export where
  owner : Id
  name : Bytes
  linked : Bytes
  extent : Span
  deriving Repr, DecidableEq

def Slot.exported (s : Slot) : Export := ⟨s.owner,s.decl.name,s.linkedName,s.decl.span s.atByte⟩
def File.selections (f : File) := f.edges.map (fun e => (e.scope, e.target))

def scopeFor (files : List File) (edge : Edge) : Option Names := do
  let lib ← files.find? (fun f => decide (f.id = edge.target))
  guard (!lib.decls.isEmpty)
  return lib.decls.map (fun d => (edge.scope ++ [46] ++ d.name, internal lib.id d.name))

def slots (id : Id) (isRoot : Bool) (visible : Names) (atByte : Nat) : List SourceDecl → List Slot
  | [] => []
  | d :: ds =>
    let linked := if isRoot then d.name else internal id d.name
    ⟨id, d, atByte, linked, visible⟩ ::
      slots id isRoot ((d.name, linked) :: visible) ((d.span atByte).stop + 1) ds

def planFrom (root : Id) (prior : List File) : List File → Option (List Slot)
  | [] => some []
  | f :: fs => do
    let names := f.decls.map SourceDecl.name
    let scopes := f.edges.map Edge.scope
    namespaceGuard (f.decls.all (fun d => d.namespaceClear scopes []))
    guard (f.id.valid && f.edges.all (fun e => e.aliasName.all identifier) && names.all moduleBindingName && names.Nodup && scopes.Nodup && !names.isEmpty &&
      !(prior.any (fun old => old.id.name == f.id.name && old.id.version == f.id.version)))
    -- An import alias cannot coincide with, or be nested in, a local declaration.
    guard (names.all (fun n => scopes.all (fun s => s != n && !(n ++ [46]).isPrefixOf s)))
    let visible := (← f.edges.mapM (scopeFor prior)).flatten
    guard ((visible.map Prod.fst).Nodup)
    let following ← planFrom root (f :: prior) fs
    return slots f.id (decide (f.id = root)) visible f.prefix.length f.decls ++ following

def plan (root : Id) (files : List File) : Option (List Slot) := do
  let last ← files.getLast?
  guard (1 < files.length && last.id == root && (last.decls.getLast?).map SourceDecl.name == some (ascii "result"))
  -- Every non-root file must be reached. Since every edge points strictly back
  -- in the order and the root is last, this also excludes disconnected graphs.
  guard ((files.dropLast).all (fun f => files.any (fun p => p.edges.any (fun e => e.target == f.id))))
  let rows ← planFrom root [] files
  guard ((rows.map Slot.linkedName).Nodup)
  return rows

def targetName (names : Names) (name : Bytes) := (names.lookup name).getD []

def materialize {α} (read : Bytes → Option α) : List Bytes → List (Bytes × α)
  | [] => []
  | k :: ks => match read k with
    | none => materialize read ks
    | some v => (k,v) :: materialize read ks

theorem materialize_lookup {α} (read : Bytes → Option α) (ks : List Bytes) (q : Bytes) :
    (materialize read ks).lookup q = if q ∈ ks then read q else none := by
  induction ks with
  | nil => simp [materialize]
  | cons k ks ih =>
    by_cases eq : q = k
    · subst k; cases h : read q <;> simp [materialize,h,ih]
    · cases h : read k <;> simp [materialize,h,List.lookup_cons,eq,beq_eq_false_iff_ne.mpr eq,ih]

def localEnv {α} (names : Names) (env : List (Bytes × α)) :=
  materialize (fun k => env.lookup (targetName names k)) (names.map Prod.fst)

theorem scoped_lookup {α : Type} (names : Names) (env : List (Bytes × α)) (empty : env.lookup [] = none) (k : Bytes) :
    (localEnv names env).lookup k = env.lookup (targetName names k) := by
  unfold localEnv
  rw [materialize_lookup]
  split
  · rfl
  · rename_i absent
    have missing : names.lookup k = none := by
      apply List.lookup_eq_none_iff.mpr
      intro pair member
      apply bne_iff_ne.mpr
      intro eq
      exact absent (List.mem_map.mpr ⟨pair,member,eq.symm⟩)
    simp [targetName,missing,empty]

def renameIR (names : Names) : IR → IR
  | .name at' ty b => .name at' ty (targetName names b)
  | .number at' ty n => .number at' ty n
  | .boolean at' ty b => .boolean at' ty b
  | .quantity at' ty n u => .quantity at' ty n u
  | .affine at' ty op sites x => .affine at' ty op sites (renameIR names x)
  | .unary at' ty op x => .unary at' ty op (renameIR names x)
  | .binary at' ty op x y => .binary at' ty op (renameIR names x) (renameIR names y)
  | .conditional at' ty c x y => .conditional at' ty (renameIR names c) (renameIR names x) (renameIR names y)

/-- Renaming reads to unique linked exports leaves every execution observation
    unchanged whenever the two lexical environments agree on those lookups. -/
theorem rename_preserves (names : Names) (src dst : List (Bytes × Value)) (lim : Limits)
    (agree : ∀ k, src.lookup k = dst.lookup (targetName names k)) (depth : Nat) (ir : IR) :
    evalIRIn src lim depth ir = evalIRIn dst lim depth (renameIR names ir) := by
  induction ir generalizing depth with
  | name span ty k => simp [renameIR, evalIRIn, agree]
  | number | boolean | quantity => rfl
  | affine s t op sites arg ih => simp only [renameIR, evalIRIn, ih]
  | unary s t op arg ih => simp only [renameIR, evalIRIn, ih]
  | binary s t op x y hx hy => simp only [renameIR, evalIRIn, hx, hy]
  | conditional s t c x y hc hx hy => simp only [renameIR, evalIRIn, hc, hx, hy]

def lower (types : List (Bytes × Ty)) : List Slot → Option (List IRDecl)
  | [] => some []
  | s :: ss => do
    if s.linkedName = [] then none else pure ()
    let scope := localEnv s.visible types
    let bound ← s.decl.bindingType scope
    let row := s.decl.lower scope s.atByte bound
    let following ← lower ((s.linkedName,bound) :: types) ss
    return { row with name := s.linkedName, rhs := renameIR s.visible row.rhs } :: following

def run (limits : Limits) (values : List (Bytes × Value)) : List Slot → EvalM Value
  | [] => match values.lookup (ascii "result") with
    | some value => pure value
    | none => fail .numericType ⟨0,0⟩
  | s :: ss => do
    let v ← evalSourceIn (localEnv s.visible values) limits (s.decl.rhsOffset s.atByte) 0 s.decl.rhs
    emit limits (.binding (s.decl.span s.atByte))
    run limits ((s.linkedName,v) :: values) ss

theorem lower_decl_preserves (s : Slot) (types : List (Bytes × Ty)) (values : List (Bytes × Value))
    (empty : values.lookup [] = none) (limits : Limits) (bound : Ty) :
    evalSourceIn (localEnv s.visible values) limits (s.decl.rhsOffset s.atByte) 0 s.decl.rhs =
    evalIRIn values limits 0 (renameIR s.visible (s.decl.lower (localEnv s.visible types) s.atByte bound).rhs) := by
  rw [← rename_preserves s.visible (localEnv s.visible values) values limits (scoped_lookup _ _ empty)]
  unfold SourceDecl.lower
  dsimp only
  split <;> simp only [widening_preserves_evaluation, evalSourceIn_evalIRIn (localEnv s.visible types)]

theorem lower_preserves (limits : Limits) (rs : List Slot) (types : List (Bytes × Ty))
    (vs : List (Bytes × Value)) (ir : List IRDecl) (empty : vs.lookup [] = none)
    (translation : lower types rs = some ir) :
    run limits vs rs = evalIRDecls limits vs ir := by
  induction rs generalizing types vs ir with
  | nil => simp [lower] at translation; subst ir; rfl
  | cons s ss ih =>
    by_cases blank : s.linkedName = []
    · simp [lower,blank] at translation
    · cases h : s.decl.bindingType (localEnv s.visible types) with
      | none => simp [lower,blank,h] at translation
      | some bound =>
        cases tail : lower ((s.linkedName,bound)::types) ss with
        | none => simp [lower,blank,h,tail] at translation
        | some rest =>
          simp [lower,blank,h,tail] at translation
          subst ir
          simp only [run, evalIRDecls, lower_decl_preserves s types vs empty limits bound]
          congr 1
          funext value
          exact congrArg (fun (action : EvalM Value) => do
            emit limits (.binding (s.decl.span s.atByte)); action)
            (ih ((s.linkedName,bound)::types) ((s.linkedName,value)::vs) rest
              (by simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm blank),empty]) tail)

theorem graph_preserves (root : Id) (files : List File) (limits : Limits) (ir : List IRDecl)
    (translation : (plan root files).bind (lower []) = some ir) :
    (plan root files).map (fun rs => declOutcome (run limits [] rs)) =
      some (declOutcome (evalIRDecls limits [] ir)) := by
  cases h : plan root files with
  | none => simp [h] at translation
  | some rs =>
    have compiled : lower [] rs = some ir := by simpa [h] using translation
    exact congrArg (fun action => some (declOutcome action)) (lower_preserves limits rs [] [] ir rfl compiled)

#print axioms scoped_lookup
#print axioms graph_preserves
#print axioms lower_preserves
#print axioms rename_preserves
end SciCert.Language.V1.CompilerLinked
