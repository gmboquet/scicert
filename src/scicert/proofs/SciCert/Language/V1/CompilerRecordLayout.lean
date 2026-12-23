import SciCert.Language.V1.CompilerRecordModuleRequests
import SciCert.Language.V1.Parser

/-! Connect the byte addresses used by the nominal interpreter to actual
    author locations. No source layout or position table is supplied by
    the certificate. Both token streams and all expression boundaries are
    recovered here. -/
namespace SciCert.Language.V1.CompilerRecordLayout
open CompilerNative

abbrev Bytes := List UInt8
abbrev File := CompilerRecordLinking.File
abbrev Id := CompilerLinked.Id
abbrev Export := CompilerRecordLinking.Export
abbrev Pair := Span × Span
abbrev Translation := CompilerRecordModules.Translation
abbrev Outcome := CompilerRecordGlobals.Outcome
abbrev Types := List (Bytes × CompilerRecords.Ty)
abbrev Env := CompilerRecords.Env

def extent (s : Parser.Span) : Span := ⟨s.start,s.finish⟩

def pair (a b : Parser.Span) : Pair := (extent a, extent b)

/-- Group erasure widens the containing node's span exactly as the host
    parser does. Still require the same precedence, associativity, call
    arity, field paths and argument labels. -/
def expressionSites : Nat → Parser.Expr → Parser.Expr → Option (List Pair)
  | 0,_,_ => none
  | fuel+1,a,b => do
    let here := pair a.span b.span
    let descend : List Parser.Expr → List Parser.Expr → Option (List Pair) := fun xs ys => do
      guard (xs.length == ys.length)
      let parts ← (xs.zip ys).mapM (fun (x,y) => expressionSites fuel x y)
      pure (here :: parts.flatten)
    match a,b with
    | .number _ x,.number _ y | .name _ x,.name _ y | .string _ x,.string _ y =>
      guard (x == y)
      return [here]
    | .boolean _ x,.boolean _ y =>
      guard (x == y)
      return [here]
    | .unary _ op x,.unary _ op' y =>
      guard (op == op')
      descend [x] [y]
    | .binary _ op x u,.binary _ op' y v =>
      guard (op == op')
      descend [x,u] [y,v]
    | .conditional _ c x u,.conditional _ d y v => descend [c,x,u] [d,y,v]
    | .field _ x n,.field _ y m =>
      guard (n == m)
      descend [x] [y]
    | .array _ xs,.array _ ys => descend xs ys
    | .index _ x xs,.index _ y ys =>
      -- The expression parser sees the unit suffix as a postfix. A
      -- parenthesized number followed by an index is no quantity literal.
      if let .number s n := y then guard (s.finish == s.start + n.length)
      descend (x::xs) (y::ys)
    | .call _ x ss ns xs,.call _ y ts ms ys =>
      guard (ns == ms && ss.length == ts.length)
      let children ← descend (x::xs) (y::ys)
      return children ++ (ss.zip ts).map (fun (s,t) => pair s t)
    | _,_ => none

structure Sites where
  tokens : List Pair := []
  expressions : List Pair := []

def align : Nat → List Parser.Token → List Parser.Token → Sites → Option Sites
  | _,[],[],sites => some sites
  | fuel+1,x::xs,y::ys,sites => do
    guard (x.kind == y.kind)
    -- EOF shares the previous token's end in a compact spelling. It must
    -- not extend a declaration into comments or blank lines at the cutoff.
    if x.kind == .eof then
      guard (xs.isEmpty && ys.isEmpty)
      return sites
    let sites := {sites with tokens := pair x.location y.location :: sites.tokens}
    if x.kind == .symbol "=" || x.kind == .word "return" then
      let (a,rest) ← Parser.parseExpression Parser.defaultLimits (Parser.parserFuel xs) 0 xs
      let (b,other) ← Parser.parseExpression Parser.defaultLimits (Parser.parserFuel ys) 0 ys
      guard (rest.head?.map (·.kind) == some (.symbol ";") &&
             other.head?.map (·.kind) == some (.symbol ";"))
      let rows ← expressionSites 1024 (Parser.eraseGroups a) (Parser.eraseGroups b)
      align fuel rest other {sites with expressions := rows ++ sites.expressions}
    else
      align fuel xs ys sites
  | _,_,_,_ => none

def significant (tokens : List Parser.Token) : List Parser.TokenKind :=
  (tokens.map (·.kind)).filter (fun k => k != .symbol "(" && k != .symbol ")")

structure Layout where
  id : Id
  size : Nat
  sites : Option Sites

def recover (file : File) (original : Id × Bytes) : Option Layout := do
  let encoded ← file.bytes
  guard (file.id == original.1 && original.2.length ≤ 8192 && encoded.length ≤ 8192)
  guard (CompilerModules.readSelections file.id file.edges encoded == some file.selections)
  if encoded == original.2 then return ⟨file.id,encoded.length,none⟩
  let left ← Parser.lex Parser.defaultLimits encoded
  let right ← Parser.lex Parser.defaultLimits original.2
  guard (significant left == significant right)
  let sites ← align (left.length+1) left right {}
  return ⟨file.id,original.2.length,some sites⟩

def recoverAll (files : List File) (originals : List (Id × Bytes)) : Option (List Layout) := do
  guard (files.length == originals.length)
  (files.zip originals).mapM (fun (file,original) => recover file original)

/-- Statements and annotations span exact token endpoints. Expressions and
    arguments use parser nodes because grouping can add or remove endpoints. -/
def endpoints (rows : List Pair) (s : Span) : Option Span := do
  let a ← rows.find? (fun row => row.1.start == s.start)
  let b ← rows.find? (fun row => row.1.stop == s.stop)
  guard (a.2.start < b.2.stop)
  return ⟨a.2.start,b.2.stop⟩

def Layout.project (layout : Layout) (s : Span) : Option Span := do
  match layout.sites with
  | none => return s
  | some sites =>
    if let some entry := sites.expressions.find? (fun p => p.1 == s) then return entry.2
    endpoints sites.tokens s

def internalExports (layouts : List Layout) (exports : List Export) : Option (List Export) :=
  exports.mapM (fun e => do
    let layout ← layouts.find? (fun l => l.id == e.owner)
    match layout.sites with
    | none => return e
    | some sites =>
      let s ← endpoints (sites.tokens.map Prod.swap) e.extent
      guard (layout.project s == some e.extent)
      return {e with extent := s})

def project (layouts : List Layout) (s : Span) : Option Span := do
  let index := s.start / CompilerModules.stride
  let base := index * CompilerModules.stride
  let layout ← layouts[index]?
  guard (s.start ≤ s.stop && s.stop < base + CompilerModules.stride)
  let location ← layout.project ⟨s.start-base,s.stop-base⟩
  guard (location.stop ≤ layout.size)
  return CompilerModules.tagSpan base location

/-- Check the same literal restrictions as the source projector. Arbitrary
    computations cannot hide below a leaf with a single recovered span. -/
def operation (move : Span → Option Span) (op : CompilerRecordFunctions.Operation) :
    Option CompilerRecordFunctions.Operation := do
  match op with
  | .base (.base (.base (.number s t n))) =>
    return .base (.base (.base (.number (← move s) t n)))
  | .base (.base (.base (.quantity s t n u))) =>
    return .base (.base (.base (.quantity (← move s) t n u)))
  | .base (.base (.base (.boolean s t b))) =>
    return .base (.base (.base (.boolean (← move s) t b)))
  | .base _ => none
  | .invoke s sig labels ss =>
    return .invoke (← move s) sig labels (← ss.mapM move)
  | .construct n s labels ss positions fields result effects =>
    return .construct n (← move s) labels (← ss.mapM move) positions fields result effects
  | .builtin code s => return .builtin code (← move s)
  | .affine code sites =>
    return .affine code ⟨← move sites.callee,← sites.strings.mapM move⟩
  | .name _ | .field .. | .unary _ | .binary _ | .conditional | .array | .index => return op

abbrev IR := CompilerRecordFunctions.IR

def expression (move : Span → Option Span) : Nat → IR → Option IR
  | 0,_ => none
  | fuel+1,.node s t op xs => do
    return .node (← move s) t (← operation move op) (← xs.mapM (expression move fuel))

def binding (move : Span → Option Span) (d : CompilerRecordFunctions.IRDecl) :
    Option CompilerRecordFunctions.IRDecl := do
  let ann ← d.annotation.mapM (fun (s,a,t) => do return (← move s,a,t))
  return {d with span := ← move d.span, value := ← expression move 1024 d.value, annotation := ann}

def fn (move : Span → Option Span) (f : CompilerRecordFunctions.IRFn) :
    Option CompilerRecordFunctions.IRFn := do
  let params ← f.params.mapM (fun p => do
    return {p with span := ← move p.span, annSpan := ← move p.annSpan})
  let limit ← f.limit.mapM (fun (s,n) => do return (← move s,n))
  let locals ← f.locals.mapM (binding move)
  return {f with span := ← move f.span, params := params, resultSpan := ← move f.resultSpan,
                 limit := limit, locals := locals, retSpan := ← move f.retSpan,
                 ret := ← expression move 1024 f.ret}

def translationAt (layouts : List Layout) (t : Translation) : Option Translation := do
  let move := project layouts
  let schemas ← t.schemas.mapM (fun s => do
    let fields ← s.fields.mapM (fun f => do
      return {f with span := ← move f.span, annotationSpan := ← move f.annotationSpan})
    return {s with span := ← move s.span, fields := fields})
  let inputs ← t.inputs.mapM (fun i => do
    return {i with span := ← move i.span, annotationSpan := ← move i.annotationSpan})
  let fs ← t.program.functions.mapM (fn move)
  let ds ← t.program.declarations.mapM (binding move)
  return ⟨schemas,inputs,⟨fs,ds⟩⟩

structure Program where
  layouts : List Layout
  plan : CompilerRecordModules.Plan

def select (root : Id) (files : List File) (originals : List (Id × Bytes)) (exports : List Export) :
    Option Program := do
  let layouts ← recoverAll files originals
  let rows ← internalExports layouts exports
  let plan ← CompilerRecordModules.selectedPlan root files rows
  return ⟨layouts,plan⟩

def lower (p : Program) (types : Types) : Option Translation := do
  translationAt p.layouts (← CompilerRecordModules.lowerPlan p.plan types)

/-- The source evaluator uses the syntax tree's internal byte addresses.
    Recover the author's trace and failure locations before comparison. -/
def sourceExecution (p : Program) (types : Types) (lim : Limits) (request : Env) :
    Option Outcome := do
  let _ ← lower p types
  let result := CompilerRecordGlobals.outcome (CompilerRecordModules.sourceProgram p.plan types lim request)
  let trace ← result.trace.mapM (fun e => do
    return CompilerModules.atSpan (← project p.layouts (CompilerModules.eventSpan e)) e)
  let failure ← result.failureSpan.mapM (project p.layouts)
  return {result with trace := trace, failureSpan := failure}

/-- Execute the submitted typed tree at its actual original spans. -/
def irExecution (p : Program) (types : Types) (lim : Limits) (request : Env)
    (target : Translation) : Option Outcome := do
  guard ((← lower p types) == target)
  let inputs ← CompilerRecordModules.requestInputs p.plan
  return CompilerRecordGlobals.outcome
    (CompilerRecordGlobals.irProgram p.plan.schemas lim inputs request target.program)

def originalSpan (p : Program) (s : Span) : Option (Bytes × Span) := do
  let index := s.start / CompilerModules.stride
  let base := index * CompilerModules.stride
  let layout ← p.layouts[index]?
  guard (s.start ≤ s.stop && s.stop ≤ base + layout.size)
  return (layout.id.hash, ⟨s.start-base,s.stop-base⟩)

def originalTrace (p : Program) (events : List Event) : Option (List CompilerModules.WireEvent) :=
  events.mapM (fun e => do
    let (source,s) ← originalSpan p (CompilerModules.eventSpan e)
    return ⟨source,CompilerModules.atSpan s e⟩)

def originalFailure (p : Program) (failure : Option Span) : Option (Option (Bytes × Span)) :=
  failure.mapM (originalSpan p)

end SciCert.Language.V1.CompilerRecordLayout
