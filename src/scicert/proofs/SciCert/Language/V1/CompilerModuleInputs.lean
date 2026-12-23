import SciCert.Language.V1.CompilerModules

/-! Independently supplied requests for source-owned imported inputs.
    Original lexical scopes, adopted export identities, immutable input caches
    and file-qualified positions remain separate from the linked IR evaluator. -/
namespace SciCert.Language.V1.CompilerModuleInputs
open SciCert.Language.V1.CompilerNative
open CompilerFunctions
abbrev Id := CompilerModules.Id
abbrev File := CompilerModules.File
abbrev Export := CompilerModules.Export
abbrev Env := CompilerFunctions.Env
abbrev Ty := CompilerFunctions.Ty
abbrev Bytes := CompilerFunctions.Bytes
abbrev M := CompilerGlobals.M

def declarations (p : CompilerModules.Plan) : List CompilerInputs.Input :=
  p.inputs.map (fun i => ⟨i.linked,i.source.annotation⟩)

def checkedRequest (lim : Limits) (root : Id) (files : List File) (exports : List Export)
    (request : Env) : Option Env := do
  let p ← CompilerModules.plan root files exports
  guard (!p.inputs.isEmpty)
  CompilerInputs.checkedRequest lim (declarations p) request

def resolvePath (files : List File) (exports : List Export) : Nat → Id → Bytes → Option Bytes
  | 0,_,_ => none
  | fuel+1,owner,address => do
    if let some entry := CompilerModules.target exports owner address then
      if entry.input then return entry.linked else none
    else
      let file ← files.find? (fun f => decide (f.id = owner))
      let edge ← file.edges.find? (fun e => (e.scope ++ [46]).isPrefixOf address)
      guard ((file.selections.lookup edge.scope).isNone)
      resolvePath files exports fuel edge.target (address.drop (edge.scope.length+1))

def resolveAddress (root : Id) (files : List File) (exports : List Export) (address : Bytes) : Option Bytes :=
  match exports.find? (fun e => e.input && e.linked == address) with
  | some e => some e.linked
  | none => resolvePath files exports (files.length+1) root address

def adoptRequest (root : Id) (files : List File) (exports : List Export)
    (request : List (Bytes × CompilerArrays.Wire)) : Option (List (Bytes × CompilerArrays.Wire)) := do
  let values ← request.mapM (fun (name,value) => do return (← resolveAddress root files exports name,value))
  guard ((values.map Prod.fst).Nodup)
  return values

def requestMatches (root : Id) (files : List File) (exports : List Export)
    (original : List (Bytes × CompilerArrays.Wire)) (values : Env) : Bool :=
  match adoptRequest root files exports original,CompilerInputs.serializedRequest values with
  | some expected,some actual => expected.length == actual.length &&
    decide ((actual.map Prod.fst).Nodup) && expected.all (fun (name,value) => actual.lookup name == some value)
  | _,_ => false

def lowerProgram (root : Id) (files : List File) (exports : List Export) (types : List (Bytes × Ty)) :
    Option (List CompilerInputs.IRInput × Program) := do
  let p ← CompilerModules.plan root files exports
  guard (!p.inputs.isEmpty)
  let program ← CompilerModules.lowerPlan p files types
  return (p.inputs.map CompilerModules.Input.ir,program)

def sourceProgram (lim : Limits) (root : Id) (files : List File) (exports : List Export)
    (request : Env) (types : List (Bytes × Ty)) : M Typed := do
  let some values := checkedRequest lim root files exports request | CompilerGlobals.failure .numericType ⟨0,0⟩
  CompilerInputs.withInputs values (CompilerModules.sourceProgram lim root files exports types)

def irProgram (lim : Limits) (root : Id) (files : List File) (exports : List Export)
    (request : Env) (program : Program) : M Typed := do
  let some values := checkedRequest lim root files exports request | CompilerGlobals.failure .numericType ⟨0,0⟩
  CompilerInputs.withInputs values (CompilerGlobals.irProgram lim program)

/-- A module graph containing any input cannot pass the closed-program profile,
    including when that input is never read and cannot change the result. -/
theorem input_modules_are_not_closed (root : Id) (files : List File) (exports : List Export)
    (types : List (Bytes × Ty)) (p : CompilerModules.Plan)
    (selected : CompilerModules.plan root files exports = some p) (hasInputs : p.inputs ≠ []) :
    CompilerModules.lowerProgram root files exports types = none := by
  simp [CompilerModules.lowerProgram,selected,hasInputs,guard]

#print axioms input_modules_are_not_closed
end SciCert.Language.V1.CompilerModuleInputs
