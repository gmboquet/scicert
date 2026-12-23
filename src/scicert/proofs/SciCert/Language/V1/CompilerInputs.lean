import SciCert.Language.V1.CompilerGlobals

/-! An independently supplied exact request seeds immutable input reads.
    Source declarations bind names, kinds and shapes before either evaluator
    runs. Input normalization must fit the declared execution limits. -/
namespace SciCert.Language.V1.CompilerInputs
open SciCert.Language.V1.CompilerNative
open CompilerFunctions
abbrev Bytes := CompilerFunctions.Bytes
abbrev Ty := CompilerFunctions.Ty
abbrev Typed := CompilerFunctions.Typed
abbrev Env := CompilerFunctions.Env

structure Input where
  name : Bytes
  annotation : CompilerArrays.Annotation
  deriving DecidableEq

def Input.bytes (i : Input) : Bytes := ascii "input " ++ i.name ++ ascii ": " ++ i.annotation.bytes ++ ascii ";"
def inputPrefix (inputs : List Input) := inputs.flatMap (fun i => i.bytes ++ [10])
def inputTypes (inputs : List Input) : Option (List (Bytes × Ty)) :=
  inputs.mapM (fun i => do return (i.name,← i.annotation.type))

structure IRInput where
  name : Bytes
  span : Span
  annotationSpan : Span
  annotation : CompilerArrays.Annotation
  type : Ty
  deriving DecidableEq

def lowerInputs (off : Nat) : List Input → Option (List IRInput)
  | [] => some []
  | i::inputs => do
    let ty ← i.annotation.type
    let start := off+8+i.name.length
    let row : IRInput := ⟨i.name,⟨off,off+i.bytes.length⟩,⟨start,start+i.annotation.bytes.length⟩,i.annotation,ty⟩
    return row::(← lowerInputs (off+i.bytes.length+1) inputs)

def scalarMatches : CompilerNative.Ty → CompilerNative.Value → Bool
  | .integer,.number q => q.den == 1
  | .rational,.number _ | .boolean,.boolean _ => true
  | .quantity a,.quantity _ b => a == b
  | .point a x,.point _ b y => a == b && x == y
  | _,_ => false

def dimensions (fuel : Nat) (v : CompilerArrays.Value) : Option (List Nat) := do
  match fuel,v with
  | 0,_ => none
  | _+1,.atom _ => some []
  | _+1,.array [] => some [0]
  | fuel+1,.array (x::xs) =>
    let ds ← dimensions fuel x
    guard (xs.all (fun y => dimensions fuel y == some ds))
    return (xs.length+1)::ds

def valueMatches (fuel : Nat) (t : Ty) (v : CompilerArrays.Value) : Bool :=
  match fuel,t,v with
  | 0,_,_ => false
  | _+1,.atom (.scalar t),.atom (.scalar v) => scalarMatches t v
  | _+1,.atom (.complex t),.atom (.complex r i) =>
    CompilerComplex.scalarType t && scalarMatches t (CompilerComplex.pack t r) && scalarMatches t (CompilerComplex.pack t i)
  | fuel+1,.array _ shape,.array xs =>
    let dims := dimensions 1024 v
    let correct := match shape,dims with
      | none,some ds => ds.length == 1
      | some expected,some actual => expected == actual
      | _,_ => false
    correct && xs.all (valueMatches fuel (CompilerArrays.childType t))
  | _,_,_ => false

def checkedRequest (lim : Limits) (inputs : List Input) (request : Env) : Option Env := do
  let types ← inputTypes inputs
  guard (request.map (fun (name,v) => (name,v.type)) == types)
  guard (request.all (fun (_,v) => valueMatches 1024 v.type v.value &&
    (CompilerArrays.consume 1024 lim 0 lim.maxElements v.type v.value).isOk))
  return request

def lowerProgram (off : Nat) (inputs : List Input) (order : List Bool) (fs : List Fn)
    (ds : List Decl) (types : List (Bytes × Ty)) : Option Program := do
  let requestTypes ← inputTypes inputs
  guard (!inputs.isEmpty && inputs.length ≤ 16 && !ds.isEmpty && inputs.length+fs.length+ds.length ≤ 32)
  let names := inputs.map Input.name ++ fs.map Fn.name ++ ds.map Decl.name
  guard (names.Nodup && names.all moduleBindingName)
  guard (CompilerGlobals.typeAcyclic ds && ds.map Decl.name == types.map Prod.fst)
  let (sourceFns,sourceGlobals) ← CompilerGlobals.locations off order fs ds
  let sigs ← fs.mapM Fn.signature
  let context := requestTypes ++ types
  let funcs ← sourceFns.mapM (fun (offset,f) => CompilerGlobals.lowerFn fs ds sigs context offset f)
  let globals ← sourceGlobals.mapM (fun (offset,d) => CompilerGlobals.lowerBinding sigs context offset d)
  guard (globals.map (fun d => (d.name,d.type)) == types)
  guard (ds.any (fun d => d.name == ascii "result"))
  return ⟨funcs,globals⟩

def seed (request : Env) (state : CompilerGlobals.State) : CompilerGlobals.State :=
  {state with globals:=request ++ state.globals}
def withInputs (request : Env) (act : CompilerGlobals.M α) : CompilerGlobals.M α :=
  fun state => act (seed request state)

def sourceProgram (lim : Limits) (off : Nat) (inputs : List Input) (request : Env)
    (order : List Bool) (fs : List Fn) (ds : List Decl) (types : List (Bytes × Ty)) : CompilerGlobals.M Typed := do
  let some values := checkedRequest lim inputs request | CompilerGlobals.failure .numericType ⟨0,0⟩
  let some requestTypes := inputTypes inputs | CompilerGlobals.failure .numericType ⟨0,0⟩
  withInputs values (CompilerGlobals.sourceProgram lim off order fs ds (requestTypes ++ types))

def irProgram (lim : Limits) (inputs : List Input) (request : Env) (p : Program) : CompilerGlobals.M Typed := do
  let some values := checkedRequest lim inputs request | CompilerGlobals.failure .numericType ⟨0,0⟩
  withInputs values (CompilerGlobals.irProgram lim p)

def serializedRequest (request : Env) : Option (List (Bytes × CompilerArrays.Wire)) :=
  request.mapM (fun (name,v) => do return (name,← CompilerArrays.serialized (some v)))

/-- A declared input cannot be replaced by a request of another name or kind. -/
theorem mismatched_request_never_admitted (lim : Limits) (inputs : List Input) (request : Env)
    (types : List (Bytes × Ty)) (declared : inputTypes inputs = some types)
    (different : request.map (fun (name,v) => (name,v.type)) ≠ types) :
    checkedRequest lim inputs request = none := by
  simp [checkedRequest,declared,different,guard]

/-- Seeding an input read preserves the rest of the runtime and never evaluates
    an arbitrary initializer for an already supplied value. -/
theorem seeded_input_never_initializes (request : Env) (name : Bytes) (value : Typed)
    (initializer : CompilerGlobals.M Typed) (state : CompilerGlobals.State)
    (found : request.lookup name = some value) :
    CompilerGlobals.cached name initializer (seed request state) = (.ok value,seed request state) := by
  apply CompilerGlobals.cached_global_never_reinitializes
  simp [seed,List.lookup_append,found]

#print axioms mismatched_request_never_admitted
#print axioms seeded_input_never_initializes
end SciCert.Language.V1.CompilerInputs
