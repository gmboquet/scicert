import SciCert.Language.V1.CompilerRecords
import SciCert.Wire.Fields

/-! Original request bytes seed concrete record/array values. Normalization is
    separate from bounded expression reads, including unused record inputs. -/
namespace SciCert.Language.V1.CompilerRecordInputs
open SciCert.Language.V1.CompilerNative
open CompilerRecords
abbrev Bytes := List UInt8
abbrev Ty := CompilerRecords.Ty
abbrev Value := CompilerRecords.Value
abbrev Typed := CompilerRecords.Typed
abbrev Env := CompilerRecords.Env
abbrev Annotation := CompilerRecords.Annotation
abbrev IRDecl := CompilerRecords.IRDecl
abbrev Dimension := CompilerNative.Dimension
abbrev Json := SciCert.Wire.Value

def text (bytes : Bytes) : String := String.mk (bytes.map (fun b => Char.ofNat b.toNat))
def asciiBytes (text : String) : Bytes := text.toList.map (fun c => UInt8.ofNat c.toNat)
def jsonLimits : SciCert.Wire.Limits := ⟨16384,256,32768,16384⟩

structure Input where
  name : Bytes
  annotation : Annotation
  deriving DecidableEq

def Input.bytes (i : Input) := ascii "input " ++ i.name ++ ascii ": " ++ i.annotation.bytes ++ [59]
def inputPrefix (inputs : List Input) := inputs.flatMap (fun i => i.bytes ++ [10])
def inputTypes (schemas : List Schema) (inputs : List Input) : Option (List (Bytes × Ty)) :=
  inputs.mapM (fun i => do
    let ty ← i.annotation.type
    guard (typeValid schemas ty)
    return (i.name,ty))

structure IRInput where
  name : Bytes
  span : Span
  annotationSpan : Span
  annotation : Annotation
  type : Ty
  deriving DecidableEq

def lowerInputs (off : Nat) : List Input → Option (List IRInput)
  | [] => some []
  | i::rest => do
    let ty ← i.annotation.type
    let start := off+8+i.name.length
    return ⟨i.name,⟨off,off+i.bytes.length⟩,⟨start,start+i.annotation.bytes.length⟩,i.annotation,ty⟩::
      (← lowerInputs (off+i.bytes.length+1) rest)

def lowerProgram (off : Nat) (schemas : List Schema) (inputs : List Input) (ds : List Decl) :
    Option (List IRSchema × List IRInput × List IRDecl) := do
  guard (schemasValid schemas && !inputs.isEmpty && inputs.length ≤ 16 && !ds.isEmpty && ds.length ≤ 32 &&
    ds.getLast?.any (fun d => d.name == ascii "result") && ds.dropLast.all (fun d => d.name != ascii "result"))
  let names := schemas.map Schema.name ++ inputs.map Input.name ++ ds.map Decl.name
  guard (names.Nodup && (inputs.map Input.name).all moduleBindingName)
  let types ← inputTypes schemas inputs
  let ss ← lowerSchemas off schemas
  let inputStart := off+(schemas.map (fun s => s.bytes.length+1)).sum
  let ins ← lowerInputs inputStart inputs
  let code ← lowerDecls schemas types (inputStart+(inputPrefix inputs).length) ds
  return (ss,ins,code)

def integer? : Json → Option Int | .integer n => some n | _ => none
def dimension? (value : Json) : Option Dimension := do
  let .array xs := value | none
  let [a,b,c,d,e,f,g] ← xs.mapM integer? | none
  let result : Dimension := ⟨a,b,c,d,e,f,g⟩
  guard result.valid
  return result

def scalarDescriptor (ty : CompilerNative.Ty) (value : Json) : Option _root_.Unit := do
  let fields ← SciCert.Wire.Fields.object? ["name","arguments"] value
  let .string name ← SciCert.Wire.Fields.field? fields "name" | none
  let .array args ← SciCert.Wire.Fields.field? fields "arguments" | none
  match ty,args with
  | .integer,[] => SciCert.Wire.Fields.literal? "Integer" (.string name)
  | .rational,[] => SciCert.Wire.Fields.literal? "Rational" (.string name)
  | .quantity d,[a] => do
    guard (name == "Quantity" && (← dimension? a) == d)
    return ()
  | _,_ => none

def scalar (ty : CompilerNative.Ty) (value : Json) : Option CompilerNative.Value := do
  match ty with
  | .boolean =>
    let fields ← SciCert.Wire.Fields.object? ["kind","value"] value
    let _ ← SciCert.Wire.Fields.literal? "bool" (← SciCert.Wire.Fields.field? fields "kind")
    let .bool b ← SciCert.Wire.Fields.field? fields "value" | none
    return .boolean b
  | .integer | .rational =>
    let fields ← SciCert.Wire.Fields.object? ["kind","value"] value
    let _ ← SciCert.Wire.Fields.literal? "number" (← SciCert.Wire.Fields.field? fields "kind")
    let q ← SciCert.Wire.Fields.rational? 16384 (← SciCert.Wire.Fields.field? fields "value")
    guard (ty != .integer || q.den == 1)
    return .number q
  | .quantity d =>
    let fields ← SciCert.Wire.Fields.object? ["kind","value","dimension"] value
    let _ ← SciCert.Wire.Fields.literal? "quantity" (← SciCert.Wire.Fields.field? fields "kind")
    let q ← SciCert.Wire.Fields.rational? 16384 (← SciCert.Wire.Fields.field? fields "value")
    guard ((← dimension? (← SciCert.Wire.Fields.field? fields "dimension")) == d)
    return .quantity q d
  | .point d origin =>
    let fields ← SciCert.Wire.Fields.object? ["kind","value","dimension","origin"] value
    let _ ← SciCert.Wire.Fields.literal? "affine_point" (← SciCert.Wire.Fields.field? fields "kind")
    let q ← SciCert.Wire.Fields.rational? 16384 (← SciCert.Wire.Fields.field? fields "value")
    guard ((← dimension? (← SciCert.Wire.Fields.field? fields "dimension")) == d)
    let .string actual ← SciCert.Wire.Fields.field? fields "origin" | none
    guard (asciiBytes actual == origin)
    return .point q d origin

def coordinate : CompilerNative.Value → Option Rat
  | .number q | .quantity q _ => some q | _ => none

/-- Source-owned types determine every expected field, tag and array axis.
    The decoder never infers a nominal type from observed values. -/
def decodeValue (schemas : List Schema) : Nat → Ty → Json → Option Value
  | 0,_,_ => none
  | fuel+1,ty,value => do
    match ty with
    | .string =>
      let fields ← SciCert.Wire.Fields.object? ["kind","value"] value
      let _ ← SciCert.Wire.Fields.literal? "string" (← SciCert.Wire.Fields.field? fields "kind")
      let .string s ← SciCert.Wire.Fields.field? fields "value" | none
      guard (s.toList.all (fun c => 32 ≤ c.toNat && c.toNat ≤ 126))
      return .string (asciiBytes s)
    | .base (.atom (.scalar t)) =>
      return .base ⟨.atom (.scalar t),.atom (.scalar (← scalar t value))⟩
    | .base (.atom (.complex t)) =>
      let fields ← SciCert.Wire.Fields.object? ["kind","component_type","real","imag"] value
      let _ ← SciCert.Wire.Fields.literal? "complex" (← SciCert.Wire.Fields.field? fields "kind")
      let _ ← scalarDescriptor t (← SciCert.Wire.Fields.field? fields "component_type")
      let r ← coordinate (← scalar t (← SciCert.Wire.Fields.field? fields "real"))
      let i ← coordinate (← scalar t (← SciCert.Wire.Fields.field? fields "imag"))
      return .base ⟨.atom (.complex t),.atom (.complex r i)⟩
    | .base (.array a shape) =>
      let fields ← SciCert.Wire.Fields.object? ["kind","items"] value
      let _ ← SciCert.Wire.Fields.literal? "array" (← SciCert.Wire.Fields.field? fields "kind")
      let .array xs ← SciCert.Wire.Fields.field? fields "items" | none
      let ys ← xs.mapM (fun x => do
        let .base result ← decodeValue schemas fuel (childType ty) x | none
        return result.value)
      return .base ⟨.array a shape,.array ys⟩
    | .recordArray _ _ =>
      let fields ← SciCert.Wire.Fields.object? ["kind","items"] value
      let _ ← SciCert.Wire.Fields.literal? "array" (← SciCert.Wire.Fields.field? fields "kind")
      let .array xs ← SciCert.Wire.Fields.field? fields "items" | none
      return .array (← xs.mapM (decodeValue schemas fuel (childType ty)))
    | .record name =>
      let fields ← SciCert.Wire.Fields.object? ["kind","type","fields"] value
      let _ ← SciCert.Wire.Fields.literal? "record" (← SciCert.Wire.Fields.field? fields "kind")
      let .string actual ← SciCert.Wire.Fields.field? fields "type" | none
      guard (asciiBytes actual == name)
      let schema ← schemaAt schemas name
      let types ← fieldTypes schema
      let fields ← SciCert.Wire.Fields.object? (types.map (fun (n,_) => text n)) (← SciCert.Wire.Fields.field? fields "fields")
      return .record name (← types.mapM (fun (n,t) => do decodeValue schemas fuel t (← SciCert.Wire.Fields.field? fields (text n))))

def wireDimensions : Nat → CompilerRecords.Wire → Option (List Nat)
  | 0,_ => none
  | _+1,.array [] => some [0]
  | fuel+1,.array (x::xs) => do
    let ds ← wireDimensions fuel x
    guard (xs.all (fun y => wireDimensions fuel y == some ds))
    return (xs.length+1)::ds
  | _+1,_ => some []

def shapesValid (schemas : List Schema) : Nat → Ty → Value → Bool
  | 0,_,_ => false
  | fuel+1,ty,value =>
    let shape := match ty with | .base (.array _ s) | .recordArray _ s => some s | _ => none
    let localShape := match shape with
      | none => true
      | some declared => match wireOf 1024 schemas ty value with
        | none => false
        | some wire => match wireDimensions 1024 wire with
          | none => false
          | some actual => match declared with | none => actual.length == 1 | some expected => actual == expected
    localShape && match ty,value with
      | .record name,.record _ xs => ((schemaAt schemas name).bind fieldTypes).any (fun fs =>
        fs.length == xs.length && (fs.zip xs).all (fun ((_,t),v) => shapesValid schemas fuel t v))
      | .recordArray _ _,.array xs => xs.all (shapesValid schemas fuel (childType ty))
      | .base (.array _ _),.base a => match a.value with
        | .array xs => xs.all (fun x => shapesValid schemas fuel (childType ty) (.base ⟨(CompilerArrays.childType a.type),x⟩))
        | _ => false
      | .string,.string _ | .base _,.base _ => true
      | _,_ => false

/-- The host normalizer checks the depth of each incoming object separately
    from its bounded normalized value. A record wrapper does not add a final
    whole-record bound; its field map does. Expression reads do add that bound. -/
def normalizes (schemas : List Schema) (lim : Limits) : Nat → Nat → Ty → Value → Bool
  | 0,_,_,_ => false
  | fuel+1,depth,ty,value =>
    depth ≤ lim.maxDepth && match ty,value with
      | .record name,.record _ xs =>
        depth+1 ≤ lim.maxDepth && ((schemaAt schemas name).bind fieldTypes).any (fun fs =>
          fs.length == xs.length && fs.length ≤ lim.maxElements &&
          (fs.zip xs).all (fun ((_,t),v) => normalizes schemas lim fuel (depth+2) t v) &&
          -- The map starts at depth zero. Siblings share what remains after its keys.
          ((fs.zip xs).foldlM (fun budget ((_,t),v) =>
            consume 1024 schemas lim 1 budget t v) (lim.maxElements - fs.length)).isOk)
      | .recordArray _ _,.array xs =>
        xs.length ≤ lim.maxElements && xs.all (normalizes schemas lim fuel (depth+1) (childType ty)) &&
          (consume 1024 schemas lim 0 lim.maxElements ty value).isOk
      | .base (.array _ _),.base a => match a.value with
        | .array xs => xs.length ≤ lim.maxElements &&
          xs.all (fun x => normalizes schemas lim fuel (depth+1) (childType ty) (.base ⟨CompilerArrays.childType a.type,x⟩)) &&
          (consume 1024 schemas lim 0 lim.maxElements ty value).isOk
        | _ => false
      | .base (.atom (.complex t)),.base a => match a.value with
        | .atom (.complex r i) =>
          [r,i].all (fun q => normalizes schemas lim fuel (depth+1) (.base (.atom (.scalar t)))
            (.base ⟨.atom (.scalar t),.atom (.scalar (CompilerComplex.pack t q))⟩)) &&
          (consume 1024 schemas lim 0 lim.maxElements ty value).isOk
        | _ => false
      | .string,.string _ | .base _,.base _ => (consume 1024 schemas lim 0 lim.maxElements ty value).isOk
      | _,_ => false

def checkedRequest (schemas : List Schema) (lim : Limits) (inputs : List Input) (request : Env) : Option Env := do
  let types ← inputTypes schemas inputs
  guard (request.map (fun (n,v) => (n,v.type)) == types)
  guard (request.all (fun (_,v) => shapesValid schemas 1024 v.type v.value && normalizes schemas lim 1024 0 v.type v.value))
  return request

def decodeRequestJson (schemas : List Schema) (lim : Limits) (inputs : List Input) (json : Json) : Option Env := do
  let types ← inputTypes schemas inputs
  let object ← SciCert.Wire.Fields.object? (types.map (fun (n,_) => text n)) json
  let request ← types.mapM (fun (n,t) => do return (n,(⟨t,← decodeValue schemas 1024 t (← SciCert.Wire.Fields.field? object (text n))⟩ : Typed)))
  checkedRequest schemas lim inputs request

def decodeRequestBytes (schemas : List Schema) (lim : Limits) (inputs : List Input) (bytes : Bytes) : Option Env :=
  SciCert.Wire.Fields.decodeBytes (decodeRequestJson schemas lim inputs) bytes jsonLimits

def serializedRequest (schemas : List Schema) (request : Env) : Option (List (Bytes × CompilerRecords.Wire)) :=
  request.mapM (fun (n,v) => do return (n,← serialized schemas (some v)))

def sourceProgram (schemas : List Schema) (lim : Limits) (off : Nat) (inputs : List Input)
    (request : Env) (ds : List Decl) : EvalM Typed := do
  let some values := checkedRequest schemas lim inputs request | fail .numericType ⟨0,0⟩
  sourceDecls schemas values lim off ds

def irProgram (schemas : List Schema) (lim : Limits) (inputs : List Input)
    (request : Env) (ds : List IRDecl) : EvalM Typed := do
  let some values := checkedRequest schemas lim inputs request | fail .numericType ⟨0,0⟩
  irDecls schemas values lim ds

theorem mismatched_request_never_admitted (schemas : List Schema) (lim : Limits) (inputs : List Input)
    (request : Env) (types : List (Bytes × Ty)) (declared : inputTypes schemas inputs = some types)
    (different : request.map (fun (n,v) => (n,v.type)) ≠ types) :
    checkedRequest schemas lim inputs request = none := by
  simp [checkedRequest,declared,different,guard]

theorem original_request_document_sound (schemas : List Schema) (lim : Limits) (inputs : List Input)
    (bytes : Bytes) (request : Env) (accepted : decodeRequestBytes schemas lim inputs bytes = some request) :
    ∃ value, SciCert.Wire.Grammar.ByteDocument bytes value ∧ SciCert.Wire.Grammar.Admissible jsonLimits bytes value ∧
      decodeRequestJson schemas lim inputs value = some request := by
  exact SciCert.Wire.Fields.decodeBytes_sound accepted

#print axioms mismatched_request_never_admitted
#print axioms original_request_document_sound
end SciCert.Language.V1.CompilerRecordInputs
