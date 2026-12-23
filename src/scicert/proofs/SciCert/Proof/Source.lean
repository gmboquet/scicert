import SciCert.Proof.Program
import SciCert.General.AffineFamilySource
import SciCert.Statistics.SequentialSource
import SciCert.Statistics.ConformalSource
import SciCert.Statistics.UniformBoxSource
import SciCert.Statistics.MeanReportSource
import SciCert.Statistics.InputBridgeSource
import SciCert.Statistics.FailureBudgetSource
import SciCert.Statistics.ImportanceEventSource
import SciCert.Scientific.TypedFEMSource
import SciCert.Scientific.UnitScaleSource
import SciCert.Scientific.UnitFEMMeanSource

namespace SciCert.Proof.Source
open SciCert.Wire SciCert.Wire.Fields SciCert.Proof.Program
open SciCert.Scientific.Shared

def string? : Value → Option String | .string s => some s | _ => none
def digest? (value : Value) : Option String := do
  let s ← string? value
  if s.toList.take 7 == ['s','h','a','2','5','6',':'] && s.toList.length == 71 &&
      (s.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then some s else none

def reference? (kind : String) (value : Value) : Option String := do
  let f ← object? ["digest","kind","schema_version"] value
  literal? kind (← field? f "kind")
  literal? "0.5" (← field? f "schema_version")
  digest? (← field? f "digest")

def blobRef? (value : Value) : Option BlobRef := do
  let f ← object? ["sha256","bytes","media_type"] value
  let sha ← digest? (← field? f "sha256")
  let size ← natural? 16384 (← field? f "bytes")
  literal? "application/json" (← field? f "media_type")
  some ⟨sha,size,"application/json"⟩

def formula? (bits : Nat) : Nat → Value → Option Formula
  | 0,_ => none
  | fuel+1,value => do
    match value with
    | .object f =>
      match ← string? (← field? f "tag") with
      | "true" => let _ ← object? ["tag"] value; some .truth
      | "false" => let _ ← object? ["tag"] value; some .falsity
      | "atom" =>
        let f ← object? ["tag","profile","claim"] value
        match ← string? (← field? f "profile") with
        | "unit-scale/v1" => some (.atom (.unitScale (← SciCert.Scientific.UnitScaleSource.claim? bits (← field? f "claim"))))
        | "fem-unit-mean/v1" =>
          let value ← field? f "claim"
          let dimension ← SciCert.Scientific.UnitFEMMeanSource.dimension? value
          some (.atom (.unitFEMMean (dimension-1)
            (← SciCert.Scientific.UnitFEMMeanSource.claim? bits (dimension-1) value)))
        | "fem-typed-integral/v1" =>
          let value ← field? f "claim"
          let dimension ← SciCert.Scientific.TypedFEMSource.dimension? value
          some (.atom (.femTypedIntegral (dimension-1)
            (← SciCert.Scientific.TypedFEMSource.integral? bits (dimension-1) value)))
        | "fem-typed-mean/v1" =>
          let value ← field? f "claim"
          let dimension ← SciCert.Scientific.TypedFEMSource.meanDimension? value
          some (.atom (.femTypedMean (dimension-1)
            (← SciCert.Scientific.TypedFEMSource.mean? bits (dimension-1) value)))
        | "importance-event/v1" => some (.atom (.importanceEvent (← SciCert.Statistics.ImportanceEventSource.claim? bits (← field? f "claim"))))
        | "failure-budget/v1" => some (.atom (.failureBudget (← SciCert.Statistics.FailureBudgetSource.claim? bits (← field? f "claim"))))
        | "input-bridge/v1" => some (.atom (.inputBridge (← SciCert.Statistics.InputBridgeSource.claim? bits (← field? f "claim"))))
        | "mean-report/v1" => some (.atom (.meanReport (← SciCert.Statistics.MeanReportSource.claim? bits (← field? f "claim"))))
        | "uniform-box-mean/v1" => some (.atom (.uniformBoxMean (← SciCert.Statistics.UniformBoxSource.claim? bits (← field? f "claim"))))
        | "conformal/v1" => some (.atom (.conformal (← SciCert.Statistics.ConformalSource.claim? bits (← field? f "claim"))))
        | "conformal-family/v1" => some (.atom (.conformalFamily (← SciCert.Statistics.ConformalSource.family? bits (← field? f "claim"))))
        | "conformal-cutoff/v1" => some (.atom (.conformalCutoff (← SciCert.Statistics.ConformalSource.cutoff? bits (← field? f "claim"))))
        | "conformal-report/v1" => some (.atom (.conformalReport (← SciCert.Statistics.ConformalSource.report? bits (← field? f "claim"))))
        | "fem-mean/v1" =>
          let value ← field? f "claim"
          let dimension ← SciCert.Statistics.FEMMeanSource.dimension? value
          some (.atom (.femMean (dimension-1) (← SciCert.Statistics.FEMMeanSource.claim? bits (dimension-1) value)))
        | "fem-box-mean/v1" =>
          let value ← field? f "claim"
          let dimension ← SciCert.Statistics.FEMMeanSource.boxDimension? value
          some (.atom (.femBoxMean (dimension-1) (← SciCert.Statistics.FEMMeanSource.boxClaim? bits (dimension-1) value)))
        | "fem-integral/v1" =>
          let value ← field? f "claim"
          let fields ← object? ["format","family","density","output_radius"] value
          let family ← object? ["format","model","candidate_coefficients","energy_radius"] (← field? fields "family")
          let model ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? family "model")
          let dimension ← natural? 3 (← field? model "dimension")
          let claim ← SciCert.FEM.Source.Integral.Wire.claim? bits (dimension-1) value
          some (.atom (.femIntegral (dimension-1) claim))
        | "fem-family/v1" =>
          let value ← field? f "claim"
          let fields ← object? ["format","model","candidate_coefficients","energy_radius"] value
          let model ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? fields "model")
          let dimension ← natural? 3 (← field? model "dimension")
          let claim ← SciCert.FEM.Source.Family.Wire.claim? bits (dimension-1) value
          some (.atom (.femFamily (dimension-1) claim))
        | "fem-energy/v1" =>
          let value ← field? f "claim"
          let fields ← object? ["format","model","candidate","energy_radius"] value
          let model ← object? ["dimension","coordinate_system","points","cells","loads","diffusion"] (← field? fields "model")
          let dimension ← natural? 3 (← field? model "dimension")
          let claim ← SciCert.FEM.Source.Wire.decodeClaim bits (dimension-1) value
          some (.atom (.femEnergy (dimension-1) claim))
        | "solver/v1" => some (.atom (.solver (← SciCert.General.SolverSource.decodeClaim bits (← field? f "claim"))))
        | "bounded-iid/v1" => some (.atom (.mean (← SciCert.Statistics.BoundedIIDSource.decodeClaim (← field? f "claim"))))
        | "affine-family/v1" => some (.atom (.family (← SciCert.General.AffineFamilySource.claim? bits (← field? f "claim"))))
        | "affine-mean/v1" => some (.atom (.familyMean (← SciCert.General.AffineFamilySource.meanClaim? bits (← field? f "claim"))))
        | "measure-eval/v1" => some (.atom (.measure (← SciCert.Scientific.MeasureSource.calculation? bits (← field? f "claim"))))
        | "unit-mean/v1" => some (.atom (.unitMean (← SciCert.General.AffineFamilySource.unitMeanClaim? bits (← field? f "claim"))))
        | "sequential/v1" => some (.atom (.sequential (← SciCert.Statistics.SequentialSource.claim? bits (← field? f "claim"))))
        | "sequential-predictable/v1" => some (.atom (.sequentialPredictable (← SciCert.Statistics.SequentialSource.predictableClaim? bits (← field? f "claim"))))
        | "sequential-family/v1" => some (.atom (.sequentialFamily (← SciCert.Statistics.SequentialSource.family? bits (← field? f "claim"))))
        | _ => none
      | "and" =>
        let f ← object? ["tag","left","right"] value
        some (.conjunction (← formula? bits fuel (← field? f "left")) (← formula? bits fuel (← field? f "right")))
      | "implies" =>
        let f ← object? ["tag","left","right"] value
        some (.implication (← formula? bits fuel (← field? f "left")) (← formula? bits fuel (← field? f "right")))
      | _ => none
    | _ => none

def rule? (value : Value) : Option Rule := do
  match value with
  | .object f =>
    match ← string? (← field? f "method") with
    | "importance-event/v1" =>
      let f ← object? ["method","family","degree"] value
      some (.importanceEvent (← reference? "certificate" (← field? f "family"))
        (← natural? 32 (← field? f "degree")))
    | "unit-scale/v1" =>
      let f ← object? ["method","witness"] value
      some (.unitScale (← SciCert.Scientific.UnitScaleSource.witness? (← field? f "witness")))
    | "fem-unit-mean/v1" =>
      let f ← object? ["method","output","procedure","energy_witness","output_witness"] value
      some (.unitFEMMean (← reference? "certificate" (← field? f "output"))
        (← reference? "certificate" (← field? f "procedure"))
        (← SciCert.Scientific.UnitScaleSource.witness? (← field? f "energy_witness"))
        (← SciCert.Scientific.UnitScaleSource.witness? (← field? f "output_witness")))
    | "fem-typed-integral/v1" =>
      let f ← object? ["method","family","output"] value
      some (.femTypedIntegral (← reference? "certificate" (← field? f "family"))
        (← reference? "certificate" (← field? f "output")))
    | "fem-typed-mean/v1" =>
      let f ← object? ["method","output","procedure"] value
      some (.femTypedMean (← reference? "certificate" (← field? f "output"))
        (← reference? "certificate" (← field? f "procedure")))
    | "failure-budget/v1" =>
      let f ← object? ["method","source"] value
      some (.failureBudget (← reference? "certificate" (← field? f "source")))
    | "input-bridge/v1" =>
      let f ← object? ["method","source"] value
      some (.inputBridge (← reference? "certificate" (← field? f "source")))
    | "mean-report/v1" =>
      let f ← object? ["method","source"] value
      some (.meanReport (← reference? "certificate" (← field? f "source")))
    | "uniform-box-mean/v1" =>
      let f ← object? ["method","source"] value
      some (.uniformBoxMean (← reference? "certificate" (← field? f "source")))
    | "conformal/v1" => let _ ← object? ["method"] value; some .conformal
    | "conformal-cutoff/v1" => let _ ← object? ["method"] value; some .conformalCutoff
    | "conformal-family/v1" =>
      let f ← object? ["method","family","procedure"] value
      some (.conformalFamily (← reference? "certificate" (← field? f "family"))
        (← reference? "certificate" (← field? f "procedure")))
    | "conformal-report/v1" =>
      let f ← object? ["method","prediction","cutoff"] value
      some (.conformalReport (← reference? "certificate" (← field? f "prediction"))
        (← reference? "certificate" (← field? f "cutoff")))
    | "sequential/v1" =>
      let f ← object? ["method","witness"] value
      some (.sequential (← SciCert.Statistics.SequentialSource.witness? 256 (← field? f "witness")))
    | "sequential-predictable/v1" =>
      let _ ← object? ["method"] value
      some .sequentialPredictable
    | "sequential-family/v1" =>
      let f ← object? ["method","family","procedure"] value
      some (.sequentialFamily (← reference? "certificate" (← field? f "family"))
        (← reference? "certificate" (← field? f "procedure")))
    | "measure-eval/v1" => let _ ← object? ["method"] value; some .measure
    | "unit-mean/v1" =>
      let f ← object? ["method","source"] value
      some (.unitMean (← reference? "certificate" (← field? f "source")))
    | "fem-mean/v1" =>
      let f ← object? ["method","output","statistics"] value
      some (.femMean (← reference? "certificate" (← field? f "output"))
        (← reference? "certificate" (← field? f "statistics")))
    | "fem-box-mean/v1" =>
      let f ← object? ["method","source"] value
      some (.femBoxMean (← reference? "certificate" (← field? f "source")))
    | "fem-integral/v1" =>
      let f ← object? ["method","family","witness"] value
      some (.femIntegral (← reference? "certificate" (← field? f "family"))
        (← SciCert.FEM.Source.Integral.Wire.witness? 4096 (← field? f "witness")))
    | "fem-family/v1" =>
      let f ← object? ["method","coefficients"] value
      some (.femFamily (← array? (reference? "certificate") (← field? f "coefficients")))
    | "affine-family/v1" =>
      let f ← object? ["method","coefficients"] value
      some (.family (← array? (reference? "certificate") (← field? f "coefficients")))
    | "affine-mean/v1" =>
      let f ← object? ["method","family","statistics"] value
      some (.familyMean (← reference? "certificate" (← field? f "family"))
        (← reference? "certificate" (← field? f "statistics")))
    | "solver-source/v1" | "bounded-iid-source/v1" | "fem-energy-source/v1" =>
      let f ← object? ["method","source","request"] value
      let source ← blobRef? (← field? f "source")
      let request ← blobRef? (← field? f "request")
      match ← string? (← field? f "method") with
      | "solver-source/v1" => some (.solver source request)
      | "bounded-iid-source/v1" => some (.mean source request)
      | _ => some (.femEnergy source request)
    | "assume/v1" =>
      let f ← object? ["method","assumption"] value
      some (.assume (← reference? "assumption" (← field? f "assumption")))
    | "truth/v1" => let _ ← object? ["method"] value; some .truth
    | "and-intro/v1" =>
      let f ← object? ["method","first","second"] value
      some (.conjunction (← reference? "certificate" (← field? f "first")) (← reference? "certificate" (← field? f "second")))
    | "and-left/v1" =>
      let f ← object? ["method","source"] value
      some (.left (← reference? "certificate" (← field? f "source")))
    | "and-right/v1" =>
      let f ← object? ["method","source"] value
      some (.right (← reference? "certificate" (← field? f "source")))
    | "false-elim/v1" =>
      let f ← object? ["method","source"] value
      some (.falseElim (← reference? "certificate" (← field? f "source")))
    | "implies-apply/v1" =>
      let f ← object? ["method","implication","argument"] value
      some (.apply (← reference? "certificate" (← field? f "implication")) (← reference? "certificate" (← field? f "argument")))
    | "implies-intro/v1" =>
      let f ← object? ["method","assumption","source"] value
      some (.introduce (← reference? "assumption" (← field? f "assumption")) (← reference? "certificate" (← field? f "source")))
    | "cut/v1" =>
      let f ← object? ["method","assumption","source","replacement"] value
      some (.cut (← reference? "assumption" (← field? f "assumption"))
        (← reference? "certificate" (← field? f "source")) (← reference? "certificate" (← field? f "replacement")))
    | "validate/v1" =>
      let f ← object? ["method","source","check"] value
      some (.validate (← reference? "certificate" (← field? f "source")) (← reference? "certificate" (← field? f "check")))
    | _ => none
  | _ => none

structure RawEntry where
  reference : String
  kind : String
  payload : Value

def entry? (value : Value) : Option RawEntry := do
  let f ← object? ["digest","object"] value
  let reference ← digest? (← field? f "digest")
  let o ← object? ["kind","schema_version","payload"] (← field? f "object")
  literal? "0.5" (← field? o "schema_version")
  let kind ← string? (← field? o "kind")
  if kind = "certificate" ∨ kind = "assumption" then
    some ⟨reference,kind,← field? o "payload"⟩ else none

structure Raw where
  entries : List RawEntry
  roots : List String
  attachments : List BlobRef

def raw? (value : Value) : Option Raw := do
  let f ← object? ["format","objects","roots","attachments"] value
  literal? "scicert-proof-program/0.5" (← field? f "format")
  let entries ← array? entry? (← field? f "objects")
  let roots ← array? (reference? "certificate") (← field? f "roots")
  let attachments ← array? blobRef? (← field? f "attachments")
  if 0 < entries.length ∧ entries.length ≤ 256 ∧ 0 < roots.length ∧ roots.length ≤ 64 ∧
      attachments.length ≤ 512 ∧ (entries.map RawEntry.reference).Nodup ∧ roots.Nodup ∧
      (attachments.map BlobRef.digest).Nodup then some ⟨entries,roots,attachments⟩ else none

def findEntry (raw : Raw) (reference kind : String) : Option RawEntry := do
  let entry ← raw.entries.find? (fun e => e.reference = reference)
  if entry.kind = kind then some entry else none

def declaration? (bits fuel : Nat) (raw : Raw) (id : String) : Option Declaration := do
  let entry ← findEntry raw id "assumption"
  let f ← object? ["category","claim"] entry.payload
  literal? "mathematical" (← field? f "category")
  some ⟨id,← formula? bits fuel (← field? f "claim")⟩

def node? (bits fuel : Nat) (raw : Raw) (id : String) : Option Node := do
  let entry ← findEntry raw id "certificate"
  let f ← object? ["conclusion","premises","rule"] entry.payload
  let claim ← formula? bits fuel (← field? f "conclusion")
  let rule ← rule? (← field? f "rule")
  let premises ← array? (reference? "certificate") (← field? f "premises")
  if premises = rule.premises then
    match rule with
    | .solver source request | .mean source request | .femEnergy source request =>
      if source ∈ raw.attachments ∧ request ∈ raw.attachments then some ⟨id,claim,rule⟩ else none
    | _ => some ⟨id,claim,rule⟩
  else none

structure State where
  declarations : List Declaration
  nodes : List Node

def addDeclarations (bits fuel : Nat) (raw : Raw) (ids : List String) (state : State) : Option State :=
  ids.foldlM (fun state id => do
    if state.declarations.any (fun d => d.reference = id) then some state
    else some {state with declarations := state.declarations ++ [← declaration? bits fuel raw id]}) state

def visit (bits formulaFuel : Nat) : Nat → Raw → String → State → Option State
  | 0,_,_,_ => none
  | fuel+1,raw,id,state => do
    if state.nodes.any (fun n => n.reference = id) then some state else do
      let node ← node? bits formulaFuel raw id
      let state ← addDeclarations bits formulaFuel raw node.rule.declarations state
      let state ← node.rule.premises.foldlM (fun state child => visit bits formulaFuel fuel raw child state) state
      if state.nodes.length < 256 ∧ state.declarations.length ≤ 256 then
        some {state with nodes := state.nodes ++ [node]} else none

def request? (bits fuel : Nat) (value : Value) : Option Request := do
  let f ← object? ["format","source","index","expected","claim","assumptions"] value
  literal? "scicert-proof-request/0.5" (← field? f "format")
  let source ← digest? (← field? f "source")
  let index ← natural? 63 (← field? f "index")
  let reference ← reference? "certificate" (← field? f "expected")
  let claim ← formula? bits fuel (← field? f "claim")
  let assumptions ← array? (reference? "assumption") (← field? f "assumptions")
  if assumptions.Nodup then some ⟨source,index,reference,claim,assumptions⟩ else none

def project (bits formulaFuel graphFuel : Nat) (request : Request) (value : Value) : Option Selected := do
  let raw ← raw? value
  if raw.roots[request.index]? = some request.reference then
    let state ← visit bits formulaFuel graphFuel raw request.reference ⟨[],[]⟩
    some ⟨state.declarations,state.nodes,request.reference⟩
  else none

structure OriginalCertificate (packet requestBytes : List UInt8) (limits : Limits)
    (bits formulaFuel graphFuel : Nat) (sourceHash : String) (inputs : List Blob) where
  request : Request
  selected : Selected
  request_decoded : decodeBytes (request? bits formulaFuel) requestBytes limits = some request
  source_exact : request.source = sourceHash
  selected_decoded : decodeBytes (project bits formulaFuel graphFuel request) packet limits = some selected
  leaves : List (Leaf inputs)
  accepted : (certify selected request inputs leaves).isSome = true

def OriginalCertificate.checked {packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs}
    (c : OriginalCertificate packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs) :
    Checked c.selected c.request inputs := (certify c.selected c.request inputs c.leaves).get
      c.accepted

theorem OriginalCertificate.source_meaning {packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs}
    (c : OriginalCertificate packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs) :
    (∃ p, Grammar.ByteDocument packet p ∧ Grammar.Admissible limits packet p ∧
      project bits formulaFuel graphFuel c.request p = some c.selected) ∧
    (∃ r, Grammar.ByteDocument requestBytes r ∧ Grammar.Admissible limits requestBytes r ∧
      request? bits formulaFuel r = some c.request) :=
  ⟨decodeBytes_sound c.selected_decoded,decodeBytes_sound c.request_decoded⟩

theorem OriginalCertificate.sound {packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs}
    (c : OriginalCertificate packet requestBytes limits bits formulaFuel graphFuel sourceHash inputs) :
    Logic.holds Program.atomMeaning (Program.assumption c.selected.declarations) c.request.assumptions () →
      Logic.meaning Program.atomMeaning c.request.claim () := c.checked.sound

#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.Proof.Source
