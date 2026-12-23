import SciCert.Language.V1.CompilerIteration
import SciCert.Wire.Fields

/-! Replay a bounded loop with its original source and independent JSON request.
    Input values are decoded in the kernel before entering the checked evaluator. -/
namespace SciCert.Language.Compilation.BoundedIterationRequests
open SciCert.Language.V1
open CompilerIteration
open SciCert.Wire.Fields

def requestLimits : SciCert.Wire.Limits := ⟨16384, 256, 32768, 16384⟩

def decodeNumber (bits : Nat) (value : SciCert.Wire.Value) : Option Rat := do
  let fields ← object? ["kind", "value"] value
  let _ ← literal? "number" (← field? fields "kind")
  rational? bits (← field? fields "value")

def decodeRequestJson (limits : CompilerNative.Limits) (names : List String)
    (json : SciCert.Wire.Value) : Option InputRequest := do
  guard names.Nodup
  let fields ← object? names json
  names.mapM fun name => do
    return (name, ← decodeNumber limits.maxBits (← field? fields name))

def decodeRequestBytes (limits : CompilerNative.Limits) (names : List String)
    (bytes : List UInt8) : Option InputRequest :=
  decodeBytes (decodeRequestJson limits names) bytes requestLimits

theorem original_request_document_sound (limits : CompilerNative.Limits) (names : List String)
    (bytes : List UInt8) (request : InputRequest)
    (h : decodeRequestBytes limits names bytes = some request) :
    ∃ json, SciCert.Wire.Grammar.ByteDocument bytes json ∧
      SciCert.Wire.Grammar.Admissible requestLimits bytes json ∧
      decodeRequestJson limits names json = some request :=
  decodeBytes_sound h

private def replayWith (run : CompilerNative.Limits → List Row → InputRequest → Option α)
    (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) : Option α := do
  let rows ← sourceProgram original src marks
  let names ← inputNames rows
  let request ← decodeRequestBytes limits names requestBytes
  run limits rows request

def replay (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) : Option Outcome :=
  replayWith executeWithInputs limits original src marks requestBytes

def replayValue (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) : Option (Outcome Val) :=
  replayWith executeValue limits original src marks requestBytes

def replayDetailed (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) : Option Execution :=
  replayWith executeDetailed limits original src marks requestBytes

/-- Replay the same source and request under a prior charge against the checker budget. -/
def replayDetailedAt (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) (prior : Nat) : Option Execution :=
  replayWith (fun l rows request => executeDetailedAt l rows request prior)
    limits original src marks requestBytes

/-- Charging prior steps preserves the source-bound result, diagnostic and
    ordered trace exactly when the total fits within the checker budget. -/
theorem replayDetailedAt_exact (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8) (prior : Nat) :
    replayDetailedAt limits original src marks requestBytes prior =
      (replayDetailed limits original src marks requestBytes).bind fun execution =>
        if execution.steps + prior ≤ 4096 then some {execution with steps := execution.steps + prior}
        else none := by
  unfold replayDetailedAt replayDetailed replayWith
  simp only [Bind.bind, Option.bind_assoc, executeDetailedAt_exact]

private theorem replayWith_uses_originals (run : CompilerNative.Limits → List Row → InputRequest → Option α)
    (limits : CompilerNative.Limits) (original : List UInt8) (src : List Instr)
    (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (outcome : α) (accepted : replayWith run limits original src marks requestBytes = some outcome) :
    ∃ rows names request,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      run limits rows request = some outcome := by
  unfold replayWith at accepted
  rcases Option.bind_eq_some_iff.mp accepted with ⟨rows, source, accepted⟩
  rcases Option.bind_eq_some_iff.mp accepted with ⟨names, declared, accepted⟩
  rcases Option.bind_eq_some_iff.mp accepted with ⟨request, decoded, executed⟩
  exact ⟨rows, names, request, source, declared, decoded, executed⟩

theorem replay_uses_originals (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (outcome : Outcome) (accepted : replay limits original src marks requestBytes = some outcome) :
    ∃ rows names request,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      executeWithInputs limits rows request = some outcome :=
  replayWith_uses_originals executeWithInputs limits original src marks requestBytes outcome accepted

theorem replayValue_uses_originals (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (outcome : Outcome Val) (accepted : replayValue limits original src marks requestBytes = some outcome) :
    ∃ rows names request,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      executeValue limits rows request = some outcome :=
  replayWith_uses_originals executeValue limits original src marks requestBytes outcome accepted

theorem replayDetailed_uses_originals (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (execution : Execution) (accepted : replayDetailed limits original src marks requestBytes = some execution) :
    ∃ rows names request,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      executeDetailed limits rows request = some execution :=
  replayWith_uses_originals executeDetailed limits original src marks requestBytes execution accepted

/-- The original source used by a detailed replay has executable while
    headers, including those outside the trace reached by this request. -/
theorem replayDetailed_whileHeadersReady (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (execution : Execution) (accepted : replayDetailed limits original src marks requestBytes = some execution) :
    ∃ rows, sourceProgram original src marks = some rows ∧ whileHeadersReady rows.toArray = true := by
  obtain ⟨rows, _, request, source, _, _, executed⟩ :=
    replayDetailed_uses_originals limits original src marks requestBytes execution accepted
  exact ⟨rows, source, executeDetailed_whileHeadersReady limits rows request execution executed⟩

/-- Original-source replay reconstructs an executable worker body and entry
    arguments, including code outside the trace reached by the request. -/
theorem replayDetailed_workerExecutable (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (execution : Execution) (accepted : replayDetailed limits original src marks requestBytes = some execution) :
    ∃ (rows : List Row) (workerIndex callIndex : Nat) (worker call : Row),
      sourceProgram original src marks = some rows ∧ rows.toArray[workerIndex]? = some worker ∧
      rows.toArray[callIndex]? = some call ∧ WorkerCodeRows rows.toArray call.children worker.children := by
  obtain ⟨rows, _, request, source, _, _, executed⟩ :=
    replayDetailed_uses_originals limits original src marks requestBytes execution accepted
  obtain ⟨workerIndex, callIndex, worker, call, workerSource, callSource, ready⟩ :=
    executeDetailed_workerExecutable limits rows request execution executed
  exact ⟨rows, workerIndex, callIndex, worker, call, source, workerSource, callSource, ready⟩

/-- A successful source-bound replay realizes the module's declared result
    type under the independently decoded request. -/
theorem replayDetailed_result_typed (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (execution : Execution) (value : Val)
    (accepted : replayDetailed limits original src marks requestBytes = some execution)
    (success : execution.result = .success value) :
    ∃ rows names request ty,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      declaredResultType rows = some ty ∧ value.HasType ty := by
  obtain ⟨rows, names, request, source, namesFound, decoded, executed⟩ :=
    replayDetailed_uses_originals limits original src marks requestBytes execution accepted
  obtain ⟨ty, declared, typed⟩ := executeDetailed_result_typed limits rows request
    execution value executed success
  exact ⟨rows, names, request, ty, source, namesFound, decoded, declared, typed⟩

/-- The original module supplies the exact ordered schema of every record
    returned by a successful replay, including records in an ordered collection. -/
theorem replayDetailed_matches_schemas (limits : CompilerNative.Limits) (original : List UInt8)
    (src : List Instr) (marks : List (CompilerNative.Span × Ty)) (requestBytes : List UInt8)
    (execution : Execution) (value : Val)
    (accepted : replayDetailed limits original src marks requestBytes = some execution)
    (success : execution.result = .success value) :
    ∃ rows names request schemas,
      sourceProgram original src marks = some rows ∧
      inputNames rows = some names ∧
      decodeRequestBytes limits names requestBytes = some request ∧
      declaredRecordSchemas rows = some schemas ∧ value.MatchesSchemas schemas := by
  obtain ⟨rows, names, request, source, namesFound, decoded, executed⟩ :=
    replayDetailed_uses_originals limits original src marks requestBytes execution accepted
  obtain ⟨schemas, declared, conforms⟩ :=
    executeDetailed_matches_schemas limits rows request execution value executed success
  exact ⟨rows, names, request, schemas, source, namesFound, decoded, declared, conforms⟩

#print axioms original_request_document_sound
#print axioms replay_uses_originals
#print axioms replayValue_uses_originals
#print axioms replayDetailed_uses_originals
#print axioms replayDetailed_workerExecutable
#print axioms replayDetailed_whileHeadersReady
#print axioms replayDetailed_result_typed
#print axioms replayDetailed_matches_schemas
#print axioms replayDetailedAt_exact
end SciCert.Language.Compilation.BoundedIterationRequests
