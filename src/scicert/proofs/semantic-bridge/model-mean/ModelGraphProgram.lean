import ModelGraphSyntax
import ExtendedProgram

namespace SciCert.Scientific.ModelGraph
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects

structure BaseInput where
  program : StatisticalProgram.ProgramData
  request : StatisticalProgram.Request
  deriving DecidableEq

def BaseInput.value (base : BaseInput) : Json := .object [
  ("program",StatisticalProgram.programValue base.program),("request",StatisticalProgram.requestValue base.request)]
def extractBase : Json → Option BaseInput
  | .object [("program",program),("request",request)] => do
      some ⟨← StatisticalProgram.decodeProgram 256 program,← StatisticalProgram.decodeRequest 256 request⟩
  | _ => none
def decodeBase := Graph.checkedDecode extractBase BaseInput.value (fun _ => True)
theorem decodeBase_source {input base} (accepted : decodeBase input=some base) : input=base.value :=
  (Graph.checkedDecode_sound accepted).1

def baseLimits : Limits := {bytes:=1000000,depth:=96,nodes:=200000,stringChars:=8192}
def BaseInput.bytes (base : BaseInput) : List UInt8 :=
  (String.mk (renderFast (StatisticalProgram.programValue base.program))).toUTF8.toList

inductive BaseView : Option BaseInput → Option Roots.EnvironmentApproval → Type where
  | empty : BaseView none none
  | loaded {input approval} (root : StatisticalProgram.OriginalProgram input.bytes baseLimits input.request approval)
      (source : root.data=input.program) : BaseView (some input) approval

def BaseView.context {input approval} : BaseView input approval → StatisticalProgram.Context
  | .empty => ⟨none,none,.empty,[],by simp⟩
  | .loaded root _ => root.certificate.context

def BaseView.selected {input approval} : (view : BaseView input approval) → Option (StatisticalProgram.BuiltNode view.context)
  | .empty => none
  | .loaded root _ => some root.certificate.selected

def readBase (input : Option BaseInput) (approval : Option Roots.EnvironmentApproval) : Option (BaseView input approval) :=
  match input,approval with
  | none,none => some .empty
  | none,some _ => none
  | some input,approval => do
      let root ← StatisticalProgram.certifyOriginalProgram input.bytes baseLimits 256 input.request approval
      if source : root.data=input.program then some (.loaded root source) else none

theorem BaseView.approved {input approval} (view : BaseView input approval) : view.context.approval=approval := by
  cases view with
  | empty => rfl
  | loaded root _ => exact root.certificate.approved

inductive Rule where
  | base : StatisticalProgram.Ref04 "certificate" → Rule
  | output : IntervalOutput.Data → Rule
  | mean : SymbolicStatistics.MeanWitness → Ref "certificate" → Ref "certificate" → Rule
  | assumption : StatisticalProgram.AssumptionId → Rule
  | conjunction : Ref "certificate" → Ref "certificate" → Rule
  | left : Ref "certificate" → Rule
  | right : Ref "certificate" → Rule
  | apply : Ref "certificate" → Ref "certificate" → Rule
  | introduce : StatisticalProgram.AssumptionId → Ref "certificate" → Rule
  | falseElim : Ref "certificate" → Rule
  | cut : StatisticalProgram.AssumptionId → Ref "certificate" → Ref "certificate" → Rule
  | validate : Ref "certificate" → Ref "certificate" → Rule
  | truth
  deriving DecidableEq

def assumptionIdValue : StatisticalProgram.AssumptionId → Json
  | .base (.legacy reference) => .object [("namespace",.string "base/legacy"),("reference",Objects.refJson reference)]
  | .base (.native reference) => .object [("namespace",.string "base/native"),("reference",Shared.ref03Value reference)]
  | .native reference => .object [("namespace",.string "native"),("reference",StatisticalProgram.refValue reference)]

def extractAssumptionId : Json → Option StatisticalProgram.AssumptionId
  | .object [("namespace",.string "base/legacy"),("reference",reference)] =>
      (fun r => .base (.legacy r)) <$> Objects.decodeTypedRef "assumption" reference
  | .object [("namespace",.string "base/native"),("reference",reference)] =>
      (fun r => .base (.native r)) <$> Shared.decodeRef03 "assumption" reference
  | .object [("namespace",.string "native"),("reference",reference)] =>
      (fun r => .native r) <$> StatisticalProgram.decodeRef "assumption" reference
  | _ => none

def ruleValue : Rule → Json
  | .base reference => .object [("method",.string "base-source/v1"),("source",StatisticalProgram.refValue reference)]
  | .output data => .object [("method",.string "model-output/v1"),("witness",IntervalOutput.value data)]
  | .mean witness zero one => .object [("method",.string "model-mean/v1"),("one",refValue one),
      ("witness",SymbolicStatistics.meanWitnessValue witness),("zero",refValue zero)]
  | .assumption id => .object [("assumption",assumptionIdValue id),("method",.string "assume/v1")]
  | .conjunction first second => .object [("first",refValue first),("method",.string "and-intro/v1"),("second",refValue second)]
  | .left source => .object [("method",.string "and-left/v1"),("source",refValue source)]
  | .right source => .object [("method",.string "and-right/v1"),("source",refValue source)]
  | .apply implication argument => .object [("argument",refValue argument),("implication",refValue implication),("method",.string "implies-apply/v1")]
  | .introduce id source => .object [("assumption",assumptionIdValue id),("method",.string "implies-intro/v1"),("source",refValue source)]
  | .falseElim source => .object [("method",.string "false-elim/v1"),("source",refValue source)]
  | .cut id source replacement => .object [("assumption",assumptionIdValue id),("method",.string "cut/v1"),
      ("replacement",refValue replacement),("source",refValue source)]
  | .validate source check => .object [("check",refValue check),("method",.string "validate/v1"),("source",refValue source)]
  | .truth => .object [("method",.string "truth/v1")]

def extractRule : Json → Option Rule
  | .object [("method",.string "base-source/v1"),("source",source)] => Rule.base <$> StatisticalProgram.decodeRef "certificate" source
  | .object [("method",.string "model-output/v1"),("witness",data)] => Rule.output <$> IntervalOutput.decode data
  | .object [("method",.string "model-mean/v1"),("one",one),("witness",witness),("zero",zero)] => do
      some (.mean (← SymbolicStatistics.decodeMeanWitness witness) (← decodeRef "certificate" zero) (← decodeRef "certificate" one))
  | .object [("assumption",id),("method",.string "assume/v1")] => Rule.assumption <$> extractAssumptionId id
  | .object [("first",first),("method",.string "and-intro/v1"),("second",second)] => do
      some (.conjunction (← decodeRef "certificate" first) (← decodeRef "certificate" second))
  | .object [("method",.string "and-left/v1"),("source",source)] => Rule.left <$> decodeRef "certificate" source
  | .object [("method",.string "and-right/v1"),("source",source)] => Rule.right <$> decodeRef "certificate" source
  | .object [("argument",argument),("implication",implication),("method",.string "implies-apply/v1")] => do
      some (.apply (← decodeRef "certificate" implication) (← decodeRef "certificate" argument))
  | .object [("assumption",id),("method",.string "implies-intro/v1"),("source",source)] => do
      some (.introduce (← extractAssumptionId id) (← decodeRef "certificate" source))
  | .object [("method",.string "false-elim/v1"),("source",source)] => Rule.falseElim <$> decodeRef "certificate" source
  | .object [("assumption",id),("method",.string "cut/v1"),("replacement",replacement),("source",source)] => do
      some (.cut (← extractAssumptionId id) (← decodeRef "certificate" source) (← decodeRef "certificate" replacement))
  | .object [("check",check),("method",.string "validate/v1"),("source",source)] => do
      some (.validate (← decodeRef "certificate" source) (← decodeRef "certificate" check))
  | .object [("method",.string "truth/v1")] => some .truth
  | _ => none

def rulePremises : Rule → List (Ref "certificate")
  | .mean _ zero one => [zero,one]
  | .conjunction first second | .apply first second | .validate first second => [first,second]
  | .left source | .right source | .introduce _ source | .falseElim source => [source]
  | .cut _ source replacement => [source,replacement]
  | _ => []

structure NodeData where
  reference : Ref "certificate"
  claim : ModelProgram.Formula
  rule : Rule
  deriving DecidableEq
structure ProgramData where
  base : Option BaseInput
  nodes : List NodeData
  roots : List (Ref "certificate")
  deriving DecidableEq

def nodeEntry (node : NodeData) : Graph.Entry := ⟨node.reference.raw.digest,
  ⟨"certificate","0.5",.object [("conclusion",formulaValue node.claim),
    ("premises",.array ((rulePremises node.rule).map refValue)),("rule",ruleValue node.rule)]⟩⟩
def nodeValue (node : NodeData) : Json := Graph.entryValue (nodeEntry node)
def programEntries (program : ProgramData) : List Graph.Entry :=
  program.nodes.map nodeEntry++(program.base.map (fun base => StatisticalProgram.programEntries base.program)).getD []
def programValue (program : ProgramData) : Json := .object [
  ("base",program.base.map BaseInput.value |>.getD .null),
  ("format",.string "scicert-model-proof-program/0.1"),
  ("nodes",.array (program.nodes.map nodeValue)),("roots",.array (program.roots.map refValue))]

def extractNode (fuel : Nat) : Json → Option NodeData
  | .object [("digest",.string digest),("object",.object [("kind",.string "certificate"),
      ("payload",.object [("conclusion",claim),("premises",_),("rule",rule)]),("schema_version",.string "0.5")])] => do
    some ⟨← decodeRef "certificate" (Graph.refValue ⟨digest,"certificate","0.5"⟩),← decodeFormula fuel claim,← extractRule rule⟩
  | _ => none

def extractProgram (fuel : Nat) : Json → Option ProgramData
  | .object [("base",base),("format",.string "scicert-model-proof-program/0.1"),
      ("nodes",.array nodes),("roots",.array roots)] => do
    let old ← match base with
      | .null => some none
      | value => some <$> decodeBase value
    some ⟨old,← nodes.mapM (extractNode fuel),← roots.mapM (decodeRef "certificate")⟩
  | _ => none

def decodeProgram (fuel : Nat) := Graph.checkedDecode (extractProgram fuel) programValue (fun _ => True)
theorem decodeProgram_source {fuel input program} (accepted : decodeProgram fuel input=some program) : input=programValue program :=
  (Graph.checkedDecode_sound accepted).1

structure BuiltNode (context : StatisticalProgram.Context) where
  reference : Ref "certificate"
  claim : ModelProgram.Formula
  assumptions : List StatisticalProgram.AssumptionId
  typed : ModelProgram.Typed context claim
  proof : Shared.Logic.ProofDAG (ModelProgram.registry context) claim assumptions

def findNode {context} : List (BuiltNode context) → Ref "certificate" → Option (BuiltNode context)
  | [],_ => none
  | node::rest,reference => if node.reference=reference then some node else findNode rest reference

theorem findNode_sound {context} {nodes : List (BuiltNode context)} {reference node}
    (accepted : findNode nodes reference=some node) : node∈nodes ∧ node.reference=reference := by
  induction nodes with
  | nil => simp [findNode] at accepted
  | cons head rest ih =>
    by_cases same : head.reference=reference
    · have equal : head=node := Option.some.inj (by simpa [findNode,same] using accepted)
      subst node;exact ⟨by simp,same⟩
    · have tail : findNode rest reference=some node := by simpa [findNode,same] using accepted
      exact ⟨List.mem_cons_of_mem _ (ih tail).1,(ih tail).2⟩

def baseProof {context claim ids} (proof : Shared.Logic.ProofDAG (StatisticalProgram.registry context) claim ids) :
    Shared.Logic.ProofDAG (ModelProgram.registry context) (liftBase claim) ids :=
  .registered (.base (.registered (.base proof)))

def declaredAssumption (context : StatisticalProgram.Context) : StatisticalProgram.AssumptionId → Option Unit
  | .base (.legacy _) => some ()
  | .base (.native reference) => do let _ ← context.base.nativeDeclaration reference;some ()
  | .native reference => do let _ ← context.nativeDeclaration reference;some ()

def buildRule (context : StatisticalProgram.Context) (base : Option (StatisticalProgram.BuiltNode context))
    (previous : List (BuiltNode context)) (target : ModelProgram.Formula) :
    Rule → Option ((ids : List StatisticalProgram.AssumptionId) × Shared.Logic.ProofDAG (ModelProgram.registry context) target ids)
  | .base reference => do
    let node ← base
    if source : node.reference=reference then
      if same : target=liftBase node.claim then some ⟨_,same.symm ▸ baseProof node.proof⟩ else none
    else none
  | .output data => do
    let certificate ← IntervalOutput.certify data
    if same : target=.atom (.modelOutput (Shared.OutputGoal.ofData data)) then
      some ⟨[],same.symm ▸ Shared.Logic.ProofDAG.registered (.output certificate)⟩ else none
  | .mean witness zeroRef oneRef => do
    let zeroNode ← findNode previous zeroRef
    let oneNode ← findNode previous oneRef
    let .atom (.modelMean goal) := target | none
    if zeroSource : zeroNode.claim=.atom (.modelOutput goal.pair.zero) then
      if oneSource : oneNode.claim=.atom (.modelOutput goal.pair.one) then do
        let certificate ← ModelTargets.certifyModelMean goal witness
        some ⟨_,ModelProgram.transportProof certificate (zeroSource ▸ zeroNode.proof) (oneSource ▸ oneNode.proof)⟩
      else none
    else none
  | .assumption id => do
    let _ ← declaredAssumption context id
    if same : target=ModelProgram.assumption context id then
      some ⟨[id],same.symm ▸ Shared.Logic.ProofDAG.assumption id⟩ else none
  | .conjunction first second => do
    let a ← findNode previous first
    let b ← findNode previous second
    if same : target=.conjunction a.claim b.claim then
      some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.conjunction a.proof b.proof⟩ else none
  | .left source => do
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction left _ =>
      if same : target=left then some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.left (shape ▸ a.proof)⟩ else none
    | _ => none
  | .right source => do
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction _ right =>
      if same : target=right then some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.right (shape ▸ a.proof)⟩ else none
    | _ => none
  | .apply implication argument => do
    let a ← findNode previous implication
    let b ← findNode previous argument
    if shape : a.claim=.implication b.claim target then
      some ⟨_,Shared.Logic.ProofDAG.apply (shape ▸ a.proof) b.proof⟩ else none
  | .introduce id source => do
    let _ ← declaredAssumption context id
    let a ← findNode previous source
    if same : target=.implication (ModelProgram.assumption context id) a.claim then
      some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.introduce id a.proof⟩ else none
  | .falseElim source => do
    let a ← findNode previous source
    if same : a.claim=.falsity then some ⟨_,Shared.Logic.ProofDAG.falseElim (same ▸ a.proof)⟩ else none
  | .cut id source replacement => do
    let _ ← declaredAssumption context id
    let a ← findNode previous source
    let b ← findNode previous replacement
    if same : target=a.claim then
      if matched : b.claim=ModelProgram.assumption context id then
        some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.cut id a.proof (matched ▸ b.proof)⟩ else none
    else none
  | .validate source check => do
    let a ← findNode previous source
    let b ← findNode previous check
    if same : target=a.claim then some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.validate a.proof b.proof⟩ else none
  | .truth => if same : target=.truth then some ⟨[],same.symm ▸ baseProof (StatisticalProgram.register .truth)⟩ else none

def buildNodes (context : StatisticalProgram.Context) (base : Option (StatisticalProgram.BuiltNode context)) :
    List NodeData → List (BuiltNode context) → Option (List (BuiltNode context))
  | [],previous => some previous
  | data::rest,previous => do
    let typed ← ModelProgram.readTyping context 256 data.claim
    let built ← buildRule context base previous data.claim data.rule
    buildNodes context base rest (previous++[⟨data.reference,data.claim,built.1,typed.down,built.2⟩])

theorem buildNodes_labels {context base data previous checked}
    (accepted : buildNodes context base data previous=some checked) :
    checked.map (fun node => (node.reference,node.claim))=
      previous.map (fun node => (node.reference,node.claim))++data.map (fun node => (node.reference,node.claim)) := by
  induction data generalizing previous with
  | nil => have same : previous=checked := Option.some.inj accepted;subst checked;simp
  | cons head tail ih =>
    unfold buildNodes at accepted
    cases typed : ModelProgram.readTyping context 256 head.claim with
    | none => simp [typed] at accepted
    | some typedValue =>
      simp only [typed] at accepted
      cases built : buildRule context base previous head.claim head.rule with
      | none => simp [built] at accepted
      | some builtValue =>
        simp only [built] at accepted
        simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using ih accepted

structure Request where
  index : Nat
  expected : Ref "certificate"
  claim : ModelProgram.Formula
  deriving DecidableEq

def requestValue (request : Request) : Json := .object [("claim",formulaValue request.claim),("expected",refValue request.expected),("index",.integer request.index)]
def extractRequest (fuel : Nat) : Json → Option Request
  | .object [("claim",claim),("expected",reference),("index",.integer (.ofNat index))] => do
      some ⟨index,← decodeRef "certificate" reference,← decodeFormula fuel claim⟩
  | _ => none
def decodeRequest (fuel : Nat) := Graph.checkedDecode (extractRequest fuel) requestValue (fun _ => True)
theorem decodeRequest_source {fuel input request} (accepted : decodeRequest fuel input=some request) : input=requestValue request :=
  (Graph.checkedDecode_sound accepted).1

structure ProgramCertificate (program : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) where
  capacity : 0<program.nodes.length ∧ program.nodes.length≤256 ∧ 0<program.roots.length ∧ program.roots.length≤64
  uniqueObjects : (programEntries program |>.map Graph.Entry.digest).Nodup
  context : StatisticalProgram.Context
  base : Option (StatisticalProgram.BuiltNode context)
  approved : context.approval=approval
  selected : BuiltNode context
  requested : program.roots[request.index]?=some request.expected
  reference : selected.reference=request.expected
  conclusion : selected.claim=request.claim
  checked : List (BuiltNode context)
  reconstruction : buildNodes context base program.nodes []=some checked
  selected_checked : selected∈checked
  rootsResolved : ∀ reference∈program.roots,reference∈checked.map BuiltNode.reference

def certifyProgram (program : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) :
    Option (ProgramCertificate program request approval) := do
  if capacity : 0<program.nodes.length ∧ program.nodes.length≤256 ∧ 0<program.roots.length ∧ program.roots.length≤64 then
    if unique : (programEntries program |>.map Graph.Entry.digest).Nodup then
      let view ← readBase program.base approval
      let context := view.context
      match checked : buildNodes context view.selected program.nodes [] with
      | none => none
      | some nodes => do
        if resolved : ∀ reference∈program.roots,reference∈nodes.map BuiltNode.reference then
          if requested : program.roots[request.index]?=some request.expected then
            match selected : findNode nodes request.expected with
            | none => none
            | some node =>
              if conclusion : node.claim=request.claim then
                have source := findNode_sound selected
                some ⟨capacity,unique,context,view.selected,view.approved,node,requested,source.2,conclusion,nodes,checked,source.1,resolved⟩
              else none
          else none
        else none
    else none
  else none

theorem ProgramCertificate.sound {program request approval} (certificate : ProgramCertificate program request approval)
    (world : Claims.World)
    (assumptions : Shared.Logic.holds (ModelProgram.atomMeaning certificate.context) (ModelProgram.assumption certificate.context)
      certificate.selected.assumptions world) :
    Shared.Logic.meaning (ModelProgram.atomMeaning certificate.context) request.claim world := by
  rw [← certificate.conclusion]
  exact certificate.selected.proof.sound world assumptions

theorem ProgramCertificate.wellTyped {program request approval} (certificate : ProgramCertificate program request approval) :
    ModelProgram.Typed certificate.context request.claim := certificate.conclusion ▸ certificate.selected.typed

theorem ProgramCertificate.hashes_bind_objects {program request approval} (_certificate : ProgramCertificate program request approval)
    (hash : List UInt8 → String) (confirmed : Graph.HashesConfirmed hash (Graph.hashRequests (programEntries program))) :
    Graph.ObjectsHashBound hash (programEntries program) := (Graph.hashRequests_iff hash _).mp confirmed

theorem ProgramCertificate.selected_original {program request approval} (certificate : ProgramCertificate program request approval) :
    ∃ node∈program.nodes,node.reference=request.expected ∧ node.claim=request.claim := by
  have member : (certificate.selected.reference,certificate.selected.claim)∈
      certificate.checked.map (fun node => (node.reference,node.claim)) := List.mem_map.mpr ⟨_,certificate.selected_checked,rfl⟩
  rw [buildNodes_labels certificate.reconstruction] at member
  simp only [List.map_nil,List.nil_append] at member
  obtain ⟨node,source,same⟩ := List.mem_map.mp member
  exact ⟨node,source,(Prod.mk.inj same).1.trans certificate.reference,(Prod.mk.inj same).2.trans certificate.conclusion⟩

structure OriginalProgram (bytes : List UInt8) (limits : Limits) (request : Request) (approval : Option Roots.EnvironmentApproval) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  data : ProgramData
  source : normalizeFast parsed=programValue data
  certificate : ProgramCertificate data request approval

def certifyOriginalProgram (bytes : List UInt8) (limits : Limits) (fuel : Nat) (request : Request)
    (approval : Option Roots.EnvironmentApproval) : Option (OriginalProgram bytes limits request approval) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok input =>
    match decoded : decodeProgram fuel (normalizeFast input) with
    | none => none
    | some data => do
      let certificate ← certifyProgram data request approval
      some ⟨input,parsed,data,decodeProgram_source decoded,certificate⟩

theorem OriginalProgram.source_binding {bytes limits request approval} (root : OriginalProgram bytes limits request approval) :
    parseBytes bytes limits=.ok root.parsed ∧ normalizeFast root.parsed=programValue root.data ∧
    root.data.roots[request.index]?=some request.expected ∧ root.certificate.selected.claim=request.claim :=
  ⟨root.parsing,root.source,root.certificate.requested,root.certificate.conclusion⟩

#print axioms decodeProgram_source
#print axioms decodeRequest_source
#print axioms baseProof
#print axioms buildNodes_labels
#print axioms ProgramCertificate.sound
#print axioms ProgramCertificate.wellTyped
#print axioms ProgramCertificate.hashes_bind_objects
#print axioms ProgramCertificate.selected_original
#print axioms OriginalProgram.source_binding
end SciCert.Scientific.ModelGraph
