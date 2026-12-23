import ExtendedSyntax

namespace SciCert.Scientific.StatisticalProgram
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects SciCert.Scientific.FiniteStatistics
open scoped SciCert.Scientific.FiniteStatistics

inductive Rule where
  | base : Shared.Ref03 "certificate" → Rule
  | coverage
  | family : List IntervalOutput.Data → Rule
  | transport : Ref04 "certificate" → Ref04 "certificate" → Rule
  | output : IntervalOutput.Data → Rule
  | assumption : Ref04 "assumption" → Rule
  | conjunction : Ref04 "certificate" → Ref04 "certificate" → Rule
  | left : Ref04 "certificate" → Rule
  | right : Ref04 "certificate" → Rule
  | apply : Ref04 "certificate" → Ref04 "certificate" → Rule
  | introduce : Ref04 "assumption" → Ref04 "certificate" → Rule
  | falseElim : Ref04 "certificate" → Rule
  | cut : Ref04 "assumption" → Ref04 "certificate" → Ref04 "certificate" → Rule
  | validate : Ref04 "certificate" → Ref04 "certificate" → Rule
  | truth
  deriving DecidableEq

def ruleValue : Rule → Json
  | .base r => .object [("method",.string "base-source/v1"),("source",Shared.ref03Value r)]
  | .coverage => .object [("method",.string "finite-coverage/v1")]
  | .family data => .object [("method",.string "interval-output-family/v1"),("witness",.array (data.map IntervalOutput.value))]
  | .transport statistical numerical => .object [("method",.string "statistical-transport/v1"),("numerical",refValue numerical),("statistical",refValue statistical)]
  | .output p => .object [("method",.string "interval-output/v1"),("witness",IntervalOutput.value p)]
  | .assumption r => .object [("assumption",refValue r),("method",.string "assume/v1")]
  | .conjunction p q => .object [("first",refValue p),("method",.string "and-intro/v1"),("second",refValue q)]
  | .left p => .object [("method",.string "and-left/v1"),("source",refValue p)]
  | .right p => .object [("method",.string "and-right/v1"),("source",refValue p)]
  | .apply p q => .object [("argument",refValue q),("implication",refValue p),("method",.string "implies-apply/v1")]
  | .introduce a p => .object [("assumption",refValue a),("method",.string "implies-intro/v1"),("source",refValue p)]
  | .falseElim p => .object [("method",.string "false-elim/v1"),("source",refValue p)]
  | .cut a p q => .object [("assumption",refValue a),("method",.string "cut/v1"),("replacement",refValue q),("source",refValue p)]
  | .validate p q => .object [("check",refValue q),("method",.string "validate/v1"),("source",refValue p)]
  | .truth => .object [("method",.string "truth/v1")]

def extractRule : Json → Option Rule
  | .object [("method",.string "base-source/v1"),("source",r)] => Rule.base <$> Shared.decodeRef03 "certificate" r
  | .object [("method",.string "finite-coverage/v1")] => some .coverage
  | .object [("method",.string "interval-output-family/v1"),("witness",.array data)] => Rule.family <$> data.mapM IntervalOutput.decode
  | .object [("method",.string "statistical-transport/v1"),("numerical",n),("statistical",s)] => do some (.transport (← decodeRef "certificate" s) (← decodeRef "certificate" n))
  | .object [("method",.string "interval-output/v1"),("witness",p)] => Rule.output <$> IntervalOutput.decode p
  | .object [("assumption",r),("method",.string "assume/v1")] => Rule.assumption <$> decodeRef "assumption" r
  | .object [("first",p),("method",.string "and-intro/v1"),("second",q)] => do some (.conjunction (← decodeRef "certificate" p) (← decodeRef "certificate" q))
  | .object [("method",.string "and-left/v1"),("source",p)] => Rule.left <$> decodeRef "certificate" p
  | .object [("method",.string "and-right/v1"),("source",p)] => Rule.right <$> decodeRef "certificate" p
  | .object [("argument",q),("implication",p),("method",.string "implies-apply/v1")] => do some (.apply (← decodeRef "certificate" p) (← decodeRef "certificate" q))
  | .object [("assumption",a),("method",.string "implies-intro/v1"),("source",p)] => do some (.introduce (← decodeRef "assumption" a) (← decodeRef "certificate" p))
  | .object [("method",.string "false-elim/v1"),("source",p)] => Rule.falseElim <$> decodeRef "certificate" p
  | .object [("assumption",a),("method",.string "cut/v1"),("replacement",q),("source",p)] => do some (.cut (← decodeRef "assumption" a) (← decodeRef "certificate" p) (← decodeRef "certificate" q))
  | .object [("check",q),("method",.string "validate/v1"),("source",p)] => do some (.validate (← decodeRef "certificate" p) (← decodeRef "certificate" q))
  | .object [("method",.string "truth/v1")] => some .truth
  | _ => none

def rulePremises : Rule → List (Ref04 "certificate")
  | .conjunction a b | .apply a b | .validate a b | .transport a b => [a,b]
  | .left p | .right p | .introduce _ p | .falseElim p => [p]
  | .cut _ p q => [p,q]
  | _ => []

structure DeclarationData where
  reference : Ref04 "assumption"
  claim : Formula
  deriving DecidableEq
structure NodeData where
  reference : Ref04 "certificate"
  claim : Formula
  rule : Rule
  deriving DecidableEq
structure ProgramData where
  base : Option BaseInput
  declarations : List DeclarationData
  nodes : List NodeData
  roots : List (Ref04 "certificate")
  deriving DecidableEq

def declarationEntry (p : DeclarationData) : Graph.Entry := ⟨p.reference.raw.digest,
  ⟨"assumption","0.4",.object [("category",.string "mathematical"),("claim",formulaValue p.claim)]⟩⟩
def declarationValue (p : DeclarationData) : Json := Graph.entryValue (declarationEntry p)
def nodeEntry (p : NodeData) : Graph.Entry := ⟨p.reference.raw.digest,
  ⟨"certificate","0.4",.object [("conclusion",formulaValue p.claim),
    ("premises",.array ((rulePremises p.rule).map refValue)),("rule",ruleValue p.rule)]⟩⟩
def nodeValue (p : NodeData) : Json := Graph.entryValue (nodeEntry p)
def programEntries (p : ProgramData) : List Graph.Entry :=
  p.declarations.map declarationEntry++p.nodes.map nodeEntry++(p.base.map (fun b => Shared.programEntries b.program)).getD []
def programValue (p : ProgramData) : Json := .object [("assumptions",.array (p.declarations.map declarationValue)),("base",p.base.map BaseInput.value |>.getD .null),
  ("format",.string "scicert-proof-program/0.4"),("nodes",.array (p.nodes.map nodeValue)),("roots",.array (p.roots.map refValue))]

def extractDeclaration (fuel : Nat) : Json → Option DeclarationData
  | .object [("digest",.string digest),("object",.object [("kind",.string "assumption"),
      ("payload",.object [("category",.string "mathematical"),("claim",claim)]),("schema_version",.string "0.4")])] => do
    let reference ← decodeRef "assumption" (Graph.refValue ⟨digest,"assumption","0.4"⟩)
    let claim ← decodeFormula fuel claim
    some ⟨reference,claim⟩
  | _ => none
def extractNode (fuel : Nat) : Json → Option NodeData
  | .object [("digest",.string digest),("object",.object [("kind",.string "certificate"),
      ("payload",.object [("conclusion",claim),("premises",_),("rule",rule)]),("schema_version",.string "0.4")])] => do
    let reference ← decodeRef "certificate" (Graph.refValue ⟨digest,"certificate","0.4"⟩)
    let claim ← decodeFormula fuel claim
    let rule ← extractRule rule
    some ⟨reference,claim,rule⟩
  | _ => none
def extractProgram (fuel : Nat) : Json → Option ProgramData
  | .object [("assumptions",.array declarations),("base",base),("format",.string "scicert-proof-program/0.4"),
      ("nodes",.array nodes),("roots",.array roots)] => do
    let old ← match base with
      | .null => some none
      | value => some <$> decodeBase value
    some ⟨old,← declarations.mapM (extractDeclaration fuel),← nodes.mapM (extractNode fuel),← roots.mapM (decodeRef "certificate")⟩
  | _ => none
def decodeProgram (fuel : Nat) := Graph.checkedDecode (extractProgram fuel) programValue (fun _ => True)
theorem decodeProgram_source {fuel input data} (accepted : decodeProgram fuel input=some data) : input=programValue data :=
  (Graph.checkedDecode_sound accepted).1

def readDeclaration (p : DeclarationData) : Option NativeDeclaration := do
  let typed ← readNativeTyping p.claim
  some ⟨p.reference,p.claim,typed.down⟩

structure BuiltNode (context : Context) where
  reference : Ref04 "certificate"
  claim : Formula
  assumptions : List AssumptionId
  typed : Typed context claim
  proof : Shared.Logic.ProofDAG (registry context) claim assumptions

def findNode {context} : List (BuiltNode context) → Ref04 "certificate" → Option (BuiltNode context)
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

def buildRule (context : Context) (previous : List (BuiltNode context)) (target : Formula) :
    Rule → Option ((ids : List AssumptionId) × Shared.Logic.ProofDAG (registry context) target ids)
  | .base reference => do
    let node ← Shared.findNode context.baseView.nodes reference
    if same : target=lift node.claim then
      some ⟨_,same.symm ▸ register (.base node.proof)⟩ else none
  | .coverage => do
    let .atom (.coverage goal) := target | none
    let certificate ← certifyCoverage goal
    some ⟨[],register (.coverage certificate)⟩
  | .family data => do
    let .atom (.family goal) := target | none
    let certificate ← certifyFamily goal data
    some ⟨[],register (.family certificate)⟩
  | .transport statistical numerical => do
    let s ← findNode previous statistical
    let n ← findNode previous numerical
    match st : s.claim,nt : n.claim,target with
    | .atom (.coverage source),.atom (.family family),.atom (.coverage goal) => do
        let certificate ← certifyTransport source family goal
        some ⟨_,transportProof certificate (st ▸ s.proof) (nt ▸ n.proof)⟩
    | _,_,_ => none
  | .output p => do
    let certificate ← IntervalOutput.certify p
    if same : target=lift (.atom (.output (Shared.OutputGoal.ofData p))) then
      let original : Shared.Logic.ProofDAG (Shared.registry context.base) (.atom (.output (Shared.OutputGoal.ofData p))) [] := .registered (.output certificate)
      some ⟨[],same.symm ▸ register (.base original)⟩ else none
  | .assumption reference => do
    let _ ← context.nativeDeclaration reference
    if same : target=context.assumption (AssumptionId.native reference) then
      some ⟨[AssumptionId.native reference],same.symm ▸ Shared.Logic.ProofDAG.assumption (AssumptionId.native reference)⟩ else none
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
  | .introduce assumption source => do
    let _ ← context.nativeDeclaration assumption
    let a ← findNode previous source
    if same : target=.implication (context.assumption (AssumptionId.native assumption)) a.claim then
      some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.introduce (AssumptionId.native assumption) a.proof⟩ else none
  | .falseElim source => do
    let a ← findNode previous source
    if same : a.claim=.falsity then some ⟨_,Shared.Logic.ProofDAG.falseElim (same ▸ a.proof)⟩ else none
  | .cut assumption source replacement => do
    let _ ← context.nativeDeclaration assumption
    let a ← findNode previous source
    let b ← findNode previous replacement
    if same : target=a.claim then
      if matched : b.claim=context.assumption (AssumptionId.native assumption) then
        some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.cut (AssumptionId.native assumption) a.proof (matched ▸ b.proof)⟩ else none
    else none
  | .validate source check => do
    let a ← findNode previous source
    let b ← findNode previous check
    if same : target=a.claim then some ⟨_,same.symm ▸ Shared.Logic.ProofDAG.validate a.proof b.proof⟩ else none
  | .truth => if same : target=.truth then some ⟨[],same.symm ▸ Shared.Logic.ProofDAG.registered .truth⟩ else none

def buildNodes (context : Context) : List NodeData → List (BuiltNode context) → Option (List (BuiltNode context))
  | [],previous => some previous
  | data::rest,previous => do
    let typed ← readTyping context 256 data.claim
    let built ← buildRule context previous data.claim data.rule
    buildNodes context rest (previous++[⟨data.reference,data.claim,built.1,typed.down,built.2⟩])

theorem buildNodes_labels {context data previous checked}
    (accepted : buildNodes context data previous=some checked) :
    checked.map (fun n => (n.reference,n.claim))=
      previous.map (fun n => (n.reference,n.claim))++data.map (fun n => (n.reference,n.claim)) := by
  induction data generalizing previous with
  | nil =>
      have same : previous=checked := Option.some.inj accepted
      subst checked;simp
  | cons head tail ih =>
      unfold buildNodes at accepted
      cases typed : readTyping context 256 head.claim with
      | none => simp [typed] at accepted
      | some typedValue =>
        simp only [typed] at accepted
        cases built : buildRule context previous head.claim head.rule with
        | none => simp [built] at accepted
        | some builtValue =>
          simp only [built] at accepted
          simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using ih accepted

structure Request where
  index : Nat
  expected : Ref04 "certificate"
  claim : Formula
  deriving DecidableEq
def requestValue (r : Request) : Json := .object [("claim",formulaValue r.claim),("expected",refValue r.expected),("index",.integer r.index)]
def extractRequest (fuel : Nat) : Json → Option Request
  | .object [("claim",claim),("expected",reference),("index",.integer (.ofNat index))] => do
      some ⟨index,← decodeRef "certificate" reference,← decodeFormula fuel claim⟩
  | _ => none
def decodeRequest (fuel : Nat) := Graph.checkedDecode (extractRequest fuel) requestValue (fun _ => True)
theorem decodeRequest_source {fuel input request} (accepted : decodeRequest fuel input=some request) : input=requestValue request :=
  (Graph.checkedDecode_sound accepted).1

structure ProgramCertificate (p : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) where
  capacity : p.declarations.length≤256 ∧ 0<p.nodes.length ∧ p.nodes.length≤256 ∧ 0<p.roots.length ∧ p.roots.length≤64
  uniqueObjects : (programEntries p |>.map Graph.Entry.digest).Nodup
  context : Context
  declarations : p.declarations.mapM readDeclaration=some context.declarations
  base_source : context.baseInput=p.base
  approved : context.approval=approval
  selected : BuiltNode context
  requested : p.roots[request.index]?=some request.expected
  reference : selected.reference=request.expected
  conclusion : selected.claim=request.claim
  checked : List (BuiltNode context)
  reconstruction : buildNodes context p.nodes []=some checked
  selected_checked : selected∈checked
  rootsResolved : ∀ r∈p.roots,r∈checked.map BuiltNode.reference

def certifyProgram (p : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) : Option (ProgramCertificate p request approval) := do
  if capacity : p.declarations.length≤256 ∧ 0<p.nodes.length ∧ p.nodes.length≤256 ∧ 0<p.roots.length ∧ p.roots.length≤64 then
    if unique : (programEntries p |>.map Graph.Entry.digest).Nodup then
      match declarations : p.declarations.mapM readDeclaration with
      | none => none
      | some declarationsData =>
        if uniqueDeclarations : (declarationsData.map NativeDeclaration.reference).Nodup then
          let view ← readBase p.base approval
          let context : Context := ⟨p.base,approval,view,declarationsData,uniqueDeclarations⟩
          match checked : buildNodes context p.nodes [] with
          | none => none
          | some nodes => do
            if resolved : ∀ r∈p.roots,r∈nodes.map BuiltNode.reference then
             if requested : p.roots[request.index]?=some request.expected then
              match selected : findNode nodes request.expected with
              | none => none
              | some node =>
                if conclusion : node.claim=request.claim then
                  have source := findNode_sound selected
                  some ⟨capacity,unique,context,declarations,rfl,rfl,node,requested,source.2,conclusion,nodes,checked,source.1,resolved⟩
                else none
             else none
            else none
        else none
    else none
  else none

theorem ProgramCertificate.sound {p request approval} (certificate : ProgramCertificate p request approval) (world : Claims.World)
    (assumptions : Shared.Logic.holds (atomMeaning certificate.context) certificate.context.assumption certificate.selected.assumptions world) :
    Shared.Logic.meaning (atomMeaning certificate.context) request.claim world := by
  rw [← certificate.conclusion]
  exact certificate.selected.proof.sound world assumptions

theorem ProgramCertificate.wellTyped {p request approval} (certificate : ProgramCertificate p request approval) :
    Typed certificate.context request.claim := certificate.conclusion ▸ certificate.selected.typed

theorem ProgramCertificate.hashes_bind_objects {p request approval} (_certificate : ProgramCertificate p request approval)
    (hash : List UInt8 → String) (confirmed : Graph.HashesConfirmed hash (Graph.hashRequests (programEntries p))) :
    Graph.ObjectsHashBound hash (programEntries p) := (Graph.hashRequests_iff hash _).mp confirmed

theorem ProgramCertificate.selected_original {p request approval} (certificate : ProgramCertificate p request approval) :
    ∃ node∈p.nodes,node.reference=request.expected ∧ node.claim=request.claim := by
  have member : (certificate.selected.reference,certificate.selected.claim)∈
      certificate.checked.map (fun n => (n.reference,n.claim)) := List.mem_map.mpr ⟨_,certificate.selected_checked,rfl⟩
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

def certifyOriginalProgram (bytes : List UInt8) (limits : Limits) (fuel : Nat) (request : Request) (approval : Option Roots.EnvironmentApproval) : Option (OriginalProgram bytes limits request approval) := do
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
#print axioms ProgramCertificate.sound
#print axioms ProgramCertificate.wellTyped
#print axioms ProgramCertificate.hashes_bind_objects
#print axioms buildNodes_labels
#print axioms ProgramCertificate.selected_original
#print axioms OriginalProgram.source_binding
end SciCert.Scientific.StatisticalProgram
