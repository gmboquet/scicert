import LegacyArchive

namespace SciCert.Scientific.Shared
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects

inductive Rule where
  | legacy : LegacyControl → Rule
  | output : IntervalOutput.Data → Rule
  | assumption : Ref03 "assumption" → Rule
  | conjunction : Ref03 "certificate" → Ref03 "certificate" → Rule
  | left : Ref03 "certificate" → Rule
  | right : Ref03 "certificate" → Rule
  | apply : Ref03 "certificate" → Ref03 "certificate" → Rule
  | introduce : Ref03 "assumption" → Ref03 "certificate" → Rule
  | falseElim : Ref03 "certificate" → Rule
  | cut : Ref03 "assumption" → Ref03 "certificate" → Ref03 "certificate" → Rule
  | validate : Ref03 "certificate" → Ref03 "certificate" → Rule
  | truth
  deriving DecidableEq

def ruleValue : Rule → Json
  | .legacy c => .object [("control",controlValue c),("method",.string "legacy-root/v1")]
  | .output p => .object [("method",.string "interval-output/v1"),("witness",IntervalOutput.value p)]
  | .assumption r => .object [("assumption",ref03Value r),("method",.string "assume/v1")]
  | .conjunction p q => .object [("first",ref03Value p),("method",.string "and-intro/v1"),("second",ref03Value q)]
  | .left p => .object [("method",.string "and-left/v1"),("source",ref03Value p)]
  | .right p => .object [("method",.string "and-right/v1"),("source",ref03Value p)]
  | .apply p q => .object [("argument",ref03Value q),("implication",ref03Value p),("method",.string "implies-apply/v1")]
  | .introduce a p => .object [("assumption",ref03Value a),("method",.string "implies-intro/v1"),("source",ref03Value p)]
  | .falseElim p => .object [("method",.string "false-elim/v1"),("source",ref03Value p)]
  | .cut a p q => .object [("assumption",ref03Value a),("method",.string "cut/v1"),("replacement",ref03Value q),("source",ref03Value p)]
  | .validate p q => .object [("check",ref03Value q),("method",.string "validate/v1"),("source",ref03Value p)]
  | .truth => .object [("method",.string "truth/v1")]

def extractRule : Json → Option Rule
  | .object [("control",c),("method",.string "legacy-root/v1")] => Rule.legacy <$> decodeControl c
  | .object [("method",.string "interval-output/v1"),("witness",p)] => Rule.output <$> IntervalOutput.decode p
  | .object [("assumption",r),("method",.string "assume/v1")] => Rule.assumption <$> decodeRef03 "assumption" r
  | .object [("first",p),("method",.string "and-intro/v1"),("second",q)] => do some (.conjunction (← decodeRef03 "certificate" p) (← decodeRef03 "certificate" q))
  | .object [("method",.string "and-left/v1"),("source",p)] => Rule.left <$> decodeRef03 "certificate" p
  | .object [("method",.string "and-right/v1"),("source",p)] => Rule.right <$> decodeRef03 "certificate" p
  | .object [("argument",q),("implication",p),("method",.string "implies-apply/v1")] => do some (.apply (← decodeRef03 "certificate" p) (← decodeRef03 "certificate" q))
  | .object [("assumption",a),("method",.string "implies-intro/v1"),("source",p)] => do some (.introduce (← decodeRef03 "assumption" a) (← decodeRef03 "certificate" p))
  | .object [("method",.string "false-elim/v1"),("source",p)] => Rule.falseElim <$> decodeRef03 "certificate" p
  | .object [("assumption",a),("method",.string "cut/v1"),("replacement",q),("source",p)] => do some (.cut (← decodeRef03 "assumption" a) (← decodeRef03 "certificate" p) (← decodeRef03 "certificate" q))
  | .object [("check",q),("method",.string "validate/v1"),("source",p)] => do some (.validate (← decodeRef03 "certificate" p) (← decodeRef03 "certificate" q))
  | .object [("method",.string "truth/v1")] => some .truth
  | _ => none

def rulePremises : Rule → List (Ref03 "certificate")
  | .conjunction a b | .apply a b | .validate a b => [a,b]
  | .left p | .right p | .introduce _ p | .falseElim p => [p]
  | .cut _ p q => [p,q]
  | _ => []

structure DeclarationData where
  reference : Ref03 "assumption"
  claim : Formula
  deriving DecidableEq
structure NodeData where
  reference : Ref03 "certificate"
  claim : Formula
  rule : Rule
  deriving DecidableEq
structure ProgramData where
  legacy : Option Graph.Packet
  declarations : List DeclarationData
  nodes : List NodeData
  roots : List (Ref03 "certificate")
  deriving DecidableEq

def declarationEntry (p : DeclarationData) : Graph.Entry := ⟨p.reference.raw.digest,
  ⟨"assumption","0.3",.object [("category",.string "mathematical"),("claim",formulaValue p.claim)]⟩⟩
def declarationValue (p : DeclarationData) : Json := Graph.entryValue (declarationEntry p)
def nodeEntry (p : NodeData) : Graph.Entry := ⟨p.reference.raw.digest,
  ⟨"certificate","0.3",.object [("conclusion",formulaValue p.claim),
    ("premises",.array ((rulePremises p.rule).map ref03Value)),("rule",ruleValue p.rule)]⟩⟩
def nodeValue (p : NodeData) : Json := Graph.entryValue (nodeEntry p)
def programEntries (p : ProgramData) : List Graph.Entry :=
  p.declarations.map declarationEntry++p.nodes.map nodeEntry++(p.legacy.map Graph.Packet.objects).getD []
def programValue (p : ProgramData) : Json := .object [("assumptions",.array (p.declarations.map declarationValue)),
  ("format",.string "scicert-proof-program/0.3"),("legacy",p.legacy.map Graph.packetValue |>.getD .null),("nodes",.array (p.nodes.map nodeValue)),("roots",.array (p.roots.map ref03Value))]

def extractDeclaration (fuel : Nat) : Json → Option DeclarationData
  | .object [("digest",.string digest),("object",.object [("kind",.string "assumption"),
      ("payload",.object [("category",.string "mathematical"),("claim",claim)]),("schema_version",.string "0.3")])] => do
    let reference ← decodeRef03 "assumption" (Graph.refValue ⟨digest,"assumption","0.3"⟩)
    let claim ← decodeFormula fuel claim
    some ⟨reference,claim⟩
  | _ => none
def extractNode (fuel : Nat) : Json → Option NodeData
  | .object [("digest",.string digest),("object",.object [("kind",.string "certificate"),
      ("payload",.object [("conclusion",claim),("premises",_),("rule",rule)]),("schema_version",.string "0.3")])] => do
    let reference ← decodeRef03 "certificate" (Graph.refValue ⟨digest,"certificate","0.3"⟩)
    let claim ← decodeFormula fuel claim
    let rule ← extractRule rule
    some ⟨reference,claim,rule⟩
  | _ => none
def extractProgram (fuel : Nat) : Json → Option ProgramData
  | .object [("assumptions",.array declarations),("format",.string "scicert-proof-program/0.3"),
      ("legacy",legacy),("nodes",.array nodes),("roots",.array roots)] => do
    let old ← match legacy with
      | .null => some none
      | value => some <$> Graph.decodePacket value
    some ⟨old,← declarations.mapM (extractDeclaration fuel),← nodes.mapM (extractNode fuel),← roots.mapM (decodeRef03 "certificate")⟩
  | _ => none
def decodeProgram (fuel : Nat) := Graph.checkedDecode (extractProgram fuel) programValue (fun _ => True)
theorem decodeProgram_source {fuel input data} (accepted : decodeProgram fuel input=some data) : input=programValue data :=
  (Graph.checkedDecode_sound accepted).1

def readDeclaration (p : DeclarationData) : Option NativeDeclaration := do
  let typed ← readNativeTyping p.claim
  some ⟨p.reference,p.claim,typed.down⟩

structure BuiltNode (context : Context) where
  reference : Ref03 "certificate"
  claim : Formula
  assumptions : List AssumptionId
  typed : Typed context claim
  proof : Logic.ProofDAG (registry context) claim assumptions

def findNode {context} : List (BuiltNode context) → Ref03 "certificate" → Option (BuiltNode context)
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

def buildRule (context : Context) (archive : Option (LegacyArchive context)) (previous : List (BuiltNode context)) (target : Formula) :
    Rule → Option ((ids : List AssumptionId) × Logic.ProofDAG (registry context) target ids)
  | .legacy control => do
    let archive ← archive
    let imported ← archive.importControl control
    if same : target=.atom (.legacyStatement imported.conclusion) then
      some ⟨_,same.symm ▸ importLegacy archive.selected imported⟩ else none
  | .output p => do
    let certificate ← IntervalOutput.certify p
    if same : target=.atom (.output (OutputGoal.ofData p)) then
      some ⟨[],same.symm ▸ Logic.ProofDAG.registered (.output certificate)⟩ else none
  | .assumption reference => do
    let _ ← context.nativeDeclaration reference
    if same : target=context.assumption (AssumptionId.native reference) then
      some ⟨[AssumptionId.native reference],same.symm ▸ Logic.ProofDAG.assumption (AssumptionId.native reference)⟩ else none
  | .conjunction first second => do
    let a ← findNode previous first
    let b ← findNode previous second
    if same : target=.conjunction a.claim b.claim then
      some ⟨_,same.symm ▸ Logic.ProofDAG.conjunction a.proof b.proof⟩ else none
  | .left source => do
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction left _ =>
        if same : target=left then some ⟨_,same.symm ▸ Logic.ProofDAG.left (shape ▸ a.proof)⟩ else none
    | _ => none
  | .right source => do
    let a ← findNode previous source
    match shape : a.claim with
    | .conjunction _ right =>
        if same : target=right then some ⟨_,same.symm ▸ Logic.ProofDAG.right (shape ▸ a.proof)⟩ else none
    | _ => none
  | .apply implication argument => do
    let a ← findNode previous implication
    let b ← findNode previous argument
    if shape : a.claim=.implication b.claim target then
      some ⟨_,Logic.ProofDAG.apply (shape ▸ a.proof) b.proof⟩ else none
  | .introduce assumption source => do
    let _ ← context.nativeDeclaration assumption
    let a ← findNode previous source
    if same : target=.implication (context.assumption (AssumptionId.native assumption)) a.claim then
      some ⟨_,same.symm ▸ Logic.ProofDAG.introduce (AssumptionId.native assumption) a.proof⟩ else none
  | .falseElim source => do
    let a ← findNode previous source
    if same : a.claim=.falsity then some ⟨_,Logic.ProofDAG.falseElim (same ▸ a.proof)⟩ else none
  | .cut assumption source replacement => do
    let _ ← context.nativeDeclaration assumption
    let a ← findNode previous source
    let b ← findNode previous replacement
    if same : target=a.claim then
      if matched : b.claim=context.assumption (AssumptionId.native assumption) then
        some ⟨_,same.symm ▸ Logic.ProofDAG.cut (AssumptionId.native assumption) a.proof (matched ▸ b.proof)⟩ else none
    else none
  | .validate source check => do
    let a ← findNode previous source
    let b ← findNode previous check
    if same : target=a.claim then some ⟨_,same.symm ▸ Logic.ProofDAG.validate a.proof b.proof⟩ else none
  | .truth => if same : target=.truth then some ⟨[],same.symm ▸ Logic.ProofDAG.registered .truth⟩ else none

def buildNodes (context : Context) (archive : Option (LegacyArchive context)) : List NodeData → List (BuiltNode context) → Option (List (BuiltNode context))
  | [],previous => some previous
  | data::rest,previous => do
    let typed ← readTyping context 256 data.claim
    let built ← buildRule context archive previous data.claim data.rule
    buildNodes context archive rest (previous++[⟨data.reference,data.claim,built.1,typed.down,built.2⟩])

theorem buildNodes_labels {context archive data previous checked}
    (accepted : buildNodes context archive data previous=some checked) :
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
        cases built : buildRule context archive previous head.claim head.rule with
        | none => simp [built] at accepted
        | some builtValue =>
          simp only [built] at accepted
          simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using ih accepted

structure Request where
  index : Nat
  expected : Ref03 "certificate"
  claim : Formula
  deriving DecidableEq
def requestValue (r : Request) : Json := .object [("claim",formulaValue r.claim),("expected",ref03Value r.expected),("index",.integer r.index)]
def extractRequest (fuel : Nat) : Json → Option Request
  | .object [("claim",claim),("expected",reference),("index",.integer (.ofNat index))] => do
      some ⟨index,← decodeRef03 "certificate" reference,← decodeFormula fuel claim⟩
  | _ => none
def decodeRequest (fuel : Nat) := Graph.checkedDecode (extractRequest fuel) requestValue (fun _ => True)
theorem decodeRequest_source {fuel input request} (accepted : decodeRequest fuel input=some request) : input=requestValue request :=
  (Graph.checkedDecode_sound accepted).1

def legacyReferences {context} {archive : LegacyArchive context} (imports : List (LegacyImport archive.legacy)) : List Graph.Ref :=
  imports.flatMap (fun imported => (Roots.rootCertificateRefs imported.root.selected.source.view.order).map (fun r => r.raw))

structure ArchiveCertificate {context} (archive : LegacyArchive context) where
  imports : List (LegacyImport archive.legacy)
  rootsResolved : ∀ r∈archive.packet.roots,∃ imported∈imports,imported.root.selected.reference.raw=r
  certificatesValidated : ∀ entry∈archive.packet.objects,entry.object.kind="certificate" →
    Graph.entryRef entry∈legacyReferences imports

def ArchiveChecked {context} (archive : Option (LegacyArchive context)) : Type :=
  match archive with | none => Unit | some archive => ArchiveCertificate archive

def readArchive {context} (archive : Option (LegacyArchive context)) (nodes : List NodeData) : Option (ArchiveChecked archive) :=
  match archive with
  | none => some ()
  | some archive => do
    let controls := nodes.filterMap (fun node => match node.rule with | .legacy c => some c | _ => none)
    let imports ← controls.mapM archive.importControl
    if roots : ∀ r∈archive.packet.roots,∃ imported∈imports,imported.root.selected.reference.raw=r then
      if coverage : ∀ entry∈archive.packet.objects,entry.object.kind="certificate" → Graph.entryRef entry∈legacyReferences imports then
        some ⟨imports,roots,coverage⟩
      else none
    else none

def archiveValidated {context} {archive : Option (LegacyArchive context)} (checked : ArchiveChecked archive) : List Graph.Ref :=
  match archive,checked with | none,_ => [] | some _,checked => (legacyReferences checked.imports).dedup

theorem ArchiveCertificate.every_certificate_checked {context archive} (checked : @ArchiveCertificate context archive)
    (entry : Graph.Entry) (member : entry∈archive.packet.objects) (kind : entry.object.kind="certificate") :
    ∃ imported∈checked.imports,Graph.entryRef entry∈
      (Roots.rootCertificateRefs imported.root.selected.source.view.order).map (fun r => r.raw) := by
  exact List.mem_flatMap.mp (checked.certificatesValidated entry member kind)

structure ProgramCertificate (p : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) where
  capacity : p.declarations.length≤256 ∧ 0<p.nodes.length ∧ p.nodes.length≤256 ∧ 0<p.roots.length ∧ p.roots.length≤64
  uniqueObjects : (programEntries p |>.map Graph.Entry.digest).Nodup
  context : Context
  declarations : p.declarations.mapM readDeclaration=some context.declarations
  archive : Option (LegacyArchive context)
  archive_checked : ArchiveChecked archive
  archive_source : archive.map LegacyArchive.packet=p.legacy
  entries_source : context.legacy.map LegacyContext.entries=p.legacy.map Graph.Packet.objects
  approved : context.legacy.map LegacyContext.approval=approval
  selected : BuiltNode context
  requested : p.roots[request.index]?=some request.expected
  reference : selected.reference=request.expected
  conclusion : selected.claim=request.claim
  checked : List (BuiltNode context)
  reconstruction : buildNodes context archive p.nodes []=some checked
  selected_checked : selected∈checked
  rootsResolved : ∀ r∈p.roots,r∈checked.map BuiltNode.reference

def certifyProgram (p : ProgramData) (request : Request) (approval : Option Roots.EnvironmentApproval) : Option (ProgramCertificate p request approval) := do
  if capacity : p.declarations.length≤256 ∧ 0<p.nodes.length ∧ p.nodes.length≤256 ∧ 0<p.roots.length ∧ p.roots.length≤64 then
    if unique : (programEntries p |>.map Graph.Entry.digest).Nodup then
      match declarations : p.declarations.mapM readDeclaration with
      | none => none
      | some declarationsData =>
        if uniqueDeclarations : (declarationsData.map NativeDeclaration.reference).Nodup then
          let view ← makeContext declarationsData uniqueDeclarations p.legacy approval
          let context := view.context
          let archive := view.archive
          match checked : buildNodes context archive p.nodes [] with
          | none => none
          | some nodes => do
            let archiveChecked ← readArchive archive p.nodes
            if resolved : ∀ r∈p.roots,r∈nodes.map BuiltNode.reference then
             if requested : p.roots[request.index]?=some request.expected then
              match selected : findNode nodes request.expected with
              | none => none
              | some node =>
                if conclusion : node.claim=request.claim then
                  have source := findNode_sound selected
                  some ⟨capacity,unique,context,view.declarations_source ▸ declarations,archive,archiveChecked,view.archive_source,view.entries_source,view.approved,node,requested,source.2,conclusion,nodes,checked,source.1,resolved⟩
                else none
             else none
            else none
        else none
    else none
  else none

theorem ProgramCertificate.sound {p request approval} (certificate : ProgramCertificate p request approval) (world : Claims.World)
    (assumptions : Logic.holds (atomMeaning certificate.context) certificate.context.assumption certificate.selected.assumptions world) :
    Logic.meaning (atomMeaning certificate.context) request.claim world := by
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

#print axioms ArchiveCertificate.every_certificate_checked
#print axioms decodeProgram_source
#print axioms decodeRequest_source
#print axioms ProgramCertificate.sound
#print axioms ProgramCertificate.wellTyped
#print axioms ProgramCertificate.hashes_bind_objects
#print axioms buildNodes_labels
#print axioms ProgramCertificate.selected_original
#print axioms OriginalProgram.source_binding
end SciCert.Scientific.Shared
