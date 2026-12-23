import SciCert.Language.Types

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! # Bounded native module-graph and lock correspondence

The input packet is rendered afresh from source-supplied Python resolutions.
SHA-256 digests and canonical module identities are host-bound premises, not
hashes computed here.  Filesystem admission is only a labelled host premise;
this theory neither reads paths nor establishes filesystem authority.  Lean
checks finite graph structure, dependency-first DFS order, namespace/export
resolution, linked-name allocation, and exact lock-row correspondence.  It does
not parse or transform the AST, prove Python equivalence or semantic
preservation, establish scientific qualification, or complete W40.
-/

namespace SciCert.Language.V1.ModulesNative

inductive FilesystemAdmission where
  | notEstablished
  | explicitSearchRootsAdmittedByHost
  deriving DecidableEq

structure HostPremises where
  sha256HostBound : Bool
  filesystemAdmission : FilesystemAdmission
  deriving DecidableEq

structure Import where
  importNamespace : String
  targetName : String
  targetVersion : String
  targetSourceSha256 : String
  target : Nat
  selected : Option (List String) := none
  deriving DecidableEq

structure Symbol where
  moduleName : String
  version : String
  sourceSha256 : String
  originalName : String
  linkedName : String
  kind : String
  start : Nat
  finish : Nat
  line : Nat
  column : Nat
  deriving DecidableEq

structure ModuleNode where
  name : String
  version : String
  language : String
  sourceSha256 : String
  moduleSha256 : String
  sourceBytes : Nat
  imports : List Import
  symbols : List Symbol
  deriving DecidableEq

structure Packet where
  lockFormat : String
  rootName : String
  rootVersion : String
  rootSourceSha256 : String
  linkedAstSha256 : String
  semanticPreservationProved : Bool
  scientificQualificationEstablished : Bool
  host : HostPremises
  initialOccupied : List String
  namingOrder : List Nat
  nodes : List ModuleNode
  deriving DecidableEq

abbrev digestSyntax := SciCert.Scientific.Measures.digestSyntax

def totalImports (nodes : List ModuleNode) : Nat :=
  (nodes.map (fun node => node.imports.length)).sum

def totalSymbols (nodes : List ModuleNode) : Nat :=
  (nodes.map (fun node => node.symbols.length)).sum

def namespaceCharsValid (previousDot : Bool) : List Char → Bool
  | [] => !previousDot
  | character :: rest =>
      if character == '.' then !previousDot && namespaceCharsValid true rest
      else namespaceCharsValid false rest

def namespaceValid (value : String) : Bool := namespaceCharsValid true value.toList

/-- Prefix at a complete dot-component boundary, including exact equality. -/
def namespacePrefix : List Char → List Char → Bool
  | [], right =>
      match right with
      | [] | '.' :: _ => true
      | _ => false
  | _ :: _, [] => false
  | left :: leftRest, right :: rightRest =>
      left == right && namespacePrefix leftRest rightRest

def namespacesOverlap (left right : String) : Bool :=
  namespacePrefix left.toList right.toList || namespacePrefix right.toList left.toList

def firstNamespacePart : List Char → List Char
  | [] | '.' :: _ => []
  | character :: rest => character :: firstNamespacePart rest

def pairwiseNamespacesDisjoint : List Import → Bool
  | [] => true
  | current :: rest =>
      rest.all (fun other => !namespacesOverlap current.importNamespace other.importNamespace) &&
      pairwiseNamespacesDisjoint rest

def validImport (nodes : List ModuleNode) (owner : Nat) (edge : Import) : Bool :=
  namespaceValid edge.importNamespace && edge.target < owner && owner < nodes.length &&
  edge.selected.all (fun names => !names.isEmpty && decide names.Nodup && names.all (fun n => !n.isEmpty)) &&
  match nodes[edge.target]? with
  | none => false
  | some target =>
      edge.targetName == target.name && edge.targetVersion == target.version &&
      edge.targetSourceSha256 == target.sourceSha256

def validSymbol (node : ModuleNode) (symbol : Symbol) : Bool :=
  symbol.moduleName == node.name && symbol.version == node.version &&
  symbol.sourceSha256 == node.sourceSha256 && !symbol.originalName.isEmpty &&
  !symbol.linkedName.isEmpty && !symbol.kind.isEmpty &&
  symbol.start ≤ symbol.finish && symbol.finish ≤ node.sourceBytes &&
  0 < symbol.line && 0 < symbol.column

def validNode (nodes : List ModuleNode) (owner : Nat) (node : ModuleNode) : Bool :=
  !node.name.isEmpty && !node.version.isEmpty && node.version.length ≤ 256 &&
  node.language == "1.0" && digestSyntax node.sourceSha256 &&
  digestSyntax node.moduleSha256 && node.sourceBytes ≤ 1000000 &&
  node.imports.all (validImport nodes owner) && pairwiseNamespacesDisjoint node.imports &&
  decide (node.imports.map Import.importNamespace).Nodup &&
  node.imports.all (fun edge =>
    node.symbols.all (fun symbol =>
      symbol.originalName != String.mk (firstNamespacePart edge.importNamespace.toList))) &&
  node.symbols.all (validSymbol node) &&
  decide (node.symbols.map Symbol.originalName).Nodup

def graphNodesValid (nodes : List ModuleNode) : Bool :=
  (List.range nodes.length).all (fun owner =>
    match nodes[owner]? with
    | none => false
    | some node => validNode nodes owner node) &&
  decide (nodes.map (fun node => (node.name, node.version))).Nodup &&
  decide (nodes.map ModuleNode.sourceSha256).Nodup &&
  decide (nodes.map ModuleNode.moduleSha256).Nodup &&
  decide ((nodes.flatMap (fun node => node.symbols)).map Symbol.linkedName).Nodup

inductive VisitAction where
  | enter (target : Nat)
  | exit (target : Nat)
  deriving DecidableEq

/-- A fuelled stack machine visits imports in source order and emits postorder. -/
def visitLoop (nodes : List ModuleNode) (fuel : Nat) (seen : List Nat)
    (actions : List VisitAction) : Option (List Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match actions with
      | [] => some seen
      | .enter current :: rest =>
          if seen.contains current then visitLoop nodes fuel seen rest else
          match nodes[current]? with
          | none => none
          | some node =>
              let entered := node.imports.map (fun edge => VisitAction.enter edge.target)
              visitLoop nodes fuel seen (entered ++ [.exit current] ++ rest)
      | .exit current :: rest => visitLoop nodes fuel (seen ++ [current]) rest
termination_by structural fuel

def exactDependencyFirstOrder (nodes : List ModuleNode) : Bool :=
  !nodes.isEmpty &&
  visitLoop nodes (totalImports nodes + nodes.length + 2) [] [.enter (nodes.length - 1)] ==
    some (List.range nodes.length)

/-- Resolve one exact namespace/export pair through the finite import tables. -/
def resolveExport (nodes : List ModuleNode) (owner : Nat) (importNamespace original : String) :
    Option String :=
  match nodes[owner]? with
  | none => none
  | some node =>
      match node.imports.find? (fun edge => edge.importNamespace == importNamespace) with
      | none => none
      | some edge =>
          if !edge.selected.all (fun names => names.contains original) then none else
          match nodes[edge.target]? with
          | none => none
          | some target =>
              (target.symbols.find? (fun symbol => symbol.originalName == original)).map
                Symbol.linkedName

def everyImportExportResolved (nodes : List ModuleNode) : Bool :=
  (List.range nodes.length).all (fun owner =>
    match nodes[owner]? with
    | none => false
    | some node =>
        node.imports.all (fun edge =>
          match nodes[edge.target]? with
          | none => false
          | some target =>
              target.symbols.all (fun symbol =>
                resolveExport nodes owner edge.importNamespace symbol.originalName ==
                  (if edge.selected.all (fun names => names.contains symbol.originalName) then
                    some symbol.linkedName else none))))

structure Assignment where
  owner : Nat
  originalName : String
  linkedName : String
  deriving DecidableEq

structure NamingState where
  occupied : List String
  assigned : List Assignment

def baseLinkedName (symbol : Symbol) : String :=
  "__scl_import_" ++ String.mk (symbol.sourceSha256.toList.drop 7) ++ "_" ++
    symbol.originalName

def freshLinkedName (fuel : Nat) (occupied : List String) (base : String) : Option String :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if occupied.contains base then freshLinkedName fuel occupied (base ++ "_") else some base
termination_by structural fuel

def actualAssignments (nodes : List ModuleNode) : List Assignment :=
  (List.range nodes.length).flatMap (fun owner =>
    match nodes[owner]? with
    | none => []
    | some node => node.symbols.map (fun symbol => ⟨owner, symbol.originalName, symbol.linkedName⟩))

def assignSymbol (nodes : List ModuleNode) (fuel : Nat) (state : NamingState)
    (owner : Nat) (symbol : Symbol) : Option NamingState :=
  let row : Assignment := ⟨owner, symbol.originalName, symbol.linkedName⟩
  if owner + 1 == nodes.length then
    if symbol.linkedName == symbol.originalName then
      some { state with assigned := state.assigned ++ [row] }
    else none
  else
    match freshLinkedName fuel state.occupied (baseLinkedName symbol) with
    | none => none
    | some linked =>
        if linked == symbol.linkedName then
          some { occupied := linked :: state.occupied, assigned := state.assigned ++ [row] }
        else none

def assignNode (nodes : List ModuleNode) (fuel : Nat) (state : NamingState)
    (owner : Nat) : Option NamingState :=
  match nodes[owner]? with
  | none => none
  | some node => node.symbols.foldlM
      (fun current symbol => assignSymbol nodes fuel current owner symbol) state

def exactLinkedNames (packet : Packet) : Bool :=
  decide packet.namingOrder.Nodup && packet.namingOrder.length == packet.nodes.length &&
  packet.namingOrder.all (fun owner => owner < packet.nodes.length) &&
  match packet.namingOrder.foldlM
      (assignNode packet.nodes (packet.initialOccupied.length + totalSymbols packet.nodes + 1))
      ⟨packet.initialOccupied, []⟩ with
  | none => false
  | some final =>
      let actual := actualAssignments packet.nodes
      final.assigned.length == actual.length && actual.all (fun row => final.assigned.contains row)

def lockCorrespondence (packet : Packet) : Bool :=
  packet.lockFormat == "scicert-v1-local-module-lock/1" &&
  digestSyntax packet.linkedAstSha256 &&
  !packet.semanticPreservationProved && !packet.scientificQualificationEstablished &&
  match packet.nodes[packet.nodes.length - 1]? with
  | none => false
  | some root =>
      packet.rootName == root.name && packet.rootVersion == root.version &&
      packet.rootSourceSha256 == root.sourceSha256

/-- Table predicates shared by full imports and original-backed projections. -/
def tablesValid (packet : Packet) : Bool :=
  packet.host.sha256HostBound && lockCorrespondence packet &&
  0 < packet.nodes.length && packet.nodes.length ≤ 128 &&
  totalImports packet.nodes ≤ 2048 && totalSymbols packet.nodes ≤ 4096 &&
  (packet.nodes.map ModuleNode.sourceBytes).sum ≤ 4000000 &&
  graphNodesValid packet.nodes && exactDependencyFirstOrder packet.nodes &&
  everyImportExportResolved packet.nodes && exactLinkedNames packet

def hasSelections (packet : Packet) : Bool :=
  packet.nodes.any (fun node => node.imports.any (fun edge => edge.selected.isSome))

/-- A packet by itself cannot prove which original declarations were omitted. -/
def Valid (packet : Packet) : Bool := !hasSelections packet && tablesValid packet

-- Closed native controls.  Digest strings are data, not host authority.
def d0 : String := "sha256:0000000000000000000000000000000000000000000000000000000000000000"
def d1 : String := "sha256:1111111111111111111111111111111111111111111111111111111111111111"
def d2 : String := "sha256:2222222222222222222222222222222222222222222222222222222222222222"
def d3 : String := "sha256:3333333333333333333333333333333333333333333333333333333333333333"

def librarySymbol : Symbol := ⟨"lib", "1", d0, "n", baseLinkedName ⟨"lib", "1", d0, "n", "", "let", 0, 0, 1, 1⟩, "let", 0, 20, 1, 1⟩
def rootSymbol : Symbol := ⟨"client", "1", d1, "result", "result", "let", 0, 30, 1, 1⟩
def libraryImport : Import := ⟨"l", "lib", "1", d0, 0, none⟩
def libraryNode : ModuleNode := ⟨"lib", "1", "1.0", d0, d2, 40, [], [librarySymbol]⟩
def rootNode : ModuleNode := ⟨"client", "1", "1.0", d1, d3, 50, [libraryImport], [rootSymbol]⟩

def positivePacket : Packet :=
  ⟨"scicert-v1-local-module-lock/1", "client", "1", d1, d2, false, false,
    ⟨true, .notEstablished⟩, ["n", "result"], [1, 0], [libraryNode, rootNode]⟩

def cyclicPacket : Packet :=
  { positivePacket with nodes := [
    { libraryNode with imports := [⟨"c", "client", "1", d1, 1, none⟩] }, rootNode] }

def ambiguousPacket : Packet :=
  { positivePacket with nodes := [libraryNode,
    { rootNode with imports := [libraryImport, ⟨"l.n", "lib", "1", d0, 0, none⟩] }] }

def staleOrderPacket : Packet := { positivePacket with nodes := positivePacket.nodes.reverse }

def tamperedDigestPacket : Packet := { positivePacket with linkedAstSha256 := "sha256:not-a-digest" }

theorem native_contract : Valid positivePacket = true := by
  decide +kernel

theorem cycle_rejected : Valid cyclicPacket = false := by
  decide +kernel

theorem ambiguous_namespace_rejected : Valid ambiguousPacket = false := by
  decide +kernel

theorem stale_order_rejected : Valid staleOrderPacket = false := by
  decide +kernel

theorem tampered_digest_rejected : Valid tamperedDigestPacket = false := by
  decide +kernel

theorem unknown_export_rejected :
    resolveExport positivePacket.nodes 1 "l" "absent" = none := by
  decide +kernel

theorem namespace_resolution_deterministic :
    resolveExport positivePacket.nodes 1 "l" "n" = some librarySymbol.linkedName := by
  decide +kernel

#print axioms native_contract
#print axioms cycle_rejected
#print axioms ambiguous_namespace_rejected
#print axioms stale_order_rejected
#print axioms tampered_digest_rejected
#print axioms unknown_export_rejected
#print axioms namespace_resolution_deterministic

end SciCert.Language.V1.ModulesNative
