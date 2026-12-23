import SciCert.Language.V1.ModulesNative
import SciCert.Language.V1.CompilerModules

/-! A selective module graph needs a witness for the declarations that were
    left out. A graph of the retained symbols alone cannot justify omission. -/
namespace SciCert.Language.V1.ModuleSelection
open CompilerNative ModulesNative

def moduleId (name version digest : String) : CompilerLinked.Id :=
  ⟨ascii name,ascii version,(ascii digest).drop 7⟩

def owner (node : ModuleNode) := moduleId node.name node.version node.sourceSha256

def matchesImport (f : CompilerModules.File) (row : Import) (edge : CompilerLinked.Edge) : Bool :=
  ascii row.importNamespace == edge.scope &&
  moduleId row.targetName row.targetVersion row.targetSourceSha256 == edge.target &&
  row.selected.map (List.map ascii) == f.selections.lookup edge.scope

def matchesFile (node : ModuleNode) (f : CompilerModules.File) (raw : List UInt8) : Bool :=
  owner node == f.id && node.sourceBytes == raw.length && f.matchesOriginal raw &&
  node.imports.length == f.edges.length &&
  (node.imports.zip f.edges).all (fun pair => matchesImport f pair.1 pair.2) &&
  node.symbols.all (fun s =>
    ["function","let","input"].contains s.kind &&
    CompilerModules.positionAt raw s.start == (s.line,s.column))

def exportsOf (node : ModuleNode) : List CompilerModules.Export :=
  node.symbols.map (fun s =>
    ⟨owner node,ascii s.originalName,ascii s.linkedName,s.kind == "function",
     ⟨s.start,s.finish⟩,s.kind == "input"⟩)

/-- Rebuild the exact projection from the original bytes. Type lowering
    checks reads from the full root as well as from the pure closure.
    This check does not run the program or claim any scientific result. -/
def valid (packet : Packet) (files : List CompilerModules.File) (raws : List (List UInt8))
    (types : List (List UInt8 × CompilerModules.Ty)) : Bool :=
  tablesValid packet && hasSelections packet &&
  packet.nodes.length == files.length && files.length == raws.length &&
  (packet.nodes.zip (files.zip raws)).all (fun (node,f,raw) => matchesFile node f raw) &&
  match CompilerModules.plan (moduleId packet.rootName packet.rootVersion packet.rootSourceSha256)
      files (packet.nodes.flatMap exportsOf) with
  | none => false
  | some p => (CompilerModules.lowerPlan p files types).isSome

theorem no_projection_without_selections (packet : Packet) (files raws types)
    (missing : hasSelections packet = false) : valid packet files raws types = false := by
  simp [valid,missing]

#print axioms no_projection_without_selections
end SciCert.Language.V1.ModuleSelection
