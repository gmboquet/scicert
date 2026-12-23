import SciCert.Scientific.RectangularBoundary

/-! Decode original frame chains and check the chosen affine re-expression. -/
namespace SciCert.Scientific.RectangularTransportSource

open SciCert.Wire SciCert.General.ScientificTypeSource

structure Affine where
  matrix : List (List Rat)
  shift : List Rat
  deriving DecidableEq

private def dot (a b : List Rat) : Rat := ((a.zip b).map (fun (x, y) => x * y)).sum

def Affine.compose (a b : Affine) : Affine :=
  let columns := (List.range b.matrix.length).map (fun index => b.matrix.map (fun row => row[index]?.getD 0))
  let matrix := a.matrix.map (fun row => columns.map (dot row))
  let shift := (a.matrix.zip a.shift).map (fun (row, shift) => dot row b.shift + shift)
  ⟨matrix, shift⟩

private def Affine.ofFrame (frame : FrameDeclaration) : Affine := ⟨frame.matrix, frame.translation⟩

private def Affine.identity (dim : Nat) : Affine := ⟨identityFrameMatrix dim, List.replicate dim 0⟩

private def affine? (bits dim : Nat) (value : Value) : Option Affine := do
  let fields ← Fields.object? ["matrix", "translation"] value
  let matrix ← Fields.field? fields "matrix" >>= matrix? bits dim
  let shift ← Fields.field? fields "translation" >>= vector? bits dim
  return ⟨matrix, shift⟩

private structure Chain where
  root : String
  tip : String
  dimension : Nat
  fromRoot : Affine

private def chain? (originals : List (List UInt8)) (limits : Limits) (bits : Nat) : Option Chain := do
  let frames ← originals.mapM (fun raw => Fields.decodeBytes (frame? bits) raw limits)
  let root :: descendants := frames | none
  guard (root.parent = none)
  let (tip, fromRoot) ← descendants.foldlM (fun (previous, total) frame => do
    guard (frame.dimension = root.dimension ∧ frame.parent = some previous)
    return (frame.identifier, (Affine.ofFrame frame).compose total)) (root.identifier, Affine.ofFrame root)
  return ⟨root.identifier, tip, root.dimension, fromRoot⟩

structure Checked where
  sourceBox : List (Rat × Rat)
  destinationBox : List (Rat × Rat)
  forward : Affine
  reverse : Affine
  deriving DecidableEq

private def maps? (witness : List (String × String)) (dim bits : Nat) (value : Value) : Option (Affine × Affine) := do
  let fields ← Fields.object? ["format", "frame_witness", "domain_witness", "forward", "reverse"] value
  let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-rectangular-transport-witness/1"
  let frame ← Fields.field? fields "frame_witness" >>= identifierString?
  let domain ← Fields.field? fields "domain_witness" >>= identifierString?
  guard (witness.lookup "frame" = some frame ∧ witness.lookup "domain" = some domain)
  let forward ← Fields.field? fields "forward" >>= affine? bits dim
  let reverse ← Fields.field? fields "reverse" >>= affine? bits dim
  return (forward, reverse)

def evaluateOriginal (transportBytes sourceBytes destinationBytes witnessBytes : List UInt8)
    (sourceFrames destinationFrames : List (List UInt8)) (limits : Limits) (bits : Nat) : Option Checked := do
  let transport ← Fields.decodeBytes transportDeclaration? transportBytes limits
  let source ← Fields.decodeBytes (domain? bits) sourceBytes limits
  let destination ← Fields.decodeBytes (domain? bits) destinationBytes limits
  guard (transport.source = source.identifier ∧ transport.destination = destination.identifier ∧ source.time = destination.time)
  let incoming ← chain? sourceFrames limits bits
  let outgoing ← chain? destinationFrames limits bits
  guard (incoming.root = outgoing.root ∧ sourceFrames.head? = destinationFrames.head? ∧
    incoming.dimension = outgoing.dimension ∧ incoming.tip = source.frame ∧ outgoing.tip = destination.frame)
  let src ← RectangularBoundary.domainIntervals source.extent
  let dst ← RectangularBoundary.domainIntervals destination.extent
  guard (src.length = incoming.dimension ∧ dst.length = incoming.dimension)
  let (forward, reverse) ← Fields.decodeBytes (maps? transport.witness incoming.dimension bits) witnessBytes limits
  guard (forward.compose incoming.fromRoot = outgoing.fromRoot ∧ reverse.compose outgoing.fromRoot = incoming.fromRoot ∧
    forward.compose reverse = Affine.identity incoming.dimension ∧ reverse.compose forward = Affine.identity incoming.dimension)
  return ⟨src.map (fun interval => (interval.lower, interval.upper)),
    dst.map (fun interval => (interval.lower, interval.upper)), forward, reverse⟩

end SciCert.Scientific.RectangularTransportSource
