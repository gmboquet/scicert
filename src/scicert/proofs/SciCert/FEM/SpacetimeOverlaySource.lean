import SciCert.FEM.SpacetimeOverlay
import SciCert.Wire.Fields
import SciCert.Wire.StableSort
import Mathlib.Data.Option.Basic

/-! Reconstruct the three registered partitions directly from the original
wire documents. The comparison uses the whole positive cell-overlap table and
both inventories of support durations, volumes and overlap fractions. -/
namespace SciCert.FEM.SpacetimeOverlaySource

open SciCert.Wire SciCert.FEM.SpacetimeOverlay

private abbrev Object := List (String × Value)
private abbrev Band := Rat × Rat

private def asObject? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def label? : Value → Option String
  | .string name => if name = "" then none else some name
  | _ => none

private def interval? (bits : Nat) : Value → Option Band
  | .array [start, stop] => do
    return (← Fields.rational? bits start, ← Fields.rational? bits stop)
  | _ => none

private def point? (bits : Nat) (window : Band) : Value → Option Point
  | .array [vx, vy, vt] => do
    let x ← Fields.rational? bits vx
    let y ← Fields.rational? bits vy
    let t ← Fields.rational? bits vt
    guard (window.1 ≤ t ∧ t ≤ window.2)
    return ⟨x, y, t⟩
  | _ => none

def elementPoints? (vertices : Array Point) (value : Value) :
    Option (List Nat × Point × Point × Point × Point) := do
  let indices ← Fields.array? (Fields.natural? (vertices.size - 1)) value
  let [a, b, c, d] := indices | none
  let [pa, pb, pc, pd] ← indices.mapM (fun index => vertices[index]?) | none
  return ([a, b, c, d], pa, pb, pc, pd)

def element? (vertices : Array Point) (value : Value) :
    Option (Tetrahedron × List Nat) := do
  let (indices, pa, pb, pc, pd) ← elementPoints? vertices value
  let element ← tetrahedron? pa pb pc pd
  return (element, indices)

theorem elementPoints_of_accept {vertices : Array Point} {value : Value}
    {element : Tetrahedron} {indices : List Nat} (accepted : element? vertices value = some (element, indices)) :
    ∃ a b c d, elementPoints? vertices value = some (indices, a, b, c, d) ∧
      tetrahedron? a b c d = some element := by
  unfold element? at accepted
  obtain ⟨⟨selected, a, b, c, d⟩, points, next⟩ := Option.bind_eq_some_iff.mp accepted
  change ((tetrahedron? a b c d).bind fun tetrahedron => some (tetrahedron, selected)) =
    some (element, indices) at next
  obtain ⟨tetrahedron, built, returned⟩ := Option.bind_eq_some_iff.mp next
  have same := Option.some.inj returned
  have sameElement : tetrahedron = element := congrArg Prod.fst same
  have sameIndices : selected = indices := congrArg Prod.snd same
  subst tetrahedron
  subst selected
  exact ⟨a, b, c, d, points, built⟩

private def extendBand (current : Band) : List Band → Option Band
  | [] => some current
  | next :: rest => do
    guard (next.1 ≤ current.2)
    extendBand (current.1, max current.2 next.2) rest

private def timeBand? (elements : List Tetrahedron) : Option Band := do
  let first :: rest := (elements.map fun element => (element.lo.t, element.hi.t)).stableSort
    (fun a b => decide (a.1 ≤ b.1)) | none
  extendBand first rest

structure Cell where
  name : String
  elements : List Tetrahedron
  indices : List Nat
  time : Band
  volume : Rat

def cell? (vertices : Array Point) (name : String) (value : Value) : Option Cell := do
  let rows ← Fields.array? (element? vertices) value
  let elements := rows.map Prod.fst
  let period ← timeBand? elements
  return ⟨name, elements, rows.flatMap Prod.snd, period, (elements.map Tetrahedron.volume).sum⟩

private def namedCell? (vertices : Array Point) (value : Value) : Option Cell := do
  let row ← Fields.object? ["cell", "elements"] value
  let name ← Fields.field? row "cell" >>= label?
  Fields.field? row "elements" >>= cell? vertices name

structure Cell.Accepted (cell : Cell) : Prop where
  elements : ∀ element ∈ cell.elements, element.IsAccepted
  volume_eq : cell.volume = (cell.elements.map Tetrahedron.volume).sum

theorem cell_original_element {vertices : Array Point} {name : String} {value : Value} {cell : Cell}
    (accepted : cell? vertices name value = some cell) {element : Tetrahedron} (used : element ∈ cell.elements) :
    ∃ rows entry indices a b c d, value = .array rows ∧ entry ∈ rows ∧
      elementPoints? vertices entry = some (indices, a, b, c, d) ∧ tetrahedron? a b c d = some element := by
  unfold cell? at accepted
  obtain ⟨rows, read, continued⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨period, _, finished⟩ := Option.bind_eq_some_iff.mp continued
  rw [← Option.some.inj finished] at used
  obtain ⟨⟨chosen, indices⟩, rowUsed, selected⟩ := List.mem_map.mp used
  change chosen = element at selected
  subst element
  obtain ⟨entries, original, entry, listed, decoded⟩ := Fields.array_member_of_accept read rowUsed
  obtain ⟨a, b, c, d, points, built⟩ := elementPoints_of_accept decoded
  exact ⟨entries, entry, indices, a, b, c, d, original, listed, points, built⟩

private theorem cell_of_accept {vertices : Array Point} {name : String} {value : Value} {cell : Cell}
    (accepted : cell? vertices name value = some cell) : cell.Accepted := by
  refine ⟨?_, ?_⟩
  · intro element used
    obtain ⟨_, _, _, a, b, c, d, _, _, _, built⟩ := cell_original_element accepted used
    exact ⟨a, b, c, d, built⟩
  · unfold cell? at accepted
    obtain ⟨_, _, continued⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, finished⟩ := Option.bind_eq_some_iff.mp continued
    rw [← Option.some.inj finished]

private theorem namedCell_of_accept {vertices : Array Point} {value : Value} {cell : Cell}
    (accepted : namedCell? vertices value = some cell) : cell.Accepted := by
  unfold namedCell? at accepted
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, _, issued⟩ := Option.bind_eq_some_iff.mp next
  exact cell_of_accept issued

structure Coordinates where
  axes : List String
  frame : String
  clock : String
  deriving DecidableEq

structure Partition where
  coordinates : Coordinates
  cells : List Cell
  volume : Rat

private def partitionCells? (vertices : Array Point) (window : Band) (domain : Bool) (entries : Value) :
    Option (List Cell) :=
  if domain then do
    let support ← cell? vertices "domain" entries
    guard (support.time = window)
    pure [support]
  else Fields.array? (namedCell? vertices) entries

private def assemblePartition? (vertexCount : Nat) (coordinates : Coordinates) (cells : List Cell) :
    Option Partition := do
  let indexed := (cells.flatMap Cell.indices).eraseDups
  guard (!cells.isEmpty ∧ (cells.map Cell.name).Nodup ∧ indexed.length = vertexCount)
  guard (disjoint (cells.flatMap Cell.elements))
  return ⟨coordinates, cells, (cells.map Cell.volume).sum⟩

def partition? (inputBits : Nat) (window : Band) (domain : Bool) (value : Value) :
    Option Partition := do
  let role := if domain then "elements" else "cells"
  let fields ← Fields.object? ["format", "axes", "frame", "time_datum", "space_unit", "time_unit",
    "vertices", role] value
  Fields.field? fields "format" >>= Fields.literal?
    (if domain then "scicert-planar-spacetime-domain/1" else "scicert-planar-spacetime-mesh/1")
  Fields.field? fields "space_unit" >>= Fields.literal? "m"
  Fields.field? fields "time_unit" >>= Fields.literal? "s"
  let axes ← Fields.field? fields "axes" >>= Fields.array? label?
  guard (axes.length = 2 ∧ axes.Nodup)
  let frame ← Fields.field? fields "frame" >>= label?
  let clock ← Fields.field? fields "time_datum" >>= label?
  let vertices ← Fields.field? fields "vertices" >>= Fields.array? (point? inputBits window)
  guard (4 ≤ vertices.length)
  let entries ← Fields.field? fields role
  let cells ← partitionCells? vertices.toArray window domain entries
  assemblePartition? vertices.length ⟨axes, frame, clock⟩ cells

structure Partition.Accepted (partition : Partition) : Prop where
  cells : ∀ cell ∈ partition.cells, cell.Accepted
  names : (partition.cells.map Cell.name).Nodup
  volume_eq : partition.volume = (partition.cells.map Cell.volume).sum
  disjoint : SciCert.FEM.SpacetimeOverlay.disjoint (partition.cells.flatMap Cell.elements) = true

private theorem partitionCells_of_accept {vertices : Array Point} {window : Band} {domain : Bool} {entries : Value}
    {cells : List Cell} (accepted : partitionCells? vertices window domain entries = some cells) :
    ∀ cell ∈ cells, cell.Accepted := by
  intro cell used
  cases domain with
  | false =>
    simp only [partitionCells?, Bool.false_eq_true, if_false] at accepted
    obtain ⟨_, _, _, _, decoded⟩ := Fields.array_member_of_accept accepted used
    exact namedCell_of_accept decoded
  | true =>
    simp only [partitionCells?, if_true] at accepted
    obtain ⟨support, decoded, next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, issued⟩ := Option.bind_eq_some_iff.mp next
    have same : [support] = cells := Option.some.inj issued
    rw [← same, List.mem_singleton] at used
    subst cell
    exact cell_of_accept decoded

private theorem assemblePartition_of_accept {vertexCount : Nat} {coordinates : Coordinates} {cells : List Cell}
    {partition : Partition} (accepted : assemblePartition? vertexCount coordinates cells = some partition)
    (read : ∀ cell ∈ cells, cell.Accepted) : partition.Accepted := by
  unfold assemblePartition? at accepted
  obtain ⟨_, shape, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, separated, finished⟩ := Option.bind_eq_some_iff.mp next
  have inventory := (Option.guard_eq_some' _).mp shape
  have distinct := (Option.guard_eq_some' _).mp separated
  rw [← Option.some.inj finished]
  exact ⟨read, inventory.2.1, rfl, distinct⟩

theorem partition_of_accept {bits : Nat} {window : Band} {domain : Bool} {value : Value} {partition : Partition}
    (accepted : partition? bits window domain value = some partition) : partition.Accepted := by
  unfold partition? at accepted
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, read, finished⟩ := Option.bind_eq_some_iff.mp step
  exact assemblePartition_of_accept finished (partitionCells_of_accept read)

structure Weight where
  source : String
  destination : String
  volume : Rat
  sourceFraction : Rat
  destinationFraction : Rat
  deriving DecidableEq

/-- Identical decoded elements already carry the exact simplex volume.
All other pairs use the supporting-plane intersection. -/
def elementIntersectionVolume (left right : Tetrahedron) : Rat :=
  if left = right then max 0 left.volume else intersectionVolume left right

def elementOverlapVolume (left right : List Tetrahedron) : Rat :=
  (left.map fun element => (right.map (elementIntersectionVolume element)).sum).sum

def overlapRow? (donor receiver : Cell) : Option Weight :=
  let volume := elementOverlapVolume donor.elements receiver.elements
  if volume = 0 then none else
    some ⟨donor.name, receiver.name, volume, volume / donor.volume, volume / receiver.volume⟩

def overlay (source destination : Partition) : List Weight :=
  source.cells.flatMap fun donor => destination.cells.filterMap (overlapRow? donor)

def covers (source destination : Partition) (weights : List Weight) : Bool :=
  let total := (weights.map Weight.volume).sum
  decide (total = source.volume ∧ total = destination.volume)

structure Support where
  name : String
  time : Band
  volume : Rat
  deriving DecidableEq

private def supports? (bits : Nat) (value : Value) : Option (List Support) := do
  let rows ← asObject? value
  rows.mapM fun (name, value) => do
    let _ ← label? (.string name)
    let row ← Fields.object? ["area_time", "time_interval"] value
    let volume ← Fields.field? row "area_time" >>= Fields.rational? bits
    let time ← Fields.field? row "time_interval" >>= interval? bits
    guard (0 < volume ∧ time.1 < time.2)
    return ⟨name, time, volume⟩

private def weight? (bits : Nat) (value : Value) : Option Weight := do
  let row ← Fields.object? ["source", "destination", "area_time", "source_fraction", "destination_fraction"] value
  let source ← Fields.field? row "source" >>= label?
  let destination ← Fields.field? row "destination" >>= label?
  let volume ← Fields.field? row "area_time" >>= Fields.rational? bits
  let sourceFraction ← Fields.field? row "source_fraction" >>= Fields.rational? bits
  let destinationFraction ← Fields.field? row "destination_fraction" >>= Fields.rational? bits
  return ⟨source, destination, volume, sourceFraction, destinationFraction⟩

structure Projection where
  areaTime : Rat
  donors : List Support
  receivers : List Support
  weights : List Weight
  deriving DecidableEq

/-- The geometric operand shared by the overlay and uncertainty nodes. -/
def geometry? (bits : Nat) (requestPin : String) (value : Value) : Option Projection := do
  let submitted ← Fields.object? ["format", "request_digest", "domain_area_time",
    "source_support", "destination_support", "overlap_weights"] value
  Fields.field? submitted "format" >>= Fields.literal? "scicert-native-spacetime-overlay-projection/1"
  Fields.field? submitted "request_digest" >>= Fields.literal? requestPin
  let areaTime ← Fields.field? submitted "domain_area_time" >>= Fields.rational? bits
  let donors ← Fields.field? submitted "source_support" >>= supports? bits
  let receivers ← Fields.field? submitted "destination_support" >>= supports? bits
  let weights ← Fields.field? submitted "overlap_weights" >>= Fields.array? (weight? bits)
  return ⟨areaTime, donors, receivers, weights⟩

private def matchesSupport (reported : List Support) (cells : List Cell) : Bool :=
  let order := fun (a b : Support) => decide (a.name ≤ b.name)
  let expected := cells.map (fun cell => (⟨cell.name, cell.time, cell.volume⟩ : Support))
  decide (reported.stableSort order = expected.stableSort order)

private def requestWindow? (request : List UInt8) (limits : Limits) (inputBits : Nat)
    (domainPin sourcePin destinationPin : String) : Option Band := do
  let registered ← Fields.decodeBytes asObject? request limits
  let format ← Fields.field? registered "format" >>= label?
  guard (format = "scicert-unstructured-transfer-request/1" ∨
    format = "scicert-unstructured-transfer-request/2")
  Fields.field? registered "domain" >>= Fields.literal? domainPin
  Fields.field? registered "source_grid" >>= Fields.literal? sourcePin
  Fields.field? registered "destination_grid" >>= Fields.literal? destinationPin
  let window ← Fields.field? registered "window" >>= interval? inputBits
  guard (window.1 < window.2)
  return window

private def weightLE (a b : Weight) : Bool :=
  decide (a.source < b.source ∨ (a.source = b.source ∧ a.destination ≤ b.destination))

private def confirmProjection? (region donors receivers : Partition) (geometry : List UInt8)
    (limits : Limits) (arithmeticBits : Nat) (requestPin : String) : Option Projection := do
  guard (region.coordinates = donors.coordinates ∧ donors.coordinates = receivers.coordinates)
  guard (covers region donors (overlay region donors))
  let weights := overlay donors receivers
  guard (covers donors receivers weights)
  let submitted ← Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits
  guard (submitted.areaTime = region.volume ∧ matchesSupport submitted.donors donors.cells ∧
    matchesSupport submitted.receivers receivers.cells)
  guard (submitted.weights.stableSort weightLE = weights.stableSort weightLE)
  return submitted

structure CheckedPartitions where
  window : Band
  region : Partition
  donors : Partition
  receivers : Partition
  submitted : Projection

def checkedPartitions? (request domain source destination geometry : List UInt8)
    (limits : Limits) (inputBits arithmeticBits : Nat)
    (requestPin domainPin sourcePin destinationPin : String) : Option CheckedPartitions := do
  let window ← requestWindow? request limits inputBits domainPin sourcePin destinationPin
  let region ← Fields.decodeBytes (partition? inputBits window true) domain limits
  let donors ← Fields.decodeBytes (partition? inputBits window false) source limits
  let receivers ← Fields.decodeBytes (partition? inputBits window false) destination limits
  let submitted ← confirmProjection? region donors receivers geometry limits arithmeticBits requestPin
  return ⟨window, region, donors, receivers, submitted⟩

structure CheckedPartitions.Accepted (checked : CheckedPartitions) : Prop where
  region : checked.region.Accepted
  donors : checked.donors.Accepted
  receivers : checked.receivers.Accepted
  domain_coverage : covers checked.region checked.donors (overlay checked.region checked.donors) = true
  mesh_coverage : covers checked.donors checked.receivers (overlay checked.donors checked.receivers) = true
  weights : checked.submitted.weights.Perm (overlay checked.donors checked.receivers)

private theorem confirmProjection_of_accept {region donors receivers : Partition} {geometry : List UInt8}
    {limits : Limits} {bits : Nat} {requestPin : String} {submitted : Projection}
    (accepted : confirmProjection? region donors receivers geometry limits bits requestPin = some submitted) :
    Fields.decodeBytes (geometry? bits requestPin) geometry limits = some submitted ∧
      covers region donors (overlay region donors) = true ∧
      covers donors receivers (overlay donors receivers) = true ∧
      submitted.weights.Perm (overlay donors receivers) := by
  unfold confirmProjection? at accepted
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, domainCoverage, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, meshCoverage, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨decoded, read, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, weights, finished⟩ := Option.bind_eq_some_iff.mp next
  have same : decoded = submitted := Option.some.inj finished
  subst decoded
  have sameOrder := (Option.guard_eq_some' _).mp weights
  rw [List.stableSort_eq_mergeSort, List.stableSort_eq_mergeSort] at sameOrder
  exact ⟨read, (Option.guard_eq_some' _).mp domainCoverage, (Option.guard_eq_some' _).mp meshCoverage,
    (List.mergeSort_perm submitted.weights weightLE).symm.trans
      ((List.Perm.of_eq sameOrder).trans (List.mergeSort_perm (overlay donors receivers) weightLE))⟩

/-- Check the request's original geometry roles and the exact overlap projection. -/
def evaluateOriginals (request domain source destination geometry : List UInt8)
    (limits : Limits) (inputBits arithmeticBits : Nat)
    (requestPin domainPin sourcePin destinationPin : String) : Option Unit :=
  (checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
    requestPin domainPin sourcePin destinationPin).map fun _ => ()

theorem checkedPartitions_decoded {request domain source destination geometry : List UInt8}
    {limits : Limits} {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    {checked : CheckedPartitions}
    (decoded : checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
      requestPin domainPin sourcePin destinationPin = some checked) :
    Fields.decodeBytes (partition? inputBits checked.window true) domain limits = some checked.region ∧
      Fields.decodeBytes (partition? inputBits checked.window false) source limits = some checked.donors ∧
      Fields.decodeBytes (partition? inputBits checked.window false) destination limits = some checked.receivers ∧
      Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits = some checked.submitted ∧
      checked.Accepted := by
  unfold checkedPartitions? at decoded
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_, readRegion, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, readDonors, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, readReceivers, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, matchesProjection, finished⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨readGeometry, domainCoverage, meshCoverage, weights⟩ := confirmProjection_of_accept matchesProjection
  obtain ⟨_, _, _, acceptedRegion⟩ := Fields.decodeBytes_sound readRegion
  obtain ⟨_, _, _, acceptedDonors⟩ := Fields.decodeBytes_sound readDonors
  obtain ⟨_, _, _, acceptedReceivers⟩ := Fields.decodeBytes_sound readReceivers
  rw [← Option.some.inj finished]
  exact ⟨readRegion, readDonors, readReceivers, readGeometry,
    ⟨partition_of_accept acceptedRegion, partition_of_accept acceptedDonors, partition_of_accept acceptedReceivers,
      domainCoverage, meshCoverage, weights⟩⟩

theorem checkedPartitions_of_accept {request domain source destination geometry : List UInt8}
    {limits : Limits} {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    (accepted : evaluateOriginals request domain source destination geometry limits inputBits arithmeticBits
      requestPin domainPin sourcePin destinationPin = some ()) :
    ∃ checked,
      checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
        requestPin domainPin sourcePin destinationPin = some checked ∧
      Fields.decodeBytes (partition? inputBits checked.window true) domain limits = some checked.region ∧
      Fields.decodeBytes (partition? inputBits checked.window false) source limits = some checked.donors ∧
      Fields.decodeBytes (partition? inputBits checked.window false) destination limits = some checked.receivers ∧
      Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits = some checked.submitted ∧
      checked.Accepted := by
  unfold evaluateOriginals at accepted
  obtain ⟨checked, decoded, _⟩ := Option.map_eq_some_iff.mp accepted
  exact ⟨checked, decoded, checkedPartitions_decoded decoded⟩

#print axioms cell_original_element
#print axioms partition_of_accept
#print axioms evaluateOriginals
#print axioms checkedPartitions_decoded
#print axioms checkedPartitions_of_accept

end SciCert.FEM.SpacetimeOverlaySource
