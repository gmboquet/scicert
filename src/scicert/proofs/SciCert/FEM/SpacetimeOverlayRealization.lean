import SciCert.FEM.SpacetimeOverlayMeshMeasure
import SciCert.FEM.SpacetimeFieldIntegral

/-! Bind the measured cells to the submitted overlap rows. The names and
keys come from the checked partitions and the original row permutation. -/
namespace SciCert.FEM.SpacetimeOverlayRealization

open Set MeasureTheory
open scoped ENNReal
open SciCert.FEM.SpacetimeOverlayGeometry (Position)
open SciCert.FEM.SpacetimeOverlaySource
  (Cell Partition CheckedPartitions Weight elementOverlapVolume overlapRow? overlay geometry?
    evaluateOriginals checkedPartitions? checkedPartitions_of_accept)
open SciCert.FEM.SpacetimeOverlayMeshMeasure
  (listUnion mem_listUnion measurable_listUnion indexed_disjoint cellRegion cellRegion_measurable
    partition_cell_regions_disjoint volume_cell_intersection elementOverlapVolume_nonnegative
    positiveCellIntersection donor_covered_by_positive_cells)
open SciCert.FEM.SpacetimeRemapUncertainty (donorOverlapRows)
open SciCert.FEM.SpacetimeFieldIntegral (OverlapRealization)

noncomputable section

def namedCellRegion (partition : Partition) (name : String) : Set Position :=
  listUnion (partition.cells.filter fun cell => decide (cell.name = name)) cellRegion

private theorem namedCellRegion_measurable (partition : Partition) (name : String) :
    MeasurableSet (namedCellRegion partition name) :=
  measurable_listUnion _ _ fun cell _ => cellRegion_measurable cell

theorem namedCellRegion_of_mem {partition : Partition} (accepted : partition.Accepted)
    {cell : Cell} (used : cell ∈ partition.cells) : namedCellRegion partition cell.name = cellRegion cell := by
  ext p
  constructor
  · intro present
    obtain ⟨found, foundUsed, inside⟩ := mem_listUnion.mp present
    obtain ⟨listed, sameName⟩ := List.mem_filter.mp foundUsed
    have equalName : found.name = cell.name := of_decide_eq_true sameName
    have same : found = cell := List.inj_on_of_nodup_map accepted.names listed used equalName
    rwa [same] at inside
  · intro inside
    exact mem_listUnion.mpr ⟨cell, List.mem_filter.mpr ⟨used, decide_eq_true rfl⟩, inside⟩

private theorem namedCellRegion_of_missing {partition : Partition} {name : String}
    (missing : ¬ ∃ cell ∈ partition.cells, cell.name = name) : namedCellRegion partition name = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p present
  obtain ⟨cell, used, _⟩ := mem_listUnion.mp present
  obtain ⟨listed, sameName⟩ := List.mem_filter.mp used
  exact missing ⟨cell, listed, of_decide_eq_true sameName⟩

private theorem row_facts {donor receiver : Cell} {row : Weight}
    (issued : overlapRow? donor receiver = some row) :
    row.source = donor.name ∧ row.destination = receiver.name ∧
      row.volume = elementOverlapVolume donor.elements receiver.elements ∧ 0 < row.volume := by
  by_cases zero : elementOverlapVolume donor.elements receiver.elements = 0
  · simp [overlapRow?, zero] at issued
  · simp [overlapRow?, zero] at issued
    subst row
    exact ⟨rfl, rfl, rfl, lt_of_le_of_ne (elementOverlapVolume_nonnegative _ _) (fun equal => zero equal.symm)⟩

private theorem submitted_row_cells {checked : CheckedPartitions} (accepted : checked.Accepted)
    {row : Weight} (listed : row ∈ checked.submitted.weights) :
    ∃ donor ∈ checked.donors.cells, ∃ receiver ∈ checked.receivers.cells, overlapRow? donor receiver = some row := by
  obtain ⟨donor, used, found⟩ := List.mem_flatMap.mp (accepted.weights.mem_iff.mp listed)
  obtain ⟨receiver, receiverUsed, issued⟩ := List.mem_filterMap.mp found
  exact ⟨donor, used, receiver, receiverUsed, issued⟩

private def weightKey (row : Weight) : String × String := (row.source, row.destination)

private theorem overlay_keys_nodup {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted) :
    ((overlay source destination).map weightKey).Nodup := by
  change ((overlay source destination).map weightKey).Pairwise (· ≠ ·)
  apply List.pairwise_map.mpr
  unfold overlay
  apply List.pairwise_flatMap.mpr
  constructor
  · intro donor _
    refine List.Pairwise.filterMap (overlapRow? donor) ?_ (List.pairwise_map.mp destinationAccepted.names)
    intro a b different first issuedFirst second issuedSecond equal
    exact different ((row_facts issuedFirst).2.1.symm.trans
      ((congrArg Prod.snd equal).trans (row_facts issuedSecond).2.1))
  · refine (List.pairwise_map.mp sourceAccepted.names).imp ?_
    intro a b different first usesFirst second usesSecond equal
    obtain ⟨_, _, issuedFirst⟩ := List.mem_filterMap.mp usesFirst
    obtain ⟨_, _, issuedSecond⟩ := List.mem_filterMap.mp usesSecond
    exact different ((row_facts issuedFirst).1.symm.trans
      ((congrArg Prod.fst equal).trans (row_facts issuedSecond).1))

private theorem named_receivers_disjoint {partition : Partition} (accepted : partition.Accepted)
    {a b : Cell} (aUsed : a ∈ partition.cells) (bUsed : b ∈ partition.cells) (different : a.name ≠ b.name) :
    AEDisjoint volume (namedCellRegion partition a.name) (namedCellRegion partition b.name) := by
  rw [namedCellRegion_of_mem accepted aUsed, namedCellRegion_of_mem accepted bUsed]
  obtain ⟨i, hi, first⟩ := List.mem_iff_getElem.mp aUsed
  obtain ⟨j, hj, second⟩ := List.mem_iff_getElem.mp bUsed
  have indices : (⟨i, hi⟩ : Fin partition.cells.length) ≠ ⟨j, hj⟩ := by
    intro equal
    have sameIndex : i = j := congrArg Fin.val equal
    subst j
    exact different (congrArg Cell.name (first.symm.trans second))
  have separate := indexed_disjoint (partition_cell_regions_disjoint accepted) indices
  simpa only [first, second] using separate

private theorem donor_rows_union {checked : CheckedPartitions} (accepted : checked.Accepted)
    {donor : Cell} (used : donor ∈ checked.donors.cells) :
    listUnion checked.receivers.cells (positiveCellIntersection donor) =
      ⋃ row ∈ (donorOverlapRows checked.submitted donor.name).toFinset,
        namedCellRegion checked.donors donor.name ∩ namedCellRegion checked.receivers row.destination := by
  ext p
  constructor
  · intro inside
    obtain ⟨receiver, receiverUsed, inPiece⟩ := mem_listUnion.mp inside
    have nonzero : elementOverlapVolume donor.elements receiver.elements ≠ 0 := by
      intro zero
      simp [positiveCellIntersection, zero] at inPiece
    let mass := elementOverlapVolume donor.elements receiver.elements
    let row : Weight := ⟨donor.name, receiver.name, mass, mass / donor.volume, mass / receiver.volume⟩
    have issued : overlapRow? donor receiver = some row := by simp [overlapRow?, row, mass, nonzero]
    have submitted : row ∈ checked.submitted.weights := accepted.weights.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨donor, used, List.mem_filterMap.mpr ⟨receiver, receiverUsed, issued⟩⟩)
    have selected : row ∈ donorOverlapRows checked.submitted donor.name :=
      List.mem_filter.mpr ⟨submitted, by simp [row]⟩
    refine Set.mem_iUnion₂.mpr ⟨row, List.mem_toFinset.mpr selected, ?_⟩
    rw [namedCellRegion_of_mem accepted.donors used, show row.destination = receiver.name from rfl,
      namedCellRegion_of_mem accepted.receivers receiverUsed]
    simpa only [positiveCellIntersection, if_neg nonzero] using inPiece
  · intro inside
    obtain ⟨row, selected, inPiece⟩ := Set.mem_iUnion₂.mp inside
    obtain ⟨listed, sameSource⟩ := List.mem_filter.mp (List.mem_toFinset.mp selected)
    obtain ⟨otherDonor, otherUsed, receiver, receiverUsed, issued⟩ := submitted_row_cells accepted listed
    obtain ⟨fromName, receiverName, mass, positive⟩ := row_facts issued
    have sourceName : row.source = donor.name := by simpa only [beq_iff_eq] using sameSource
    have sameDonor : otherDonor = donor :=
      List.inj_on_of_nodup_map accepted.donors.names otherUsed used (fromName.symm.trans sourceName)
    subst otherDonor
    have nonzero : elementOverlapVolume donor.elements receiver.elements ≠ 0 := mass ▸ positive.ne'
    rw [namedCellRegion_of_mem accepted.donors used, receiverName,
      namedCellRegion_of_mem accepted.receivers receiverUsed] at inPiece
    exact mem_listUnion.mpr ⟨receiver, receiverUsed,
      by simpa only [positiveCellIntersection, if_neg nonzero] using inPiece⟩

def realization_of_checked_partitions {checked : CheckedPartitions} (accepted : checked.Accepted) :
    OverlapRealization (volume : Measure Position) checked.submitted := by
  let donor := namedCellRegion checked.donors
  let receiver := namedCellRegion checked.receivers
  have keys : (checked.submitted.weights.map weightKey).Nodup :=
    (accepted.weights.map weightKey).nodup_iff.mpr (overlay_keys_nodup accepted.donors accepted.receivers)
  refine ⟨donor, receiver, namedCellRegion_measurable _, namedCellRegion_measurable _, ?_, ?_, ?_, ?_, ?_⟩
  · intro row used
    obtain ⟨_, _, _, _, issued⟩ := submitted_row_cells accepted used
    exact (row_facts issued).2.2.2
  · intro row used
    obtain ⟨source, sourceUsed, destination, destinationUsed, issued⟩ := submitted_row_cells accepted used
    obtain ⟨sourceName, destinationName, mass, _⟩ := row_facts issued
    change volume (namedCellRegion checked.donors row.source ∩ namedCellRegion checked.receivers row.destination) =
      ENNReal.ofReal (row.volume : ℝ)
    rw [sourceName, destinationName, mass, namedCellRegion_of_mem accepted.donors sourceUsed,
      namedCellRegion_of_mem accepted.receivers destinationUsed]
    exact volume_cell_intersection accepted.donors accepted.receivers sourceUsed destinationUsed
  · intro name
    exact (List.Nodup.of_map weightKey keys).filter _
  · intro name a aUsed b bUsed different
    obtain ⟨aListed, sourceA⟩ := List.mem_filter.mp (List.mem_toFinset.mp aUsed)
    obtain ⟨bListed, sourceB⟩ := List.mem_filter.mp (List.mem_toFinset.mp bUsed)
    have aName : a.source = name := by simpa only [beq_iff_eq] using sourceA
    have bName : b.source = name := by simpa only [beq_iff_eq] using sourceB
    have distinctDestinations : a.destination ≠ b.destination := fun same =>
      different (List.inj_on_of_nodup_map keys aListed bListed (Prod.ext (aName.trans bName.symm) same))
    obtain ⟨_, _, receiverA, aReceiverUsed, issuedA⟩ := submitted_row_cells accepted aListed
    obtain ⟨_, _, receiverB, bReceiverUsed, issuedB⟩ := submitted_row_cells accepted bListed
    have receiverNameA := (row_facts issuedA).2.1
    have receiverNameB := (row_facts issuedB).2.1
    have separate := named_receivers_disjoint accepted.receivers aReceiverUsed bReceiverUsed (by
      simpa only [receiverNameA, receiverNameB] using distinctDestinations)
    change AEDisjoint volume (donor name ∩ namedCellRegion checked.receivers a.destination)
      (donor name ∩ namedCellRegion checked.receivers b.destination)
    rw [receiverNameA, receiverNameB]
    exact separate.mono Set.inter_subset_right Set.inter_subset_right
  · intro name
    by_cases present : ∃ cell ∈ checked.donors.cells, cell.name = name
    · obtain ⟨cell, used, rfl⟩ := present
      have coverage := donor_covered_by_positive_cells accepted.donors accepted.receivers accepted.mesh_coverage used
      rw [donor_rows_union accepted used] at coverage
      simpa only [donor, receiver, namedCellRegion_of_mem accepted.donors used] using coverage
    · have absent := namedCellRegion_of_missing present
      simp only [donor, absent, Set.empty_inter, Set.iUnion_empty] <;> exact Filter.EventuallyEq.rfl

theorem original_overlap_realization_of_accept {request domain source destination geometry : List UInt8}
    {limits : SciCert.Wire.Limits} {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    (accepted : evaluateOriginals request domain source destination geometry limits inputBits arithmeticBits
      requestPin domainPin sourcePin destinationPin = some ()) :
    ∃ checked,
      checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
        requestPin domainPin sourcePin destinationPin = some checked ∧
      SciCert.Wire.Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits = some checked.submitted ∧
      Nonempty (OverlapRealization (volume : Measure Position) checked.submitted) := by
  obtain ⟨checked, decoded, _, _, _, submitted, facts⟩ := checkedPartitions_of_accept accepted
  exact ⟨checked, decoded, submitted, ⟨realization_of_checked_partitions facts⟩⟩

end

#print axioms namedCellRegion_of_mem
#print axioms realization_of_checked_partitions
#print axioms original_overlap_realization_of_accept

end SciCert.FEM.SpacetimeOverlayRealization
