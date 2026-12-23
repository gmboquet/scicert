import SciCert.FEM.SpacetimeOverlayFacetFanProof

/-! The decoded partitions are finite measurable unions of their original
tetrahedra. Their computed cell overlaps are the Lebesgue measures of the
actual intersections, including the omitted zero rows. -/
namespace SciCert.FEM.SpacetimeOverlayMeshMeasure

open Set MeasureTheory
open scoped ENNReal BigOperators
open SciCert.FEM.SpacetimeOverlay
  (Tetrahedron FanSimplex intersectionFan intersectionVolume disjoint_iff_pairwise)
open SciCert.FEM.SpacetimeOverlayGeometry (Position tetrahedronRegion tetrahedronRegion_closed)
open SciCert.FEM.SpacetimeOverlayVolume (tetrahedron_volume_of_accept)
open SciCert.FEM.SpacetimeOverlayFacetFanProof (exact_intersection_volume)
open SciCert.FEM.SpacetimeOverlaySource
  (Cell Partition CheckedPartitions Weight elementIntersectionVolume elementOverlapVolume overlapRow? overlay covers
    evaluateOriginals checkedPartitions? checkedPartitions_of_accept)

noncomputable section

/-- Quantify over list positions so that repeated occurrences remain
separate summands in the disjointness obligation. -/
def listUnion {α : Type*} (rows : List α) (region : α → Set Position) : Set Position :=
  ⋃ i : Fin rows.length, region rows[i.val]

theorem mem_listUnion {α : Type*} {rows : List α} {region : α → Set Position} {p : Position} :
    p ∈ listUnion rows region ↔ ∃ row ∈ rows, p ∈ region row := by
  constructor
  · intro used
    obtain ⟨i, inside⟩ := Set.mem_iUnion.mp used
    exact ⟨rows[i.val], List.getElem_mem i.isLt, inside⟩
  · rintro ⟨row, used, inside⟩
    obtain ⟨i, bound, exactRow⟩ := List.mem_iff_getElem.mp used
    exact Set.mem_iUnion.mpr ⟨⟨i, bound⟩, by simpa only [exactRow] using inside⟩

theorem measurable_listUnion {α : Type*} (rows : List α) (region : α → Set Position)
    (measurable : ∀ row ∈ rows, MeasurableSet (region row)) :
    MeasurableSet (listUnion rows region) :=
  MeasurableSet.iUnion fun i : Fin rows.length => measurable _ (List.getElem_mem i.isLt)

theorem indexed_disjoint {α : Type*} {rows : List α} {region : α → Set Position}
    (disjoint : rows.Pairwise fun a b => AEDisjoint volume (region a) (region b)) :
    Pairwise fun i j : Fin rows.length => AEDisjoint volume (region rows[i.val]) (region rows[j.val]) := by
  intro i j different
  have separate : i.val ≠ j.val := fun equal => different (Fin.ext equal)
  rcases lt_or_gt_of_ne separate with earlier | later
  · exact List.pairwise_iff_getElem.mp disjoint i.val j.val i.isLt j.isLt earlier
  · exact (List.pairwise_iff_getElem.mp disjoint j.val i.val j.isLt i.isLt later).symm

private theorem volume_listUnion {α : Type*} (rows : List α) (region : α → Set Position) (mass : α → ℚ)
    (measurable : ∀ row ∈ rows, MeasurableSet (region row))
    (nonnegative : ∀ row ∈ rows, 0 ≤ mass row)
    (disjoint : rows.Pairwise fun a b => AEDisjoint volume (region a) (region b))
    (agrees : ∀ row ∈ rows, volume (region row) = ENNReal.ofReal (mass row : ℝ)) :
    volume (listUnion rows region) = ENNReal.ofReal ((rows.map mass).sum : ℝ) := by
  calc
    volume (listUnion rows region) = ∑ i : Fin rows.length, volume (region rows[i.val]) := by
      rw [listUnion, measure_iUnion₀ (indexed_disjoint disjoint)
        (fun i => (measurable _ (List.getElem_mem i.isLt)).nullMeasurableSet), tsum_fintype]
    _ = ∑ i : Fin rows.length, ENNReal.ofReal (mass rows[i.val] : ℝ) := by
      exact Finset.sum_congr rfl (fun i _ => agrees _ (List.getElem_mem i.isLt))
    _ = ENNReal.ofReal (∑ i : Fin rows.length, (mass rows[i.val] : ℝ)) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i _
      exact_mod_cast nonnegative rows[i.val] (List.getElem_mem i.isLt)
    _ = ENNReal.ofReal ((rows.map mass).sum : ℝ) := by
      rw [← Rat.cast_sum, Fin.sum_univ_fun_getElem]

private theorem sum_nonnegative {α : Type*} (rows : List α) (mass : α → ℚ)
    (bound : ∀ row ∈ rows, 0 ≤ mass row) : 0 ≤ (rows.map mass).sum :=
  List.sum_nonneg fun _ member =>
    let ⟨row, used, equal⟩ := List.mem_map.mp member
    equal ▸ bound row used

private theorem volume_listUnion_inter {α β : Type*} (left : List α) (right : List β)
    (leftRegion : α → Set Position) (rightRegion : β → Set Position) (mass : α → β → ℚ)
    (leftMeasurable : ∀ row ∈ left, MeasurableSet (leftRegion row))
    (rightMeasurable : ∀ row ∈ right, MeasurableSet (rightRegion row))
    (leftDisjoint : left.Pairwise fun a b => AEDisjoint volume (leftRegion a) (leftRegion b))
    (rightDisjoint : right.Pairwise fun a b => AEDisjoint volume (rightRegion a) (rightRegion b))
    (nonnegative : ∀ a ∈ left, ∀ b ∈ right, 0 ≤ mass a b)
    (agrees : ∀ a ∈ left, ∀ b ∈ right,
      volume (leftRegion a ∩ rightRegion b) = ENNReal.ofReal (mass a b : ℝ)) :
    volume (listUnion left leftRegion ∩ listUnion right rightRegion) =
      ENNReal.ofReal ((left.map fun a => (right.map (mass a)).sum).sum : ℝ) := by
  have expand : listUnion left leftRegion ∩ listUnion right rightRegion =
      listUnion left (fun a => leftRegion a ∩ listUnion right rightRegion) := by
    simp only [listUnion, Set.iUnion_inter]
  rw [expand]
  apply volume_listUnion
  · intro a used
    exact (leftMeasurable a used).inter (measurable_listUnion right rightRegion rightMeasurable)
  · exact fun a used => sum_nonnegative right (mass a) (nonnegative a used)
  · exact leftDisjoint.imp fun apart => apart.mono Set.inter_subset_left Set.inter_subset_left
  · intro a used
    have spread : leftRegion a ∩ listUnion right rightRegion =
        listUnion right (fun b => leftRegion a ∩ rightRegion b) := by
      simp only [listUnion, Set.inter_iUnion]
    rw [spread]
    exact volume_listUnion right _ (mass a)
      (fun b member => (leftMeasurable a used).inter (rightMeasurable b member))
      (nonnegative a used) (rightDisjoint.imp fun apart => apart.mono Set.inter_subset_right Set.inter_subset_right)
      (agrees a used)

theorem intersectionVolume_nonnegative (left right : Tetrahedron) : 0 ≤ intersectionVolume left right :=
  sum_nonnegative (intersectionFan left right) FanSimplex.volume (fun piece _ => piece.volume_nonneg)

private theorem elementIntersectionVolume_nonnegative (left right : Tetrahedron) :
    0 ≤ elementIntersectionVolume left right := by
  unfold elementIntersectionVolume
  split
  · exact le_max_left _ _
  · exact intersectionVolume_nonnegative left right

theorem elementOverlapVolume_nonnegative (left right : List Tetrahedron) : 0 ≤ elementOverlapVolume left right :=
  sum_nonnegative left _ fun a _ =>
    sum_nonnegative right _ fun b _ => elementIntersectionVolume_nonnegative a b

private theorem accepted_element_volume {element : Tetrahedron} (accepted : element.IsAccepted) :
    volume (tetrahedronRegion element) = ENNReal.ofReal (element.volume : ℝ) := by
  obtain ⟨_, _, _, _, built⟩ := accepted
  exact tetrahedron_volume_of_accept built

private theorem accepted_element_intersection {left right : Tetrahedron}
    (leftAccepted : left.IsAccepted) (rightAccepted : right.IsAccepted) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) = ENNReal.ofReal (intersectionVolume left right : ℝ) := by
  obtain ⟨_, _, _, _, leftBuilt⟩ := leftAccepted
  obtain ⟨_, _, _, _, rightBuilt⟩ := rightAccepted
  exact exact_intersection_volume leftBuilt rightBuilt

private theorem accepted_element_overlap {left right : Tetrahedron}
    (leftAccepted : left.IsAccepted) (rightAccepted : right.IsAccepted) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) =
      ENNReal.ofReal (elementIntersectionVolume left right : ℝ) := by
  by_cases same : left = right
  · subst right
    rw [elementIntersectionVolume, if_pos rfl, max_eq_right (Tetrahedron.positive_volume leftAccepted).le, Set.inter_self]
    exact accepted_element_volume leftAccepted
  · rw [elementIntersectionVolume, if_neg same]
    exact accepted_element_intersection leftAccepted rightAccepted

private theorem aedisjoint_of_zero_overlap {left right : Tetrahedron}
    (leftAccepted : left.IsAccepted) (rightAccepted : right.IsAccepted) (zero : intersectionVolume left right = 0) :
    AEDisjoint volume (tetrahedronRegion left) (tetrahedronRegion right) := by
  unfold AEDisjoint
  rw [accepted_element_intersection leftAccepted rightAccepted, zero, Rat.cast_zero, ENNReal.ofReal_zero]

def cellRegion (cell : Cell) : Set Position :=
  listUnion cell.elements tetrahedronRegion

def partitionRegion (partition : Partition) : Set Position :=
  listUnion partition.cells cellRegion

theorem cellRegion_measurable (cell : Cell) : MeasurableSet (cellRegion cell) :=
  measurable_listUnion _ _ fun element _ => (tetrahedronRegion_closed element).measurableSet

theorem partitionRegion_measurable (partition : Partition) : MeasurableSet (partitionRegion partition) :=
  measurable_listUnion _ _ fun cell _ => cellRegion_measurable cell

private theorem zero_overlaps_of_partition {partition : Partition} (accepted : partition.Accepted) :
    (∀ cell ∈ partition.cells, cell.elements.Pairwise fun a b => intersectionVolume a b = 0) ∧
    (partition.cells.Pairwise fun a b =>
      ∀ left ∈ a.elements, ∀ right ∈ b.elements, intersectionVolume left right = 0) :=
  List.pairwise_flatMap.mp (disjoint_iff_pairwise.mp accepted.disjoint)

private theorem cell_element_regions_disjoint {partition : Partition} (accepted : partition.Accepted)
    {cell : Cell} (used : cell ∈ partition.cells) :
    cell.elements.Pairwise fun a b => AEDisjoint volume (tetrahedronRegion a) (tetrahedronRegion b) := by
  have read := accepted.cells cell used
  refine ((zero_overlaps_of_partition accepted).1 cell used).imp_of_mem ?_
  intro a b aUsed bUsed zero
  exact aedisjoint_of_zero_overlap (read.elements a aUsed) (read.elements b bUsed) zero

theorem partition_cell_regions_disjoint {partition : Partition} (accepted : partition.Accepted) :
    partition.cells.Pairwise fun a b => AEDisjoint volume (cellRegion a) (cellRegion b) := by
  refine (zero_overlaps_of_partition accepted).2.imp_of_mem ?_
  intro a b aUsed bUsed zero
  simp only [cellRegion, listUnion, AEDisjoint.iUnion_left_iff, AEDisjoint.iUnion_right_iff]
  intro j i
  have left : a.elements[i.val] ∈ a.elements := List.getElem_mem i.isLt
  have right : b.elements[j.val] ∈ b.elements := List.getElem_mem j.isLt
  exact aedisjoint_of_zero_overlap ((accepted.cells a aUsed).elements _ left)
    ((accepted.cells b bUsed).elements _ right) (zero _ left _ right)

theorem volume_cellRegion {partition : Partition} (accepted : partition.Accepted) {cell : Cell}
    (used : cell ∈ partition.cells) : volume (cellRegion cell) = ENNReal.ofReal (cell.volume : ℝ) := by
  have read := accepted.cells cell used
  rw [read.volume_eq]
  exact volume_listUnion cell.elements tetrahedronRegion Tetrahedron.volume
    (fun element _ => (tetrahedronRegion_closed element).measurableSet)
    (fun element member => (Tetrahedron.positive_volume (read.elements element member)).le)
    (cell_element_regions_disjoint accepted used)
    (fun element member => accepted_element_volume (read.elements element member))

theorem volume_partitionRegion {partition : Partition} (accepted : partition.Accepted) :
    volume (partitionRegion partition) = ENNReal.ofReal (partition.volume : ℝ) := by
  rw [accepted.volume_eq]
  exact volume_listUnion partition.cells cellRegion Cell.volume
    (fun cell _ => cellRegion_measurable cell)
    (fun cell used => by
      rw [(accepted.cells cell used).volume_eq]
      exact sum_nonnegative _ _ fun element member =>
        (Tetrahedron.positive_volume ((accepted.cells cell used).elements element member)).le)
    (partition_cell_regions_disjoint accepted) (fun _ used => volume_cellRegion accepted used)

theorem volume_cell_intersection {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted)
    {donor receiver : Cell} (donorUsed : donor ∈ source.cells) (receiverUsed : receiver ∈ destination.cells) :
    volume (cellRegion donor ∩ cellRegion receiver) =
      ENNReal.ofReal (elementOverlapVolume donor.elements receiver.elements : ℝ) :=
  volume_listUnion_inter donor.elements receiver.elements tetrahedronRegion tetrahedronRegion elementIntersectionVolume
    (fun element _ => (tetrahedronRegion_closed element).measurableSet)
    (fun element _ => (tetrahedronRegion_closed element).measurableSet)
    (cell_element_regions_disjoint sourceAccepted donorUsed)
    (cell_element_regions_disjoint destinationAccepted receiverUsed)
    (fun a _ b _ => elementIntersectionVolume_nonnegative a b)
    (fun a ha b hb => accepted_element_overlap ((sourceAccepted.cells donor donorUsed).elements a ha)
      ((destinationAccepted.cells receiver receiverUsed).elements b hb))

private theorem unfiltered_overlap_sum (donor : Cell) (receivers : List Cell) :
    ((receivers.filterMap (overlapRow? donor)).map Weight.volume).sum =
      (receivers.map fun receiver => elementOverlapVolume donor.elements receiver.elements).sum := by
  induction receivers with
  | nil => rfl
  | cons receiver rest ih =>
    by_cases zero : elementOverlapVolume donor.elements receiver.elements = 0 <;>
      simp [List.filterMap_cons, overlapRow?, zero, ih]

private theorem overlay_sum (donors receivers : List Cell) :
    ((donors.flatMap fun donor => receivers.filterMap (overlapRow? donor)).map Weight.volume).sum =
      (donors.map fun donor => (receivers.map fun receiver => elementOverlapVolume donor.elements receiver.elements).sum).sum := by
  induction donors with
  | nil => rfl
  | cons donor rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      unfiltered_overlap_sum, ih]

theorem volume_partition_intersection {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted) :
    volume (partitionRegion source ∩ partitionRegion destination) =
      ENNReal.ofReal (((overlay source destination).map Weight.volume).sum : ℝ) := by
  rw [overlay, overlay_sum]
  exact volume_listUnion_inter source.cells destination.cells cellRegion cellRegion
    (fun donor receiver => elementOverlapVolume donor.elements receiver.elements)
    (fun cell _ => cellRegion_measurable cell) (fun cell _ => cellRegion_measurable cell)
    (partition_cell_regions_disjoint sourceAccepted) (partition_cell_regions_disjoint destinationAccepted)
    (fun a _ b _ => elementOverlapVolume_nonnegative a.elements b.elements)
    (fun _ donorUsed _ receiverUsed => volume_cell_intersection sourceAccepted destinationAccepted donorUsed receiverUsed)

theorem partition_regions_ae_eq_of_covers {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted)
    (coverage : covers source destination (overlay source destination) = true) :
    partitionRegion source =ᵐ[volume] partitionRegion destination := by
  have equal : ((overlay source destination).map Weight.volume).sum = source.volume ∧
      ((overlay source destination).map Weight.volume).sum = destination.volume := of_decide_eq_true coverage
  have firstVolume := volume_partitionRegion sourceAccepted
  have secondVolume := volume_partitionRegion destinationAccepted
  have overlapVolume := volume_partition_intersection sourceAccepted destinationAccepted
  have measureLeft : volume (partitionRegion source ∩ partitionRegion destination) = volume (partitionRegion source) :=
    by rw [overlapVolume, equal.1, firstVolume]
  have measureRight : volume (partitionRegion source ∩ partitionRegion destination) = volume (partitionRegion destination) :=
    by rw [overlapVolume, equal.2, secondVolume]
  have measurable := (partitionRegion_measurable source).inter (partitionRegion_measurable destination)
  have finiteLeft : volume (partitionRegion source) ≠ ∞ := by rw [firstVolume]; exact ENNReal.ofReal_ne_top
  have finiteRight : volume (partitionRegion destination) ≠ ∞ := by rw [secondVolume]; exact ENNReal.ofReal_ne_top
  exact (ae_eq_of_subset_of_measure_ge Set.inter_subset_left measureLeft.ge measurable.nullMeasurableSet
    finiteLeft).symm.trans
    (ae_eq_of_subset_of_measure_ge Set.inter_subset_right measureRight.ge measurable.nullMeasurableSet finiteRight)

theorem checked_partition_regions_ae_eq {checked : CheckedPartitions} (accepted : checked.Accepted) :
    partitionRegion checked.region =ᵐ[volume] partitionRegion checked.donors ∧
    partitionRegion checked.donors =ᵐ[volume] partitionRegion checked.receivers :=
  ⟨partition_regions_ae_eq_of_covers accepted.region accepted.donors accepted.domain_coverage,
    partition_regions_ae_eq_of_covers accepted.donors accepted.receivers accepted.mesh_coverage⟩

abbrev CellPair (source destination : Partition) :=
  Fin source.cells.length × Fin destination.cells.length

def cellIntersection (source destination : Partition) (index : CellPair source destination) : Set Position :=
  cellRegion source.cells[index.1.val] ∩ cellRegion destination.cells[index.2.val]

theorem partition_intersections_union (source destination : Partition) :
    partitionRegion source ∩ partitionRegion destination = ⋃ index, cellIntersection source destination index := by
  ext p
  constructor
  · rintro ⟨inSource, inDestination⟩
    obtain ⟨i, left⟩ := Set.mem_iUnion.mp inSource
    obtain ⟨j, right⟩ := Set.mem_iUnion.mp inDestination
    exact Set.mem_iUnion.mpr ⟨(i, j), left, right⟩
  · intro member
    obtain ⟨⟨i, j⟩, left, right⟩ := Set.mem_iUnion.mp member
    exact ⟨Set.mem_iUnion.mpr ⟨i, left⟩, Set.mem_iUnion.mpr ⟨j, right⟩⟩

theorem intersections_pairwise_aeDisjoint {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted) :
    Pairwise fun a b : CellPair source destination =>
      AEDisjoint volume (cellIntersection source destination a) (cellIntersection source destination b) := by
  intro a b distinct
  by_cases sameSource : a.1 = b.1
  · have distinctDestination : a.2 ≠ b.2 := fun same => distinct (Prod.ext sameSource same)
    have separate := indexed_disjoint (partition_cell_regions_disjoint destinationAccepted) distinctDestination
    exact separate.mono Set.inter_subset_right Set.inter_subset_right
  · have separate := indexed_disjoint (partition_cell_regions_disjoint sourceAccepted) sameSource
    exact separate.mono Set.inter_subset_left Set.inter_subset_left

structure CommonPartition (checked : CheckedPartitions) : Prop where
  measurable : ∀ index, MeasurableSet (cellIntersection checked.donors checked.receivers index)
  disjoint : Pairwise fun a b : CellPair checked.donors checked.receivers =>
    AEDisjoint volume (cellIntersection checked.donors checked.receivers a)
      (cellIntersection checked.donors checked.receivers b)
  domain_covered : partitionRegion checked.region =ᵐ[volume] (⋃ index, cellIntersection checked.donors checked.receivers index)
  donors_covered : partitionRegion checked.donors =ᵐ[volume] (⋃ index, cellIntersection checked.donors checked.receivers index)
  receivers_covered : partitionRegion checked.receivers =ᵐ[volume] (⋃ index, cellIntersection checked.donors checked.receivers index)

theorem common_partition_of_accept {checked : CheckedPartitions} (accepted : checked.Accepted) :
    CommonPartition checked := by
  obtain ⟨domain, donors⟩ := checked_partition_regions_ae_eq accepted
  have intersection : partitionRegion checked.donors =ᵐ[volume]
      (partitionRegion checked.donors ∩ partitionRegion checked.receivers : Set Position) := by
    have identity : partitionRegion checked.donors =ᵐ[volume] partitionRegion checked.donors := Filter.EventuallyEq.rfl
    simpa only [Set.inter_self] using identity.inter donors
  rw [partition_intersections_union] at intersection
  exact ⟨fun index => (cellRegion_measurable _).inter (cellRegion_measurable _),
    intersections_pairwise_aeDisjoint accepted.donors accepted.receivers,
    domain.trans intersection, intersection, donors.symm.trans intersection⟩

def positiveCellIntersection (donor receiver : Cell) : Set Position :=
  if elementOverlapVolume donor.elements receiver.elements = 0 then ∅ else cellRegion donor ∩ cellRegion receiver

/-- The exact coverage check allows the zero-measure intersections omitted
by the runtime overlay to be removed from every donor union. -/
theorem donor_covered_by_positive_cells {source destination : Partition}
    (sourceAccepted : source.Accepted) (destinationAccepted : destination.Accepted)
    (coverage : covers source destination (overlay source destination) = true)
    {donor : Cell} (used : donor ∈ source.cells) :
    cellRegion donor =ᵐ[volume] listUnion destination.cells (positiveCellIntersection donor) := by
  have contained : cellRegion donor ⊆ partitionRegion source := fun _ inside =>
    mem_listUnion.mpr ⟨donor, used, inside⟩
  have identity : cellRegion donor =ᵐ[volume] cellRegion donor := Filter.EventuallyEq.rfl
  have throughReceiver := identity.inter (partition_regions_ae_eq_of_covers sourceAccepted destinationAccepted coverage)
  rw [Set.inter_eq_left.mpr contained] at throughReceiver
  have full : cellRegion donor =ᵐ[volume] listUnion destination.cells
      (fun receiver => cellRegion donor ∩ cellRegion receiver) := by
    simpa only [partitionRegion, listUnion, Set.inter_iUnion] using throughReceiver
  refine full.trans ?_
  have each (i : Fin destination.cells.length) :
      (cellRegion donor ∩ cellRegion destination.cells[i.val] : Set Position) =ᵐ[volume]
        positiveCellIntersection donor destination.cells[i.val] := by
    by_cases zero : elementOverlapVolume donor.elements destination.cells[i.val].elements = 0
    · rw [positiveCellIntersection, if_pos zero]
      apply ae_eq_empty.mpr
      rw [volume_cell_intersection sourceAccepted destinationAccepted used (List.getElem_mem i.isLt),
        zero, Rat.cast_zero, ENNReal.ofReal_zero]
    · rw [positiveCellIntersection, if_neg zero] <;> exact Filter.EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr each] with p point
  change (p ∈ listUnion destination.cells (fun receiver => cellRegion donor ∩ cellRegion receiver)) =
    (p ∈ listUnion destination.cells (positiveCellIntersection donor))
  simp only [listUnion, Set.mem_iUnion]
  exact propext (exists_congr fun i => Iff.of_eq (point i))

theorem original_mesh_measurable_partition {request domain source destination geometry : List UInt8}
    {limits : SciCert.Wire.Limits} {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    (accepted : evaluateOriginals request domain source destination geometry limits inputBits arithmeticBits
      requestPin domainPin sourcePin destinationPin = some ()) :
    ∃ checked,
      checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
        requestPin domainPin sourcePin destinationPin = some checked ∧
      CommonPartition checked ∧
      ∀ donor ∈ checked.donors.cells,
        cellRegion donor =ᵐ[volume] listUnion checked.receivers.cells (positiveCellIntersection donor) := by
  obtain ⟨checked, decoded, _, _, _, _, facts⟩ := checkedPartitions_of_accept accepted
  exact ⟨checked, decoded, common_partition_of_accept facts,
    fun _ used => donor_covered_by_positive_cells facts.donors facts.receivers facts.mesh_coverage used⟩

end

#print axioms volume_cellRegion
#print axioms accepted_element_overlap
#print axioms volume_cell_intersection
#print axioms volume_partitionRegion
#print axioms volume_partition_intersection
#print axioms partition_regions_ae_eq_of_covers
#print axioms checked_partition_regions_ae_eq
#print axioms common_partition_of_accept
#print axioms donor_covered_by_positive_cells
#print axioms original_mesh_measurable_partition

end SciCert.FEM.SpacetimeOverlayMeshMeasure
