import SciCert.FEM.E2ETwoCellReplay
import SciCert.FEM.RT0Assembly
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Real weak balance for the two positively oriented triangles admitted by
the PP10 numerical packet. The Piola coefficients are derived from that
packet's physical RT0 fields and the actual translated second cell. -/
namespace SciCert.FEM.E2ETwoCellBalance

open MeasureTheory Set
open scoped ContDiff
open SciCert.FEM.SimplexIntegration
open SciCert.FEM.AnisotropicSource (Packet)

noncomputable section

private def leftVertices : Fin 3 → Fin 2 → ℚ :=
  ![![0,0],![1,0],![0,1]]

private def rightVertices : Fin 3 → Fin 2 → ℚ :=
  ![![1,0],![1,1],![0,1]]

private theorem left_det : (rationalEdges leftVertices).det = 1 := by
  norm_num [rationalEdges, leftVertices, Matrix.det_fin_two] <;> rfl

private theorem right_det : (rationalEdges rightVertices).det = 1 := by
  norm_num [rationalEdges, rightVertices, Matrix.det_fin_two] <;> rfl

private theorem left_nondegenerate : (rationalEdges leftVertices).det ≠ 0 := by
  rw [left_det]
  exact one_ne_zero

private theorem right_nondegenerate : (rationalEdges rightVertices).det ≠ 0 := by
  rw [right_det]
  exact one_ne_zero

private def separation : RationalSeparation leftVertices rightVertices where
  normal := ![1,1]
  nonzero := ⟨0,by norm_num⟩
  level := 1
  left_vertices j := by
    fin_cases j <;> norm_num [leftVertices, Fin.sum_univ_two]
  right_vertices j := by
    fin_cases j <;> norm_num [rightVertices, Fin.sum_univ_two]

def mesh : SeparatedMesh 2 2 :=
  SeparatedMesh.ofTwo (Cell.ofRationalVertices leftVertices left_nondegenerate)
    (Cell.ofRationalVertices rightVertices right_nondegenerate)
    (separation.toReal left_nondegenerate right_nondegenerate)

def meshVertices : Fin 2 → Fin 3 → Fin 2 → ℚ :=
  ![leftVertices,rightVertices]

theorem mesh_nondegenerate (i : Fin 2) : (rationalEdges (meshVertices i)).det ≠ 0 := by
  fin_cases i
  · exact left_nondegenerate
  · exact right_nondegenerate

theorem mesh_cells (i : Fin 2) : mesh.cell i = Cell.ofRationalVertices (meshVertices i) (mesh_nondegenerate i) := by
  fin_cases i <;> rfl

theorem jacobian_one (i : Fin 2) : (mesh.cell i).jacobian = 1 := by
  fin_cases i
  · change (Cell.ofRationalVertices leftVertices left_nondegenerate).jacobian = 1
    rw [Cell.rational_jacobian] <;> norm_num [rationalJacobian, left_det]
  · change (Cell.ofRationalVertices rightVertices right_nondegenerate).jacobian = 1
    rw [Cell.rational_jacobian] <;> norm_num [rationalJacobian, right_det]

private def leftInterface : FacetSlot 1 2 := (0,0)
private def rightInterface : FacetSlot 1 2 := (1,1)

private def interfaceMatch : FacetMatch (mesh.cell 0) 0 (mesh.cell 1) 1 where
  permutation := Equiv.refl (Fin 2)
  vertices k := by
    simp only [Cell.facetVertex_source, Equiv.refl_apply]
    change (Cell.ofRationalVertices rightVertices right_nondegenerate).vertex (facetVertexIndex 1 k) =
      (Cell.ofRationalVertices leftVertices left_nondegenerate).vertex (facetVertexIndex 0 k)
    rw [Cell.ofRationalVertices_vertex, Cell.ofRationalVertices_vertex]
    fin_cases k <;> funext coordinate <;> fin_cases coordinate <;> rfl

def pairing : FacetPairing mesh :=
  FacetPairing.single mesh leftInterface rightInterface (by decide) interfaceMatch

private theorem mate_left : pairing.mate leftInterface = rightInterface :=
  Equiv.swap_apply_left _ _

private theorem mate_right : pairing.mate rightInterface = leftInterface :=
  Equiv.swap_apply_right _ _

private theorem mate_other {slot : FacetSlot 1 2}
    (left : slot ≠ leftInterface) (right : slot ≠ rightInterface) : pairing.mate slot = slot :=
  Equiv.swap_apply_of_ne_of_ne left right

def dirichlet (slot : FacetSlot 1 2) : Bool := slot.1 == 0

def cellLoad (packet : Packet) (i : Fin 2) : ℚ := packet.model.loads[i.val]!

def physicalOffset (packet : Packet) (i : Fin 2) : Fin 2 → ℚ :=
  let q := packet.flux[i.val]!
  ![q.offset.x,q.offset.y]

def drift (packet : Packet) (i : Fin 2) : ℚ := packet.flux[i.val]!.scale

def referenceOffset (packet : Packet) (i : Fin 2) : Fin 2 → ℚ :=
  let c := physicalOffset packet i
  if i = 0 then c
  else
    let shifted := c 0 + drift packet i
    ![c 1 + shifted,-shifted]

def faceTrace (packet : Packet) (slot : FacetSlot 1 2) : ℚ :=
  rationalRT0Trace (referenceOffset packet slot.1) (drift packet slot.1) slot.2

/-- Check the original numeric geometry and boundary records before applying
the selected real realization. Flux coefficients and loads may vary. -/
def Conditions (packet : Packet) : Prop :=
  E2ETwoCellReplay.selectedMesh packet ∧
  packet.model.mesh.materials = [.constant ⟨1,0,0,1⟩,.constant ⟨1,0,0,1⟩] ∧
  packet.model.mesh.boundaries = [⟨0,1,.dirichlet⟩, ⟨1,3,.neumann⟩,
    ⟨2,3,.neumann⟩, ⟨0,2,.dirichlet⟩] ∧
  packet.model.loads.length = 2 ∧ packet.flux.length = 2 ∧
  (∀ i : Fin 2, cellLoad packet i + 2*drift packet i = 0) ∧
  faceTrace packet leftInterface + faceTrace packet rightInterface = 0 ∧
  faceTrace packet (1,0) = 0 ∧ faceTrace packet (1,2) = 0

instance (packet : Packet) : Decidable (Conditions packet) := by
  unfold Conditions
  infer_instance

private theorem left_edge : (mesh.cell 0).edge = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mesh, SeparatedMesh.ofTwo, Cell.ofRationalVertices, Cell.ofVertices,
      edgeFromVertices, realVertices, leftVertices, Matrix.one_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]

private theorem right_edge : (mesh.cell 1).edge = !![0,-1;1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mesh, SeparatedMesh.ofTwo, Cell.ofRationalVertices, Cell.ofVertices,
      edgeFromVertices, realVertices, rightVertices,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]

private theorem left_origin : (mesh.cell 0).origin = 0 := by
  funext coordinate
  fin_cases coordinate <;>
    norm_num [mesh, SeparatedMesh.ofTwo, Cell.ofRationalVertices, Cell.ofVertices,
      realVertices, leftVertices]

private theorem right_origin : (mesh.cell 1).origin = ![1,0] := by
  funext coordinate
  fin_cases coordinate <;>
    norm_num [mesh, SeparatedMesh.ofTwo, Cell.ofRationalVertices, Cell.ofVertices,
      realVertices, rightVertices]

private theorem left_map (x : Coordinates 2) : (mesh.cell 0).map x = x := by
  rw [Cell.map_apply, left_origin, left_edge, Matrix.one_mulVec, zero_add]

private theorem right_map (x : Coordinates 2) : (mesh.cell 1).map x = ![1-x 1,x 0+x 1] := by
  rw [Cell.map_apply, right_origin, right_edge]
  funext coordinate
  fin_cases coordinate <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

def square : Set (Coordinates 2) := Icc 0 1

private theorem reference_two {x : Coordinates 2} :
    x ∈ reference 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro inside
    exact ⟨inside.1 0,inside.1 1,by simpa only [Fin.sum_univ_two] using inside.2⟩
  · rintro ⟨first,second,total⟩
    refine ⟨?_,by simpa only [Fin.sum_univ_two] using total⟩
    intro i
    fin_cases i <;> assumption

private theorem square_coordinates {x : Coordinates 2} :
    x ∈ square ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  constructor
  · intro inside
    exact ⟨inside.1 0,inside.2 0,inside.1 1,inside.2 1⟩
  · rintro ⟨firstLow,firstHigh,secondLow,secondHigh⟩
    constructor <;> intro i <;> fin_cases i <;> assumption

theorem domain_eq_square : mesh.domain = square := by
  ext x
  change (x ∈ ⋃ i,(mesh.cell i).map '' reference 2) ↔ x ∈ square
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨i,y,inside,rfl⟩
    fin_cases i
    · change (mesh.cell 0).map y ∈ square
      rw [left_map]
      exact reference_subset_cube 2 inside
    · obtain ⟨first,second,total⟩ := reference_two.mp inside
      change (mesh.cell 1).map y ∈ square
      rw [right_map, square_coordinates]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro inside
    obtain ⟨firstLow,firstHigh,secondLow,secondHigh⟩ := square_coordinates.mp inside
    by_cases lower : x 0 + x 1 ≤ 1
    · exact ⟨0,x,reference_two.mpr ⟨firstLow,secondLow,lower⟩,left_map x⟩
    · let y : Coordinates 2 := ![x 0+x 1-1,1-x 0]
      refine ⟨1,y,reference_two.mpr ?_,?_⟩
      · simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith,by linarith,by linarith⟩
      · rw [right_map]
        funext i
        fin_cases i <;> simp [y] <;> ring

theorem first_cell_below {x : Coordinates 2} (inside : x ∈ (mesh.cell 0).domain) :
    x 0 + x 1 ≤ 1 := by
  obtain ⟨y,referencePoint,rfl⟩ := inside
  rw [left_map]
  exact (reference_two.mp referencePoint).2.2

theorem second_cell_above {x : Coordinates 2} (inside : x ∈ (mesh.cell 1).domain) :
    1 ≤ x 0 + x 1 := by
  obtain ⟨y,referencePoint,rfl⟩ := inside
  rw [right_map]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith [(reference_two.mp referencePoint).1]

/-- The Piola transport of the reconstructed reference coefficients gives
the original physical vector field, including the translation term. -/
theorem physical_flux (packet : Packet) (i : Fin 2) :
    (mesh.cell i).pushFlux (rationalRT0Family (referenceOffset packet) (drift packet) i) =
      rationalRT0Family (physicalOffset packet) (drift packet) i := by
  funext y
  let x := (mesh.cell i).inverse y
  have location : (mesh.cell i).map x = y := (mesh.cell i).map_inverse y
  rw [← location, Cell.pushFlux, Cell.inverse_map, jacobian_one, inv_one, one_smul, Cell.linear_apply]
  fin_cases i
  · change (mesh.cell 0).edge.mulVec (rationalRT0Family (referenceOffset packet) (drift packet) 0 x) =
      rationalRT0Family (physicalOffset packet) (drift packet) 0 ((mesh.cell 0).map x)
    rw [left_edge, Matrix.one_mulVec, left_map]
    rfl
  · change (mesh.cell 1).edge.mulVec (rationalRT0Family (referenceOffset packet) (drift packet) 1 x) =
      rationalRT0Family (physicalOffset packet) (drift packet) 1 ((mesh.cell 1).map x)
    rw [right_edge, right_map]
    funext coordinate
    fin_cases coordinate <;>
      simp [rationalRT0Family, rt0Flux, referenceOffset, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

def ZeroDirichletTrace (f : Coordinates 2 → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, f ![0,t] = 0 ∧ f ![t,0] = 0

def volumeLoad (packet : Packet) : Coordinates 2 → ℝ :=
  mesh.field (fun i _ => (cellLoad packet i : ℝ))

def assembledFlux (packet : Packet) : Coordinates 2 → Coordinates 2 :=
  mesh.field (rationalRT0Family (physicalOffset packet) (drift packet))

theorem assembledFlux_piola (packet : Packet) :
    assembledFlux packet = mesh.flux (rationalRT0Family (referenceOffset packet) (drift packet)) := by
  unfold SeparatedMesh.flux assembledFlux
  rw [funext (physical_flux packet)]

private theorem registered_test_trace {f : Coordinates 2 → ℝ} (vanishes : ZeroDirichletTrace f)
    (slot : FacetSlot 1 2) (fixed : pairing.mate slot = slot) (isDirichlet : dirichlet slot = true)
    (x : Coordinates 1) (inside : x ∈ reference 1) : f ((mesh.cell slot.1).facetMap slot.2 x) = 0 := by
  have unit : x 0 ∈ Icc (0 : ℝ) 1 := by
    exact ⟨inside.1 0,by simpa only [Fin.sum_univ_one] using inside.2⟩
  obtain ⟨atLeft,atBottom⟩ := vanishes (x 0) unit
  rcases slot with ⟨cell,face⟩
  fin_cases cell
  · fin_cases face
    · have different : leftInterface ≠ rightInterface := by decide
      exact (different (fixed.symm.trans mate_left)).elim
    · have left : (mesh.cell 0).facetMap 1 x = ![0,x 0] := by
        rw [Cell.facetMap, left_map]
        funext coordinate
        fin_cases coordinate <;> rfl
      change f ((mesh.cell 0).facetMap 1 x) = 0
      simpa only [left] using atLeft
    · have bottom : (mesh.cell 0).facetMap 2 x = ![x 0,0] := by
        rw [Cell.facetMap, left_map]
        funext coordinate
        fin_cases coordinate <;> rfl
      change f ((mesh.cell 0).facetMap 2 x) = 0
      simpa only [bottom] using atBottom
  · simp [dirichlet] at isDirichlet

def MixedBalance (packet : Packet) : Prop :=
  ∀ f : Coordinates 2 → ℝ, ContDiff ℝ 1 f → ZeroDirichletTrace f →
    (∫ y in square, fderiv ℝ f y (assembledFlux packet y) - volumeLoad packet y * f y) = 0

theorem mixed_balance (packet : Packet) (valid : Conditions packet) : MixedBalance packet := by
  intro f smooth zeroTrace
  obtain ⟨_,_,_,_,_,volumeCheck,interfaceCheck,topCheck,rightCheck⟩ := valid
  have interior (slot : FacetSlot 1 2) (internal : pairing.mate slot ≠ slot) :
      faceTrace packet slot + faceTrace packet (pairing.mate slot) = 0 := by
    rcases eq_or_ne slot leftInterface with rfl | left
    · simpa only [mate_left] using interfaceCheck
    rcases eq_or_ne slot rightInterface with rfl | right
    · simpa only [mate_right, add_comm] using interfaceCheck
    exact (internal (mate_other left right)).elim
  have divergenceCheck (i : Fin 2) :
      (mesh.cell i).jacobian*(cellLoad packet i : ℝ) + (2 : ℝ)*(drift packet i : ℝ) = 0 := by
    rw [jacobian_one, one_mul]
    exact_mod_cast volumeCheck i
  have exterior (slot : FacetSlot 1 2) (fixed : pairing.mate slot = slot)
      (kind : dirichlet slot = false) : faceTrace packet slot = 0 := by
    rcases slot with ⟨cell,face⟩
    fin_cases cell
    · simp [dirichlet] at kind
    · fin_cases face
      · exact topCheck
      · have different : rightInterface ≠ leftInterface := by decide
        exact (different (fixed.symm.trans mate_right)).elim
      · exact rightCheck
  have equation := pairing.rational_rt0_mixed_equilibrium (referenceOffset packet)
    (drift packet) (cellLoad packet) dirichlet smooth interior divergenceCheck
    (registered_test_trace zeroTrace) exterior
  simpa only [← assembledFlux_piola packet,domain_eq_square,volumeLoad] using equation

#print axioms domain_eq_square
#print axioms physical_flux
#print axioms mixed_balance

end
end SciCert.FEM.E2ETwoCellBalance
