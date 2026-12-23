import SciCert.FEM.SourceModel

/-! Finite rational geometry witnesses over the original model's vertex and
cell arrays. Every table, index, permutation, pairing and retained facet is
checked before it constructs the actual geometric objects. -/
namespace SciCert.FEM.Source
open MeasureTheory Set SimplexIntegration
open scoped BigOperators

structure Plane where
  normal : List ℚ
  level : ℚ
  deriving DecidableEq

def Plane.coefficient (p : Plane) {d : Nat} (j : Fin (d+1)) : ℚ := p.normal[j]?.getD 0

def Plane.Separates (p : Plane) {d : Nat} (left right : Fin (d+2) → Fin (d+1) → ℚ) : Prop :=
  (∃ j : Fin (d+1),p.coefficient j≠0) ∧ (∀ k,(∑ j,p.coefficient j*left k j)≤p.level) ∧
    ∀ k,p.level≤∑ j,p.coefficient j*right k j

instance (p : Plane) {d : Nat} (left right : Fin (d+2) → Fin (d+1) → ℚ) :
    Decidable (p.Separates left right) := by unfold Plane.Separates;infer_instance

def Plane.separation (p : Plane) {d : Nat} {left right : Fin (d+2) → Fin (d+1) → ℚ}
    (checked : p.Separates left right) : RationalSeparation left right where
  normal := p.coefficient
  nonzero := checked.1
  level := p.level
  left_vertices := checked.2.1
  right_vertices := checked.2.2

structure Geometry where
  separations : List (List Plane)
  mates : List Nat
  permutations : List (List Nat)
  boundarySeparations : List (List Plane)
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Geometry.plane (g : Geometry) (left right : Nat) : Plane :=
  ((g.separations[left]?.getD [])[right]?).getD ⟨[],0⟩
def slotNumber {d count : Nat} (slot : FacetSlot d count) : Nat := slot.1.val*(d+2)+slot.2.val
def Geometry.mateNumber (g : Geometry) {d count : Nat} (slot : FacetSlot d count) : Nat :=
  g.mates[slotNumber slot]?.getD 0

/-- Total accessors use modulo only to form finite types. The separate range
checks below prohibit wrapping any submitted out-of-range index. -/
def Geometry.mate (g : Geometry) (m : Model) (d : Nat) (slot : FacetSlot d m.cellCount) : FacetSlot d m.cellCount :=
  (⟨(g.mateNumber slot/(d+2))%m.cellCount,Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) slot.1.isLt)⟩,
   ⟨g.mateNumber slot%(d+2),Nat.mod_lt _ (by omega)⟩)

def Geometry.permutationNumber (g : Geometry) {d count : Nat} (slot : FacetSlot d count)
    (k : Fin (d+1)) : Nat := (g.permutations[slotNumber slot]?.getD [])[k]?.getD 0

def Geometry.permutationFun (g : Geometry) {d count : Nat} (slot : FacetSlot d count)
    (k : Fin (d+1)) : Fin (d+1) := ⟨g.permutationNumber slot k%(d+1),Nat.mod_lt _ (by omega)⟩

def Geometry.boundaryPlane (g : Geometry) {d count : Nat} (slot : FacetSlot d count) (j : Fin count) : Plane :=
  ((g.boundarySeparations[slotNumber slot]?.getD [])[j]?).getD ⟨[],0⟩

def Geometry.Shape (g : Geometry) (m : Model) (d : Nat) : Prop :=
  g.separations.length=m.cellCount ∧
  (∀ row∈g.separations,row.length=m.cellCount ∧ ∀ p∈row,p.normal.length=d+1) ∧
  g.mates.length=m.cellCount*(d+2) ∧ g.permutations.length=m.cellCount*(d+2) ∧
  (∀ row∈g.permutations,row.length=d+1) ∧ g.boundarySeparations.length=m.cellCount*(d+2) ∧
  ∀ row∈g.boundarySeparations,row.length=m.cellCount ∧ ∀ p∈row,p.normal.length=d+1

def Geometry.SeparationChecks (g : Geometry) (m : Model) (d : Nat) : Prop :=
  ∀ i j : Fin m.cellCount,i≠j → (g.plane i j).Separates (m.vertices d i) (m.vertices d j)

def Geometry.MatchChecks (g : Geometry) (m : Model) (d : Nat) : Prop :=
  ∀ slot : FacetSlot d m.cellCount,g.mate m d slot≠slot → ∀ k j,
    m.vertices d (g.mate m d slot).1 (facetVertexIndex (g.mate m d slot).2 k) j=
      m.vertices d slot.1 (facetVertexIndex slot.2 (g.permutationFun slot k)) j

def Geometry.BoundaryChecks (g : Geometry) (m : Model) (d : Nat) : Prop :=
  ∀ slot : FacetSlot d m.cellCount,g.mate m d slot=slot → ∀ j : Fin m.cellCount,j≠slot.1 →
    (g.boundaryPlane slot j).Separates (m.vertices d slot.1) (m.vertices d j) ∧
    ∃ k,(∑ coordinate,(g.boundaryPlane slot j).coefficient coordinate*
      m.vertices d slot.1 (facetVertexIndex slot.2 k) coordinate)<(g.boundaryPlane slot j).level

def Geometry.Valid (g : Geometry) (m : Model) (d : Nat) : Prop :=
  m.Shape d ∧ m.NonDegenerate d ∧ g.Shape m d ∧ g.SeparationChecks m d ∧
  (∀ slot : FacetSlot d m.cellCount,g.mateNumber slot<m.cellCount*(d+2)) ∧
  (∀ slot : FacetSlot d m.cellCount,g.mate m d (g.mate m d slot)=slot) ∧
  (∀ slot : FacetSlot d m.cellCount,∀ k,g.permutationNumber slot k<d+1) ∧
  (∀ slot : FacetSlot d m.cellCount,Function.Injective (g.permutationFun slot)) ∧
  g.MatchChecks m d ∧ g.BoundaryChecks m d ∧ g.lower≤g.upper ∧
  ∀ i k,g.lower≤m.vertices d i k 0 ∧ m.vertices d i k 0≤g.upper

instance (g : Geometry) (m : Model) (d : Nat) : Decidable (g.Valid m d) := by
  unfold Geometry.Valid Geometry.Shape Geometry.SeparationChecks Geometry.MatchChecks Geometry.BoundaryChecks Function.Injective
  infer_instance

structure Geometry.Facts (g : Geometry) (m : Model) (d : Nat) : Prop where
  modelShape : m.Shape d
  nondegenerate : m.NonDegenerate d
  shape : g.Shape m d
  separation : g.SeparationChecks m d
  mateRange : ∀ slot : FacetSlot d m.cellCount,g.mateNumber slot<m.cellCount*(d+2)
  involution : ∀ slot : FacetSlot d m.cellCount,g.mate m d (g.mate m d slot)=slot
  permutationRange : ∀ slot : FacetSlot d m.cellCount,∀ k,g.permutationNumber slot k<d+1
  injective : ∀ slot : FacetSlot d m.cellCount,Function.Injective (g.permutationFun slot)
  vertexMatches : g.MatchChecks m d
  boundary : g.BoundaryChecks m d
  ordered : g.lower≤g.upper
  vertices : ∀ i k,g.lower≤m.vertices d i k 0 ∧ m.vertices d i k 0≤g.upper

theorem Geometry.facts {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d) : g.Facts m d := by
  obtain ⟨shape,nd,tables,separation,range,involution,permutationRange,injective,vertexMatches,boundary,ordered,vertices⟩ := valid
  exact ⟨shape,nd,tables,separation,range,involution,permutationRange,injective,vertexMatches,boundary,ordered,vertices⟩

theorem Geometry.model_good {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d) : m.Good d := by
  have checked := Geometry.facts valid
  refine ⟨checked.modelShape,checked.nondegenerate,?_⟩
  intro i j different
  exact ⟨(g.plane i j).separation (checked.separation i j different)⟩

theorem Geometry.mate_number_exact {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d)
    (slot : FacetSlot d m.cellCount) : slotNumber (g.mate m d slot)=g.mateNumber slot := by
  have bound := (Geometry.facts valid).mateRange slot
  have quotient : g.mateNumber slot/(d+2)<m.cellCount :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr bound
  simp only [slotNumber,Geometry.mate,Nat.mod_eq_of_lt quotient]
  simpa only [Nat.mul_comm] using Nat.div_add_mod (g.mateNumber slot) (d+2)

noncomputable section

def Geometry.permutation {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d)
    (slot : FacetSlot d m.cellCount) : Equiv.Perm (Fin (d+1)) :=
  Equiv.ofBijective (g.permutationFun slot)
    ⟨(Geometry.facts valid).injective slot,Finite.surjective_of_injective ((Geometry.facts valid).injective slot)⟩

def Geometry.pairing {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d) :
    FacetPairing (m.mesh (Geometry.model_good valid)) where
  mate := ⟨g.mate m d,g.mate m d,(Geometry.facts valid).involution,(Geometry.facts valid).involution⟩
  involution := (Geometry.facts valid).involution
  matching slot internal := {
    permutation := Geometry.permutation valid slot
    vertices := by
      intro k
      rw [Cell.facetVertex_source,Cell.facetVertex_source]
      change (Cell.ofRationalVertices (m.vertices d (g.mate m d slot).1) ((Geometry.model_good valid).2.1 _)).vertex
          (facetVertexIndex (g.mate m d slot).2 k)=
        (Cell.ofRationalVertices (m.vertices d slot.1) ((Geometry.model_good valid).2.1 _)).vertex
          (facetVertexIndex slot.2 (Geometry.permutation valid slot k))
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      dsimp only [realVertices]
      exact_mod_cast (Geometry.facts valid).vertexMatches slot internal k j }

def Geometry.boundary {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d) :
    MeshBoundary (Geometry.pairing valid) where
  exclusion slot fixed j different := {
    separation := ((g.boundaryPlane slot j).separation ((Geometry.facts valid).boundary slot fixed j different).1).toReal
      ((Geometry.model_good valid).2.1 slot.1) ((Geometry.model_good valid).2.1 j)
    strict_vertex := by
      obtain ⟨k,strict⟩ := ((Geometry.facts valid).boundary slot fixed j different).2
      refine ⟨k,?_⟩
      rw [Cell.facetVertex_source]
      change covector (fun coordinate => ((g.boundaryPlane slot j).coefficient coordinate : ℝ))
        ((Cell.ofRationalVertices (m.vertices d slot.1) ((Geometry.model_good valid).2.1 slot.1)).vertex
          (facetVertexIndex slot.2 k))<((g.boundaryPlane slot j).level : ℝ)
      rw [Cell.ofRationalVertices_vertex]
      change covector (fun coordinate => ((g.boundaryPlane slot j).coefficient coordinate : ℝ))
        (fun coordinate => (m.vertices d slot.1 (facetVertexIndex slot.2 k) coordinate : ℝ))<
          ((g.boundaryPlane slot j).level : ℝ)
      rw [rational_covector_apply]
      exact_mod_cast strict }

def Geometry.slab {g : Geometry} {m : Model} {d : Nat} (valid : g.Valid m d) :
    MeshVariationalBridge.Slab (m.mesh (Geometry.model_good valid)) where
  lower := g.lower
  upper := g.upper
  ordered := (Geometry.facts valid).ordered
  lower_vertices i k := by
    change (g.lower : ℝ)≤(Cell.ofRationalVertices (m.vertices d i) ((Geometry.model_good valid).2.1 i)).vertex k 0
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    exact_mod_cast ((Geometry.facts valid).vertices i k).1
  upper_vertices i k := by
    change (Cell.ofRationalVertices (m.vertices d i) ((Geometry.model_good valid).2.1 i)).vertex k 0≤(g.upper : ℝ)
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    exact_mod_cast ((Geometry.facts valid).vertices i k).2

#print axioms SciCert.FEM.Source.Geometry.facts
#print axioms SciCert.FEM.Source.Geometry.model_good
#print axioms SciCert.FEM.Source.Geometry.mate_number_exact
#print axioms SciCert.FEM.Source.Geometry.pairing
#print axioms SciCert.FEM.Source.Geometry.boundary
#print axioms SciCert.FEM.Source.Geometry.slab
end
end SciCert.FEM.Source
