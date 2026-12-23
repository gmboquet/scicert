import SciCert.FEM.BoundaryCompletion

/-! Original finite model/candidate data and their actual PDE interpretation.
Geometry-separation witnesses prove a property of this model; they cannot
choose its vertices, loads, diffusion, candidate or mathematical target. -/
namespace SciCert.FEM.Source
open MeasureTheory Set SimplexIntegration
open scoped InnerProductSpace

structure Model where
  points : List (List ℚ)
  cells : List (List Nat)
  loads : List ℚ
  diffusion : ℚ
  deriving DecidableEq

structure Candidate where
  values : List ℚ
  deriving DecidableEq

def Model.nodeCount (m : Model) : Nat := m.points.length
def Model.cellCount (m : Model) : Nat := m.cells.length
def Model.point (m : Model) (node coordinate : Nat) : ℚ := (m.points[node]?.getD [])[coordinate]?.getD 0
def Model.node (m : Model) (cell localNode : Nat) : Nat := (m.cells[cell]?.getD [])[localNode]?.getD 0
def Model.vertices (m : Model) (d : Nat) (i : Fin m.cellCount) (k : Fin (d+2)) (j : Fin (d+1)) : ℚ :=
  m.point (m.node i k) j
def Model.load (m : Model) (i : Fin m.cellCount) : ℚ := m.loads[i]?.getD 0
def Candidate.nodeValue (c : Candidate) (node : Nat) : ℚ := c.values[node]?.getD 0
def Candidate.localValues (c : Candidate) (m : Model) (d : Nat) (i : Fin m.cellCount) (k : Fin (d+2)) : ℝ :=
  (c.nodeValue (m.node i k) : ℝ)

/-- Padding in total accessors is never an admission of missing coordinates,
nodes or loads: all shapes and every source index must pass these checks. -/
def Model.Shape (m : Model) (d : Nat) : Prop :=
  0<m.nodeCount ∧ 0<m.cellCount ∧ 0<m.diffusion ∧
  (∀ row∈m.points,row.length=d+1) ∧
  (∀ i : Fin m.cellCount,(m.cells[i]?.getD []).length=d+2 ∧
    ∀ k : Fin (d+2),m.node i k<m.nodeCount) ∧
  m.loads.length=m.cellCount

instance (m : Model) (d : Nat) : Decidable (m.Shape d) := by unfold Model.Shape;infer_instance

def Candidate.Shape (c : Candidate) (m : Model) : Prop := c.values.length=m.nodeCount
instance (c : Candidate) (m : Model) : Decidable (c.Shape m) := inferInstanceAs (Decidable (_=_))

def Model.NonDegenerate (m : Model) (d : Nat) : Prop :=
  ∀ i : Fin m.cellCount,(rationalEdges (m.vertices d i)).det≠0

instance (m : Model) (d : Nat) : Decidable (m.NonDegenerate d) := by
  unfold Model.NonDegenerate;infer_instance

/-- The existence of separating rational planes is a property of the original
vertices. Concrete finite plane tables will witness it; the target stores no
submitted separating plane or flux. -/
def Model.Separated (m : Model) (d : Nat) : Prop :=
  ∀ i j : Fin m.cellCount,i≠j → Nonempty (RationalSeparation (m.vertices d i) (m.vertices d j))

def Model.Good (m : Model) (d : Nat) : Prop := m.Shape d ∧ m.NonDegenerate d ∧ m.Separated d

noncomputable section

def Model.mesh (m : Model) {d : Nat} (good : m.Good d) : SeparatedMesh (d+1) m.cellCount where
  cell i := Cell.ofRationalVertices (m.vertices d i) (good.2.1 i)
  separation i j different := (Classical.choice (good.2.2 i j different)).toReal (good.2.1 i) (good.2.1 j)

theorem Model.source_cell (m : Model) {d : Nat} (good : m.Good d) (i : Fin m.cellCount) :
    (m.mesh good).cell i=Cell.ofRationalVertices (m.vertices d i) (good.2.1 i) := rfl

theorem Model.mesh_independent (m : Model) {d : Nat} (first second : m.Good d) :
    m.mesh first=m.mesh second := rfl

theorem Model.positive (m : Model) {d : Nat} (good : m.Good d) : (0 : ℝ)<(m.diffusion : ℝ) := by
  exact_mod_cast good.1.2.2.1

abbrev Model.domain (m : Model) {d : Nat} (good : m.Good d) : Set (DirichletGraph.Point d) :=
  MeshVariationalBridge.domain (m.mesh good)

abbrev Model.problem (m : Model) {d : Nat} (good : m.Good d) :=
  MeshVariationalBridge.problem (m.mesh good) (m.diffusion : ℝ) m.load

theorem Model.problem_independent (m : Model) {d : Nat} (first second : m.Good d) :
    m.problem first=m.problem second := rfl

def Model.candidateField (m : Model) {d : Nat} (good : m.Good d) (c : Candidate) : Coordinates (d+1) → ℝ :=
  (m.mesh good).field (fun i => ((m.mesh good).cell i).p1 (c.localValues m d i))

theorem Model.candidate_memLp (m : Model) {d : Nat} (good : m.Good d) (c : Candidate) :
    MemLp (m.candidateField good c) 2 volume :=
  (m.mesh good).field_memLp _ (fun i => (((m.mesh good).cell i).p1_smooth _).continuous) 2

def Model.candidateValue (m : Model) {d : Nat} (good : m.Good d) (c : Candidate) : DirichletGraph.Values d :=
  CartesianBridge.source (m.candidate_memLp good c)

theorem Model.candidate_independent (m : Model) {d : Nat} (first second : m.Good d) (c : Candidate) :
    m.candidateValue first c=m.candidateValue second c := rfl

theorem Model.state_unique (m : Model) {d : Nat} (good : m.Good d) (c : Candidate)
    (v w : DirichletGraph.Space d (m.domain good))
    (vSource : DirichletGraph.values (m.domain good) v=m.candidateValue good c)
    (wSource : DirichletGraph.values (m.domain good) w=m.candidateValue good c) : v=w :=
  DirichletGraph.values_injective (m.domain good) (vSource.trans wSource.symm)

structure Claim where
  model : Model
  candidate : Candidate
  radius : ℚ
  deriving DecidableEq

/-- The independently requested claim has an actual fixed-model weak-solution
meaning. A source-valued Dirichlet state must exist, and every valid slab gives
the same bound. Slab existence prevents a vacuous universal statement. Slabs
and the state's membership are derived by the numerical certificate theorem. -/
def Claim.Holds (claim : Claim) (d : Nat) : Prop :=
  ∃ good : claim.model.Good d,
    claim.candidate.Shape claim.model ∧ 0≤claim.radius ∧
    ∃ state : DirichletGraph.Space d (claim.model.domain good),
      DirichletGraph.values (claim.model.domain good) state=claim.model.candidateValue good claim.candidate ∧
      Nonempty (MeshVariationalBridge.Slab (claim.model.mesh good)) ∧
      ∀ slab : MeshVariationalBridge.Slab (claim.model.mesh good),
        ‖(MeshVariationalBridge.gradient (claim.model.mesh good) (claim.model.diffusion : ℝ)
          claim.model.load (claim.model.positive good)).map
          ((claim.model.problem good).value
            (slab.stable (claim.model.diffusion : ℝ) claim.model.load (claim.model.positive good)).defined-state)‖≤
          (claim.radius : ℝ)

#print axioms SciCert.FEM.Source.Model.source_cell
#print axioms SciCert.FEM.Source.Model.mesh_independent
#print axioms SciCert.FEM.Source.Model.positive
#print axioms SciCert.FEM.Source.Model.problem_independent
#print axioms SciCert.FEM.Source.Model.candidate_memLp
#print axioms SciCert.FEM.Source.Model.candidate_independent
#print axioms SciCert.FEM.Source.Model.state_unique
end
end SciCert.FEM.Source
