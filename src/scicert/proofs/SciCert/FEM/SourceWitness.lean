import SciCert.FEM.SourceGeometry

/-! Finite numerical witnesses construct source P1/RT0 objects and prove the
independently defined model/candidate claim. Membership and desired gradient
correspondence are derived, never numerical witness fields. -/
namespace SciCert.FEM.Source
open MeasureTheory Set SimplexIntegration
open scoped BigOperators InnerProductSpace

structure Witness where
  geometry : Geometry
  gradients : List (List ℚ)
  conormals : List (List ℚ)
  fluxConstants : List (List ℚ)
  fluxDrifts : List ℚ
  radius : ℚ
  deriving DecidableEq

def Witness.gradient (w : Witness) {m : Model} {d : Nat} (i : Fin m.cellCount) (j : Fin (d+1)) : ℚ :=
  (w.gradients[i]?.getD [])[j]?.getD 0
def Witness.conormal (w : Witness) {m : Model} {d : Nat} (slot : FacetSlot d m.cellCount) (j : Fin (d+1)) : ℚ :=
  (w.conormals[slotNumber slot]?.getD [])[j]?.getD 0
def Witness.fluxConstant (w : Witness) {m : Model} {d : Nat} (i : Fin m.cellCount) (j : Fin (d+1)) : ℚ :=
  (w.fluxConstants[i]?.getD [])[j]?.getD 0
def Witness.fluxDrift (w : Witness) {m : Model} (i : Fin m.cellCount) : ℚ := w.fluxDrifts[i]?.getD 0

def Witness.Shape (w : Witness) (m : Model) (d : Nat) : Prop :=
  w.gradients.length=m.cellCount ∧ (∀ row∈w.gradients,row.length=d+1) ∧
  w.conormals.length=m.cellCount*(d+2) ∧ (∀ row∈w.conormals,row.length=d+1) ∧
  w.fluxConstants.length=m.cellCount ∧ (∀ row∈w.fluxConstants,row.length=d+1) ∧
  w.fluxDrifts.length=m.cellCount

def Witness.GradientChecks (w : Witness) (m : Model) (c : Candidate) (d : Nat) : Prop :=
  ∀ i : Fin m.cellCount,∀ k : Fin (d+1),
    (∑ j,w.gradient i j*rationalEdges (m.vertices d i) j k)=
      c.nodeValue (m.node i k.succ)-c.nodeValue (m.node i 0)

def Witness.ConormalChecks (w : Witness) (m : Model) (d : Nat) : Prop :=
  ∀ slot : FacetSlot d m.cellCount,∀ k : Fin (d+1),
    (∑ j,w.conormal slot j*rationalEdges (m.vertices d slot.1) j k)=
      rationalJacobian (m.vertices d slot.1)*rationalFacetNormal slot.2 k

def Witness.CancellationChecks (w : Witness) (m : Model) (d : Nat) : Prop :=
  ∀ slot : FacetSlot d m.cellCount,w.geometry.mate m d slot≠slot → ∀ j : Fin (d+1),
    w.conormal slot j+w.conormal (w.geometry.mate m d slot) j=0

def Witness.ValueChecks (w : Witness) (m : Model) (c : Candidate) (d : Nat) : Prop :=
  (∀ slot : FacetSlot d m.cellCount,w.geometry.mate m d slot≠slot → ∀ k,
    c.nodeValue (m.node (w.geometry.mate m d slot).1 (facetVertexIndex (w.geometry.mate m d slot).2 k))=
      c.nodeValue (m.node slot.1 (facetVertexIndex slot.2 (w.geometry.permutationFun slot k)))) ∧
  ∀ slot : FacetSlot d m.cellCount,w.geometry.mate m d slot=slot → ∀ k,
    c.nodeValue (m.node slot.1 (facetVertexIndex slot.2 k))=0

def Witness.FluxChecks (w : Witness) (m : Model) (d : Nat) : Prop :=
  (∀ slot : FacetSlot d m.cellCount,w.geometry.mate m d slot≠slot →
    rationalRT0Trace (w.fluxConstant (m := m) (d := d) slot.1) (w.fluxDrift slot.1) slot.2+
      rationalRT0Trace (w.fluxConstant (m := m) (d := d) (w.geometry.mate m d slot).1)
        (w.fluxDrift (w.geometry.mate m d slot).1) (w.geometry.mate m d slot).2=0) ∧
  ∀ i : Fin m.cellCount,rationalJacobian (m.vertices d i)*m.load i+(d+1 : ℚ)*w.fluxDrift i=0

def Witness.residualSquared (w : Witness) (m : Model) (d : Nat) : ℚ :=
  rt0MeshResidualSquared (m.vertices d) w.fluxConstant w.fluxDrift m.diffusion w.gradient

def Witness.Valid (w : Witness) (m : Model) (c : Candidate) (d : Nat) : Prop :=
  w.geometry.Valid m d ∧ c.Shape m ∧ w.Shape m d ∧ w.GradientChecks m c d ∧
  w.ConormalChecks m d ∧ w.CancellationChecks m d ∧ w.ValueChecks m c d ∧ w.FluxChecks m d ∧
  0≤w.radius ∧ m.diffusion⁻¹*w.residualSquared m d≤w.radius^2

instance (w : Witness) (m : Model) (c : Candidate) (d : Nat) : Decidable (w.Valid m c d) := by
  unfold Witness.Valid Witness.Shape Witness.GradientChecks Witness.ConormalChecks Witness.CancellationChecks
    Witness.ValueChecks Witness.FluxChecks
  infer_instance

structure Witness.Facts (w : Witness) (m : Model) (c : Candidate) (d : Nat) : Prop where
  geometry : w.geometry.Valid m d
  candidateShape : c.Shape m
  shape : w.Shape m d
  gradient : w.GradientChecks m c d
  conormal : w.ConormalChecks m d
  cancellation : w.CancellationChecks m d
  values : w.ValueChecks m c d
  flux : w.FluxChecks m d
  nonnegative : 0≤w.radius
  bound : m.diffusion⁻¹*w.residualSquared m d≤w.radius^2

theorem Witness.facts {w : Witness} {m : Model} {c : Candidate} {d : Nat}
    (valid : w.Valid m c d) : w.Facts m c d := by
  obtain ⟨geometry,candidate,shape,gradient,conormal,cancellation,values,flux,nonnegative,bound⟩ := valid
  exact ⟨geometry,candidate,shape,gradient,conormal,cancellation,values,flux,nonnegative,bound⟩

theorem Witness.model_good {w : Witness} {m : Model} {c : Candidate} {d : Nat}
    (valid : w.Valid m c d) : m.Good d := Geometry.model_good (Witness.facts valid).geometry

noncomputable section

def Witness.data {w : Witness} {m : Model} {c : Candidate} {d : Nat} (valid : w.Valid m c d) :
    RationalP1Data (m.mesh (Witness.model_good valid)) (Geometry.pairing (Witness.facts valid).geometry) where
  nodeCount := m.nodeCount
  points i j := m.point i j
  cellNodes i k := ⟨m.node i k,((Geometry.facts (Witness.facts valid).geometry).modelShape.2.2.2.2.1 i).2 k⟩
  nodalValues i := c.nodeValue i
  nondegenerate := (Witness.model_good valid).2.1
  cells _ := rfl
  gradient := w.gradient
  gradientChecks := (Witness.facts valid).gradient
  conormal := w.conormal
  conormalChecks := (Witness.facts valid).conormal
  normalCancellation := (Witness.facts valid).cancellation
  valueMatching slot internal k := (Witness.facts valid).values.1 slot internal k
  boundaryValues := (Witness.facts valid).values.2

theorem Witness.source_value {w : Witness} {m : Model} {c : Candidate} {d : Nat}
    (valid : w.Valid m c d) : (Witness.data valid).value=m.candidateValue (Witness.model_good valid) c := rfl

def Witness.flux {w : Witness} {m : Model} {c : Candidate} {d : Nat} (valid : w.Valid m c d) :
    MeshVariationalBridge.RationalRT0Certificate (m.mesh (Witness.model_good valid))
      (Geometry.pairing (Witness.facts valid).geometry) m.load where
  vertices := m.vertices d
  nondegenerate := (Witness.model_good valid).2.1
  cells _ := rfl
  constant := w.fluxConstant
  drift := w.fluxDrift
  traceChecks := (Witness.facts valid).flux.1
  sourceChecks i := by
    change (Cell.ofRationalVertices (m.vertices d i) ((Witness.model_good valid).2.1 i)).jacobian*(m.load i : ℝ)+
      ((d+1 : Nat) : ℝ)*(w.fluxDrift i : ℝ)=0
    rw [Cell.rational_jacobian]
    exact_mod_cast (Witness.facts valid).flux.2 i

theorem Witness.residual_exact {w : Witness} {m : Model} {c : Candidate} {d : Nat}
    (valid : w.Valid m c d) :
    (Witness.flux valid).residualSquared m.diffusion (Witness.data valid).gradient=w.residualSquared m d := rfl

/-- Finite witnesses prove the actual independently requested PDE error.
Any valid slab is allowed; no exact solution, state membership, desired
gradient equality or error integral is supplied by the producer. -/
theorem Witness.sound {w : Witness} {m : Model} {c : Candidate} {d : Nat}
    (valid : w.Valid m c d) {radius : ℚ} (widening : w.radius≤radius) :
    (Claim.mk m c radius).Holds d := by
  have checked := Witness.facts valid
  have nonnegative : 0≤radius := checked.nonnegative.trans widening
  refine ⟨Witness.model_good valid,checked.candidateShape,nonnegative,(Witness.data valid).dirichlet,?_,?_,?_⟩
  · exact (Witness.data valid).dirichlet_value.trans (Witness.source_value valid)
  · exact ⟨Geometry.slab checked.geometry⟩
  · intro slab
    apply (Witness.data valid).automatic_energy_radius (Witness.flux valid) (Geometry.boundary checked.geometry)
      slab m.diffusion (Geometry.facts checked.geometry).modelShape.2.2.1 radius nonnegative
    rw [Witness.residual_exact]
    exact checked.bound.trans (pow_le_pow_left₀ checked.nonnegative widening 2)

#print axioms SciCert.FEM.Source.Witness.facts
#print axioms SciCert.FEM.Source.Witness.model_good
#print axioms SciCert.FEM.Source.Witness.data
#print axioms SciCert.FEM.Source.Witness.source_value
#print axioms SciCert.FEM.Source.Witness.flux
#print axioms SciCert.FEM.Source.Witness.residual_exact
#print axioms SciCert.FEM.Source.Witness.sound
end
end SciCert.FEM.Source
