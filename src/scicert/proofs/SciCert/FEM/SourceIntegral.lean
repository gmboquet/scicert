import SciCert.FEM.IntegralOutput

/-! Original-source integral outputs of affine-load PDE families. The output
density is part of the target. Slab/slope witnesses cannot change that target
or the exact candidate integral derived from the original nodal coefficients. -/
namespace SciCert.FEM.Source.Integral
open MeasureTheory Set SimplexIntegration
open scoped BigOperators InnerProductSpace

structure Claim where
  family : Family.Claim
  density : List ℚ
  radius : ℚ
  deriving DecidableEq

structure Witness where
  lower : ℚ
  upper : ℚ
  slope : ℚ
  deriving DecidableEq

def Claim.densityAt (c : Claim) (i : Nat) : ℚ := c.density[i]?.getD 0
def Claim.base (c : Claim) : Source.Model := c.family.model.coefficient 0

def Claim.densitySquared (c : Claim) (d : Nat) : ℚ :=
  ∑ i : Fin c.base.cellCount,rationalJacobian (c.base.vertices d i)/((d+1).factorial : ℚ)*c.densityAt i^2

def Claim.coefficient (c : Claim) (d : Nat) (k : Fin (c.family.model.parameterCount+1)) : ℚ :=
  ∑ i : Fin c.base.cellCount,c.densityAt i*rationalJacobian (c.base.vertices d i)*
    polynomialMoment (p1Coefficients (fun j : Fin (d+2) =>
      (c.family.candidate.coefficient k).nodeValue (c.base.node i j))) (affinePowers (d+1)) (fun _ => 0)

def Claim.Valid (c : Claim) (d : Nat) (w : Witness) : Prop :=
  c.density.length=c.base.cellCount ∧ w.lower≤w.upper ∧
  (∀ i : Fin c.base.cellCount,∀ k : Fin (d+2),w.lower≤c.base.vertices d i k 0 ∧
    c.base.vertices d i k 0≤w.upper) ∧
  0≤w.slope ∧ 0≤c.radius ∧
  c.densitySquared d*(w.upper-w.lower+2)^2≤c.family.model.diffusion*w.slope^2 ∧
  w.slope*c.family.radius≤c.radius
instance (c : Claim) (d : Nat) (w : Witness) : Decidable (c.Valid d w) := by
  unfold Claim.Valid;infer_instance

noncomputable section

def Claim.densityValues (c : Claim) {d : Nat} (good : c.family.model.Good d) : DirichletGraph.Values d :=
  MeshVariationalBridge.loadValues (c.family.model.mesh good) (fun i => c.densityAt i)

def Claim.output (c : Claim) {d : Nat} (good : c.family.model.Good d) :=
  DirichletGraph.IntegralOutput.output (c.family.model.domain good) (c.densityValues good)

def Claim.predictor (c : Claim) (d : Nat) (parameter : Fin c.family.model.parameterCount → ℝ) : ℝ :=
  ∑ i,c.family.model.weights parameter i*(c.coefficient d i : ℝ)

def Claim.target (c : Claim) {d : Nat} (good : c.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.family.model.mesh good))
    (parameter : Fin c.family.model.parameterCount → ℝ) : ℝ :=
  c.output good ((c.family.model.problem good).value (c.family.model.baseStable good slab)
    (c.family.model.weights parameter))

theorem Claim.target_independent (c : Claim) {d : Nat} (good : c.family.model.Good d)
    (first second : MeshVariationalBridge.Slab (c.family.model.mesh good))
    (parameter : Fin c.family.model.parameterCount → ℝ) :
    c.target good first parameter=c.target good second parameter := by
  unfold Claim.target
  rw [c.family.model.target_independent good first second]

theorem Claim.density_norm_sq (c : Claim) {d : Nat} (good : c.family.model.Good d) :
    ‖c.densityValues good‖^2=(c.densitySquared d : ℝ) := by
  rw [Claim.densityValues,MeshVariationalBridge.IntegralOutput.density_norm_sq]
  simp only [Claim.densitySquared,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [Family.Model.mesh,Source.Model.source_cell,Cell.rational_jacobian]
  rfl

theorem Claim.candidate_coefficient (c : Claim) {d : Nat} (good : c.family.model.Good d)
    (k : Fin (c.family.model.parameterCount+1)) :
    ⟪c.densityValues good,c.family.model.candidateValue good c.family.candidate k⟫_ℝ=
      (c.coefficient d k : ℝ) := by
  have paired := MeshVariationalBridge.IntegralOutput.p1_pairing (c.family.model.mesh good)
    (fun i => c.densityAt i) (fun i j => (c.family.candidate.coefficient k).nodeValue (c.base.node i j))
  change ⟪c.densityValues good,c.family.model.candidateValue good c.family.candidate k⟫_ℝ=_ at paired
  rw [paired]
  simp only [Claim.coefficient,Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Family.Model.mesh,Source.Model.source_cell,Cell.rational_jacobian]
  rfl

theorem Claim.predictor_eq (c : Claim) {d : Nat} (good : c.family.model.Good d)
    (states : Fin (c.family.model.parameterCount+1) → DirichletGraph.Space d (c.family.model.domain good))
    (source : ∀ i,DirichletGraph.values (c.family.model.domain good) (states i)=
      c.family.model.candidateValue good c.family.candidate i)
    (parameter : Fin c.family.model.parameterCount → ℝ) :
    c.output good (∑ i,c.family.model.weights parameter i • states i)=c.predictor d parameter := by
  rw [map_sum]
  simp_rw [map_smul]
  apply Finset.sum_congr rfl
  intro i _
  change c.family.model.weights parameter i*⟪c.densityValues good,
    DirichletGraph.values (c.family.model.domain good) (states i)⟫_ℝ=_
  rw [source,c.candidate_coefficient]

def Claim.slab (c : Claim) {d : Nat} {w : Witness} (good : c.family.model.Good d)
    (valid : c.Valid d w) : MeshVariationalBridge.Slab (c.family.model.mesh good) where
  lower := w.lower
  upper := w.upper
  ordered := valid.2.1
  lower_vertices i k := by
    rw [Family.Model.mesh,Source.Model.source_cell,Cell.ofRationalVertices_vertex]
    change (w.lower : ℝ)≤(c.base.vertices d i k 0 : ℝ)
    exact_mod_cast (valid.2.2.1 i k).1
  upper_vertices i k := by
    rw [Family.Model.mesh,Source.Model.source_cell,Cell.ofRationalVertices_vertex]
    change (c.base.vertices d i k 0 : ℝ)≤(w.upper : ℝ)
    exact_mod_cast (valid.2.2.1 i k).2

def Claim.Holds (c : Claim) (d : Nat) : Prop :=
  ∃ good : c.family.model.Good d,c.density.length=c.base.cellCount ∧ 0≤c.radius ∧
    Nonempty (MeshVariationalBridge.Slab (c.family.model.mesh good)) ∧
    ∀ slab : MeshVariationalBridge.Slab (c.family.model.mesh good),
      ∀ parameter,c.family.model.InBox parameter →
        |c.target good slab parameter-c.predictor d parameter|≤(c.radius : ℝ)

theorem Claim.compose (c : Claim) {d : Nat} (w : Witness) (valid : c.Valid d w)
    (family : c.family.Holds d) : c.Holds d := by
  rcases family with ⟨good,shape,candidateShapes,nonnegative,states,source,slabs,bounds⟩
  refine ⟨good,valid.1,valid.2.2.2.2.1,slabs,?_⟩
  intro requestedSlab parameter inside
  let slab := c.slab good valid
  have ordered : (slab.lower : ℝ)-1≤(slab.upper : ℝ)+1 := by
    have h : (w.lower : ℝ)≤(w.upper : ℝ) := by exact_mod_cast valid.2.1
    change (w.lower : ℝ)-1≤(w.upper : ℝ)+1
    linarith
  have budget : ‖c.densityValues good‖^2*((slab.upper : ℝ)+1-((slab.lower : ℝ)-1))^2≤
      (c.family.model.diffusion : ℝ)*(w.slope : ℝ)^2 := by
    rw [c.density_norm_sq]
    change (c.densitySquared d : ℝ)*((w.upper : ℝ)+1-((w.lower : ℝ)-1))^2≤_
    have cast : (c.densitySquared d : ℝ)*((w.upper : ℝ)-(w.lower : ℝ)+2)^2≤
        (c.family.model.diffusion : ℝ)*(w.slope : ℝ)^2 := by exact_mod_cast valid.2.2.2.2.2.1
    convert cast using 1 <;> ring
  have energyBound := bounds slab parameter inside
  have scalar := DirichletGraph.IntegralOutput.output_radius (c.family.model.domain good)
    (c.family.model.diffusion : ℝ) (c.family.model.positive good) ordered slab.contained
    (c.densityValues good) (w.slope : ℝ) (c.family.radius : ℝ)
    (by exact_mod_cast valid.2.2.2.1) budget
    ((c.family.model.problem good).value (c.family.model.baseStable good slab) (c.family.model.weights parameter))
    (∑ i,c.family.model.weights parameter i • states i) energyBound
  change |c.target good slab parameter-c.output good (∑ i,c.family.model.weights parameter i • states i)|≤_ at scalar
  rw [c.predictor_eq good states source parameter] at scalar
  rw [c.target_independent good requestedSlab slab]
  apply scalar.trans
  exact_mod_cast valid.2.2.2.2.2.2

#print axioms SciCert.FEM.Source.Integral.Claim.target_independent
#print axioms SciCert.FEM.Source.Integral.Claim.density_norm_sq
#print axioms SciCert.FEM.Source.Integral.Claim.candidate_coefficient
#print axioms SciCert.FEM.Source.Integral.Claim.predictor_eq
#print axioms SciCert.FEM.Source.Integral.Claim.compose
end
end SciCert.FEM.Source.Integral
