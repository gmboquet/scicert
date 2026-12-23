import SciCert.FEM.FluxReliability
import SciCert.FEM.Reliability

/-! Consolidation with existing weak-problem/reliability records. The legacy
`reliable` field is constructed from actual residual/flux theorems, never taken
as new certificate input. Boundary conditions must be encoded in V or in the
explicit affine lifting below; this adapter does not qualify a physical mesh. -/
namespace SciCert.FEM.Variational
open scoped InnerProductSpace
noncomputable section
variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Problem.weakProblem (p : Problem V) : SciCert.FEM.WeakProblem V where
  trial := fun _ => True
  test := fun _ => True
  diffusion := fun u v => p.form u v
  load := p.load
  dirichlet := fun _ => True
  neumann := fun _ => True

def Problem.weakSolution (p : Problem V) (defined : p.Defined) : SciCert.FEM.WeakSolution p.weakProblem where
  value := p.value defined
  admissible := True.intro
  boundary := True.intro
  weak := fun v _ => p.value_spec defined v

def Stable.weakSolution [CompleteSpace V] {p : Problem V} (stable : Stable p) :
    SciCert.FEM.WeakSolution p.weakProblem := p.weakSolution stable.defined

theorem Problem.weakSolution_unique (p : Problem V) (defined : p.Defined)
    (other : SciCert.FEM.WeakSolution p.weakProblem) : other.value=(p.weakSolution defined).value :=
  p.value_unique defined other.value (fun v => other.weak v True.intro)

def Stable.reliability {p : Problem V} (stable : Stable p) (defined : p.Defined) (candidate : V) :
    SciCert.FEM.ReliabilityCertificate (p.weakSolution defined) where
  approximation := candidate
  errorNorm := fun v => ‖v‖
  estimator := ‖p.residual candidate‖/stable.alpha
  algebraic := 0
  quadrature := 0
  geometry := 0
  reconstruction := 0
  estimator_nonnegative := div_nonneg (norm_nonneg _) stable.positive.le
  algebraic_nonnegative := le_rfl
  quadrature_nonnegative := le_rfl
  geometry_nonnegative := le_rfl
  reconstruction_nonnegative := le_rfl
  reliable := by simpa using stable.residual_error defined candidate

def Gradient.reliability {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) :
    SciCert.FEM.ReliabilityCertificate (p.weakSolution defined) where
  approximation := candidate
  errorNorm := fun v => ‖g.map v‖
  estimator := ‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha
  algebraic := 0
  quadrature := 0
  geometry := 0
  reconstruction := 0
  estimator_nonnegative := add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  algebraic_nonnegative := le_rfl
  quadrature_nonnegative := le_rfl
  geometry_nonnegative := le_rfl
  reconstruction_nonnegative := le_rfl
  reliable := by simpa using g.energy_error stable defined flux candidate

def Gradient.qoi {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) (output : V →L[ℝ] ℝ) (dual : H)
    (representation : ∀ v,output v=⟪dual,g.map v⟫_ℝ) :
    SciCert.FEM.QoIBound (g.reliability stable defined flux candidate) where
  functional := output
  dualConstant := ‖dual‖
  dual_nonnegative := norm_nonneg _
  lipschitz := by intro value; rw [representation]; exact abs_real_inner_le_norm _ _

/-- p is the pulled-back homogeneous problem; the ambient form/load and lift
are independent physical/mathematical model data. The equalities are mandatory. -/
structure AffineLift (p : Problem V) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  embed : V →L[ℝ] W
  offset : W
  form : W →L[ℝ] W →L[ℝ] ℝ
  load : W →L[ℝ] ℝ
  form_identity : ∀ u v,p.form u v=form (embed u) (embed v)
  load_identity : ∀ v,p.load v=load (embed v)-form offset (embed v)

def AffineLift.value {p : Problem V} (lift : AffineLift p W) (defined : p.Defined) : W :=
  lift.offset+lift.embed (p.value defined)

theorem AffineLift.weak_equation {p : Problem V} (lift : AffineLift p W) (defined : p.Defined) (v : V) :
    lift.form (lift.value defined) (lift.embed v)=lift.load (lift.embed v) := by
  have equation := p.value_spec defined v
  rw [lift.form_identity,lift.load_identity] at equation
  simp only [AffineLift.value,map_add,ContinuousLinearMap.add_apply]
  linarith

theorem AffineLift.boundary {p : Problem V} (lift : AffineLift p W) (defined : p.Defined)
    {B : Type*} [AddCommGroup B] [Module ℝ B] (trace : W →ₗ[ℝ] B) (boundary : B)
    (offsetTrace : trace lift.offset=boundary) (homogeneous : ∀ v,trace (lift.embed v)=0) :
    trace (lift.value defined)=boundary := by
  rw [AffineLift.value,map_add,offsetTrace,homogeneous,add_zero]

theorem AffineLift.reconstruction_error {p : Problem V} (lift : AffineLift p W) (stable : Stable p)
    (defined : p.Defined) (candidate : V) (raw : W) (reconstruction : ℝ)
    (bound : ‖(lift.offset+lift.embed candidate)-raw‖ ≤ reconstruction) :
    ‖lift.value defined-raw‖ ≤ ‖lift.embed‖*(‖p.residual candidate‖/stable.alpha)+reconstruction := by
  have split : lift.value defined-raw =
      lift.embed (p.value defined-candidate)+((lift.offset+lift.embed candidate)-raw) := by
    rw [map_sub,AffineLift.value]; abel
  rw [split]
  apply (norm_add_le _ _).trans
  exact add_le_add ((lift.embed.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (stable.residual_error defined candidate) (norm_nonneg _))) bound

#print axioms Stable.weakSolution
#print axioms Problem.weakSolution_unique
#print axioms Stable.reliability
#print axioms Gradient.reliability
#print axioms Gradient.qoi
#print axioms AffineLift.weak_equation
#print axioms AffineLift.boundary
#print axioms AffineLift.reconstruction_error
end
end SciCert.FEM.Variational
