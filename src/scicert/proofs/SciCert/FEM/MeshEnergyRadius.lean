import SciCert.FEM.MeshVariationalBridge
import SciCert.FEM.RT0Residual

/-! Finite rational RT0 energy radii for the fixed mesh diffusion problem.
The certificate is indexed by the original mesh, pairing and prescribed load.
A nonzero trial still needs an actual graph-space and gradient correspondence
proof; arbitrary submitted gradient arrays do not establish that obligation. -/
namespace SciCert.FEM.CartesianBridge
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section

theorem flux_sub_smul {d : Nat}
    {q r : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (qMember : MemLp q 2 volume) (rMember : MemLp r 2 volume) (coefficient : ℝ) :
    flux (qMember.sub (rMember.const_smul coefficient))=flux qMember-coefficient • flux rMember := by
  apply Lp.ext
  filter_upwards [flux_agrees (qMember.sub (rMember.const_smul coefficient)),
    Lp.coeFn_sub (flux qMember) (coefficient • flux rMember),flux_agrees qMember,
    Lp.coeFn_smul coefficient (flux rMember),flux_agrees rMember] with p left difference qp scaling rp
  rw [left,difference]
  change toVector d (q (chart d p)-coefficient • r (chart d p))=
    (flux qMember : DirichletGraph.Gradients d) p-(coefficient • flux rMember : DirichletGraph.Gradients d) p
  rw [qp,scaling]
  change toVector d (q (chart d p)-coefficient • r (chart d p))=
    vectorField q p-coefficient • (flux rMember : DirichletGraph.Gradients d) p
  rw [rp]
  exact (toVector d).map_sub _ _ |>.trans (by rw [map_smul];rfl)

theorem normalizedFlux_residual {d : Nat}
    {q r : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (qMember : MemLp q 2 volume) (rMember : MemLp r 2 volume)
    (diffusion : ℝ) (positive : 0<diffusion) :
    normalizedFlux diffusion (qMember.sub (rMember.const_smul diffusion))=
      normalizedFlux diffusion qMember-Real.sqrt diffusion • flux rMember := by
  have factor : (Real.sqrt diffusion)⁻¹*diffusion=Real.sqrt diffusion := by
    calc
      (Real.sqrt diffusion)⁻¹*diffusion=
          (Real.sqrt diffusion)⁻¹*(Real.sqrt diffusion*Real.sqrt diffusion) := by
        rw [Real.mul_self_sqrt (le_of_lt positive)]
      _ = Real.sqrt diffusion := by
        rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr positive)),one_mul]
  rw [normalizedFlux,flux_sub_smul,smul_sub,smul_smul,factor]
  rfl

#print axioms SciCert.FEM.CartesianBridge.flux_sub_smul
#print axioms SciCert.FEM.CartesianBridge.normalizedFlux_residual
end
end SciCert.FEM.CartesianBridge

namespace SciCert.FEM.MeshVariationalBridge
open MeasureTheory Set SimplexIntegration
open scoped InnerProductSpace ENNReal
noncomputable section

/-- Geometry and flux witnesses for a fixed source-defined target. The load
is a type index, not selected by a flux after the target has been defined. -/
structure RationalRT0Certificate {d count : Nat} (mesh : SeparatedMesh (d+1) count)
    (pairing : FacetPairing mesh) (loads : Fin count → ℚ) where
  vertices : Fin count → Fin (d+2) → Fin (d+1) → ℚ
  nondegenerate : ∀ i,(rationalEdges (vertices i)).det ≠ 0
  cells : ∀ i,mesh.cell i=Cell.ofRationalVertices (vertices i) (nondegenerate i)
  constant : Fin count → Fin (d+1) → ℚ
  drift : Fin count → ℚ
  traceChecks : ∀ slot,pairing.mate slot ≠ slot →
    rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
      rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0
  sourceChecks : ∀ i,(mesh.cell i).jacobian*(loads i : ℝ)+((d+1 : Nat) : ℝ)*(drift i : ℝ)=0

namespace RationalRT0Certificate
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}
  {loads : Fin count → ℚ}

def normSquared (certificate : RationalRT0Certificate mesh pairing loads) : ℚ :=
  rt0MeshNormSquared certificate.vertices certificate.constant certificate.drift

def residualSquared (certificate : RationalRT0Certificate mesh pairing loads)
    (diffusion : ℚ) (trialGradient : Fin count → Fin (d+1) → ℚ) : ℚ :=
  rt0MeshResidualSquared certificate.vertices certificate.constant certificate.drift diffusion trialGradient

theorem norm_integral (certificate : RationalRT0Certificate mesh pairing loads) :
    (∫ y,∑ j,mesh.flux (rationalRT0Family certificate.constant certificate.drift) y j^2)=
      (certificate.normSquared : ℝ) :=
  mesh.rational_rt0_norm_integral certificate.vertices certificate.nondegenerate certificate.cells
    certificate.constant certificate.drift

theorem residual_integral (certificate : RationalRT0Certificate mesh pairing loads)
    (diffusion : ℚ) (trialGradient : Fin count → Fin (d+1) → ℚ) :
    (∫ y,∑ j,(mesh.rt0Residual certificate.constant certificate.drift diffusion trialGradient y j)^2)=
      (certificate.residualSquared diffusion trialGradient : ℝ) :=
  mesh.rational_rt0_residual_integral certificate.vertices certificate.nondegenerate certificate.cells
    certificate.constant certificate.drift diffusion trialGradient

theorem normalized_norm (certificate : RationalRT0Certificate mesh pairing loads)
    (diffusion : ℚ) (positive : 0<diffusion) :
    ‖CartesianBridge.normalizedFlux (diffusion : ℝ) (flux_memLp mesh certificate.constant certificate.drift)‖^2=
      ((diffusion⁻¹*certificate.normSquared : ℚ) : ℝ) := by
  rw [CartesianBridge.normalizedFlux_norm_sq _ (by exact_mod_cast positive),certificate.norm_integral]
  simp only [Rat.cast_mul,Rat.cast_inv]

/-- The finite residual norm is tied to the actual trial's L2 weak gradient.
No coefficient array can stand in for this equality without a proof. -/
theorem defect_norm (certificate : RationalRT0Certificate mesh pairing loads)
    (boundary : MeshBoundary pairing) (diffusion : ℚ) (positive : 0<diffusion)
    (candidate : DirichletGraph.Space d (domain mesh)) (trialGradient : Fin count → Fin (d+1) → ℚ)
    (gradientAgrees : DirichletGraph.gradients (domain mesh) candidate=
      CartesianBridge.flux (mesh.constantGradient_memLp trialGradient)) :
    ‖(equilibrated boundary certificate.constant certificate.drift loads certificate.traceChecks certificate.sourceChecks
      (diffusion : ℝ) (by exact_mod_cast positive)).flux-
        (gradient mesh (diffusion : ℝ) loads (by exact_mod_cast positive)).map candidate‖^2=
      ((diffusion⁻¹*certificate.residualSquared diffusion trialGradient : ℚ) : ℝ) := by
  have realPositive : (0 : ℝ)<(diffusion : ℝ) := by exact_mod_cast positive
  change ‖CartesianBridge.normalizedFlux (diffusion : ℝ) (flux_memLp mesh certificate.constant certificate.drift)-
    Real.sqrt (diffusion : ℝ) • DirichletGraph.gradients (domain mesh) candidate‖^2=_
  rw [gradientAgrees,← CartesianBridge.normalizedFlux_residual _ _ _ realPositive,
    CartesianBridge.normalizedFlux_norm_sq _ realPositive]
  have integral := certificate.residual_integral diffusion trialGradient
  rw [mesh.rt0Residual_eq] at integral
  rw [integral]
  simp only [Rat.cast_mul,Rat.cast_inv]

theorem energy_radius (certificate : RationalRT0Certificate mesh pairing loads)
    (boundary : MeshBoundary pairing) (slab : Slab mesh) (diffusion : ℚ) (positive : 0<diffusion)
    (candidate : DirichletGraph.Space d (domain mesh)) (trialGradient : Fin count → Fin (d+1) → ℚ)
    (gradientAgrees : DirichletGraph.gradients (domain mesh) candidate=
      CartesianBridge.flux (mesh.constantGradient_memLp trialGradient))
    (radius : ℚ) (nonnegative : 0≤radius)
    (bound : diffusion⁻¹*certificate.residualSquared diffusion trialGradient≤radius^2) :
    ‖(gradient mesh (diffusion : ℝ) loads (by exact_mod_cast positive)).map
      ((problem mesh (diffusion : ℝ) loads).value
        (slab.stable (diffusion : ℝ) loads (by exact_mod_cast positive)).defined-candidate)‖≤(radius : ℝ) := by
  have majorant := energy_majorant boundary slab certificate.constant certificate.drift loads
    certificate.traceChecks certificate.sourceChecks (diffusion : ℝ) (by exact_mod_cast positive) candidate
  apply majorant.trans
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast nonnegative)).mp
  rw [certificate.defect_norm boundary diffusion positive candidate trialGradient gradientAgrees]
  exact_mod_cast bound

theorem zero_energy_radius (certificate : RationalRT0Certificate mesh pairing loads)
    (boundary : MeshBoundary pairing) (slab : Slab mesh) (diffusion : ℚ) (positive : 0<diffusion)
    (radius : ℚ) (nonnegative : 0≤radius)
    (bound : diffusion⁻¹*certificate.normSquared≤radius^2) :
    ‖(gradient mesh (diffusion : ℝ) loads (by exact_mod_cast positive)).map
      ((problem mesh (diffusion : ℝ) loads).value
        (slab.stable (diffusion : ℝ) loads (by exact_mod_cast positive)).defined)‖≤(radius : ℝ) := by
  apply zero_trial_radius boundary slab certificate.constant certificate.drift loads
    certificate.traceChecks certificate.sourceChecks (diffusion : ℝ) (by exact_mod_cast positive)
    (radius : ℝ) (by exact_mod_cast nonnegative)
  rw [certificate.norm_integral]
  exact_mod_cast bound

#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.norm_integral
#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.residual_integral
#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.normalized_norm
#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.defect_norm
#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.energy_radius
#print axioms SciCert.FEM.MeshVariationalBridge.RationalRT0Certificate.zero_energy_radius
end RationalRT0Certificate
end
end SciCert.FEM.MeshVariationalBridge
