import SciCert.FEM.CartesianBridge

/-! Distributional flux/source balance implies equality of the actual bounded
Dirichlet load functionals. Agreement is proved on every raw smooth test and
lifted through the actual dense graph completion. -/
namespace SciCert.FEM.CartesianBridge
open MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal
noncomputable section

theorem raw_equilibrium {d : Nat} {domain : Set (SimplexIntegration.Coordinates (d+1))}
    {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (qMember : MemLp q 2 volume) (sMember : MemLp s 2 volume)
    (balance : SimplexIntegration.WeakDivergenceOn domain q (fun x => -s x))
    (z : DirichletGraph.raw d ((chart d) ⁻¹' domain)) :
    ⟪flux qMember,DirichletGraph.gradientProjection d z⟫_ℝ=
      ⟪source sMember,DirichletGraph.valueProjection d z⟫_ℝ := by
  obtain ⟨f,smooth,compact,supported,valueAgrees,gradientAgrees⟩ := z.property
  let test : SimplexIntegration.Coordinates (d+1) → ℝ := fun x => f ((chart d).symm x)
  have smoothTest : ContDiff ℝ ∞ test := smooth.comp (chart d).symm.contDiff
  have compactTest : HasCompactSupport test := compact.comp_homeomorph (chart d).symm.toHomeomorph
  have supportTest : tsupport test ⊆ domain := pull_test_supported supported
  have identity := balance test smoothTest compactTest supportTest
  have exterior (x : SimplexIntegration.Coordinates (d+1)) (outside : x ∉ domain) :
      fderiv ℝ test x (q x)+(-s x)*test x=0 := by
    have notSupported : x ∉ tsupport test := fun member => outside (supportTest member)
    rw [fderiv_of_notMem_tsupport ℝ notSupported,image_eq_zero_of_notMem_tsupport notSupported]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero exterior] at identity
  have transported :
      (∫ p,fderiv ℝ test (chart d p) (q (chart d p))+(-s (chart d p))*test (chart d p)
        ∂DirichletGraph.measure d)=0 :=
    (chart_integral d (fun x => fderiv ℝ test x (q x)+(-s x)*test x)).trans identity
  have agreement :
      (fun p : DirichletGraph.Point d =>
        ⟪(flux qMember : DirichletGraph.Gradients d) p,(DirichletGraph.gradientProjection d z : DirichletGraph.Gradients d) p⟫_ℝ-
          ⟪(source sMember : DirichletGraph.Values d) p,(DirichletGraph.valueProjection d z : DirichletGraph.Values d) p⟫_ℝ)
      =ᵐ[DirichletGraph.measure d]
      (fun p => fderiv ℝ test (chart d p) (q (chart d p))+(-s (chart d p))*test (chart d p)) := by
    filter_upwards [flux_agrees qMember,source_agrees sMember,valueAgrees,gradientAgrees] with p qp sp vp gp
    rw [qp,sp,vp,gp]
    change ⟪toVector d (q (chart d p)),DirichletGraph.smoothGradient f p⟫_ℝ-⟪s (chart d p),f p⟫_ℝ=
      fderiv ℝ (fun x => f ((chart d).symm x)) (chart d p) (q (chart d p))+
        (-s (chart d p))*f ((chart d).symm (chart d p))
    rw [derivative_pairing p _ (smooth.differentiable (by simp) p),(chart d).symm_apply_apply]
    simp [RCLike.inner_apply,mul_comm,sub_eq_add_neg]
  have zeroDifference := (integral_congr_ae agreement).trans transported
  rw [integral_sub (L2.integrable_inner (flux qMember) (DirichletGraph.gradientProjection d z))
    (L2.integrable_inner (source sMember) (DirichletGraph.valueProjection d z))] at zeroDifference
  change ⟪flux qMember,DirichletGraph.gradientProjection d z⟫_ℝ-
    ⟪source sMember,DirichletGraph.valueProjection d z⟫_ℝ=0 at zeroDifference
  exact sub_eq_zero.mp zeroDifference

def normalizedFlux {d : Nat} {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (diffusion : ℝ) (member : MemLp q 2 volume) : DirichletGraph.Gradients d :=
  (Real.sqrt diffusion)⁻¹ • flux member

/-- The majorant uses the Euclidean sum of component squares, with the
material factor fixed by the independently specified diffusion coefficient. -/
theorem normalizedFlux_norm_sq {d : Nat}
    {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (diffusion : ℝ) (positive : 0<diffusion) (member : MemLp q 2 volume) :
    ‖normalizedFlux diffusion member‖^2=diffusion⁻¹*(∫ x,∑ i,q x i^2) := by
  rw [normalizedFlux,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (le_of_lt positive),flux_norm_sq]

theorem raw_weighted_equilibrium {d : Nat} {domain : Set (SimplexIntegration.Coordinates (d+1))}
    {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (qMember : MemLp q 2 volume) (sMember : MemLp s 2 volume)
    (balance : SimplexIntegration.WeakDivergenceOn domain q (fun x => -s x))
    (diffusion : ℝ) (positive : 0<diffusion) (z : DirichletGraph.raw d ((chart d) ⁻¹' domain)) :
    ⟪normalizedFlux diffusion qMember,
      (DirichletGraph.weightedGradient ((chart d) ⁻¹' domain) diffusion (source sMember) positive).map
        (DirichletGraph.embedRaw _ z)⟫_ℝ=
      (DirichletGraph.problem ((chart d) ⁻¹' domain) diffusion (source sMember)).load (DirichletGraph.embedRaw _ z) := by
  change ⟪(Real.sqrt diffusion)⁻¹ • flux qMember,Real.sqrt diffusion • DirichletGraph.gradientProjection d z⟫_ℝ=
    ⟪source sMember,DirichletGraph.valueProjection d z⟫_ℝ
  rw [real_inner_smul_left,inner_smul_right,← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr positive)),one_mul]
  exact raw_equilibrium qMember sMember balance z

def equilibrated {d : Nat} {domain : Set (SimplexIntegration.Coordinates (d+1))}
    {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (qMember : MemLp q 2 volume) (sMember : MemLp s 2 volume)
    (balance : SimplexIntegration.WeakDivergenceOn domain q (fun x => -s x))
    (diffusion : ℝ) (positive : 0<diffusion) :
    Variational.Equilibrated (DirichletGraph.weightedGradient ((chart d) ⁻¹' domain) diffusion (source sMember) positive) where
  flux := normalizedFlux diffusion qMember
  equation := (DirichletGraph.weightedGradient ((chart d) ⁻¹' domain) diffusion (source sMember) positive).equilibrium_from_dense
    (normalizedFlux diffusion qMember) (DirichletGraph.embedRaw _) (DirichletGraph.embedRaw_dense _)
    (raw_weighted_equilibrium qMember sMember balance diffusion positive)

theorem energy_majorant {d : Nat} {domain : Set (SimplexIntegration.Coordinates (d+1))}
    {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (qMember : MemLp q 2 volume) (sMember : MemLp s 2 volume)
    (balance : SimplexIntegration.WeakDivergenceOn domain q (fun x => -s x))
    (diffusion : ℝ) (positive : 0<diffusion)
    (stable : Variational.Stable (DirichletGraph.problem ((chart d) ⁻¹' domain) diffusion (source sMember)))
    (candidate : DirichletGraph.Space d ((chart d) ⁻¹' domain)) :
    ‖(DirichletGraph.weightedGradient ((chart d) ⁻¹' domain) diffusion (source sMember) positive).map
      ((DirichletGraph.problem ((chart d) ⁻¹' domain) diffusion (source sMember)).value stable.defined-candidate)‖ ≤
    ‖normalizedFlux diffusion qMember-
      (DirichletGraph.weightedGradient ((chart d) ⁻¹' domain) diffusion (source sMember) positive).map candidate‖ :=
  (equilibrated qMember sMember balance diffusion positive).energy_error stable stable.defined candidate

#print axioms SciCert.FEM.CartesianBridge.raw_equilibrium
#print axioms SciCert.FEM.CartesianBridge.normalizedFlux_norm_sq
#print axioms SciCert.FEM.CartesianBridge.raw_weighted_equilibrium
#print axioms SciCert.FEM.CartesianBridge.equilibrated
#print axioms SciCert.FEM.CartesianBridge.energy_majorant
end
end SciCert.FEM.CartesianBridge
