import SciCert.FEM.MixedSquareProblem
import SciCert.FEM.RT0Residual
import SciCert.FEM.SmoothHinge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The P1 function at the free corner is the positive part of x+y-1.
Smooth ramps preserve both essential traces and converge in the actual
restricted L² value-and-gradient norm. -/
namespace SciCert.FEM.MixedSquareP1

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open SciCert.FEM.SimplexIntegration
open SciCert.FEM.MixedSquareProblem
open SciCert.FEM.E2ETwoCellBalance (square ZeroDirichletTrace)
open SciCert.FEM.AnisotropicSource (Packet)

noncomputable section

private def diagonalLinear : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

def diagonal (point : Point) : ℝ := diagonalLinear point - 1

theorem diagonal_apply (point : Point) : diagonal point = point 0 + point 1 - 1 := rfl

private theorem diagonal_smooth : ContDiff ℝ 1 diagonal :=
  diagonalLinear.contDiff.sub contDiff_const

def unitGradient : Vector := CartesianBridge.toVector 1 ![1,1]

def basisField (point : Point) : ℝ := max 0 (diagonal point)

def basisGradientField : Point → Vector :=
  {x : Point | 0 < diagonal x}.indicator (fun _ => unitGradient)

private theorem basis_gradient_slope (point : Point) :
    basisGradientField point = SmoothHinge.positiveSlope (diagonal point) • unitGradient := by
  by_cases side : 0 < diagonal point <;>
    simp [basisGradientField, SmoothHinge.positiveSlope, side]

private def approximation (n : ℕ) (point : Point) : ℝ :=
  SmoothHinge.approximant n (diagonal point)

private theorem approximation_smooth (n : ℕ) : ContDiff ℝ 1 (approximation n) :=
  (SmoothHinge.approximant_smooth n).comp diagonal_smooth

private theorem approximation_trace (n : ℕ) : ZeroDirichletTrace (approximation n) := by
  intro t within
  constructor <;> apply SmoothHinge.approximant_zero n <;>
    simp only [diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero] <;>
    linarith [within.2]

private theorem approximation_gradient (n : ℕ) (point : Point) :
    smoothGradient (approximation n) point =
      SmoothHinge.approximantSlope n (diagonal point) • unitGradient := by
  have inside : HasFDerivAt diagonal diagonalLinear point :=
    diagonalLinear.hasFDerivAt.sub_const 1
  have derivative :=
    (SmoothHinge.approximant_derivative n (diagonal point)).hasFDerivAt.comp point inside
  ext i
  change (CartesianBridge.toVector 1 (cartesianGradient (approximation n) point)) i = _
  simp only [CartesianBridge.toVector_apply, cartesianGradient, coordinateDerivative]
  change fderiv ℝ (approximation n) point (Pi.single i 1) = _
  rw [show fderiv ℝ (approximation n) point = _ from derivative.fderiv]
  fin_cases i <;>
    simp [diagonalLinear, unitGradient, CartesianBridge.toVector_apply, Pi.single_apply,
      smul_eq_mul, mul_comm]

private theorem basis_memLp : MemLp basisField 2 measure :=
  continuous_memLp (continuous_const.max diagonal_smooth.continuous)

private theorem basisGradient_memLp : MemLp basisGradientField 2 measure :=
  memLp_indicator_const 2 (measurableSet_lt measurable_const diagonal_smooth.continuous.measurable)
    unitGradient (Or.inr (measure_ne_top _ _))

/-- A finite uniform majorant and pointwise convergence suffice for the
required L² convergence. The square-integral identity is about the actual L²
elements and includes their almost-everywhere representatives. -/
private theorem toLp_converges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {sequence : ℕ → Point → E} {limit : Point → E}
    (sequenceLp : ∀ n, MemLp (sequence n) 2 measure) (limitLp : MemLp limit 2 measure)
    (bound : ℝ) (nonnegative : 0 ≤ bound)
    (dominated : ∀ n, ∀ᵐ x ∂measure, ‖sequence n x-limit x‖ ≤ bound)
    (pointwise : ∀ᵐ x ∂measure, Tendsto (fun n => sequence n x) atTop (𝓝 (limit x))) :
    Tendsto (fun n => (sequenceLp n).toLp (sequence n)) atTop (𝓝 (limitLp.toLp limit)) := by
  let difference := fun n x => ‖sequence n x-limit x‖^2
  have integralLimit := tendsto_integral_of_dominated_convergence (F := difference)
    (f := fun _ => (0 : ℝ)) (fun _ => bound^2)
    (fun n => (((sequenceLp n).sub limitLp).aestronglyMeasurable.norm).pow 2) (integrable_const _)
    (fun n => (dominated n).mono (fun x hx => by
      change ‖(‖sequence n x-limit x‖^2 : ℝ)‖ ≤ bound^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) nonnegative).mpr hx))
    (pointwise.mono fun x hx => by
      have constant : Tendsto (fun _ : ℕ => limit x) atTop (𝓝 (limit x)) := tendsto_const_nhds
      simpa [difference] using ((hx.sub constant).norm).pow 2)
  have squareNorm (n : ℕ) :
      ‖(sequenceLp n).toLp (sequence n)-limitLp.toLp limit‖^2 = ∫ x,difference n x ∂measure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((sequenceLp n).toLp (sequence n)) (limitLp.toLp limit),
      (sequenceLp n).coeFn_toLp,limitLp.coeFn_toLp] with x sub left right
    rw [sub]
    simpa only [left,right,Pi.sub_apply,difference] using
      (real_inner_self_eq_norm_sq (sequence n x-limit x))
  have squared : Tendsto (fun n => ‖(sequenceLp n).toLp (sequence n)-limitLp.toLp limit‖^2)
      atTop (𝓝 0) := by
    have zero := integralLimit.congr (fun n => (squareNorm n).symm)
    simpa only [integral_zero] using zero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have root := (Real.continuous_sqrt.tendsto 0).comp squared
  change Tendsto (fun n => Real.sqrt (‖(sequenceLp n).toLp (sequence n)-limitLp.toLp limit‖^2))
    atTop (𝓝 (Real.sqrt 0)) at root
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using root

private theorem value_converges :
    Tendsto (fun n => (continuous_memLp (approximation_smooth n).continuous).toLp (approximation n))
      atTop (𝓝 (basis_memLp.toLp basisField)) := by
  apply toLp_converges _ _ 1 zero_le_one
  · intro n
    have measurableSquare : MeasurableSet square := measurableSet_Icc
    filter_upwards [ae_restrict_mem measurableSquare] with x inside
    have upper (i : Fin 2) : x i ≤ 1 := inside.2 i
    have diag : diagonal x ≤ 1 := by rw [diagonal_apply]; linarith [upper 0,upper 1]
    have both : 0 ≤ approximation n x ∧ approximation n x ≤ basisField x :=
      SmoothHinge.approximant_range n (diagonal x)
    have basisBound : basisField x ≤ 1 := max_le_iff.mpr ⟨zero_le_one,diag⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [both.1],by linarith [both.2]⟩
  · exact Eventually.of_forall (fun x => SmoothHinge.approximant_limit (diagonal x))

private theorem gradient_converges :
    Tendsto (fun n => (continuous_memLp (smoothGradient_continuous (approximation_smooth n))).toLp
      (smoothGradient (approximation n))) atTop (𝓝 (basisGradient_memLp.toLp basisGradientField)) := by
  apply toLp_converges _ _ ‖unitGradient‖ (norm_nonneg _)
  · intro n
    apply Eventually.of_forall
    intro x
    rw [approximation_gradient, basis_gradient_slope, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have range := SmoothHinge.approximant_slope_range n (diagonal x)
    have stepRange : 0 ≤ SmoothHinge.positiveSlope (diagonal x) ∧ SmoothHinge.positiveSlope (diagonal x) ≤ 1 := by
      unfold SmoothHinge.positiveSlope
      split <;> norm_num
    have factor : |SmoothHinge.approximantSlope n (diagonal x)-SmoothHinge.positiveSlope (diagonal x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [range.1,stepRange.2],by linarith [range.2,stepRange.1]⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right factor (norm_nonneg unitGradient)
  · apply Eventually.of_forall
    intro x
    rw [basis_gradient_slope]
    have transform : Continuous (fun c : ℝ => c • unitGradient) := continuous_id.smul continuous_const
    exact ((transform.tendsto _).comp (SmoothHinge.approximant_slope_limit (diagonal x))).congr
      (fun n => (approximation_gradient n x).symm)

/-- The exact corner basis in the mixed space, with its two traces retained
by every smooth approximant. -/
def basis : Space :=
  ⟨WithLp.toLp 2 (basis_memLp.toLp basisField,basisGradient_memLp.toLp basisGradientField),
    mem_raw_of_converging_fields approximation_smooth approximation_trace value_converges gradient_converges⟩

theorem basis_value : (values basis : Point → ℝ) =ᵐ[measure] basisField :=
  basis_memLp.coeFn_toLp

theorem basis_gradient : (gradients basis : Point → Vector) =ᵐ[measure] basisGradientField :=
  basisGradient_memLp.coeFn_toLp

def coefficient (packet : Packet) : ℚ := packet.model.candidate[3]!

def trial (packet : Packet) : Space := (coefficient packet : ℝ) • basis

def cellGradient (packet : Packet) (i : Fin 2) : Fin 2 → ℚ :=
  let g := AnisotropicSource.candidateGradient packet.model packet.model.mesh.elements[i.val]!
  ![g.x,g.y]

def GradientConditions (packet : Packet) : Prop :=
  E2ETwoCellReplay.selectedMesh packet ∧
    ∀ i j, cellGradient packet i j = if i = 0 then 0 else coefficient packet

instance (packet : Packet) : Decidable (GradientConditions packet) := by
  unfold GradientConditions
  infer_instance

def cellValue (packet : Packet) (i : Fin 2) (x : Point) : ℝ :=
  if i = 0 then 0 else (coefficient packet : ℝ)*diagonal x

private theorem field_ae_of_cell {E : Type*} [AddCommMonoid E] (fields : Fin 2 → Point → E)
    (target : Point → E)
    (identifies : ∀ᵐ x ∂(volume : Measure Point),
      ∀ i, x ∈ (E2ETwoCellBalance.mesh.cell i).domain → fields i x = target x) :
    target =ᵐ[measure] E2ETwoCellBalance.mesh.field fields := by
  apply (ae_restrict_iff' (show MeasurableSet square from measurableSet_Icc)).mpr
  have actual (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Point),
      x ∈ (E2ETwoCellBalance.mesh.cell i).domain → E2ETwoCellBalance.mesh.field fields x = fields i x :=
    (ae_restrict_iff' (E2ETwoCellBalance.mesh.cell i).domain_compact.measurableSet).mp
      (E2ETwoCellBalance.mesh.field_ae_cell fields i)
  filter_upwards [identifies,ae_all_iff.mpr actual] with x source meshAgrees inside
  have member : x ∈ E2ETwoCellBalance.mesh.domain := by
    rw [E2ETwoCellBalance.domain_eq_square]
    exact inside
  obtain ⟨i,inCell⟩ := mem_iUnion.mp member
  exact (source i inCell).symm.trans (meshAgrees i inCell).symm

theorem trial_value (packet : Packet) :
    (values (trial packet) : Point → ℝ) =ᵐ[measure] E2ETwoCellBalance.mesh.field (cellValue packet) := by
  have piecewise := field_ae_of_cell (cellValue packet)
    (fun x => (coefficient packet : ℝ)*basisField x) (by
      apply Eventually.of_forall
      intro x i inside
      fin_cases i
      · have lower : diagonal x ≤ 0 := by
          rw [diagonal_apply]
          linarith [E2ETwoCellBalance.first_cell_below inside]
        simp [cellValue,basisField,max_eq_left lower]
      · have upper : 0 ≤ diagonal x := by
          rw [diagonal_apply]
          linarith [E2ETwoCellBalance.second_cell_above inside]
        simp [cellValue,basisField,max_eq_right upper])
  rw [trial,map_smul]
  filter_upwards [piecewise,basis_value,Lp.coeFn_smul (coefficient packet : ℝ) (values basis)]
    with x fieldAgrees basisAgrees scalar
  simpa only [scalar,Pi.smul_apply,basisAgrees,smul_eq_mul] using fieldAgrees

private theorem off_diagonal : ∀ᵐ x ∂(volume : Measure Point), diagonal x ≠ 0 := by
  have nonzero : diagonalLinear ≠ 0 := by
    intro zero
    have impossible := congrArg (fun f : Point →L[ℝ] ℝ => f ![1,0]) zero
    norm_num [diagonalLinear] at impossible
  have away : ∀ᵐ x ∂(volume : Measure Point),
      x ∈ {x | diagonalLinear x = (1 : ℝ)}ᶜ :=
    compl_mem_ae_iff.2 (covector_level_null diagonalLinear nonzero 1)
  exact away.mono (fun _ away zero => away (sub_eq_zero.mp zero))

/-- The mixed-space trial is the actual continuous P1 packet field, and its
L² gradient is the assembled finite gradient away from the null diagonal. -/
theorem trial_gradient (packet : Packet) (checked : GradientConditions packet) :
    (gradients (trial packet) : Point → Vector) =ᵐ[measure]
      fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient (cellGradient packet) x) := by
  let target : Point → Point := fun x =>
    ((coefficient packet : ℝ)*SmoothHinge.positiveSlope (diagonal x)) • ![1,1]
  have piecewise := field_ae_of_cell (fun i _ j => (cellGradient packet i j : ℝ)) target (by
    filter_upwards [off_diagonal] with x away
    intro i inside
    funext j
    fin_cases i
    · have below : diagonal x ≤ 0 := by
        rw [diagonal_apply]
        linarith [E2ETwoCellBalance.first_cell_below inside]
      simp [target,checked.2 0 j,SmoothHinge.positiveSlope,not_lt_of_ge below]
    · have above : 0 < diagonal x := by
        have weak : 0 ≤ diagonal x := by
          rw [diagonal_apply]
          linarith [E2ETwoCellBalance.second_cell_above inside]
        exact lt_of_le_of_ne weak (Ne.symm away)
      fin_cases j <;> simp [target,checked.2,SmoothHinge.positiveSlope,above])
  rw [trial,map_smul]
  filter_upwards [piecewise,basis_gradient,Lp.coeFn_smul (coefficient packet : ℝ) (gradients basis)]
    with x fieldAgrees baseAgrees scalar
  change target x = E2ETwoCellBalance.mesh.constantGradient (cellGradient packet) x at fieldAgrees
  rw [← fieldAgrees,scalar]
  change (coefficient packet : ℝ) • (gradients basis : Point → Vector) x = CartesianBridge.toVector 1 (target x)
  rw [baseAgrees,basis_gradient_slope]
  simp only [target,map_smul,smul_smul,unitGradient]

def TrialMeaning (packet : Packet) : Prop :=
  ((values (trial packet) : Point → ℝ) =ᵐ[measure]
      E2ETwoCellBalance.mesh.field (cellValue packet)) ∧
  ((gradients (trial packet) : Point → Vector) =ᵐ[measure]
      fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient (cellGradient packet) x))

theorem trial_meaning (packet : Packet) (checked : GradientConditions packet) : TrialMeaning packet :=
  ⟨trial_value packet,trial_gradient packet checked⟩

def momentResidualSquared (packet : Packet) : ℚ :=
  rt0MeshResidualSquared E2ETwoCellBalance.meshVertices
    (E2ETwoCellBalance.referenceOffset packet) (E2ETwoCellBalance.drift packet) 1 (cellGradient packet)

private def residualField (packet : Packet) : Point → Point :=
  E2ETwoCellBalance.mesh.rt0Residual (E2ETwoCellBalance.referenceOffset packet)
    (E2ETwoCellBalance.drift packet) 1 (cellGradient packet)

theorem residual_norm (packet : Packet) (checked : GradientConditions packet) :
    ‖flux packet-gradients (trial packet)‖^2 = (momentResidualSquared packet : ℝ) := by
  have representation :
      (↑(flux packet-gradients (trial packet)) : Point → Vector) =ᵐ[measure]
        fun x => CartesianBridge.toVector 1 (residualField packet x) := by
    filter_upwards [Lp.coeFn_sub (flux packet) (gradients (trial packet)),
      flux_ae packet, trial_gradient packet checked] with x difference actualFlux actualGradient
    rw [difference,Pi.sub_apply,actualFlux,actualGradient,← map_sub]
    simp only [residualField,SeparatedMesh.rt0Residual_eq,Rat.cast_one,one_smul,Pi.sub_apply,
      E2ETwoCellBalance.assembledFlux_piola]
  have integralNorm : ‖flux packet-gradients (trial packet)‖^2 =
      ∫ x, ∑ j : Fin 2, (residualField packet x j)^2 ∂measure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [representation] with x agrees
    rw [agrees,real_inner_self_eq_norm_sq]
    exact CartesianBridge.toVector_norm_sq 1 _
  have outside (x : Point) (excluded : x ∉ square) : residualField packet x = 0 := by
    have notInMesh : x ∉ E2ETwoCellBalance.mesh.domain := by
      simpa only [E2ETwoCellBalance.domain_eq_square] using excluded
    unfold residualField SeparatedMesh.rt0Residual
    exact E2ETwoCellBalance.mesh.field_zero_of_notMem _ notInMesh
  have vanishes (x : Point) (excluded : x ∉ square) : (∑ j : Fin 2, (residualField packet x j)^2) = 0 := by
    simp [outside x excluded]
  rw [integralNorm,MixedSquareProblem.measure,setIntegral_eq_integral_of_forall_compl_eq_zero vanishes]
  exact E2ETwoCellBalance.mesh.rational_rt0_residual_integral
    E2ETwoCellBalance.meshVertices E2ETwoCellBalance.mesh_nondegenerate E2ETwoCellBalance.mesh_cells
    (E2ETwoCellBalance.referenceOffset packet) (E2ETwoCellBalance.drift packet) 1 (cellGradient packet)

def EnergyEnclosure (packet : Packet) : Prop :=
  ‖gradients ((problem (source packet)).value (weak_solution_exists (source packet))-trial packet)‖ ≤
    (packet.energyRadius : ℝ)

/-- The original finite residual equals the continuum hypercircle majorant
for the checked trial. The packet's rational radius consequently bounds its
energy error relative to the independently defined weak solution. -/
theorem energy_enclosure (packet : Packet) (physical : E2ETwoCellBalance.Conditions packet)
    (geometry : GradientConditions packet) (finite : AnisotropicSource.FiniteValid packet)
    (sameMoment : momentResidualSquared packet = AnisotropicSource.residualSquared packet) :
    EnergyEnclosure packet := by
  have radius : 0 ≤ (packet.energyRadius : ℝ) := by exact_mod_cast finite.2.1
  have squared : ‖flux packet-gradients (trial packet)‖^2 ≤ (packet.energyRadius : ℝ)^2 := by
    rw [residual_norm packet geometry,sameMoment]
    exact_mod_cast finite.2.2.1
  exact (packet_energy_error packet physical (trial packet)).trans
    ((sq_le_sq₀ (norm_nonneg _) radius).mp squared)

#print axioms basis_value
#print axioms basis_gradient
#print axioms trial_meaning
#print axioms residual_norm
#print axioms energy_enclosure

end
end SciCert.FEM.MixedSquareP1
