import SciCert.FEM.MixedSquareP1

/-! The packet's affine gradient output on the real mixed weak solution.
Both the output at the conforming trial and the dual norm are exact cell
moments. The original radius combines the certified continuum energy error
with the norm of that same output's dual. -/
namespace SciCert.FEM.MixedSquareQoI

open MeasureTheory Set
open scoped InnerProductSpace
open SciCert.FEM.SimplexIntegration
open SciCert.FEM.MixedSquareProblem
open SciCert.FEM.AnisotropicSource (Packet EnergyDual FiniteValid QoiValid qoiCenter dualNormSquared)

noncomputable section

private theorem piecewise_memLp (weights : Fin 2 → Fin 2 → ℚ) :
    MemLp (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x))
      2 measure :=
  ((E2ETwoCellBalance.mesh.constantGradient_memLp weights).mono_measure
    (show MixedSquareProblem.measure ≤ volume from Measure.restrict_le_self)).continuousLinearMap_comp
      (CartesianBridge.toVector 1).toContinuousLinearMap

def piecewise (weights : Fin 2 → Fin 2 → ℚ) : Gradients :=
  (piecewise_memLp weights).toLp
    (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x))

private theorem piecewise_ae (weights : Fin 2 → Fin 2 → ℚ) : (piecewise weights : Point → Vector)
    =ᵐ[measure] fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x) :=
  (piecewise_memLp weights).coeFn_toLp

def pairMoment (first second : Fin 2 → Fin 2 → ℚ) : ℚ :=
  ∑ i, (∑ j,first i j*second i j)/2

theorem piecewise_pairing (first second : Fin 2 → Fin 2 → ℚ) :
    ⟪piecewise first,piecewise second⟫_ℝ = (pairMoment first second : ℝ) := by
  let localMoment := fun i : Fin 2 => ∑ j : Fin 2,(first i j : ℝ)*(second i j : ℝ)
  let product := fun x => ∑ j : Fin 2,
    E2ETwoCellBalance.mesh.constantGradient first x j * E2ETwoCellBalance.mesh.constantGradient second x j
  have represented : ⟪piecewise first,piecewise second⟫_ℝ = ∫ x,product x ∂measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [piecewise_ae first,piecewise_ae second] with x firstValue secondValue
    rw [firstValue,secondValue]
    simp [product,PiLp.inner_apply,CartesianBridge.toVector_apply,RCLike.inner_apply,mul_comm]
  have onCell (i : Fin 2) :
      product =ᵐ[volume.restrict (E2ETwoCellBalance.mesh.cell i).domain]
        fun _ => localMoment i := by
    filter_upwards [
      E2ETwoCellBalance.mesh.field_ae_cell (fun k _ j => (first k j : ℝ)) i,
      E2ETwoCellBalance.mesh.field_ae_cell (fun k _ j => (second k j : ℝ)) i] with x firstValue secondValue
    simp only [product,localMoment,SeparatedMesh.constantGradient,firstValue,secondValue]
  have integrable (i : Fin 2) : IntegrableOn product (E2ETwoCellBalance.mesh.cell i).domain := by
    letI : IsFiniteMeasure (volume.restrict (E2ETwoCellBalance.mesh.cell i).domain) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (E2ETwoCellBalance.mesh.cell i).domain_compact.measure_lt_top⟩
    exact (integrable_const (localMoment i)).congr (onCell i).symm
  rw [represented,MixedSquareProblem.measure,← E2ETwoCellBalance.domain_eq_square,
    E2ETwoCellBalance.mesh.integral_sum _ integrable]
  simp only [pairMoment,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (onCell i),integral_const,measureReal_restrict_apply_univ,
    Cell.volume,E2ETwoCellBalance.jacobian_one]
  norm_num [localMoment,smul_eq_mul] <;> ring

def weights (qoi : EnergyDual) (i : Fin 2) : Fin 2 → ℚ :=
  let weight := qoi.weights[i.val]!
  ![weight.x,weight.y]

def output (qoi : EnergyDual) (state : Space) : ℝ :=
  (qoi.offset : ℝ) + ⟪piecewise (weights qoi),gradients state⟫_ℝ

def OutputConditions (packet : Packet) (lower upper : ℚ) : Prop :=
  match packet.qoi with
  | none => False
  | some qoi =>
    qoi.offset + pairMoment (weights qoi) (MixedSquareP1.cellGradient packet) = qoiCenter packet ∧
    pairMoment (weights qoi) (weights qoi) = dualNormSquared packet ∧
    lower = qoiCenter packet - qoi.outputRadius ∧ upper = qoiCenter packet + qoi.outputRadius

instance (packet : Packet) (lower upper : ℚ) : Decidable (OutputConditions packet lower upper) := by
  unfold OutputConditions
  split <;> infer_instance

def Enclosure (packet : Packet) (lower upper : ℚ) : Prop :=
  match packet.qoi with
  | none => False
  | some qoi =>
    let exactState := (problem (source packet)).value (weak_solution_exists (source packet))
    (lower : ℝ) ≤ output qoi exactState ∧ output qoi exactState ≤ (upper : ℝ)

theorem continuous_qoi_enclosure (packet : Packet) {lower upper : ℚ}
    (trialAgreement : MixedSquareP1.GradientConditions packet)
    (finite : FiniteValid packet) (energy : MixedSquareP1.EnergyEnclosure packet)
    (computed : OutputConditions packet lower upper) : Enclosure packet lower upper := by
  cases selected : packet.qoi with
  | none => simpa [OutputConditions,Enclosure,selected] using computed
  | some qoi =>
    unfold OutputConditions at computed
    rw [selected] at computed
    obtain ⟨center,normMoment,publishedLower,publishedUpper⟩ := computed
    have valid := finite.2.2.2
    unfold QoiValid at valid
    rw [selected] at valid
    obtain ⟨_,nonnegativeDual,_,normBudget,radiusBudget⟩ := valid
    let dual := piecewise (weights qoi)
    let solution := (problem (source packet)).value (weak_solution_exists (source packet))
    have trialGradient : gradients (MixedSquareP1.trial packet) = piecewise (MixedSquareP1.cellGradient packet) :=
      Lp.ext ((MixedSquareP1.trial_gradient packet trialAgreement).trans (piecewise_ae _).symm)
    have trialOutput : output qoi (MixedSquareP1.trial packet) = (qoiCenter packet : ℝ) := by
      rw [output,trialGradient,piecewise_pairing]
      exact_mod_cast center
    have dualNonnegative : 0 ≤ (qoi.dualBound : ℝ) := by exact_mod_cast nonnegativeDual
    have dualBound : ‖dual‖ ≤ (qoi.dualBound : ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) dualNonnegative).mp
      dsimp [dual]
      rw [← real_inner_self_eq_norm_sq,piecewise_pairing,normMoment]
      exact_mod_cast normBudget
    have difference : output qoi solution - output qoi (MixedSquareP1.trial packet) =
        ⟪dual,gradients (solution-MixedSquareP1.trial packet)⟫_ℝ := by
      simp only [output,dual,map_sub,inner_sub_right]
      ring
    have error : |output qoi solution-(qoiCenter packet : ℝ)| ≤ (qoi.outputRadius : ℝ) := by
      rw [← trialOutput,difference]
      calc
        _ ≤ ‖dual‖*‖gradients (solution-MixedSquareP1.trial packet)‖ := abs_real_inner_le_norm _ _
        _ ≤ (qoi.dualBound : ℝ)*(packet.energyRadius : ℝ) :=
          mul_le_mul dualBound energy (norm_nonneg _) dualNonnegative
        _ ≤ _ := by exact_mod_cast radiusBudget
    have sides := abs_le.mp error
    unfold Enclosure
    rw [selected]
    change (lower : ℝ) ≤ output qoi solution ∧ output qoi solution ≤ (upper : ℝ)
    rw [publishedLower,publishedUpper,Rat.cast_sub,Rat.cast_add]
    constructor <;> linarith [sides.1,sides.2]

#print axioms piecewise_pairing
#print axioms continuous_qoi_enclosure

end
end SciCert.FEM.MixedSquareQoI
