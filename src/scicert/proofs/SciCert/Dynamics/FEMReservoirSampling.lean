import SciCert.Dynamics.FEMForcingTransfer
import SciCert.General.E2EReservoirProjection

namespace SciCert.Dynamics.FEMReservoirSampling

open Set
open FEMForcingTransfer
open ForcedMultirateHistory (Forcing RealPoint)
open SciCert.FEM.AnisotropicSource (Packet)
open SciCert.FEM.MixedSquareProblem (problem source weak_solution_exists)
open SciCert.E2EReservoirProjection
open SciCert.Statistics.PoissonCountBounds (partialExp)
open SciCert.Wire SciCert.Wire.Fields

def checkRegistrationRoster (sha : String) (protocol : Value) : Option Unit := do
  let .object fields := protocol | none
  let .array inputs ← field? fields "inputs" | none
  let matching := inputs.filter fun entry =>
    match entry with
    | .object row => ((field? row "id").bind (literal? "upstream-fem-forcing")).isSome
    | _ => false
  let [.object row] := matching | none
  literal? "registered-upstream-fem-forcing" (← field? row "role")
  literal? sha (← field? row "sha256")

/-- The registered scale multiplies the change from the nominal forcing.
The same continuum output is shared by every history and reservoir. -/
def reservoirTransfer (reg : Registration) (slow : Bool) (base : ℚ) : Registration :=
  { reg with
    offset := base
    gain := if slow = reg.slowForcing then reg.samplingScale * reg.gain else 0 }

noncomputable def physicalOutput (p : Packet) : ℝ :=
  match p.qoi with
  | none => 0
  | some qoi => SciCert.FEM.MixedSquareQoI.output qoi
      ((problem (source p)).value (weak_solution_exists (source p)))

theorem physicalOutput_mem {p : Packet} {lo hi : ℚ} (proof : QoI p lo hi) :
    physicalOutput p ∈ Icc (lo : ℝ) (hi : ℝ) := by
  cases selected : p.qoi with
  | none =>
    have impossible : False := by
      simpa only [QoI,SciCert.FEM.MixedSquareQoI.Enclosure,selected] using proof
    exact impossible.elim
  | some qoi =>
    simpa only [Set.mem_Icc,physicalOutput,QoI,SciCert.FEM.MixedSquareQoI.Enclosure,selected] using proof

/-- Apply the published ODE enclosure at the same continuum output used by
the registered reservoir and acquisition models. -/
theorem publishedTrajectory_at {reg : Registration} {p : Packet}
    {h : ForcedMultirateHistory.History} {result : ForcedMultirateHistory.Result}
    {solution : ℝ → RealPoint}
    (enclosure : CoupledEnclosure reg p h result)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (laws : ∀ entry ∈ h.stages,
      FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal (physicalOutput p))) :
    PublishedTrajectory h result solution := by
  cases selected : p.qoi with
  | none =>
    have impossible : False := by simpa only [CoupledEnclosure, selected] using enclosure
    exact impossible.elim
  | some functional =>
    simp only [CoupledEnclosure, selected] at enclosure
    exact enclosure solution initial (by simpa only [physicalOutput, selected] using laws)

#print axioms publishedTrajectory_at

def driveBounds (law : Registration) (lo hi : ℚ) : Forcing :=
  ⟨0, min (law.transfer lo) (law.transfer hi), max (law.transfer lo) (law.transfer hi)⟩

theorem drive_mem_at {lo hi : ℚ} {q : ℝ} (law : Registration)
    (enclosed : q ∈ Icc (lo : ℝ) (hi : ℝ)) :
    law.transferReal q ∈
      Icc ((driveBounds law lo hi).lower : ℝ) ((driveBounds law lo hi).upper : ℝ) :=
  affine_image_mem (reg := law) (f := driveBounds law lo hi) enclosed
    ⟨min_le_left _ _, le_max_left _ _,
    min_le_right _ _, le_max_right _ _⟩

theorem drive_mem {p : Packet} {lo hi : ℚ} (law : Registration) (proof : QoI p lo hi) :
    law.transferReal (physicalOutput p) ∈
      Icc ((driveBounds law lo hi).lower : ℝ) ((driveBounds law lo hi).upper : ℝ) :=
  drive_mem_at law (physicalOutput_mem proof)

def terminalBand (reg : Registration) (slow : Bool) (rate base time lo hi : ℚ) : ℚ × ℚ :=
  let drive := driveBounds (reservoirTransfer reg slow base) lo hi
  ((band rate drive.lower time).1, (band rate drive.upper time).2)

noncomputable def forcedTerminal (reg : Registration) (p : Packet) (slow : Bool)
    (rate base time : ℚ) : ℝ :=
  terminalValueReal rate ((reservoirTransfer reg slow base).transferReal (physicalOutput p)) time

theorem forcedTerminal_enclosed_in_cell {p : Packet} {reg : Registration} {slow : Bool}
    {rate base time lo hi : ℚ} (enclosed : physicalOutput p ∈ Icc (lo : ℝ) (hi : ℝ))
    (driveNonnegative : 0 ≤ (driveBounds (reservoirTransfer reg slow base) lo hi).lower)
    (positiveRate : 0 < rate) (nonnegativeTime : 0 ≤ time)
    (ratio : rate * time / 34 < 1) (partialPositive : 0 < partialExp 33 (rate * time)) :
    ((terminalBand reg slow rate base time lo hi).1 : ℝ) ≤ forcedTerminal reg p slow rate base time ∧
      forcedTerminal reg p slow rate base time ≤ ((terminalBand reg slow rate base time lo hi).2 : ℝ) := by
  obtain ⟨lower, upper⟩ := drive_mem_at (reservoirTransfer reg slow base) enclosed
  exact terminalValueReal_band lower upper driveNonnegative positiveRate nonnegativeTime ratio partialPositive

theorem forcedTerminal_enclosed {p : Packet} {reg : Registration} {slow : Bool}
    {rate base time lo hi : ℚ} (proof : QoI p lo hi)
    (driveNonnegative : 0 ≤ (driveBounds (reservoirTransfer reg slow base) lo hi).lower)
    (positiveRate : 0 < rate) (nonnegativeTime : 0 ≤ time)
    (ratio : rate * time / 34 < 1) (partialPositive : 0 < partialExp 33 (rate * time)) :
    ((terminalBand reg slow rate base time lo hi).1 : ℝ) ≤ forcedTerminal reg p slow rate base time ∧
      forcedTerminal reg p slow rate base time ≤ ((terminalBand reg slow rate base time lo hi).2 : ℝ) :=
  forcedTerminal_enclosed_in_cell (physicalOutput_mem proof) driveNonnegative positiveRate
    nonnegativeTime ratio partialPositive

private theorem mixture_extrema (a b p lo hi : ℝ) (within : lo ≤ p ∧ p ≤ hi) :
    min (lo * a + (1-lo) * b) (hi * a + (1-hi) * b) ≤ p * a + (1-p) * b ∧
      p * a + (1-p) * b ≤ max (lo * a + (1-lo) * b) (hi * a + (1-hi) * b) := by
  rcases le_total b a with increasing | decreasing
  · have lower := mul_le_mul_of_nonneg_right within.1 (sub_nonneg.mpr increasing)
    have upper := mul_le_mul_of_nonneg_right within.2 (sub_nonneg.mpr increasing)
    exact ⟨(min_le_left _ _).trans (by nlinarith only [lower]),
      (show p * a + (1-p) * b ≤ hi * a + (1-hi) * b by nlinarith only [upper]).trans (le_max_right _ _)⟩
  · have lower := mul_le_mul_of_nonpos_right within.2 (sub_nonpos.mpr decreasing)
    have upper := mul_le_mul_of_nonpos_right within.1 (sub_nonpos.mpr decreasing)
    exact ⟨(min_le_right _ _).trans (by nlinarith only [lower]),
      (show p * a + (1-p) * b ≤ lo * a + (1-lo) * b by nlinarith only [upper]).trans (le_max_left _ _)⟩

def mixtureBand (weights first second : ℚ × ℚ) : ℚ × ℚ :=
  (min (weights.1 * first.1 + (1-weights.1) * second.1)
      (weights.2 * first.1 + (1-weights.2) * second.1),
    max (weights.1 * first.2 + (1-weights.1) * second.2)
      (weights.2 * first.2 + (1-weights.2) * second.2))

theorem mixture_enclosed {weights first second : ℚ × ℚ} {weight a b : ℝ}
    (left : 0 ≤ weights.1) (right : weights.2 ≤ 1)
    (posterior : (weights.1 : ℝ) ≤ weight ∧ weight ≤ (weights.2 : ℝ))
    (one : (first.1 : ℝ) ≤ a ∧ a ≤ (first.2 : ℝ))
    (two : (second.1 : ℝ) ≤ b ∧ b ≤ (second.2 : ℝ)) :
    ((mixtureBand weights first second).1 : ℝ) ≤ weight * a + (1-weight) * b ∧
      weight * a + (1-weight) * b ≤ ((mixtureBand weights first second).2 : ℝ) := by
  have p0 : 0 ≤ weight := (by exact_mod_cast left : (0 : ℝ) ≤ weights.1).trans posterior.1
  have p1 : 0 ≤ 1-weight :=
    sub_nonneg.mpr (posterior.2.trans (by exact_mod_cast right))
  have lo := (mixture_extrema (first.1 : ℝ) (second.1 : ℝ) weight _ _ posterior).1
  have hi := (mixture_extrema (first.2 : ℝ) (second.2 : ℝ) weight _ _ posterior).2
  constructor
  · simpa only [mixtureBand,Rat.cast_min,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] using lo.trans
      (add_le_add (mul_le_mul_of_nonneg_left one.1 p0) (mul_le_mul_of_nonneg_left two.1 p1))
  · simpa only [mixtureBand,Rat.cast_max,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] using
      (add_le_add (mul_le_mul_of_nonneg_left one.2 p0) (mul_le_mul_of_nonneg_left two.2 p1)).trans hi

theorem forcedTerminal_from_diffusion {m : SciCert.E2EDiffusionMean.Model} {p : Packet}
    {reg : Registration} {slow : Bool} {rate gain offset time point : ℚ}
    (conserved : SciCert.E2EDiffusionMean.ExactMean m point)
    (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time) :
    CoupledOutput m rate gain ((reservoirTransfer reg slow offset).transferReal (physicalOutput p)) time
      (fun value => value = forcedTerminal reg p slow rate (gain * point + offset) time) := by
  have sameDrive : (gain : ℝ) * (point : ℝ) +
      (reservoirTransfer reg slow offset).transferReal (physicalOutput p) =
      (reservoirTransfer reg slow (gain * point + offset)).transferReal (physicalOutput p) := by
    simp only [reservoirTransfer,Registration.transferReal,Rat.cast_add,Rat.cast_mul]
    ring
  unfold forcedTerminal
  rw [← sameDrive]
  exact terminalValueReal_from_diffusion conserved ratePositive timeNonnegative

#print axioms forcedTerminal_enclosed
#print axioms forcedTerminal_enclosed_in_cell
#print axioms forcedTerminal_from_diffusion
#print axioms mixture_enclosed

end SciCert.Dynamics.FEMReservoirSampling
