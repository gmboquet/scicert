import SciCert.Dynamics.FEMForcingTransfer
import SciCert.Statistics.BoundedIID

/-! Concrete mixed Poisson problem and a conditional error test.
The continuum enclosure below concerns the two-cell trial. The probability
theorem has explicit sampling and numerical premises. Neither proof reads
a file or authenticates an observation. -/
namespace Examples.DiffusionValidation
open SciCert.FEM
open SciCert.FEM.AnisotropicSource
open SciCert.Statistics.BoundedIID

def squareMesh : Mesh where
  vertices := [⟨0,0⟩, ⟨1,0⟩, ⟨0,1⟩, ⟨1,1⟩]
  elements := [⟨0,1,2⟩, ⟨1,3,2⟩]
  materials := [.constant ⟨1,0,0,1⟩, .constant ⟨1,0,0,1⟩]
  shapeRegularity := 2
  boundaries := [⟨0,1,.dirichlet⟩, ⟨1,3,.neumann⟩, ⟨2,3,.neumann⟩, ⟨0,2,.dirichlet⟩]

def field : Flux := ⟨⟨1/2,1/2⟩,-1/2⟩

def packet : Packet where
  model := ⟨squareMesh, [1,1], [0,0,0,1/6], [⟨0,0⟩,⟨1,0⟩,⟨2,0⟩]⟩
  flux := [field, field]
  energyRadius := 3/8
  qoi := some ⟨0,[⟨1,0⟩,⟨0,1/2⟩],4/5,3/10⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem balance : E2ETwoCellBalance.Conditions packet := by decide +kernel
theorem gradients : MixedSquareP1.GradientConditions packet := by decide +kernel
theorem finiteChecks : FiniteValid packet := by decide +kernel
theorem residual : residualSquared packet = 5/36 := by decide +kernel

theorem energy : MixedSquareP1.EnergyEnclosure packet :=
  MixedSquareP1.energy_enclosure packet balance gradients finiteChecks (by decide +kernel)

/-- This is an interval for the continuous weak solution's output. -/
theorem output : MixedSquareQoI.Enclosure packet (-31/120) (41/120) :=
  MixedSquareQoI.continuous_qoi_enclosure packet gradients finiteChecks energy (by decide +kernel)

open SciCert.Dynamics.FEMForcingTransfer
open SciCert.Dynamics.ForcedMultirateHistory

/-- A separate time integrator must cover every allowed forcing at every stage. -/
theorem coupled (law : Registration) (history : History) (result : Result)
    (stages : history.ContinuousEnclosure result)
    (transfer : TransferConditions law packet history (-31/120) (41/120)) :
    CoupledEnclosure law packet history result :=
  couple output stages transfer

def protocol : Parameters := ⟨128, 0, 1, 1/100, 1/8, 27/200, 1/20, 6⟩

theorem validProtocol : Valid protocol := by decide +kernel

/-- A uniform bound on the sensor prediction transfers to absolute loss. -/
theorem loss_stability (x y reading : ℝ) (bound : |x - y| ≤ 1/100) :
    abs (|x - reading| - |y - reading|) ≤ 1/100 := by
  apply le_trans (abs_abs_sub_abs_le_abs_sub (x - reading) (y - reading))
  simpa only [sub_sub_sub_cancel_right] using bound

theorem lossCoverage : Coverage protocol := coverage protocol validProtocol

#print axioms output
#print axioms coupled
#print axioms loss_stability
#print axioms lossCoverage

end Examples.DiffusionValidation
