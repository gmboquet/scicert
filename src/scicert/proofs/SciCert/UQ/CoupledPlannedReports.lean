import SciCert.UQ.CoupledCensoredReports

/-! The original fit supports a forecast and two hypothetical target updates.
Each question uses its own evidence band as the normalization gate. -/
namespace SciCert.UQ.CoupledPlannedReports

open CalibratedPredictiveMeasure (Masses)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals)
open CoupledCensoredReports (Rows rowMasses)
open CalibratedPosteriorMixture (Prior)

inductive Question where
  | forecast
  | targetInside
  | targetOutside
  deriving DecidableEq

def masses (inside outside : Rows) (q : Question) (row : WorldIntegrals) : Masses :=
  match q with
  | .forecast => ⟨row.integral.masses.evidence, (rowMasses inside row).evidence, (rowMasses outside row).evidence⟩
  | .targetInside => rowMasses inside row
  | .targetOutside => rowMasses outside row

abbrev scenario (s : Reconstruction) (inside outside : Rows) (q : Question) :=
  CoupledCensoredReports.scenarioFor s (masses inside outside q)

abbrev report (s : Reconstruction) (inside outside : Rows) (q : Question) :=
  CoupledCensoredReports.reportFor s (masses inside outside q)

end SciCert.UQ.CoupledPlannedReports
