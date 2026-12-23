import SciCert.Scientific.CompartmentOriginals
import SciCert.Scientific.CompartmentErrorBound

/-! Bind the adopted reduced recurrence, its tolerance, and the full reference
to one decoded source, request, transfer matrix and forcing schedule. -/
namespace SciCert.CompartmentReductionOriginals
open SciCert.CompartmentOriginals

def OriginalBound (source request model forcing : List UInt8) (binding m f : String) (bound : Rat) : Prop :=
  ∃ s, decodeSelected source request model forcing binding m f = some s ∧
    s.retained = [s.target] ∧ s.domain.Inhabited ∧ 0 ≤ bound ∧ bound ≤ s.tolerance ∧
    CompartmentErrorBound.UniformBound s.domain s.target s.memory bound ∧
    CompartmentErrorBound.OriginalTrajectoryBound s.domain s.target s.memory bound

def accepted (source request model forcing : List UInt8) (binding m f : String) (bound : Rat) : Bool :=
  match decodeSelected source request model forcing binding m f with
  | none => false
  | some s =>
    s.retained == [s.target] && CompartmentTrajectory.check s.domain &&
    decide (0 ≤ bound) && decide (bound ≤ s.tolerance) &&
    CompartmentErrorBound.check s.domain s.target s.memory bound

theorem original_uniform_error {source request model forcing binding m f bound}
    (h : accepted source request model forcing binding m f bound = true) :
    OriginalBound source request model forcing binding m f bound := by
  unfold accepted at h
  split at h
  · contradiction
  · rename_i s hs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨s, hs, h.1.1.1.1, CompartmentTrajectory.checked_inhabited s.domain h.1.1.1.2,
      h.1.1.2, h.1.2, CompartmentErrorBound.checked_uniform _ _ _ _ h.2,
      CompartmentErrorBound.checked_original_trajectory _ _ _ _ h.2⟩

#print axioms original_uniform_error
end SciCert.CompartmentReductionOriginals
