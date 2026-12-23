import SciCert.Scientific.CompartmentOriginals
import SciCert.Scientific.NetworkMemoryBound

/-! Bind original named partition, target, shape, rational data and precision
limits to the uniform finite-memory theorem. The undeleted compartment vector
retains the order in the original model and forcing schedule. -/
namespace SciCert.NetworkMemoryOriginals
open SciCert.CompartmentOriginals

structure Scope where
  dimension : Nat
  retained : List Nat
  hidden : List Nat
  target : Nat
  memory : Nat
  knots : Nat
  inputWidth : Nat
  dimensionLimit : Nat
  inputLimit : Nat
  arithmeticLimit : Nat

def width (q : Rat) : Nat := max (q.num.natAbs.log2 + 1) (q.den.log2 + 1)

def inputWidth (s : Selection) : Nat :=
  let d := s.domain
  let values := [s.tolerance, d.start, d.finish, d.step, d.cap] ++ d.transition.flatten ++
    (d.initial ++ d.stages.flatMap (·.bounds)).flatMap (fun p => [p.1, p.2])
  values.foldl (fun acc q => max acc (width q)) 0

def Matches (p : Scope) (s : Selection) (bound : Rat) : Prop :=
  p.dimension = s.domain.initial.length ∧ p.retained = s.retained ∧ p.target = s.target ∧
  p.hidden = (List.range p.dimension).filter (fun i => !s.retained.contains i) ∧
  p.memory = s.memory ∧ p.knots = s.domain.schedule.length + 1 ∧ p.inputWidth = inputWidth s ∧
  p.dimension ≤ p.dimensionLimit ∧ p.inputWidth ≤ p.inputLimit ∧ width bound ≤ p.arithmeticLimit

instance (p : Scope) (s : Selection) (bound : Rat) : Decidable (Matches p s bound) := by
  unfold Matches; infer_instance

def OriginalBound (source request model forcing : List UInt8) (binding m f : String) (p : Scope) (bound : Rat) : Prop :=
  ∃ s, decodeSelected source request model forcing binding m f = some s ∧
    Matches p s bound ∧ s.domain.Inhabited ∧ 0 ≤ bound ∧ bound ≤ s.tolerance ∧
    NetworkMemoryBound.UniformBound s.domain s.retained s.target s.memory bound ∧
    NetworkMemoryBound.OriginalTrajectoryBound s.domain s.retained s.target s.memory bound

def accepted (source request model forcing : List UInt8) (binding m f : String) (p : Scope) (bound : Rat) : Bool :=
  match decodeSelected source request model forcing binding m f with
  | none => false
  | some s => decide (Matches p s bound) && CompartmentTrajectory.check s.domain &&
      decide (0 ≤ bound) && decide (bound ≤ s.tolerance) &&
      NetworkMemoryBound.check s.domain s.retained s.target s.memory bound

theorem original_uniform_error {source request model forcing binding m f p bound}
    (h : accepted source request model forcing binding m f p bound = true) :
    OriginalBound source request model forcing binding m f p bound := by
  unfold accepted at h
  split at h
  · contradiction
  · rename_i s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨s, hs, h.1.1.1.1, CompartmentTrajectory.checked_inhabited _ h.1.1.1.2,
      h.1.1.2, h.1.2, NetworkMemoryBound.checked_uniform _ _ _ _ _ h.2,
      NetworkMemoryBound.checked_original_trajectory _ _ _ _ _ h.2⟩

#print axioms original_uniform_error
end SciCert.NetworkMemoryOriginals
