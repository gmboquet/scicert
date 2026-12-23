import SciCert.UQ.CoupledGuardedOriginals

namespace SciCert.UQ.CoupledGuardedEpochAge

open SciCert.Statistics
open AffineFeasibility (Fits)
open AffineProjection (Interval)
open CoupledHistoryOriginals (World)
open CoupledGuardedOriginals (priorForm prior_form_exact)
open ProxyCalibration (inside)

private def useBox {n} (w : World n) : Bool :=
  w.restrictions.isEmpty || w.targetProbe.age.coefficients.all (· == 0)

/-- Both the original coordinate box and the range used for acquisition
are part of the result. A nonconstant clock with a restricted prior needs
the original inequality system's endpoint certificates. -/
def check {n} (w : World n) (box ages : Interval) (basis : String)
    (tree : Option CalibratedProjection.Tree) : Bool :=
  decide (box = w.targetProbe.age.range n w.box ∧ ages.1 ≤ ages.2) &&
    match tree with
    | none => decide (basis = "coordinate-box" ∧ useBox w = true ∧ ages = box)
    | some cert => decide (basis = "constrained-prior" ∧ useBox w = false ∧
        priorForm w w.targetProbe.age cert = some [ages])

theorem exact_of_projected {n} (w : World n) (box ages : Interval) (tree : CalibratedProjection.Tree)
    (ok : check w box ages "constrained-prior" (some tree) = true) (y : ℝ) :
    inside ages y ↔ ∃ z, Fits n w.prior z ∧ w.targetProbe.age.value z = y := by
  obtain ⟨_, proof⟩ := Bool.and_eq_true_iff.mp ok
  exact prior_form_exact w w.targetProbe.age tree ages (of_decide_eq_true proof).2.2 y

theorem sound {n} (w : World n) (box ages : Interval) (basis : String) (tree : Option CalibratedProjection.Tree)
    (ok : check w box ages basis tree = true) (z : Fin n → ℝ) (hz : Fits n w.prior z) :
    inside ages (w.targetProbe.age.value z) := by
  cases tree with
  | none =>
    obtain ⟨registered, mode⟩ := Bool.and_eq_true_iff.mp ok
    have hbox : box = w.targetProbe.age.range n w.box := (of_decide_eq_true registered).1
    have hage : ages = box := (of_decide_eq_true mode).2.2
    rw [hage,hbox]
    exact ContinuousForwardOriginals.affine_age_bounds w.targetProbe.age w.box z (w.in_box z hz)
  | some cert =>
    obtain ⟨_, mode⟩ := Bool.and_eq_true_iff.mp ok
    have proof : priorForm w w.targetProbe.age cert = some [ages] := (of_decide_eq_true mode).2.2
    exact (prior_form_exact w w.targetProbe.age cert ages proof _).mpr ⟨z,hz,rfl⟩

#print axioms exact_of_projected
#print axioms sound
end SciCert.UQ.CoupledGuardedEpochAge
