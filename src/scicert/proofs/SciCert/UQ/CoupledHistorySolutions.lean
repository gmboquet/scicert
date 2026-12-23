import SciCert.UQ.CoupledHistoryExistence
import SciCert.UQ.CoupledHistoryUniqueness
import SciCert.UQ.CoupledHistoryOriginals

namespace SciCert.UQ.CoupledHistoryOriginals

/-- The original law and one choice of the shared nuisance coordinates determine
one state history on the registered physical interval, including for nonzero defect. -/
theorem World.unique_physical_history {n} (w : World n)
    (horizon : (w.steps : ℚ) * w.h = w.finish - w.start) (z : Fin n → ℝ) :
    ∃ Y : ℝ → Fin w.states.length → ℝ, w.law.Equation ((w.finish - w.start : ℚ) : ℝ) z Y ∧
      ∀ other, w.law.Equation ((w.finish - w.start : ℚ) : ℝ) z other →
        Set.EqOn Y other (Set.Icc 0 ((w.finish - w.start : ℚ) : ℝ)) := by
  have timeEq : (w.steps : ℝ) * w.h = ((w.finish - w.start : ℚ) : ℝ) := by exact_mod_cast horizon
  rw [← timeEq]
  obtain ⟨Y, original⟩ := w.law.exists_equation ((w.steps : ℝ) * w.h) z
  refine ⟨Y, original, ?_⟩
  intro other h
  exact w.law.physical_unique w.h w.steps z Y other w.positiveStep w.targetProbe.stable
    ((w.law.physical_iff_equation w.h w.steps z Y w.positiveStep).mpr original)
    ((w.law.physical_iff_equation w.h w.steps z other w.positiveStep).mpr h)

#print axioms World.unique_physical_history
end SciCert.UQ.CoupledHistoryOriginals
