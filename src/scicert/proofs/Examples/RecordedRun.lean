import SciCert.RecordedRun

open scoped BigOperators

namespace Examples.RecordedRun

def entry : SciCert.RecordedRun.Entry := ⟨0,false,0,0,false,0,0⟩
def blocks (_ : Fin 1) : SciCert.RecordedRun.Block := ⟨1,entry⟩

lemma count : (∑ i : Fin 1, (blocks i).count) = 1 := by decide +kernel
lemma valid : ∀ i : Fin 1, SciCert.RecordedRun.Valid 1 0 1 0 (blocks i).entry := by
  intro i
  simp [SciCert.RecordedRun.Valid,blocks,entry,SciCert.Bernoulli.output]

noncomputable def trace : SciCert.Procedure.Trace 1 1 ((0:ℚ):ℝ) :=
  SciCert.RecordedRun.trace blocks count 1 0 1 0 valid
noncomputable def data : Fin 1 → Bool := SciCert.RecordedRun.observed blocks count

/-- A correct arithmetic report can still miss a fixed model mean. -/
lemma endpoints : SciCert.Procedure.intervalLower trace 0 (1/10) data = -(1/10:ℝ) ∧
    SciCert.Procedure.intervalUpper trace 1 (1/10) data = (1/10:ℝ) := by
  have h := SciCert.RecordedRun.report_interval blocks count 1 0 1 0 (1/10) valid
  constructor
  · simpa [blocks,entry,trace,data] using h.1
  · simpa [blocks,entry,trace,data] using h.2

end Examples.RecordedRun
