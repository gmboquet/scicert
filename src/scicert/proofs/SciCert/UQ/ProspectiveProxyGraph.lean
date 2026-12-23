import SciCert.UQ.ProspectiveProxyOriginals

/-! Reading centers under the original registered transfer. Each stage passes
its output to the next stage. The calibration discrepancy and instrument
radius apply in the terminal output chart. -/
namespace SciCert.UQ.ProspectiveProxyGraph

open SciCert.Wire SciCert.Statistics
open ProspectiveProxyOriginals
open ProxyCalibration (Band)

def originalReadingPossible {n} (c : Case n) (y : ℝ) : Prop :=
  ∃ x v : ℝ, c.future.realizable true x ∧ c.curve.originalGraph x v ∧ |y - v| ≤ (c.error : ℝ)

def chainReadingPossible {n} (c : Case n) (stages : List ProxyCalibrationOriginals.ChainStage) (y : ℝ) : Prop :=
  ∃ x v : ℝ, c.future.realizable true x ∧ ProxyCalibrationOriginals.chainGraph stages x v ∧
    |y - v| ≤ (c.error : ℝ)

theorem chain_reading_iff {n} (c : Case n) (stages : List ProxyCalibrationOriginals.ChainStage)
    (registered : c.curve.chainStages = some stages) (y : ℝ) :
    chainReadingPossible c stages y ↔ originalReadingPossible c y := by
  have hg (x v : ℝ) : ProxyCalibrationOriginals.chainGraph stages x v ↔ c.curve.originalGraph x v :=
    (c.curve.chain_graph_iff stages registered x v).symm.trans (c.curve.graph_iff_original x v)
  constructor
  · rintro ⟨x,v,hx,hv,hy⟩
    exact ⟨x,v,hx,(hg x v).mp hv,hy⟩
  · rintro ⟨x,v,hx,hv,hy⟩
    exact ⟨x,v,hx,(hg x v).mpr hv,hy⟩

theorem original_reading_iff {n} (c : Case n) (y : ℝ) :
    originalReadingPossible c y ↔ c.readingPossible y := by
  constructor
  · rintro ⟨x,v,hx,graph,bound⟩
    obtain ⟨s,hs,inside,value⟩ := (c.curve.graph_iff_original x v).mpr graph
    exact ⟨x,hx,s,hs,inside,by simpa only [value] using bound⟩
  · rintro ⟨x,hx,s,hs,inside,bound⟩
    exact ⟨x,s.value x,hx,(c.curve.graph_iff_original x (s.value x)).mp ⟨s,hs,inside,rfl⟩,bound⟩

theorem original_forecast_domain {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (fit : c.projectInput tree = some inputs) (covered : coversDomain c.curve.knots inputs = true)
    (x : ℝ) (hx : c.future.realizable true x) : ∃ v, c.curve.originalGraph x v := by
  obtain ⟨s,hs,inside⟩ := forecast_domain c tree inputs fit covered x hx
  exact ⟨s.value x,(c.curve.graph_iff_original x (s.value x)).mp ⟨s,hs,inside,rfl⟩⟩

theorem original_reading_exact {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (fit : c.projectInput tree = some inputs) (kind : c.exact = true) (y : ℝ) :
    originalReadingPossible c y ↔ AffineProjection.covers y (c.projectReading inputs) :=
  (original_reading_iff c y).trans (reading_exact c tree inputs fit kind y)

theorem original_reading_enclosed {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (fit : c.projectInput tree = some inputs) (y : ℝ) :
    originalReadingPossible c y → AffineProjection.covers y (c.projectReading inputs) :=
  fun actual => reading_enclosed c tree inputs fit y ((original_reading_iff c y).mp actual)

theorem original_released_center_iff_target {n} (c : Case n) {reading : Value}
    {r : ReleasedReading c.instrumentRadius} {w : CalibratedHistoryOriginals.World n}
    (hr : c.readRelease reading = some r) (hw : c.withReading reading = some w) :
    originalReadingPossible c (r.center : ℝ) ↔ ∃ y, w.realizable true y :=
  (original_reading_iff c _).trans (released_center_iff_target c hr hw)

#print axioms chain_reading_iff
#print axioms original_reading_iff
#print axioms original_forecast_domain
#print axioms original_reading_exact
#print axioms original_reading_enclosed
#print axioms original_released_center_iff_target
end SciCert.UQ.ProspectiveProxyGraph
