import SciCert.UQ.CoupledJointPredictionLaw
import SciCert.UQ.SharedTriangularReadingLaw

/-! One shared standardized error gives a joint law for any registered vector of
triangular instruments. All its marginals have the original instrument widths. -/
namespace SciCert.UQ.CoupledJointPredictionWitness

open Set MeasureTheory
open CalibratedForecastInstruments (Instrument)
open CoupledJointPredictionLaw (Sample Coupling rectangle)
open TriangularReadingPrediction (noise)

noncomputable section

private def widthFor : List Instrument → String → ℝ
  | [], _ => 0
  | q :: qs, name => if q.name = name then q.width else widthFor qs name

private theorem widthFor_mem {qs : List Instrument} (names : (qs.map Instrument.name).Nodup)
    (q : Instrument) (hq : q ∈ qs) : widthFor qs q.name = (q.width : ℝ) := by
  induction qs with
  | nil => simp at hq
  | cons head tail ih =>
    rw [List.map_cons,List.nodup_cons] at names
    rcases List.mem_cons.mp hq with eq | member
    · subst q
      simp [widthFor]
    · have distinct : head.name ≠ q.name := by
        intro eq
        apply names.1
        simpa only [eq] using List.mem_map_of_mem (f := Instrument.name) member
      simpa [widthFor,distinct] using ih names.2 member

theorem jointSet_measurable {Z : Type*} [MeasurableSpace Z] (qs : List Instrument)
    (centers : String → Z → ℝ) (hcenters : ∀ q ∈ qs, Measurable (centers q.name)) :
    MeasurableSet {p : Z × Sample | p.2 ∈ rectangle (fun k => centers k p.1) qs} := by
  induction qs with
  | nil => exact MeasurableSet.univ
  | cons q rest ih =>
    have reading : Measurable (fun p : Z × Sample => centers q.name p.1 + p.2 q.name) :=
      ((hcenters q (by simp)).comp measurable_fst).add ((measurable_pi_apply q.name).comp measurable_snd)
    have hit : MeasurableSet ((fun p : Z × Sample => centers q.name p.1 + p.2 q.name) ⁻¹'
        Icc (q.interval.1 : ℝ) (q.interval.2 : ℝ)) := measurableSet_Icc.preimage reading
    exact hit.inter (ih fun r hr => hcenters r (List.mem_cons_of_mem _ hr))

/-- A sample from a single width-one triangular distribution is multiplied by
each instrument's registered width. The fitted history only changes its center. -/
def commonNoiseCoupling {Z : Type*} [MeasurableSpace Z] (qs : List Instrument)
    (centers : String → Z → ℝ) (hwidth : ∀ q ∈ qs, 0 < q.width)
    (hnames : (qs.map Instrument.name).Nodup) (hcenters : ∀ q ∈ qs, Measurable (centers q.name)) :
    Coupling qs centers := by
  let draw : ℝ → Sample := fun u name => widthFor qs name * u
  have measured : Measurable draw :=
    measurable_pi_lambda _ (fun _ => measurable_const.mul measurable_id)
  let μ := Measure.map draw (noise 1)
  letI : IsProbabilityMeasure (noise 1) := TriangularReadingPrediction.noise_probability (by norm_num)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measured.aemeasurable
  refine { law := fun _ => μ, law_measurable := measurable_const, normalized := fun _ => inferInstance,
           marginal := ?_, measured := ?_ }
  · intro _ q member
    change Measure.map (fun e : Sample => e q.name) (Measure.map draw (noise 1)) = noise q.width
    rw [Measure.map_map (measurable_pi_apply q.name) measured]
    change Measure.map (fun u : ℝ => widthFor qs q.name * u) (noise 1) = noise q.width
    rw [widthFor_mem hnames q member]
    exact SharedTriangularReadingLaw.scaled_noise (by exact_mod_cast hwidth q member)
  · exact (measurable_measure_prodMk_left (ν := μ) (jointSet_measurable qs centers hcenters)).ennreal_toReal

#print axioms commonNoiseCoupling

end
end SciCert.UQ.CoupledJointPredictionWitness
