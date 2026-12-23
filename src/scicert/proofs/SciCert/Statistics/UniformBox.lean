import SciCert.Statistics.AffineMean
import SciCert.Statistics.ParameterBox
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Probability.Independence.Basic

/-! A concrete continuous input law, rather than an uninterpreted law name.
Each normalized coefficient is the affine image of an independent U[0,1].
Singleton intervals become constant coordinates; no division by box volume is
used. The target depends only on the exact model and this law. -/
namespace SciCert.Statistics.UniformBox
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory SciCert.General

instance (m : AffineFamily.Model) : MeasurableSpace m.Input :=
  inferInstanceAs (MeasurableSpace {θ : AffineFamily.Coefficient m → ℝ // m.InBox θ})

abbrev Noise (m : AffineFamily.Model) := AffineFamily.Coefficient m → I

/-- Shared normalized Lebesgue law; the alias preserves the old public name. -/
noncomputable abbrev unitLaw : Measure I := UniformUnit.law

def box (m : AffineFamily.Model) : ParameterBox.Box m.rhs.length := ⟨m.lower,m.upper⟩
def ordered (m : AffineFamily.Model) (valid : m.Valid) : (box m).Ordered := valid.2.2.2.2.2.1

noncomputable def noiseLaw (m : AffineFamily.Model) : Measure (Noise m) := ParameterBox.noiseLaw m.rhs.length
instance (m : AffineFamily.Model) : IsProbabilityMeasure (noiseLaw m) := by unfold noiseLaw;infer_instance

def input (m : AffineFamily.Model) (valid : m.Valid) (u : Noise m) : m.Input :=
  (box m).input (ordered m valid) u

theorem measurable_input (m : AffineFamily.Model) (valid : m.Valid) :
    Measurable (input m valid) := (box m).measurable_input (ordered m valid)

noncomputable def law (m : AffineFamily.Model) (valid : m.Valid) : Measure m.Input := (box m).law (ordered m valid)
instance (m : AffineFamily.Model) (valid : m.Valid) : IsProbabilityMeasure (law m valid) := (box m).law_probability (ordered m valid)

theorem law_nonzero (m : AffineFamily.Model) (valid : m.Valid) : law m valid ≠ 0 := IsProbabilityMeasure.ne_zero _

theorem input_fixed_coordinate (m : AffineFamily.Model) (valid : m.Valid)
    (k : AffineFamily.Coefficient m) (fixed : m.lower k = m.upper k) (u : Noise m) :
    (input m valid u).val k = (m.lower k : ℝ) := (box m).input_fixed_coordinate (ordered m valid) k fixed u

theorem law_independent (m : AffineFamily.Model) (first second : m.Valid) : law m first = law m second := rfl

theorem shared_noise_law (m : AffineFamily.Model) : noiseLaw m=ParameterBox.noiseLaw m.rhs.length := rfl

theorem shared_law (m : AffineFamily.Model) (valid : m.Valid) : law m valid=(box m).law (ordered m valid) := rfl

noncomputable def basisSolution (m : AffineFamily.Model) (defined : m.Defined)
    (k : AffineFamily.Coefficient m) : AffineFamily.Row m → ℝ :=
  Classical.choose (defined (Pi.single k 1))

theorem basisSolution_spec (m : AffineFamily.Model) (defined : m.Defined)
    (k : AffineFamily.Coefficient m) :
    SciCert.MatrixBounds.linearMap m.A (basisSolution m defined k) = m.b k := by
  have h := (Classical.choose_spec (defined (Pi.single k 1))).1
  simpa [basisSolution, AffineFamily.Model.solution, AffineFamily.Model.rhsAt] using h

theorem value_eq_sum (m : AffineFamily.Model) (defined : m.Defined) (θ : m.Input) :
    m.value defined θ = ∑ k, θ.val k • basisSolution m defined k := by
  apply ((Classical.choose_spec (defined θ.val)).2 _ ?_).symm
  change SciCert.MatrixBounds.linearMap m.A _ = _
  simp only [map_sum, map_smul, basisSolution_spec, AffineFamily.Model.rhsAt]

theorem measurable_output (m : AffineFamily.Model) (defined : m.Defined) :
    Measurable (fun θ : m.Input => (m.output defined θ).value) := by
  simp only [AffineFamily.Model.output, AffineFamily.Model.qoiAt, value_eq_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply measurable_const.add
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_pi_apply k).comp measurable_subtype_coe).mul_const _

theorem output_integrable (m : AffineFamily.Model) (defined : m.Defined)
    (μ : Measure m.Input) [IsFiniteMeasure μ] :
    Integrable (fun θ => (m.output defined θ).value) μ := by
  have coords : ∀ k, Integrable (fun θ : m.Input => θ.val k) μ := fun k => (box m).coordinate_integrable μ k
  simp only [AffineFamily.Model.output, AffineFamily.Model.qoiAt, value_eq_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply (integrable_const _).add
  apply integrable_finset_sum
  intro i _
  apply Integrable.const_mul
  apply integrable_finset_sum
  intro k _
  exact (coords k).mul_const _

noncomputable def mean (m : AffineFamily.Model) (valid : m.Valid) (defined : m.Defined) :
    SciCert.Scientific.Measures.Value m.outputType ℝ :=
  ⟨∫ θ, (m.output defined θ).value ∂law m valid⟩

theorem mean_independent (m : AffineFamily.Model) (v₁ v₂ : m.Valid)
    (d₁ d₂ : m.Defined) : mean m v₁ d₁ = mean m v₂ d₂ := by
  congr 1

noncomputable def samples (m : AffineFamily.Model) (valid : m.Valid) (n : Nat) :
    Measure (Fin n → m.Input) := (box m).samples (ordered m valid) n

instance (m : AffineFamily.Model) (valid : m.Valid) (n : Nat) :
    IsProbabilityMeasure (samples m valid n) := (box m).samples_probability (ordered m valid) n

theorem independent_outputs (m : AffineFamily.Model) (valid : m.Valid)
    (defined : m.Defined) (n : Nat) :
    iIndepFun (fun i (ω : Fin n → m.Input) => (m.output defined (ω i)).value)
      (samples m valid n) :=
  (box m).independent_outputs (ordered m valid) n _ (measurable_output m defined)

theorem sample_expectation (m : AffineFamily.Model) (valid : m.Valid)
    (defined : m.Defined) (n : Nat) (i : Fin n) :
    (∫ ω, (m.output defined (ω i)).value ∂samples m valid n) =
      (mean m valid defined).value := by
  exact (box m).sample_expectation (ordered m valid) n _ (measurable_output m defined) i

structure Claim where
  base : AffineMean.Claim
  deriving DecidableEq

/-- All mathematical sampling premises are discharged by a concrete product
law. This does not assert that an external acquisition follows that law. -/
def Claim.denotation (c : Claim) : Prop :=
  ∃ (valid : c.base.family.model.Valid) (defined : c.base.family.model.Defined),
    (samples c.base.family.model valid c.base.statistics.count).real
      {ω | ¬ ((∑ i, (c.base.family.report (ω i)).value) / (c.base.statistics.count : ℝ) -
        (c.base.statistics.totalRadius : ℝ) ≤ (mean c.base.family.model valid defined).value ∧
        (mean c.base.family.model valid defined).value ≤
        (∑ i, (c.base.family.report (ω i)).value) / (c.base.statistics.count : ℝ) +
        (c.base.statistics.totalRadius : ℝ))} ≤ (c.base.statistics.risk : ℝ)

theorem compose (c : Claim) (valid : c.base.family.model.Valid)
    (coverage : c.base.denotation) : c.denotation := by
  obtain ⟨defined, coverage⟩ := coverage
  refine ⟨valid, defined, ?_⟩
  apply coverage (samples c.base.family.model valid c.base.statistics.count)
    (fun i ω => ω i) (mean c.base.family.model valid defined)
  · exact independent_outputs _ valid defined _
  · intro i
    exact ((measurable_output _ defined).comp (measurable_pi_apply i)).aemeasurable
  · exact sample_expectation _ valid defined _

#print axioms compose
#print axioms mean_independent
#print axioms output_integrable
#print axioms law_nonzero
#print axioms measurable_input
#print axioms input_fixed_coordinate
#print axioms law_independent
#print axioms basisSolution_spec
#print axioms value_eq_sum
#print axioms measurable_output
#print axioms independent_outputs
#print axioms sample_expectation
end SciCert.Statistics.UniformBox

#print axioms SciCert.Statistics.UniformBox.shared_noise_law
#print axioms SciCert.Statistics.UniformBox.shared_law
