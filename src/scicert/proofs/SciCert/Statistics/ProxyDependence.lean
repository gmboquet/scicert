import SciCert.Statistics.Risk
import SciCert.Statistics.UniformUnit

/-! The bounded synthetic proxy-dependence reference has two shared bad events.
The two site-A archive records denote the same event and therefore consume one
risk allocation. No independence or product-of-marginals rule is used. -/
namespace SciCert.Statistics.ProxyDependence
open MeasureTheory
open scoped unitInterval

/-- The shared site-A archive/chronology/calibration failure event. -/
def siteABad : Set I := {u | (u : ℝ) ≤ 1 / 20}

/-- The distinct site-B failure event. -/
def siteBBad : Set I := {u | (u : ℝ) ≤ 1 / 10}

theorem measurable_bad : MeasurableSet (siteABad ∪ siteBBad) :=
  (measurableSet_le measurable_subtype_coe measurable_const).union
    (measurableSet_le measurable_subtype_coe measurable_const)

theorem siteA_mass : UniformUnit.law.real siteABad = 1 / 20 := by
  exact UniformUnit.threshold_mass (1 / 20) (by norm_num) (by norm_num)

theorem siteB_mass : UniformUnit.law.real siteBBad = 1 / 10 := by
  exact UniformUnit.threshold_mass (1 / 10) (by norm_num) (by norm_num)

/-- Duplicate-free union bound: site A occurs once even though two archive
records expose it. Arbitrary dependence between site A and site B is retained. -/
theorem union_risk : UniformUnit.law.real (siteABad ∪ siteBBad) ≤ 3 / 20 := by
  let siteA : Risk.Bound UniformUnit.law siteABad (1 / 20 : ℝ) :=
    ⟨le_of_eq siteA_mass⟩
  let siteB : Risk.Bound UniformUnit.law siteBBad (1 / 10 : ℝ) :=
    ⟨le_of_eq siteB_mass⟩
  have bound := (Risk.union UniformUnit.law siteA siteB).bound
  norm_num at bound
  exact bound

/-- The coverage claim is exactly the complement of the duplicate-free union
risk, not a product of per-record or per-site marginal coverages. -/
theorem coverage_complement :
    17 / 20 ≤ UniformUnit.law.real (siteABad ∪ siteBBad)ᶜ := by
  have partition := measureReal_add_measureReal_compl
    (μ := UniformUnit.law) measurable_bad
  rw [measureReal_univ_eq_one] at partition
  linarith [union_risk]

#print axioms siteA_mass
#print axioms siteB_mass
#print axioms union_risk
#print axioms coverage_complement
end SciCert.Statistics.ProxyDependence
