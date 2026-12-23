import SciCert.Scientific.UnitScales
import SciCert.EventBounds

namespace SciCert.Scientific.UnitScale
open Dimensions MeasureTheory
open scoped BigOperators
noncomputable section

structure Claim where
  bases : Exponents
  dimension : Exponents
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Witness where
  degree : Nat
  powers : Fin 7 → Int
  deriving DecidableEq

def Witness.product (w : Witness) (bases : Exponents) : ℚ := ∏ i : Fin 7,(bases i)^(w.powers i)

def Claim.Valid (c : Claim) (w : Witness) : Prop :=
  (∀ i,0<c.bases i) ∧ 0<w.degree ∧ (∀ i,(w.degree : ℚ)*c.dimension i=(w.powers i : ℚ)) ∧
  0≤c.lower ∧ 0≤c.upper ∧ c.lower^w.degree≤w.product c.bases ∧ w.product c.bases≤c.upper^w.degree
instance (c : Claim) (w : Witness) : Decidable (c.Valid w) := by unfold Claim.Valid;infer_instance

/-- The real scale depends only on the declared dimension and unit bases,
independently of witnesses, requested enclosures and displayed radii. -/
def Claim.scale (c : Claim) : ℝ := ∏ i : Fin 7,(c.bases i : ℝ)^((c.dimension i : ℚ) : ℝ)

def Claim.denotation (c : Claim) : Prop :=
  (∀ i,0<c.bases i) ∧ (c.lower : ℝ)≤c.scale ∧ c.scale≤(c.upper : ℝ)

theorem Claim.sound (c : Claim) (w : Witness) (valid : c.Valid w) : c.denotation := by
  rcases valid with ⟨positive,degree,powers,lo,hi,lower,upper⟩
  let units : UnitScales.RationalSystem := ⟨c.bases,positive⟩
  let root : UnitScales.RootWitness c.dimension := ⟨w.degree,degree,w.powers,powers⟩
  let certificate : UnitScales.BoundCertificate units c.dimension := ⟨root,c.lower,c.upper,lo,hi,lower,upper⟩
  exact ⟨positive,certificate.sound⟩

theorem Claim.scale_positive (c : Claim) (proof : c.denotation) : 0<c.scale :=
  Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (by exact_mod_cast proof.1 i) _)

theorem Claim.radius_bound (c : Claim) (proof : c.denotation)
    (value referenceRadius radius : ℝ) (nonnegative : 0≤radius)
    (budget : referenceRadius≤(c.lower : ℝ)*radius) (bound : value≤referenceRadius) :
    value/c.scale≤radius := by
  apply (div_le_iff₀ (c.scale_positive proof)).mpr
  exact bound.trans (budget.trans (by nlinarith [proof.2.1]))

theorem Claim.interval_inclusion (c : Claim) (proof : c.denotation)
    (center mean referenceRadius radius : ℝ) (nonnegative : 0≤radius)
    (budget : referenceRadius≤(c.lower : ℝ)*radius)
    (inside : center-referenceRadius≤mean ∧ mean≤center+referenceRadius) :
    center/c.scale-radius≤mean/c.scale ∧ mean/c.scale≤center/c.scale+radius := by
  have error : |mean-center|≤referenceRadius := abs_le.mpr ⟨by linarith [inside.1],by linarith [inside.2]⟩
  have divided : |mean/c.scale-center/c.scale|≤radius := by
    rw [← sub_div,abs_div,abs_of_pos (c.scale_positive proof)]
    exact c.radius_bound proof _ _ _ nonnegative budget error
  have endpoints := abs_le.mp divided
  constructor <;> linarith [endpoints.1,endpoints.2]

theorem Claim.coverage_transport (c : Claim) (proof : c.denotation)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (center : Ω → ℝ) (mean referenceRadius radius risk : ℝ) (nonnegative : 0≤radius)
    (budget : referenceRadius≤(c.lower : ℝ)*radius)
    (coverage : μ.real {ω | ¬ (center ω-referenceRadius≤mean ∧ mean≤center ω+referenceRadius)}≤risk) :
    μ.real {ω | ¬ (center ω/c.scale-radius≤mean/c.scale ∧ mean/c.scale≤center ω/c.scale+radius)}≤risk := by
  have inclusion : {ω | ¬ (center ω/c.scale-radius≤mean/c.scale ∧ mean/c.scale≤center ω/c.scale+radius)} ⊆
      {ω | ¬ (center ω-referenceRadius≤mean ∧ mean≤center ω+referenceRadius)} := by
    intro ω outside inside
    exact outside (c.interval_inclusion proof _ _ _ _ nonnegative budget inside)
  exact (measureReal_mono inclusion).trans coverage

#print axioms Claim.sound
#print axioms Claim.scale_positive
#print axioms Claim.radius_bound
#print axioms Claim.interval_inclusion
#print axioms Claim.coverage_transport
end
end SciCert.Scientific.UnitScale
