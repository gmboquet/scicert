import SciCert.General.LinearSystem
import SciCert.Units
import SciCert.Scientific.Measures

/-! A continuous family of exact discrete models, independent of candidates.
Inputs are dimensionless normalized coefficients in a closed real box. A fixed
coefficient of an affine model is represented by a singleton interval [1,1].
Output scalars use the declared SI reference dimension; no affine unit change or
physical model adequacy is inferred. -/
namespace SciCert.General.AffineFamily
open scoped BigOperators
open SciCert.MatrixBounds LinearSystem

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Model where
  operator : CSR
  rhs : List (List ℚ)
  box : List Interval
  qoi : Affine
  outputType : SciCert.Scientific.Measures.Ty
  deriving DecidableEq

abbrev Row (m : Model) := Fin m.operator.n
abbrev Coefficient (m : Model) := Fin m.rhs.length
def Model.outputDimension (m : Model) := m.outputType.dimension
def Model.A (m : Model) (i j : Row m) : ℝ := (m.operator.entry i.val j.val : ℝ)
def Model.b (m : Model) (k : Coefficient m) (i : Row m) : ℝ :=
  (((m.rhs[k.val]?.getD [])[i.val]?.getD 0 : ℚ) : ℝ)
def Model.lower (m : Model) (k : Coefficient m) : ℚ := (m.box[k.val]?.getD ⟨0,0⟩).lower
def Model.upper (m : Model) (k : Coefficient m) : ℚ := (m.box[k.val]?.getD ⟨0,0⟩).upper
def Model.magnitude (m : Model) (k : Coefficient m) : ℚ := max |m.lower k| |m.upper k|
def Model.InBox (m : Model) (θ : Coefficient m → ℝ) : Prop :=
  ∀ k, (m.lower k : ℝ) ≤ θ k ∧ θ k ≤ (m.upper k : ℝ)
def Model.Input (m : Model) := {θ : Coefficient m → ℝ // m.InBox θ}
def Model.Valid (m : Model) : Prop :=
  m.operator.Valid ∧ 0 < m.rhs.length ∧ m.box.length = m.rhs.length ∧
  (∀ row ∈ m.rhs, row.length = m.operator.n) ∧ m.qoi.weights.length = m.operator.n ∧
  (∀ k : Coefficient m, m.lower k ≤ m.upper k) ∧ m.outputType.Valid
instance (m : Model) : Decidable m.Valid := by unfold Model.Valid; infer_instance

def Model.rhsAt (m : Model) (θ : Coefficient m → ℝ) : Row m → ℝ :=
  ∑ k, θ k • m.b k
def Model.solution (m : Model) (θ : Coefficient m → ℝ) (u : Row m → ℝ) : Prop :=
  linearMap m.A u = m.rhsAt θ
def Model.Defined (m : Model) : Prop := ∀ θ, ∃! u, m.solution θ u

noncomputable def Model.value (m : Model) (defined : m.Defined) (θ : m.Input) : Row m → ℝ :=
  Classical.choose (defined θ.val)
theorem Model.value_spec (m : Model) (defined : m.Defined) (θ : m.Input) :
    m.solution θ.val (m.value defined θ) := (Classical.choose_spec (defined θ.val)).1
theorem Model.value_independent (m : Model) (first second : m.Defined) (θ : m.Input) :
    m.value first θ = m.value second θ := by
  exact (Classical.choose_spec (first θ.val)).2 _ (m.value_spec second θ) |>.symm

def Model.qoiAt (m : Model) (u : Row m → ℝ) : ℝ :=
  (m.qoi.offset : ℝ) + ∑ i, ((m.qoi.weights[i.val]?.getD 0 : ℚ) : ℝ) * u i
noncomputable def Model.output (m : Model) (defined : m.Defined) (θ : m.Input) :
    SciCert.Scientific.Measures.Value m.outputType ℝ := ⟨m.qoiAt (m.value defined θ)⟩

theorem Model.output_independent (m : Model) (first second : m.Defined) (θ : m.Input) :
    m.output first θ = m.output second θ := by
  unfold Model.output
  rw [m.value_independent first second θ]

theorem Model.input_nonempty (m : Model) (valid : m.Valid) : Nonempty m.Input := by
  refine ⟨⟨fun k => (m.lower k : ℝ), fun k => ⟨le_rfl, ?_⟩⟩⟩
  change (m.lower k : ℝ) ≤ (m.upper k : ℝ)
  exact_mod_cast valid.2.2.2.2.2.1 k

structure Claim where
  model : Model
  candidates : List (List ℚ)
  radius : ℚ
  deriving DecidableEq

def Claim.Valid (c : Claim) : Prop :=
  c.model.Valid ∧ c.candidates.length = c.model.rhs.length ∧
  (∀ row ∈ c.candidates, row.length = c.model.operator.n) ∧ 0 ≤ c.radius
instance (c : Claim) : Decidable c.Valid := by unfold Claim.Valid; infer_instance
def Claim.v (c : Claim) (k : Coefficient c.model) (i : Row c.model) : ℝ :=
  (((c.candidates[k.val]?.getD [])[i.val]?.getD 0 : ℚ) : ℝ)
def Claim.prediction (c : Claim) (θ : Coefficient c.model → ℝ) : Row c.model → ℝ :=
  ∑ k, θ k • c.v k
def Claim.coefficient (c : Claim) (k : Coefficient c.model) : ℚ :=
  ∑ i : Row c.model, (c.model.qoi.weights[i.val]?.getD 0) *
    ((c.candidates[k.val]?.getD [])[i.val]?.getD 0)
def Claim.report (c : Claim) (θ : c.model.Input) : SciCert.Scientific.Measures.Value c.model.outputType ℝ :=
  ⟨(c.model.qoi.offset : ℝ) + ∑ k, θ.val k * (c.coefficient k : ℝ)⟩
def Claim.qoiRadius (c : Claim) : ℚ :=
  (∑ i : Row c.model, |c.model.qoi.weights[i.val]?.getD 0|) * c.radius
def Claim.reportLower (c : Claim) : ℚ :=
  c.model.qoi.offset + ∑ k : Coefficient c.model,
    min (c.model.lower k * c.coefficient k) (c.model.upper k * c.coefficient k)
def Claim.reportUpper (c : Claim) : ℚ :=
  c.model.qoi.offset + ∑ k : Coefficient c.model,
    max (c.model.lower k * c.coefficient k) (c.model.upper k * c.coefficient k)

def Claim.basis (c : Claim) (k : Coefficient c.model) (radius : ℚ) : LinearSystem.Claim :=
  ⟨⟨c.model.operator,c.model.rhs[k.val]?.getD [],c.candidates[k.val]?.getD [],none⟩,radius⟩

def Claim.denotation (c : Claim) : Prop := c.Valid ∧ c.model.Defined ∧
  ∀ θ : c.model.Input, ∀ u, c.model.solution θ.val u →
    ∀ i, |u i - c.prediction θ.val i| ≤ (c.radius : ℝ)

theorem injective_of_unique {n : Nat} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (unique : ∃! u, linearMap A u = b) : Function.Injective (linearMap A) := by
  obtain ⟨z,hz,unique⟩ := unique
  intro x y same
  have exact : linearMap A (x-y+z) = b := by
    rw [map_add, map_sub, same, sub_self, zero_add, hz]
  have equality := unique _ exact
  funext i
  have := congrFun equality i
  simp only [Pi.add_apply,Pi.sub_apply] at this
  linarith

theorem claim_sound (c : Claim) (valid : c.Valid) (radii : Coefficient c.model → ℚ)
    (_nonnegative : ∀ k, 0 ≤ radii k)
    (basis : ∀ k, (c.basis k (radii k)).denotation)
    (budget : (∑ k, c.model.magnitude k * radii k) ≤ c.radius) : c.denotation := by
  let u : Coefficient c.model → Row c.model → ℝ := fun k => Classical.choose (basis k).1
  have exact : ∀ k, linearMap c.model.A (u k) = c.model.b k := fun k =>
    (Classical.choose_spec (basis k).1).1
  have coordinates : ∀ k i, |u k i-c.v k i| ≤ (radii k : ℝ) := fun k =>
    ((basis k).2 _ (exact k)).1
  let first : Coefficient c.model := ⟨0,valid.1.2.1⟩
  have injective : Function.Injective (linearMap c.model.A) :=
    injective_of_unique _ _ (basis first).1
  have defined : c.model.Defined := by
    intro θ
    refine ⟨∑ k, θ k • u k, ?_, fun other h => injective (h.trans ?_)⟩
    · change linearMap c.model.A (∑ k, θ k • u k) = _
      simp only [map_sum,map_smul,exact,Model.rhsAt]
    · change c.model.rhsAt θ = linearMap c.model.A (∑ k, θ k • u k)
      simp only [map_sum,map_smul,exact,Model.rhsAt]
  refine ⟨valid,defined,?_⟩
  intro θ actual actual_exact i
  have equal : actual = ∑ k, θ.val k • u k := by
    apply injective
    rw [actual_exact]
    simp only [map_sum,map_smul,exact,Model.rhsAt]
  rw [equal]
  have magnitudes : ∀ k, |θ.val k| ≤ (c.model.magnitude k : ℝ) := by
    intro k
    apply abs_le.mpr
    have lower : -(c.model.magnitude k : ℝ) ≤ (c.model.lower k : ℝ) := by
      have h : |c.model.lower k| ≤ c.model.magnitude k := le_max_left _ _
      have real : -(c.model.lower k : ℝ) ≤ (c.model.magnitude k : ℝ) := by
        exact_mod_cast (neg_le_abs (c.model.lower k)).trans h
      linarith
    have upper : (c.model.upper k : ℝ) ≤ (c.model.magnitude k : ℝ) := by
      exact_mod_cast (le_abs_self (c.model.upper k)).trans (le_max_right _ _)
    exact ⟨lower.trans (θ.property k).1,(θ.property k).2.trans upper⟩
  have real_budget : (∑ k, (c.model.magnitude k : ℝ) * (radii k : ℝ)) ≤ (c.radius : ℝ) := by
    exact_mod_cast budget
  calc
    |(∑ k, θ.val k • u k) i - c.prediction θ.val i| =
        |∑ k, θ.val k * (u k i - c.v k i)| := by
      simp [Claim.prediction,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ k, |θ.val k * (u k i - c.v k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (c.model.magnitude k : ℝ) * (radii k : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have nonnegative : (0 : ℝ) ≤ (c.model.magnitude k : ℝ) :=
        (abs_nonneg _).trans (magnitudes k)
      exact mul_le_mul (magnitudes k) (coordinates k i) (abs_nonneg _) nonnegative
    _ ≤ _ := real_budget

theorem prediction_qoi (c : Claim) (θ : c.model.Input) :
    c.model.qoiAt (c.prediction θ.val) = (c.report θ).value := by
  simp only [Model.qoiAt,Claim.prediction,Claim.report,Claim.coefficient,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Claim.v]
  ring

theorem qoi_error (c : Claim) (proof : c.denotation) (defined : c.model.Defined) (θ : c.model.Input) :
    |(c.model.output defined θ).value - (c.report θ).value| ≤ (c.qoiRadius : ℝ) := by
  have bound := ApproximateInverse.affine_qoi_error (c.model.value defined θ) (c.prediction θ.val)
    (fun i => ((c.model.qoi.weights[i.val]?.getD 0 : ℚ) : ℝ))
    (c.model.qoi.offset : ℝ) (c.radius : ℝ)
    (proof.2.2 θ _ (c.model.value_spec defined θ))
  rw [← prediction_qoi]
  simpa [Model.output,Model.qoiAt,Claim.qoiRadius] using bound

theorem mul_interval (l h θ a : ℝ) (inside : l ≤ θ ∧ θ ≤ h) :
    min (l*a) (h*a) ≤ θ*a ∧ θ*a ≤ max (l*a) (h*a) := by
  by_cases positive : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right inside.1 positive),
      (mul_le_mul_of_nonneg_right inside.2 positive).trans (le_max_right _ _)⟩
  · have nonpositive := le_of_not_ge positive
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right inside.2 nonpositive),
      (mul_le_mul_of_nonpos_right inside.1 nonpositive).trans (le_max_left _ _)⟩

theorem report_interval (c : Claim) (θ : c.model.Input) :
    (c.reportLower : ℝ) ≤ (c.report θ).value ∧ (c.report θ).value ≤ (c.reportUpper : ℝ) := by
  have bounds := fun k => mul_interval (c.model.lower k : ℝ) (c.model.upper k : ℝ)
    (θ.val k) (c.coefficient k : ℝ) (θ.property k)
  constructor
  · simpa [Claim.reportLower,Claim.report] using
      add_le_add_left (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => (bounds k).1)) (c.model.qoi.offset : ℝ)
  · simpa [Claim.reportUpper,Claim.report] using
      add_le_add_left (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => (bounds k).2)) (c.model.qoi.offset : ℝ)

def normalize (claim : LinearSystem.Claim) : LinearSystem.Claim :=
  ⟨{claim.approximation with qoi := none},claim.radius⟩

theorem normalize_sound (claim : LinearSystem.Claim) (proof : claim.denotation) :
    (normalize claim).denotation :=
  ⟨proof.1,fun u exact => ⟨(proof.2 u exact).1,trivial⟩⟩

def emptyClaim : LinearSystem.Claim := ⟨⟨⟨0,[],[],[]⟩,[],[],none⟩,0⟩
def coefficientClaim (claims : List LinearSystem.Claim) (k : Nat) : LinearSystem.Claim :=
  claims[k]?.getD emptyClaim

def Compatible (c : Claim) (claims : List LinearSystem.Claim) : Prop :=
  c.Valid ∧ claims.length = c.model.rhs.length ∧
  (∀ k : Coefficient c.model,
    0 ≤ (coefficientClaim claims k.val).radius ∧
    normalize (coefficientClaim claims k.val) = c.basis k (coefficientClaim claims k.val).radius) ∧
  (∑ k : Coefficient c.model, c.model.magnitude k * (coefficientClaim claims k.val).radius) ≤ c.radius
instance (c : Claim) (claims : List LinearSystem.Claim) : Decidable (Compatible c claims) := by
  unfold Compatible
  infer_instance

theorem compatible_sound (c : Claim) (claims : List LinearSystem.Claim) (compatible : Compatible c claims)
    (proofs : ∀ k : Fin claims.length, (coefficientClaim claims k.val).denotation) : c.denotation := by
  apply claim_sound c compatible.1 (fun k => (coefficientClaim claims k.val).radius)
    (fun k => (compatible.2.2.1 k).1) ?_ compatible.2.2.2
  intro k
  let index : Fin claims.length := ⟨k.val,by rw [compatible.2.1]; exact k.isLt⟩
  have h := normalize_sound (coefficientClaim claims index.val) (proofs index)
  change (normalize (coefficientClaim claims k.val)).denotation at h
  rw [(compatible.2.2.1 k).2] at h
  exact h

#print axioms Model.value_independent
#print axioms Model.output_independent
#print axioms Model.input_nonempty
#print axioms claim_sound
#print axioms prediction_qoi
#print axioms qoi_error
#print axioms report_interval
#print axioms normalize_sound
#print axioms compatible_sound
end SciCert.General.AffineFamily
