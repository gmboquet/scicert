import SciCert.General.ApproximateInverse

namespace SciCert.General.LinearSystem
open scoped BigOperators
open SciCert.MatrixBounds

structure CSR where
  n : Nat
  rows : List Nat
  columns : List Nat
  values : List ℚ
  deriving DecidableEq

def CSR.start (a : CSR) (i : Nat) : Nat := a.rows[i]?.getD 0
def CSR.row (a : CSR) (i : Nat) : List (Nat × ℚ) :=
  (a.columns.zip a.values).drop (a.start i) |>.take (a.start (i+1)-a.start i)
def CSR.entry (a : CSR) (i j : Nat) : ℚ := ((a.row i).lookup j).getD 0

def CSR.Valid (a : CSR) : Prop :=
  0 < a.n ∧ a.n ≤ 100000 ∧ a.values.length ≤ 2000000 ∧
  a.rows.length = a.n+1 ∧ a.columns.length = a.values.length ∧
  a.rows.headD 0 = 0 ∧ a.rows.getLastD 0 = a.values.length ∧
  a.rows.Pairwise (· ≤ ·) ∧ (∀ j ∈ a.columns, j < a.n) ∧
  (∀ v ∈ a.values, v ≠ 0) ∧
  ∀ i : Fin a.n, ((a.row i.val).map Prod.fst).Pairwise (· < ·)

instance (a : CSR) : Decidable a.Valid := by unfold CSR.Valid; infer_instance

structure Affine where
  offset : ℚ
  weights : List ℚ
  deriving DecidableEq

structure Approximation where
  operator : CSR
  rhs : List ℚ
  candidate : List ℚ
  qoi : Option Affine
  deriving DecidableEq

abbrev Index (a : Approximation) := Fin a.operator.n
def Approximation.A (a : Approximation) (i j : Index a) : ℚ := a.operator.entry i.val j.val
def Approximation.b (a : Approximation) (i : Index a) : ℚ := a.rhs[i.val]?.getD 0
def Approximation.v (a : Approximation) (i : Index a) : ℚ := a.candidate[i.val]?.getD 0
def Approximation.Valid (a : Approximation) : Prop :=
  a.operator.Valid ∧ a.rhs.length = a.operator.n ∧ a.candidate.length = a.operator.n ∧
  match a.qoi with | none => True | some g => g.weights.length = a.operator.n
instance (a : Approximation) : Decidable a.Valid := by
  unfold Approximation.Valid
  cases a.qoi <;> infer_instance

def applyQ {n : Nat} (A : Fin n → Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ := ∑ j, A i j*x j
def offQ {n : Nat} (A : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ := if i=j then 0 else A i j
def defectQ {n : Nat} (R A : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ :=
  (if i=j then 1 else 0) - ∑ k, R i k*A k j

@[simp] theorem cast_applyQ {n : Nat} (A : Fin n → Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) :
    ((applyQ A x i : ℚ) : ℝ) = applyMatrix (fun i j => (A i j : ℝ)) (fun i => (x i : ℝ)) i := by
  simp [applyQ, applyMatrix]

@[simp] theorem cast_offQ {n : Nat} (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    ((offQ A i j : ℚ) : ℝ) = off (fun i j => (A i j : ℝ)) i j := by
  by_cases h : i=j <;> simp [offQ, off, h]

@[simp] theorem cast_defectQ {n : Nat} (R A : Fin n → Fin n → ℚ) (i j : Fin n) :
    ((defectQ R A i j : ℚ) : ℝ) = ApproximateInverse.defect
      (fun i j => (R i j : ℝ)) (fun i j => (A i j : ℝ)) i j := by
  by_cases h : i=j <;> simp [defectQ, ApproximateInverse.defect, ApproximateInverse.product, h]

inductive Stability where
  | dominance (lower : ℚ)
  | approximate (inverse : CSR) (contraction : ℚ)
  deriving DecidableEq

structure Packet where
  approximation : Approximation
  stability : Stability
  residualUpper : ℚ
  deriving DecidableEq

def residual (a : Approximation) (i : Index a) : ℚ := a.b i - applyQ a.A a.v i
def inverseA (a : Approximation) (R : CSR) (i j : Index a) : ℚ := R.entry i.val j.val

/-- Numerical conditions only. Scientific error-channel basis strings are not
proof fields and cannot discharge or strengthen these mathematical premises. -/
def Valid (p : Packet) (eta radius : ℚ) : Prop :=
  p.approximation.Valid ∧ 0 ≤ radius ∧ 0 ≤ p.residualUpper ∧
  (∑ i, residual p.approximation i ^ 2) ≤ p.residualUpper ^ 2 ∧
  match p.stability with
  | .dominance s =>
    0 < s ∧ (∀ i j, p.approximation.A i j = p.approximation.A j i) ∧
    (∀ i, s + ∑ j, |offQ p.approximation.A i j| ≤ p.approximation.A i i) ∧
    p.residualUpper/s ≤ radius
  | .approximate R q =>
    R.Valid ∧ R.n = p.approximation.operator.n ∧ 0 ≤ q ∧ q < 1 ∧ 0 ≤ eta ∧
    (∀ i, ∑ j, |defectQ (inverseA p.approximation R) p.approximation.A i j| ≤ q) ∧
    (∀ i, |applyQ (inverseA p.approximation R) (residual p.approximation) i| ≤ eta) ∧
    eta/(1-q) ≤ radius

instance (p : Packet) (eta radius : ℚ) : Decidable (Valid p eta radius) := by
  unfold Valid
  cases p.stability <;> infer_instance

theorem valid_mono (p : Packet) (eta r s : ℚ) (valid : Valid p eta r) (wider : r ≤ s) :
    Valid p eta s := by
  rcases valid with ⟨shape, nonnegative, residual_nonnegative, residual_bound, witness⟩
  refine ⟨shape, nonnegative.trans wider, residual_nonnegative, residual_bound, ?_⟩
  cases h : p.stability with
  | dominance lower =>
    rw [h] at witness
    rcases witness with ⟨positive, symmetric, dominant, bound⟩
    exact ⟨positive, symmetric, dominant, bound.trans wider⟩
  | approximate R q =>
    rw [h] at witness
    rcases witness with ⟨shape, dimension, nonnegative, contraction, eta_nonnegative, rows, transformed, bound⟩
    exact ⟨shape, dimension, nonnegative, contraction, eta_nonnegative, rows, transformed, bound.trans wider⟩

def solution (a : Approximation) (u : Index a → ℝ) : Prop :=
  applyMatrix (fun i j => (a.A i j : ℝ)) u = fun i => (a.b i : ℝ)

theorem numerical_sound (p : Packet) (eta radius : ℚ) (valid : Valid p eta radius) :
    (∃! u, solution p.approximation u) ∧
    ∀ u, solution p.approximation u → ∀ i, |u i-(p.approximation.v i : ℝ)| ≤ (radius : ℝ) := by
  rcases valid with ⟨shape, radius_nonnegative, residual_nonnegative, residual_bound, witness⟩
  have real_residual : squareNorm (fun i => (p.approximation.b i : ℝ) -
      applyMatrix (fun i j => (p.approximation.A i j : ℝ))
        (fun i => (p.approximation.v i : ℝ)) i) ≤ (p.residualUpper : ℝ)^2 := by
    have cast : (((∑ i, residual p.approximation i ^ 2) : ℚ) : ℝ) ≤ (p.residualUpper : ℝ)^2 := by
      exact_mod_cast residual_bound
    simpa [squareNorm, residual] using cast
  cases stability : p.stability with
  | dominance s =>
    rw [stability] at witness
    rcases witness with ⟨positive, symmetric, dominant, bound⟩
    have positive_real : (0:ℝ) < (s:ℝ) := by exact_mod_cast positive
    have residual_real : (0:ℝ) ≤ (p.residualUpper:ℝ) := by exact_mod_cast residual_nonnegative
    have symmetric_real : ∀ i j, (p.approximation.A i j:ℝ) = (p.approximation.A j i:ℝ) := by
      intro i j; exact_mod_cast symmetric i j
    have dominant_real : ∀ i, (s:ℝ) + ∑ j, |off (fun i j => (p.approximation.A i j:ℝ)) i j| ≤
        (p.approximation.A i i:ℝ) := by
      intro i
      have cast : (s:ℝ) + ∑ j, |((offQ p.approximation.A i j:ℚ):ℝ)| ≤ (p.approximation.A i i:ℝ) := by
        exact_mod_cast dominant i
      simpa using cast
    constructor
    · exact MatrixBounds.unique_solution _ _ positive_real symmetric_real dominant_real _
    · intro u exact i
      have coordinate := MatrixBounds.coordinate_error _ _ _ positive_real residual_real
        symmetric_real dominant_real u (fun i => (p.approximation.v i:ℝ))
        (fun i => (p.approximation.b i:ℝ)) exact real_residual i
      have widened : (p.residualUpper:ℝ)/(s:ℝ) ≤ (radius:ℝ) := by exact_mod_cast bound
      exact coordinate.trans widened
  | approximate R q =>
    rw [stability] at witness
    rcases witness with ⟨inverse_shape, dimension, nonnegative, contraction, eta_nonnegative, rows, transformed, bound⟩
    have contractive : (q:ℝ) < 1 := by exact_mod_cast contraction
    have rows_real : ∀ i, ∑ j, |ApproximateInverse.defect
        (fun i j => (inverseA p.approximation R i j:ℝ))
        (fun i j => (p.approximation.A i j:ℝ)) i j| ≤ (q:ℝ) := by
      intro i
      have cast : (∑ j, |((defectQ (inverseA p.approximation R) p.approximation.A i j:ℚ):ℝ)|) ≤ (q:ℝ) := by
        exact_mod_cast rows i
      simpa using cast
    have transformed_real : ∀ i, |applyMatrix (fun i j => (inverseA p.approximation R i j:ℝ))
        (fun i => (p.approximation.b i:ℝ) - applyMatrix (fun i j => (p.approximation.A i j:ℝ))
          (fun i => (p.approximation.v i:ℝ)) i) i| ≤ (eta:ℝ) := by
      intro i
      have cast : |((applyQ (inverseA p.approximation R) (residual p.approximation) i:ℚ):ℝ)| ≤ (eta:ℝ) := by
        exact_mod_cast transformed i
      simpa [residual] using cast
    constructor
    · exact ApproximateInverse.unique_solution _ _ _ contractive rows_real _
    · intro u exact i
      have coordinate := ApproximateInverse.coordinate_error _ _ _ _ contractive rows_real
        u (fun i => (p.approximation.v i:ℝ)) (fun i => (p.approximation.b i:ℝ)) exact transformed_real i
      have widened : (eta:ℝ)/(1-(q:ℝ)) ≤ (radius:ℝ) := by exact_mod_cast bound
      exact coordinate.trans widened

structure Claim where
  approximation : Approximation
  radius : ℚ
  deriving DecidableEq

def qoiBound (a : Approximation) (radius : ℚ) (u : Index a → ℝ) : Prop :=
  match a.qoi with
  | none => True
  | some g =>
    |((g.offset:ℝ) + ∑ i : Index a, ((g.weights[i.val]?.getD 0:ℚ):ℝ)*u i) -
      ((g.offset:ℝ) + ∑ i : Index a, ((g.weights[i.val]?.getD 0:ℚ):ℝ)*(a.v i:ℝ))| ≤
      (∑ i : Index a, |((g.weights[i.val]?.getD 0:ℚ):ℝ)|)*(radius:ℝ)

def Claim.denotation (c : Claim) : Prop :=
  (∃! u, solution c.approximation u) ∧ ∀ u, solution c.approximation u →
    (∀ i, |u i-(c.approximation.v i:ℝ)| ≤ (c.radius:ℝ)) ∧ qoiBound c.approximation c.radius u

theorem claim_sound (p : Packet) (eta radius : ℚ) (valid : Valid p eta radius) :
    (Claim.mk p.approximation radius).denotation := by
  obtain ⟨unique, coordinates⟩ := numerical_sound p eta radius valid
  refine ⟨unique, fun u exact => ⟨coordinates u exact, ?_⟩⟩
  unfold qoiBound
  cases p.approximation.qoi with
  | none => trivial
  | some g =>
    exact ApproximateInverse.affine_qoi_error u
      (fun i => (p.approximation.v i:ℝ)) (fun i => ((g.weights[i.val]?.getD 0:ℚ):ℝ))
      (g.offset:ℝ) (radius:ℝ) (coordinates u exact)

#print axioms cast_applyQ
#print axioms numerical_sound
#print axioms claim_sound
end SciCert.General.LinearSystem
