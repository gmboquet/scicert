import SciCert.Analysis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators

namespace SciCert.MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def off (A : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else A i j

def applyMatrix (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

def squareNorm (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

def quadratic (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * x i * x j

lemma pair_lower (a x y : ℝ) : -( |a| * (x ^ 2 + y ^ 2) / 2) ≤ a * x * y := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]
    have := mul_nonneg h (sq_nonneg (x+y))
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    have := mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sq_nonneg (x-y))
    nlinarith

lemma quadratic_split (A : ι → ι → ℝ) (x : ι → ℝ) :
    quadratic A x = (∑ i, A i i * x i ^ 2) + quadratic (off A) x := by
  have split : ∀ i j, A i j * x i * x j =
      (if i = j then A i i * x i ^ 2 else 0) + off A i j * x i * x j := by
    intro i j
    by_cases h : i=j
    · subst j; simp [off,pow_two,mul_assoc]
    · simp [off,h]
  unfold quadratic
  simp_rw [split,Finset.sum_add_distrib]
  simp

lemma off_symmetric (A : ι → ι → ℝ) (symmetric : ∀ i j, A i j = A j i) :
    ∀ i j, off A i j = off A j i := by
  intro i j
  by_cases h : i=j
  · subst j; rfl
  · simp [off,h,Ne.symm h,symmetric i j]

lemma off_penalty (A : ι → ι → ℝ) (x : ι → ℝ)
    (symmetric : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, |off A i j| * (x i ^ 2 + x j ^ 2) / 2) =
      ∑ i, (∑ j, |off A i j|) * x i ^ 2 := by
  have same : (∑ i, ∑ j, |off A i j| * x j ^ 2) =
      ∑ i, ∑ j, |off A i j| * x i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [off_symmetric A symmetric j i]
  simp_rw [mul_add,add_div,Finset.sum_add_distrib,← Finset.sum_div]
  rw [same]
  simp_rw [← Finset.sum_mul]
  ring

/-- Symmetric row dominance gives the exact quadratic coercivity inequality. -/
theorem diagonal_dominance_coercive (A : ι → ι → ℝ) (s : ℝ)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i) (x : ι → ℝ) :
    s * squareNorm x ≤ quadratic A x := by
  have diag := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (dominant i) (sq_nonneg (x i)))
  have pairs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ pair_lower (off A i j) (x i) (x j)))
  have off_bound : -(∑ i, (∑ j, |off A i j|) * x i ^ 2) ≤ quadratic (off A) x := by
    simpa only [quadratic,Finset.sum_neg_distrib,off_penalty A x symmetric] using pairs
  rw [quadratic_split]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at diag
  unfold squareNorm
  linarith

lemma quadratic_dot (A : ι → ι → ℝ) (x : ι → ℝ) :
    quadratic A x = ∑ i, x i * applyMatrix A x i := by
  unfold quadratic applyMatrix
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Coercivity and Cauchy-Schwarz yield squared Euclidean inverse stability. -/
theorem squared_stability (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i) (x : ι → ℝ) :
    s ^ 2 * squareNorm x ≤ squareNorm (applyMatrix A x) := by
  have positive : 0 ≤ squareNorm x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  by_cases zero : squareNorm x = 0
  · simp only [zero,mul_zero]
    exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have strict : 0 < squareNorm x := lt_of_le_of_ne positive (Ne.symm zero)
  have coercive := diagonal_dominance_coercive A s symmetric dominant x
  rw [quadratic_dot] at coercive
  have lower : 0 ≤ s * squareNorm x := mul_nonneg hs.le positive
  have squared : (s * squareNorm x)^2 ≤ (∑ i, x i * applyMatrix A x i)^2 :=
    sq_le_sq₀ lower (lower.trans coercive) |>.mpr coercive
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (applyMatrix A x)
  change (∑ i, x i * applyMatrix A x i)^2 ≤ squareNorm x * squareNorm (applyMatrix A x) at cauchy
  have result := squared.trans cauchy
  have factor : (s ^ 2 * squareNorm x) * squareNorm x ≤ squareNorm (applyMatrix A x) * squareNorm x := by
    nlinarith [result]
  exact (mul_le_mul_iff_left₀ strict).mp factor


lemma apply_sub (A : ι → ι → ℝ) (u v : ι → ℝ) :
    applyMatrix A (fun i ↦ u i-v i) = fun i ↦ applyMatrix A u i-applyMatrix A v i := by
  funext i
  simp [applyMatrix,mul_sub,Finset.sum_sub_distrib]

/-- A residual upper witness yields the Euclidean solution error for every RHS. -/
theorem residual_error_squared (A : ι → ι → ℝ) (s r : ℝ) (hs : 0 < s)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i)
    (u v b : ι → ℝ) (solution : applyMatrix A u=b)
    (residual : squareNorm (fun i ↦ b i-applyMatrix A v i) ≤ r^2) :
    squareNorm (fun i ↦ u i-v i) ≤ (r/s)^2 := by
  have stable := squared_stability A s hs symmetric dominant (fun i ↦ u i-v i)
  rw [apply_sub,solution] at stable
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  simpa only [mul_comm] using stable.trans residual

/-- Coordinate QoIs are 1-Lipschitz in the checked squared Euclidean norm. -/
theorem coordinate_error (A : ι → ι → ℝ) (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i)
    (u v b : ι → ℝ) (solution : applyMatrix A u=b)
    (residual : squareNorm (fun i ↦ b i-applyMatrix A v i) ≤ r^2) (j : ι) :
    |u j-v j| ≤ r/s := by
  have total := residual_error_squared A s r hs symmetric dominant u v b solution residual
  have coordinate : (u j-v j)^2 ≤ squareNorm (fun i ↦ u i-v i) :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i-v i)) (Finset.mem_univ j)
  have target_nonnegative : 0 ≤ r/s := div_nonneg hr hs.le
  apply (sq_le_sq₀ (abs_nonneg _) target_nonnegative).mp
  simpa only [sq_abs] using coordinate.trans total

/-- Matrix multiplication as a finite-dimensional linear endomorphism. -/
def linearMap (A : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := applyMatrix A
  map_add' := by
    intro u v
    funext i
    simp [applyMatrix,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext i
    simp only [applyMatrix,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
    exact (Finset.mul_sum _ _ _).symm

/-- Positive symmetric row dominance also proves existence, rather than making
    residual error bounds conditional on an unproved solution. -/
theorem unique_solution (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i) (b : ι → ℝ) :
    ∃! u, applyMatrix A u=b := by
  have injective : Function.Injective (linearMap A) := by
    intro u v equality
    have residual : squareNorm (fun i ↦ applyMatrix A v i-applyMatrix A v i) ≤ (0:ℝ)^2 := by
      simp [squareNorm]
    have bounds := coordinate_error A s 0 hs le_rfl symmetric dominant u v
      (applyMatrix A v) equality residual
    funext i
    have zero : |u i-v i|=0 := le_antisymm (by simpa using bounds i) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp zero)
  obtain ⟨u,solution⟩ := LinearMap.surjective_of_injective injective b
  refine ⟨u,solution,?_⟩
  intro v hv
  exact injective (hv.trans solution.symm)

end SciCert.MatrixBounds
