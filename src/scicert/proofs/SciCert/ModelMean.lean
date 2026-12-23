import SciCert.MatrixBounds
import SciCert.BernoulliLaw

open scoped BigOperators
open SciCert.MatrixBounds

namespace SciCert.ModelMean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma apply_scaled (A : ι → ι → ℝ) (u : ι → ℝ) (x : ℝ) :
    applyMatrix A (fun i ↦ x * u i) = fun i ↦ x * applyMatrix A u i := by
  have h := (linearMap A).map_smul x u
  exact h

/-- The unique scaled solution's coordinate, including the exact RHS binding. -/
theorem solution_coordinate (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i)
    (b unit u : ι → ℝ) (unit_solution : applyMatrix A unit = b)
    (x : ℝ) (solution : applyMatrix A u = fun i ↦ x*b i) (j : ι) :
    u j = x*unit j := by
  have scaled : applyMatrix A (fun i ↦ x*unit i) = fun i ↦ x*b i := by
    rw [apply_scaled,unit_solution]
  obtain ⟨v,hv,unique⟩ := unique_solution A s hs symmetric dominant (fun i ↦ x*b i)
  have identity := (unique u solution).trans (unique (fun i ↦ x*unit i) scaled).symm
  exact congrFun identity j

/-- The Bool model output is exactly the coordinate of the equation's unique
    solution at the encoded input, rather than a detached Bernoulli surrogate. -/
theorem bit_coordinate (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (symmetric : ∀ i j, A i j = A j i)
    (dominant : ∀ i, s + ∑ j, |off A i j| ≤ A i i)
    (b unit u : ι → ℝ) (unit_solution : applyMatrix A unit = b)
    (bit : Bool) (solution : applyMatrix A u = fun i ↦ (cond bit (1:ℝ) 0)*b i)
    (j : ι) : u j = SciCert.Bernoulli.output (unit j) bit := by
  have h := solution_coordinate A s hs symmetric dominant b unit u unit_solution
    (cond bit (1:ℝ) 0) solution j
  cases bit <;> simpa [SciCert.Bernoulli.output] using h

end SciCert.ModelMean
