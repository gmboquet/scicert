import SciCert.FEM.SimplexMoments

/-! Exact rational polynomial-integral and local L² majorant certificates.
The actual reference-simplex integral is derived from the supplied coefficients;
no unproved quadrature accuracy or manufactured solution is used. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set

def rationalMoment (n : Nat) (powers : Fin n → Nat) (k : Nat) : ℚ :=
  (∏ i : Fin n,((powers i).factorial : ℚ))*(k.factorial : ℚ)/
    ((n+k+∑ i : Fin n,powers i).factorial : ℚ)

def polynomialMoment {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) : ℚ :=
  ∑ i,coefficients i*rationalMoment n (powers i) (heights i)

def squaredMoment {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) : ℚ :=
  polynomialMoment (fun p : ι × ι => coefficients p.1*coefficients p.2)
    (fun p j => powers p.1 j+powers p.2 j) (fun p => heights p.1+heights p.2)

noncomputable section

def weightedMonomial {n : Nat} (powers : Fin n → Nat) (k : Nat) (x : Coordinates n) : ℝ :=
  monomial powers x*(height x)^k

def polynomialValue {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) (x : Coordinates n) : ℝ :=
  ∑ i,(coefficients i : ℝ)*weightedMonomial (powers i) (heights i) x

theorem weightedMonomial_continuous {n : Nat} (powers : Fin n → Nat) (k : Nat) :
    Continuous (weightedMonomial powers k) :=
  (monomial_continuous powers).mul ((height_continuous n).pow k)

theorem weightedMonomial_mul {n : Nat} (first second : Fin n → Nat) (k l : Nat) (x : Coordinates n) :
    weightedMonomial first k x*weightedMonomial second l x =
      weightedMonomial (fun j => first j+second j) (k+l) x := by
  simp only [weightedMonomial,monomial,pow_add,Finset.prod_mul_distrib]
  ring

theorem rationalMoment_cast (n : Nat) (powers : Fin n → Nat) (k : Nat) :
    (rationalMoment n powers k : ℝ) = monomialMoment powers k := by
  rw [monomialMoment_formula]
  simp only [rationalMoment,Rat.cast_div,Rat.cast_mul,Rat.cast_prod,Rat.cast_natCast]

theorem polynomialValue_continuous {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) : Continuous (polynomialValue coefficients powers heights) := by
  unfold polynomialValue
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (weightedMonomial_continuous _ _))

/-- The rational recipe denotes the actual Lebesgue integral of the complete
finite polynomial, including every coefficient and exponent. -/
theorem polynomialMoment_cast {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) :
    (polynomialMoment coefficients powers heights : ℝ) =
      ∫ x in reference n,polynomialValue coefficients powers heights x := by
  simp only [polynomialMoment,polynomialValue,Rat.cast_sum,Rat.cast_mul]
  rw [integral_finset_sum _ (fun i _ => continuous_integrable
    (continuous_const.mul (weightedMonomial_continuous (powers i) (heights i))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,rationalMoment_cast]
  rfl

theorem polynomialValue_square {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) (x : Coordinates n) :
    (polynomialValue coefficients powers heights x)^2 =
      polynomialValue (fun p : ι × ι => coefficients p.1*coefficients p.2)
        (fun p j => powers p.1 j+powers p.2 j) (fun p => heights p.1+heights p.2) x := by
  simp only [polynomialValue,Fintype.sum_prod_type,Rat.cast_mul]
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← weightedMonomial_mul]
  ring

/-- Exact integration of the squared polynomial, with cross terms retained. -/
theorem squaredMoment_cast {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) :
    (squaredMoment coefficients powers heights : ℝ) =
      ∫ x in reference n,(polynomialValue coefficients powers heights x)^2 := by
  rw [squaredMoment,polynomialMoment_cast]
  apply integral_congr_ae
  filter_upwards with x
  exact (polynomialValue_square coefficients powers heights x).symm

theorem squaredMoment_nonnegative {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) : 0 ≤ squaredMoment coefficients powers heights := by
  have nonnegative : (0 : ℝ) ≤ (squaredMoment coefficients powers heights : ℝ) := by
    rw [squaredMoment_cast]
    exact integral_nonneg (fun x => sq_nonneg _)
  exact_mod_cast nonnegative

/-- An exact rational inequality produces a local L² error majorant. This
bounds the stated polynomial itself, with no unstated field/geometry transport. -/
theorem polynomial_l2_bound {n : Nat} {ι : Type*} [Fintype ι] (coefficients : ι → ℚ)
    (powers : ι → Fin n → Nat) (heights : ι → Nat) (radius : ℚ)
    (nonnegative : 0 ≤ radius) (bound : squaredMoment coefficients powers heights ≤ radius^2) :
    Real.sqrt (∫ x in reference n,(polynomialValue coefficients powers heights x)^2) ≤ (radius : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast nonnegative
  · rw [← squaredMoment_cast]
    exact_mod_cast bound

#print axioms weightedMonomial_continuous
#print axioms weightedMonomial_mul
#print axioms rationalMoment_cast
#print axioms polynomialValue_continuous
#print axioms polynomialMoment_cast
#print axioms polynomialValue_square
#print axioms squaredMoment_cast
#print axioms squaredMoment_nonnegative
#print axioms polynomial_l2_bound
end
end SciCert.FEM.SimplexIntegration
