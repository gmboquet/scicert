import ObjectPackets
import SciCert.MatrixBounds

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open scoped BigOperators

def rationalOff {n : Nat} (A : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  if i = j then 0 else A i j

def rationalRowMargin {n : Nat} (A : Fin n → Fin n → Rat) (i : Fin n) : Rat :=
  A i i - ∑ j, |rationalOff A i j|

def realMatrix {entries reference} (m : MatrixView entries reference) :
    Fin m.space.payload.value.dimension.val → Fin m.space.payload.value.dimension.val → ℝ :=
  fun i j => ((matrixDenote m i j : Rat) : ℝ)

structure MatrixStability {entries reference} (m : MatrixView entries reference) where
  lower : Rat
  positive : 0 < lower
  symmetric : ∀ i j,matrixDenote m i j = matrixDenote m j i
  dominant : ∀ i,lower + ∑ j,|rationalOff (matrixDenote m) i j| ≤ matrixDenote m i i

/- An owned exact rational witness search. This is intentionally a conservative
   SDD profile, not a solver-success flag or a test of floating eigenvalues. The
   certificate stores all proposition evidence on the actual decoded matrix. -/
def certifyMatrix {entries reference} (m : MatrixView entries reference) : Option (MatrixStability m) :=
  let n := m.space.payload.value.dimension.val
  let first : Fin n := ⟨0,m.space.payload.value.dimension.property⟩
  let lower := (List.finRange n).foldl (fun a i => min a (rationalRowMargin (matrixDenote m) i))
    (rationalRowMargin (matrixDenote m) first)
  if hp : 0 < lower then
    if hs : ∀ i j,matrixDenote m i j = matrixDenote m j i then
      if hd : ∀ i,lower + ∑ j,|rationalOff (matrixDenote m) i j| ≤ matrixDenote m i i then
        some ⟨lower,hp,hs,hd⟩
      else none
    else none
  else none

theorem rational_off_cast {n : Nat} (A : Fin n → Fin n → Rat) (i j : Fin n) :
    ((rationalOff A i j : Rat) : ℝ) = SciCert.MatrixBounds.off (fun i j => ((A i j : Rat) : ℝ)) i j := by
  by_cases h : i = j <;> simp [rationalOff,SciCert.MatrixBounds.off,h]

theorem stability_real_conditions {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m) :
    0 < (cert.lower : ℝ) ∧
    (∀ i j,realMatrix m i j = realMatrix m j i) ∧
    ∀ i,(cert.lower : ℝ)+∑ j,|SciCert.MatrixBounds.off (realMatrix m) i j| ≤ realMatrix m i i := by
  refine ⟨by exact_mod_cast cert.positive,?_,?_⟩
  · intro i j; exact congrArg (fun q : Rat => (q : ℝ)) (cert.symmetric i j)
  · intro i
    have bound := cert.dominant i
    have realBound : ((cert.lower + ∑ j,|rationalOff (matrixDenote m) i j| : Rat) : ℝ) ≤
        ((matrixDenote m i i : Rat) : ℝ) := by exact_mod_cast bound
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_abs,rational_off_cast,realMatrix] using realBound

theorem matrix_stability_squared {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m)
    (x : Fin m.space.payload.value.dimension.val → ℝ) :
    (cert.lower : ℝ)^2 * SciCert.MatrixBounds.squareNorm x ≤
      SciCert.MatrixBounds.squareNorm (SciCert.MatrixBounds.applyMatrix (realMatrix m) x) := by
  obtain ⟨positive,symmetric,dominant⟩ := stability_real_conditions cert
  exact SciCert.MatrixBounds.squared_stability _ _ positive symmetric dominant x

theorem matrix_solution_exists_unique {entries reference} {m : MatrixView entries reference} (cert : MatrixStability m)
    (b : Fin m.space.payload.value.dimension.val → ℝ) :
    ∃! u,SciCert.MatrixBounds.applyMatrix (realMatrix m) u = b := by
  obtain ⟨positive,symmetric,dominant⟩ := stability_real_conditions cert
  exact SciCert.MatrixBounds.unique_solution _ _ positive symmetric dominant b

#print axioms rational_off_cast
#print axioms stability_real_conditions
#print axioms matrix_stability_squared
#print axioms matrix_solution_exists_unique
end SciCert.Scientific.Predicates
