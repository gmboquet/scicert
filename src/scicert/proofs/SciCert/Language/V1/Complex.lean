import SciCert.Scientific.Measures
import Mathlib.Data.Complex.Basic

/-! Exact Cartesian complex denotations for the source scalar family. Components
    are reference rationals in the same SI difference dimension. This is a
    mathematical primitive library, not a source/compiler preservation proof or
    a physical qualification result. -/
namespace SciCert.Language.V1.ExactComplex

structure Value (dimension : SciCert.Dimension) where
  real : ℚ
  imag : ℚ
  deriving DecidableEq, Repr

def zero {d} : Value d := ⟨0,0⟩
def add {d} (a b : Value d) : Value d := ⟨a.real+b.real,a.imag+b.imag⟩
def negate {d} (a : Value d) : Value d := ⟨-a.real,-a.imag⟩
def subtract {d} (a b : Value d) : Value d := add a (negate b)
def conjugate {d} (a : Value d) : Value d := ⟨a.real,-a.imag⟩
def scale {d} (s : ℚ) (a : Value d) : Value d := ⟨s*a.real,s*a.imag⟩
def multiply {d e} (a : Value d) (b : Value e) : Value (d.product e) :=
  ⟨a.real*b.real-a.imag*b.imag,a.real*b.imag+a.imag*b.real⟩
def normSquared {d} (a : Value d) : ℚ := a.real*a.real+a.imag*a.imag

def magnitudeSquared {d} (a : Value d) : SciCert.Quantity (d.product d) ℚ := ⟨normSquared a⟩
def quotientDimension (d e : SciCert.Dimension) : SciCert.Dimension :=
  ⟨d.length-e.length,d.mass-e.mass,d.time-e.time,d.current-e.current,
   d.temperature-e.temperature,d.amount-e.amount,d.luminousIntensity-e.luminousIntensity⟩
def quotient {d e} (a : Value d) (b : Value e) : Value (quotientDimension d e) :=
  ⟨(a.real*b.real+a.imag*b.imag)/normSquared b,
   (a.imag*b.real-a.real*b.imag)/normSquared b⟩
def divide? {d e} (a : Value d) (b : Value e) : Option (Value (quotientDimension d e)) :=
  if normSquared b = 0 then none else some (quotient a b)

/-- Phase comparison is partial at zero. Cross and dot products retain phase
    without a numerical angle, square root, branch cut or rounding convention. -/
def samePhase? {d} (a b : Value d) : Option Bool :=
  if (a.real=0 ∧ a.imag=0) ∨ (b.real=0 ∧ b.imag=0) then none
  else some (decide (a.real*b.imag-a.imag*b.real=0 ∧ 0<a.real*b.real+a.imag*b.imag))

def toComplex {d} (a : Value d) : ℂ := ⟨a.real,a.imag⟩

theorem addition_denotation {d} (a b : Value d) : toComplex (add a b) = toComplex a + toComplex b := by
  apply Complex.ext <;> simp [toComplex,add]

theorem multiplication_denotation {d e} (a : Value d) (b : Value e) :
    toComplex (multiply a b) = toComplex a * toComplex b := by
  apply Complex.ext <;> simp [toComplex,multiply,Complex.mul_re,Complex.mul_im]

theorem conjugation_denotation {d} (a : Value d) :
    toComplex (conjugate a) = star (toComplex a) := by
  apply Complex.ext <;> simp [toComplex,conjugate]

theorem conjugate_involution {d} (a : Value d) : conjugate (conjugate a) = a := by
  cases a; simp [conjugate]

theorem conjugate_norm {d} (a : Value d) : normSquared (conjugate a) = normSquared a := by
  simp [normSquared,conjugate]

theorem product_norm {d e} (a : Value d) (b : Value e) :
    normSquared (multiply a b) = normSquared a * normSquared b := by
  dsimp [normSquared,multiply]; ring

theorem product_conjugate {d} (a : Value d) :
    multiply a (conjugate a) = (⟨normSquared a,0⟩ : Value (d.product d)) := by
  cases a; simp [multiply,conjugate,normSquared]; ring

theorem division_cancels {d e} (a : Value d) (b : Value e) (h : normSquared b ≠ 0) :
    (quotient a b).real*b.real-(quotient a b).imag*b.imag = a.real ∧
    (quotient a b).real*b.imag+(quotient a b).imag*b.real = a.imag := by
  have hz : b.real*b.real+b.imag*b.imag ≠ 0 := h
  have hz₁ : b.real^2+b.imag^2 ≠ 0 := by simpa [pow_two] using hz
  have hz₂ : b.imag^2+b.real^2 ≠ 0 := by simpa [add_comm] using hz₁
  dsimp [quotient,normSquared]
  constructor <;> field_simp [hz,hz₁,hz₂] <;> ring

theorem zero_denominator_rejected {d e} (a : Value d) : divide? a (zero : Value e) = none := by
  simp [divide?,zero,normSquared]

theorem zero_phase_undefined {d} (a : Value d) : samePhase? zero a = none ∧ samePhase? a zero = none := by
  simp [samePhase?,zero]

theorem positive_scaling_preserves_phase {d} (a : Value d) (s : ℚ) (hs : 0<s)
    (ha : a.real ≠ 0 ∨ a.imag ≠ 0) : samePhase? a (scale s a) = some true := by
  have hn : ¬(a.real=0 ∧ a.imag=0) := by tauto
  have sn : s ≠ 0 := ne_of_gt hs
  have scaled : ¬((scale s a).real=0 ∧ (scale s a).imag=0) := by
    simpa [scale,mul_eq_zero,sn] using hn
  have hp : 0<normSquared a := by
    dsimp [normSquared]
    rcases ha with h | h <;> nlinarith [sq_nonneg a.real,sq_nonneg a.imag,sq_pos_of_ne_zero h]
  have cross : a.real*(scale s a).imag-a.imag*(scale s a).real=0 := by dsimp [scale]; ring
  have dot : 0<a.real*(scale s a).real+a.imag*(scale s a).imag := by
    have positive := mul_pos hs hp
    dsimp [scale,normSquared] at *
    nlinarith
  simp [samePhase?,hn,scaled,cross,dot]

#print axioms addition_denotation
#print axioms multiplication_denotation
#print axioms conjugation_denotation
#print axioms conjugate_involution
#print axioms conjugate_norm
#print axioms product_norm
#print axioms product_conjugate
#print axioms division_cancels
#print axioms zero_denominator_rejected
#print axioms zero_phase_undefined
#print axioms positive_scaling_preserves_phase
end SciCert.Language.V1.ExactComplex
