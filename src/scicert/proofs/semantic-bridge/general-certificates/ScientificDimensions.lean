import ScientificTypes
import GeneralNumerical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SciCert.Scientific.General

/- Rational SI exponents accommodate L2 and energy norms. This is an extension
   semantic type; the legacy integer-exponent wire grammar is unchanged. -/
abbrev RationalDimension := Fin 7 → Rat

def dimensionZero : RationalDimension := fun _ => 0
def dimensionAdd (a b : RationalDimension) : RationalDimension := fun i => a i+b i
def dimensionScale (r : Rat) (a : RationalDimension) : RationalDimension := fun i => r*a i

def embedDimension (unit : Dimension) : RationalDimension := fun i =>
  (unit.val[i.val]?.getD 0 : Rat)

def l2Dimension (field volume : RationalDimension) : RationalDimension :=
  dimensionAdd field (dimensionScale (1/2) volume)

structure Quantity (dimension : RationalDimension) where
  value : ℝ

namespace Quantity
variable {unit other : RationalDimension}
def add (a b : Quantity unit) : Quantity unit := ⟨a.value+b.value⟩
def subtract (a b : Quantity unit) : Quantity unit := ⟨a.value-b.value⟩
def multiply (a : Quantity unit) (b : Quantity other) : Quantity (dimensionAdd unit other) := ⟨a.value*b.value⟩
def scale (r : ℝ) (a : Quantity unit) : Quantity unit := ⟨r*a.value⟩
end Quantity

/- Affine points and differences are different types. A frame is nominal:
   converting Celsius/Kelvin or spatial origins requires an explicit map. -/
structure AffinePoint (dimension : RationalDimension) (frame : Nominal) where
  coordinate : ℝ

def AffinePoint.difference {dimension frame} (a b : AffinePoint dimension frame) : Quantity dimension :=
  ⟨a.coordinate-b.coordinate⟩
def AffinePoint.translate {dimension frame} (a : AffinePoint dimension frame) (difference : Quantity dimension) : AffinePoint dimension frame :=
  ⟨a.coordinate+difference.value⟩

theorem AffinePoint.translation_difference {dimension frame} (a b : AffinePoint dimension frame) :
    (a.translate (b.difference a)).coordinate=b.coordinate := by simp [translate,difference]

/- A norm declaration must state its physical dimension and reference scale.
   The scale is part of its meaning, not an implicit conversion based on units. -/
structure NormInterpretation (V : Type*) [NormedAddCommGroup V] where
  dimension : RationalDimension
  reference : ℝ
  positive : 0 < reference

noncomputable def NormInterpretation.measure {V : Type*} [NormedAddCommGroup V]
    (interpretation : NormInterpretation V) (v : V) : Quantity interpretation.dimension :=
  ⟨interpretation.reference*‖v‖⟩

theorem NormInterpretation.error_transport {V : Type*} [NormedAddCommGroup V]
    (interpretation : NormInterpretation V) (u v : V) (bound : ℝ) (numerical : ‖u-v‖ ≤ bound) :
    (interpretation.measure (u-v)).value ≤ interpretation.reference*bound :=
  mul_le_mul_of_nonneg_left numerical interpretation.positive.le

#print axioms AffinePoint.translation_difference
#print axioms NormInterpretation.error_transport
end SciCert.Scientific.General
