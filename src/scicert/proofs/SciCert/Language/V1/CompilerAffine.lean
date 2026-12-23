import SciCert.Language.V1.CompilerNative
import SciCert.Scientific.Measures

namespace SciCert.Language.V1.CompilerAffine
open SciCert.Language.V1.CompilerNative


def dimension (d : CompilerNative.Dimension) : SciCert.Dimension :=
  ⟨d.length,d.mass,d.time,d.current,d.temperature,d.amount,d.luminous⟩

def origin (bytes : List UInt8) : String := String.mk (bytes.map (fun b => Char.ofNat b.toNat))

def referenceChart (c : PointChart) (o : List UInt8) : SciCert.Scientific.Measures.Unit :=
  ⟨.point (dimension c.dimension) (origin o), c.scale, c.shift⟩

theorem reading_agrees (c : PointChart) (o : List UInt8) (x : Rat) :
    (SciCert.Scientific.Measures.toReferenceQ (referenceChart c o) ⟨x⟩).value = c.toReference x := rfl

theorem coordinate_agrees (c : PointChart) (o : List UInt8) (x : Rat) :
    (SciCert.Scientific.Measures.fromReferenceQ (referenceChart c o) ⟨x⟩).value = c.fromReference x := rfl

theorem translation_agrees (d : CompilerNative.Dimension) (o : List UInt8) (x v : Rat) :
    affineBinary .add (.point x d o) (.quantity v d) = some (.ok (.point
      (SciCert.Scientific.Measures.translate (d := dimension d) (origin := origin o) ⟨x⟩ ⟨v⟩).value d o)) := by
  simp [affineBinary, SciCert.Scientific.Measures.translate]

theorem subtraction_agrees (d : CompilerNative.Dimension) (o : List UInt8) (x y : Rat) :
    affineBinary .sub (.point x d o) (.point y d o) = some (.ok (.quantity
      (SciCert.Scientific.Measures.subtractPoints (d := dimension d) (origin := origin o) ⟨x⟩ ⟨y⟩).value d)) := by
  simp [affineBinary, SciCert.Scientific.Measures.subtractPoints]

theorem different_origins_rejected (d : CompilerNative.Dimension) (o1 o2 : List UInt8)
    (different : o1 ≠ o2) (x : Rat) :
    affineBinary .sub (.point x d o1) (.point x d o2) = some (.error .unitMismatch) := by
  simp [affineBinary, different]

#print axioms reading_agrees
#print axioms coordinate_agrees
#print axioms translation_agrees
#print axioms subtraction_agrees
#print axioms different_origins_rejected
end SciCert.Language.V1.CompilerAffine
