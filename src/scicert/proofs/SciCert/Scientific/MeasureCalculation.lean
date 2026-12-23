import SciCert.Scientific.Measures

namespace SciCert.Scientific.MeasureCalculation
open Measures

structure Datum where
  unit : Measures.Unit
  value : ℚ
  deriving DecidableEq
def Datum.referenceQ (d : Datum) := toReferenceQ d.unit ⟨d.value⟩
def Datum.reference (d : Datum) := toReference d.unit ⟨(d.value : ℝ)⟩
theorem Datum.reference_cast (d : Datum) : d.reference.value = (d.referenceQ.value : ℝ) := by
  simp [Datum.reference,Datum.referenceQ,toReference,toReferenceQ]

structure Claim where
  operation : Operator
  left : Datum
  right : Option Datum
  result : Datum
  deriving DecidableEq

def Claim.rightDatum (c : Claim) : Datum := c.right.getD ⟨Measures.reference c.left.unit.type,0⟩
def Claim.Valid (c : Claim) : Prop :=
  c.left.unit.Valid ∧ c.result.unit.Valid ∧ c.rightDatum.unit.Valid ∧
  (if c.operation = .convert then c.right = none else c.right.isSome = true)
instance (c : Claim) : Decidable c.Valid := by unfold Claim.Valid; infer_instance

structure Certificate (c : Claim) where
  valid : c.Valid
  typed : Operation c.operation c.left.unit.type c.rightDatum.unit.type c.result.unit.type
  safe : typed.Safe c.rightDatum.referenceQ
  exact : (typed.evaluateQ c.left.referenceQ c.rightDatum.referenceQ).value = c.result.referenceQ.value

def check (c : Claim) : Option (Certificate c) := do
  if valid : c.Valid then
    let ⟨out,typed⟩ ← infer c.operation c.left.unit.type c.rightDatum.unit.type
    if same : out = c.result.unit.type then
      let typed : Operation c.operation c.left.unit.type c.rightDatum.unit.type c.result.unit.type := same ▸ typed
      if safe : typed.Safe c.rightDatum.referenceQ then
        if exact : (typed.evaluateQ c.left.referenceQ c.rightDatum.referenceQ).value = c.result.referenceQ.value then
          some ⟨valid,typed,safe,exact⟩ else none
      else none
    else none
  else none

def Claim.denotation (c : Claim) : Prop := c.Valid ∧
  ∃ typed : Operation c.operation c.left.unit.type c.rightDatum.unit.type c.result.unit.type,
    (c.operation = .div → c.rightDatum.reference.value ≠ 0) ∧
    (typed.evaluate c.left.reference c.rightDatum.reference).value = c.result.reference.value

theorem Certificate.sound {c : Claim} (certificate : Certificate c) : c.denotation := by
  refine ⟨certificate.valid,certificate.typed,?_,?_⟩
  · intro division
    have nonzero := certificate.safe division
    rw [Datum.reference_cast]
    exact_mod_cast nonzero
  · have embedded := congrArg (fun q : ℚ => (q : ℝ)) certificate.exact
    change (((certificate.typed.evaluateQ c.left.referenceQ c.rightDatum.referenceQ).value : ℚ) : ℝ) =
      (c.result.referenceQ.value : ℝ) at embedded
    rw [operation_rational_real] at embedded
    simpa only [Datum.reference,Datum.referenceQ,toReference,toReferenceQ,Rat.cast_add,Rat.cast_mul] using embedded

#print axioms Datum.reference_cast
#print axioms Certificate.sound
end SciCert.Scientific.MeasureCalculation
