import SciCert

namespace Examples.Statistical
open SciCert

/- This is a mathematical language example, not an analysis of a dataset.
   false = a fair coin model; true = an always-heads alternative model.
   A number 0..15 encodes four coin flips; 15 is four heads. -/
def fourFlips : Experiment Bool (Fin 16) where
  outcomes world := if world then List.replicate 16 ⟨15, by decide⟩ else List.finRange 16
  denominator := 16
  nonempty := by decide
  normalized world := by cases world <;> simp

def modelAssumptions (_ : Bool) : Prop := True

/-- The procedure asserts the alternative only when four heads were observed. -/
def assertedClaim (world : Bool) (data : Fin 16) : Bool :=
  !(data.val == 15) || world

/-- Exact false-assertion bound: at most one of sixteen equally likely outcomes.
    Exhaustive reduction produces an ordinary proof checked by Lean's kernel. -/
theorem fourFlips_valid : Valid fourFlips modelAssumptions assertedClaim 1 := by
  intro world _
  cases world <;> decide

science_claim fourFlips_certificate :
    Derivation fourFlips modelAssumptions assertedClaim 1 :=
  .statistical fourFlips_valid

def observedFourHeads : Evidence fourFlips modelAssumptions assertedClaim 1 ⟨15, by decide⟩ :=
  ⟨fourFlips_certificate⟩

/-- Reusing evidence is not independent replication. The safe generic conjunction
    rule adds bounds; it does not multiply 1/16 by 1/16. -/
science_claim combined : Derivation fourFlips modelAssumptions
    (fun w x => assertedClaim w x && assertedClaim w x) 2 :=
  .conjunction fourFlips_certificate fourFlips_certificate

theorem combined_valid : Valid fourFlips modelAssumptions
    (fun w x => assertedClaim w x && assertedClaim w x) 2 :=
  combined.sound

/-- A statistically valid procedure can still make a false assertion. -/
theorem realized_claim_can_be_false : assertedClaim false ⟨15, by decide⟩ = false := by
  decide

theorem no_zero_risk_certificate : ¬ Valid fourFlips modelAssumptions assertedClaim 0 := by
  intro h
  have impossible := h false trivial
  change 1 ≤ 0 at impossible
  omega

end Examples.Statistical
