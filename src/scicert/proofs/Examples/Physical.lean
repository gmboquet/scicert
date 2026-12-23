import SciCert

namespace Examples.Physical
open SciCert

/-- A closed two-reservoir model with an exact transfer amount. -/
def transferStep (before after : Nat × Nat) : Prop :=
  ∃ amount : Nat, amount ≤ before.1 ∧
    after.1 = before.1 - amount ∧ after.2 = before.2 + amount

def totalMass (state : Nat × Nat) : Nat := state.1 + state.2

/-- A general invariant for all transitions of the stated model. -/
theorem mass_preserved (before after : Nat × Nat) (h : transferStep before after) :
    totalMass after = totalMass before := by
  obtain ⟨amount, enough, left, right⟩ := h
  simp only [totalMass]
  omega

theorem any_trajectory_preserves_mass {start finish : Nat × Nat}
    (trace : Trajectory transferStep start finish) : totalMass finish = totalMass start := by
  apply trace.invariant (property := fun state => totalMass state = totalMass start)
  · intro before after known transition
    exact (mass_preserved before after transition).trans known
  · rfl

/-- These two bounds are distinct obligations; neither is erased. Units here are
    fixed-point ticks chosen by the model (for example, milligrams). -/
theorem combined_error (physical model computed : Int)
    (material_assumption : Within physical model 3)
    (numerical_certificate : Within model computed 2) : Within physical computed 5 :=
  Within.compose material_assumption numerical_certificate

/-- A physical interpretation must be supplied explicitly and remains a parameter. -/
theorem physical_consequence {World : Type} (A : World → Prop)
    (representation : World → Nat × Nat) (Q : World → Prop)
    (adequacy : Bridge A representation (fun s => totalMass s = 10) Q)
    (model_result : ∀ w, A w → totalMass (representation w) = 10) :
    ∀ w, A w → Q w :=
  adequacy.transfer model_result

def distance : Quantity length Int := ⟨3⟩
def duration : Quantity time Int := ⟨2⟩
def speed : Quantity velocity Int := ⟨4⟩
def travelled : Quantity length Int := speed.multiply duration

end Examples.Physical
