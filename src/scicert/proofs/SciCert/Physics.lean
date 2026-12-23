import SciCert.Finite

namespace SciCert

universe u v

/-- Reachability under a specified model; no simulation program is trusted. -/
inductive Trajectory {State : Type u} (step : State → State → Prop) :
    State → State → Prop
  | initial (state) : Trajectory step state state
  | advance {start current next} : Trajectory step start current →
      step current next → Trajectory step start next

theorem Trajectory.invariant {State : Type u} {step : State → State → Prop}
    {initial final : State} {property : State → Prop}
    (trace : Trajectory step initial final)
    (preserves : ∀ a b, property a → step a b → property b)
    (start : property initial) : property final := by
  induction trace with
  | initial => exact start
  | advance previous transition ih => exact preserves _ _ ih transition

/-- A numerical enclosure stated in exact fixed-point integer units. -/
def Within (x y : Int) (error : Nat) : Prop :=
  -(Int.ofNat error) ≤ x - y ∧ x - y ≤ Int.ofNat error

instance (x y : Int) (error : Nat) : Decidable (Within x y error) :=
  inferInstanceAs (Decidable (-(Int.ofNat error) ≤ x - y ∧ x - y ≤ Int.ofNat error))

theorem Within.refl (x : Int) : Within x x 0 := by
  simp [Within]

/-- Discrepancy between model and world adds to numerical approximation error. -/
theorem Within.compose {physical model numerical : Int} {modelError numericalError : Nat}
    (modelBound : Within physical model modelError)
    (solverBound : Within model numerical numericalError) :
    Within physical numerical (modelError + numericalError) := by
  simp only [Within] at *
  have cast_add : Int.ofNat (modelError + numericalError) =
      Int.ofNat modelError + Int.ofNat numericalError := rfl
  rw [cast_add]
  omega

/-- Compose statistical certificates about model discrepancy and numerical error.
    Both must refer to the same joint experiment. No independence is presumed. -/
def combine_error_certificates {World : Type u} {Observation : Type v}
    {E : Experiment World Observation} {A : World → Prop}
    (physical model numerical : World → Observation → Int)
    (modelError numericalError modelRisk numericalRisk : Nat)
    (modelCertificate : Derivation E A
      (fun w x => decide (Within (physical w x) (model w x) modelError)) modelRisk)
    (numericalCertificate : Derivation E A
      (fun w x => decide (Within (model w x) (numerical w x) numericalError)) numericalRisk) :
    Derivation E A
      (fun w x => decide (Within (physical w x) (numerical w x) (modelError + numericalError)))
      (modelRisk + numericalRisk) :=
  .consequence (.conjunction modelCertificate numericalCertificate) (by
    intro w _ x both
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both ⊢
    exact Within.compose both.1 both.2)

/-- A bridge is an explicit scientific assumption or separately proved theorem.
    It cannot be constructed from successful simulation alone. -/
structure Bridge {World : Type u} {State : Type v}
    (assumptions : World → Prop) (representation : World → State)
    (modelClaim : State → Prop) (physicalClaim : World → Prop) : Prop where
  sound : ∀ w, assumptions w → modelClaim (representation w) → physicalClaim w

theorem Bridge.transfer {World : Type u} {State : Type v}
    {A : World → Prop} {representation : World → State}
    {P : State → Prop} {Q : World → Prop}
    (bridge : Bridge A representation P Q)
    (modelTheorem : ∀ w, A w → P (representation w)) : ∀ w, A w → Q w := by
  intro w hw
  exact bridge.sound w hw (modelTheorem w hw)

end SciCert
