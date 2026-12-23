import Std

/- Exact discrete compartment trajectories over an explicit Cartesian product
   of initial inventories and one independent rate box per scheduled step.
   Columns of the transition matrix describe transfers out of a compartment. -/
namespace SciCert.CompartmentTrajectory

abbrev Box := List (Rat × Rat)

structure Stage where
  steps : Nat
  bounds : Box
  deriving Repr, DecidableEq

structure Domain where
  transition : List (List Rat)
  initial : Box
  stages : List Stage
  step : Rat
  start : Rat
  finish : Rat
  cap : Rat
  deriving Repr, DecidableEq

/-- At each move, the input is a rate over the step and the state is its end inventory. -/
structure Move where
  rate : List Rat
  state : List Rat
  deriving Repr, DecidableEq

structure Trajectory where
  initial : List Rat
  moves : List Move
  deriving Repr, DecidableEq

abbrev ValidBox (dimension : Nat) (box : Box) : Prop :=
  box.length = dimension ∧ ∀ interval ∈ box, 0 ≤ interval.1 ∧ interval.1 ≤ interval.2

abbrev Belongs (values : List Rat) (box : Box) : Prop :=
  values.length = box.length ∧
    ∀ pair ∈ box.zip values, pair.1.1 ≤ pair.2 ∧ pair.2 ≤ pair.1.2

abbrev ValidState (d : Domain) (state : List Rat) : Prop :=
  state.length = d.initial.length ∧ (∀ x ∈ state, 0 ≤ x) ∧ state.sum ≤ d.cap

/-- Expansion preserves the order and full duration of every stage. -/
def Domain.schedule (d : Domain) : List Box :=
  d.stages.flatMap fun stage => List.replicate stage.steps stage.bounds

/-- A nonnegative, column-substochastic transition can lose mass to the
    environment. Every row and stage must use the same number of compartments. -/
abbrev Domain.WellFormed (d : Domain) : Prop :=
  0 < d.initial.length ∧ 0 < d.step ∧ 0 ≤ d.cap ∧ d.start < d.finish ∧
  ValidBox d.initial.length d.initial ∧ d.transition.length = d.initial.length ∧
  (∀ row ∈ d.transition, row.length = d.initial.length ∧ ∀ x ∈ row, 0 ≤ x) ∧
  (∀ j ∈ List.range d.initial.length, (d.transition.map (fun row => row.getD j 0)).sum ≤ (1 : Rat)) ∧
  (∀ stage ∈ d.stages, 0 < stage.steps ∧ ValidBox d.initial.length stage.bounds)

def advance (d : Domain) (state rate : List Rat) : List Rat :=
  d.transition.zipWith (fun row flow => (row.zipWith (· * ·) state).sum + d.step * flow) rate

/-- Match one move to each scheduled box. Unequal list lengths cannot realize
    the recurrence, including truncating the simulation before the horizon. -/
def Follows (d : Domain) : List Box → List Rat → List Move → Prop
  | [], _, [] => True
  | [], _, _ :: _ => False
  | _ :: _, _, [] => False
  | box :: tail, current, move :: rest =>
      Belongs move.rate box ∧ move.state = advance d current move.rate ∧
      ValidState d move.state ∧ Follows d tail move.state rest

private def decidableFollows (d : Domain) :
    (boxes : List Box) → (current : List Rat) → (moves : List Move) → Decidable (Follows d boxes current moves)
  | [], _, [] => isTrue True.intro
  | [], _, _ :: _ => isFalse id
  | _ :: _, _, [] => isFalse id
  | box :: tail, current, move :: rest =>
      letI := decidableFollows d tail move.state rest
      inferInstanceAs (Decidable (Belongs move.rate box ∧ move.state = advance d current move.rate ∧
        ValidState d move.state ∧ Follows d tail move.state rest))

instance (d : Domain) (boxes : List Box) (current : List Rat) (moves : List Move) :
    Decidable (Follows d boxes current moves) := decidableFollows d boxes current moves

/-- Knot k has the physical time start + k * step. The final knot is exactly
    the adopted finish. Both the initial inventory and every later inventory
    respect the mass cap, including intermediate knots between stage boundaries. -/
abbrev Domain.Realizes (d : Domain) (t : Trajectory) : Prop :=
  d.WellFormed ∧ Belongs t.initial d.initial ∧ ValidState d t.initial ∧
  d.finish = d.start + (t.moves.length : Rat) * d.step ∧
  Follows d d.schedule t.initial t.moves

def Domain.Inhabited (d : Domain) : Prop := ∃ t : Trajectory, d.Realizes t

private def lowerMoves (d : Domain) : List Box → List Rat → List Move
  | [], _ => []
  | box :: tail, current =>
      let rate := box.map Prod.fst
      let next := advance d current rate
      ⟨rate, next⟩ :: lowerMoves d tail next

def Domain.lowerTrajectory (d : Domain) : Trajectory :=
  let initial := d.initial.map Prod.fst
  ⟨initial, lowerMoves d d.schedule initial⟩

def check (d : Domain) : Bool := decide (d.Realizes d.lowerTrajectory)

theorem checked_inhabited (d : Domain) (accepted : check d = true) : d.Inhabited :=
  ⟨d.lowerTrajectory, of_decide_eq_true accepted⟩

def Trajectory.endpoint (t : Trajectory) : List Rat :=
  match t.moves.getLast? with
  | none => t.initial
  | some move => move.state

def endpoint (d : Domain) : List Rat := d.lowerTrajectory.endpoint

def Domain.InhabitedAt (d : Domain) (finalState : List Rat) : Prop :=
  ∃ t : Trajectory, d.Realizes t ∧ t.endpoint = finalState

theorem checked_inhabited_at (d : Domain) (finalState : List Rat) (accepted : check d = true)
    (endpoint_eq : endpoint d = finalState) : d.InhabitedAt finalState :=
  ⟨d.lowerTrajectory, of_decide_eq_true accepted, endpoint_eq⟩

end SciCert.CompartmentTrajectory
