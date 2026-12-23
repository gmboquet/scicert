import SciCert.FEM.LoadFamily
import SciCert.FEM.SourceWitness

/-! Actual fixed-geometry PDE families. Model data owns load coefficients and
parameter intervals; candidate/radius/source witnesses cannot select a target.
Coefficient hypotheses are actual source PDE claims, not reported error flags. -/
namespace SciCert.FEM.Source.Family
open MeasureTheory Set SimplexIntegration
open scoped BigOperators InnerProductSpace

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Model where
  points : List (List ℚ)
  cells : List (List Nat)
  diffusion : ℚ
  parameterCount : Nat
  loads : List (List ℚ)
  box : List Interval
  deriving DecidableEq

structure Candidate where
  coefficients : List (List ℚ)
  deriving DecidableEq

def Model.coefficient (m : Model) (i : Fin (m.parameterCount+1)) : Source.Model :=
  ⟨m.points,m.cells,m.loads[i]?.getD [],m.diffusion⟩
def Candidate.coefficient (c : Candidate) {n : Nat} (i : Fin (n+1)) : Source.Candidate :=
  ⟨c.coefficients[i]?.getD []⟩
def Model.interval (m : Model) (j : Fin m.parameterCount) : Interval :=
  (m.box[j]?).getD ⟨0,0⟩
def Model.Shape (m : Model) : Prop := m.loads.length=m.parameterCount+1 ∧ m.box.length=m.parameterCount
instance (m : Model) : Decidable m.Shape := by unfold Model.Shape;infer_instance

def Model.Good (m : Model) (d : Nat) : Prop :=
  m.Shape ∧ (∀ j,(m.interval j).lower≤(m.interval j).upper) ∧ ∀ i,(m.coefficient i).Good d

def Model.InBox (m : Model) (parameter : Fin m.parameterCount → ℝ) : Prop :=
  ∀ j,((m.interval j).lower : ℝ)≤parameter j ∧ parameter j≤((m.interval j).upper : ℝ)

theorem Model.input_nonempty (m : Model) {d : Nat} (good : m.Good d) :
    ∃ parameter,m.InBox parameter := by
  refine ⟨fun j => ((m.interval j).lower : ℝ),?_⟩
  intro j
  refine ⟨le_rfl,?_⟩
  change ((m.interval j).lower : ℝ)≤((m.interval j).upper : ℝ)
  exact_mod_cast good.2.1 j

def Model.weights (m : Model) (parameter : Fin m.parameterCount → ℝ) : Fin (m.parameterCount+1) → ℝ :=
  Fin.cases 1 parameter

def Model.envelope (m : Model) : Fin (m.parameterCount+1) → ℚ :=
  Fin.cases 1 (fun j => max |(m.interval j).lower| |(m.interval j).upper|)

theorem Model.envelope_nonnegative (m : Model) (i : Fin (m.parameterCount+1)) : 0≤m.envelope i := by
  refine Fin.cases (by norm_num [Model.envelope]) (fun j => ?_) i
  exact (abs_nonneg _).trans (le_max_left _ _)

theorem Model.weights_bounded (m : Model) {parameter : Fin m.parameterCount → ℝ}
    (inside : m.InBox parameter) (i : Fin (m.parameterCount+1)) :
    |m.weights parameter i|≤(m.envelope i : ℝ) := by
  refine Fin.cases (by norm_num [Model.weights,Model.envelope]) (fun j => ?_) i
  change |parameter j|≤((max |(m.interval j).lower| |(m.interval j).upper| : ℚ) : ℝ)
  rw [Rat.cast_max,Rat.cast_abs,Rat.cast_abs]
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (inside j).1)
  · exact (inside j).2.trans ((le_abs_self _).trans (le_max_right _ _))

noncomputable section

def Model.mesh (m : Model) {d : Nat} (good : m.Good d) := (m.coefficient 0).mesh (good.2.2 0)
abbrev Model.domain (m : Model) {d : Nat} (good : m.Good d) := (m.coefficient 0).domain (good.2.2 0)

theorem Model.coefficient_mesh (m : Model) {d : Nat} (good : m.Good d) (i : Fin (m.parameterCount+1)) :
    (m.coefficient i).mesh (good.2.2 i)=m.mesh good := rfl

theorem Model.coefficient_domain (m : Model) {d : Nat} (good : m.Good d) (i : Fin (m.parameterCount+1)) :
    (m.coefficient i).domain (good.2.2 i)=m.domain good := rfl

def Model.sources (m : Model) {d : Nat} (good : m.Good d) (i : Fin (m.parameterCount+1)) : DirichletGraph.Values d :=
  MeshVariationalBridge.loadValues (m.mesh good) (m.coefficient i).load

def Model.problem (m : Model) {d : Nat} (good : m.Good d) :
    Variational.LoadFamily.Model (DirichletGraph.Space d (m.domain good)) m.parameterCount :=
  DirichletGraph.LoadFamily.model (m.domain good) (m.diffusion : ℝ) (m.sources good)

def Model.positive (m : Model) {d : Nat} (good : m.Good d) : (0 : ℝ)<(m.diffusion : ℝ) :=
  (m.coefficient 0).positive (good.2.2 0)

def Model.baseStable (m : Model) {d : Nat} (good : m.Good d)
    (slab : MeshVariationalBridge.Slab (m.mesh good)) : Variational.Stable ((m.problem good).basis 0) :=
  slab.stable (m.diffusion : ℝ) (m.coefficient 0).load (m.positive good)

def Model.gradient (m : Model) {d : Nat} (good : m.Good d) :=
  (DirichletGraph.weightedGradient (m.domain good) (m.diffusion : ℝ) (m.sources good 0) (m.positive good)).map

theorem Model.problem_coefficient (m : Model) {d : Nat} (good : m.Good d) (i : Fin (m.parameterCount+1)) :
    (m.problem good).basis i=(m.coefficient i).problem (good.2.2 i) := rfl

theorem Model.actual_combined_problem (m : Model) {d : Nat} (good : m.Good d)
    (parameter : Fin m.parameterCount → ℝ) :
    (m.problem good).problem (m.weights parameter)=
      DirichletGraph.problem (m.domain good) (m.diffusion : ℝ)
        (∑ i,m.weights parameter i • m.sources good i) :=
  DirichletGraph.LoadFamily.problem_eq _ _ _ _

theorem Model.target_independent (m : Model) {d : Nat} (good : m.Good d)
    (first second : MeshVariationalBridge.Slab (m.mesh good)) (parameter : Fin m.parameterCount → ℝ) :
    (m.problem good).value (m.baseStable good first) (m.weights parameter)=
      (m.problem good).value (m.baseStable good second) (m.weights parameter) :=
  (m.problem good).target_independent _ _ _

def Model.candidateValue (m : Model) {d : Nat} (good : m.Good d) (c : Candidate)
    (i : Fin (m.parameterCount+1)) : DirichletGraph.Values d :=
  (m.coefficient 0).candidateValue (good.2.2 0) (c.coefficient i)

theorem Model.state_unique (m : Model) {d : Nat} (good : m.Good d) (c : Candidate)
    (first second : Fin (m.parameterCount+1) → DirichletGraph.Space d (m.domain good))
    (firstSource : ∀ i,DirichletGraph.values (m.domain good) (first i)=m.candidateValue good c i)
    (secondSource : ∀ i,DirichletGraph.values (m.domain good) (second i)=m.candidateValue good c i) : first=second := by
  funext i
  exact DirichletGraph.values_injective _ ((firstSource i).trans (secondSource i).symm)

structure Claim where
  model : Model
  candidate : Candidate
  radius : ℚ
  deriving DecidableEq

def Claim.coefficient (c : Claim) (i : Fin (c.model.parameterCount+1)) (radius : ℚ) : Source.Claim :=
  ⟨c.model.coefficient i,c.candidate.coefficient i,radius⟩

def Claim.Holds (c : Claim) (d : Nat) : Prop :=
  ∃ good : c.model.Good d,
    c.candidate.coefficients.length=c.model.parameterCount+1 ∧
    (∀ i,(c.candidate.coefficient i).Shape (c.model.coefficient i)) ∧ 0≤c.radius ∧
    ∃ states : Fin (c.model.parameterCount+1) → DirichletGraph.Space d (c.model.domain good),
      (∀ i,DirichletGraph.values (c.model.domain good) (states i)=c.model.candidateValue good c.candidate i) ∧
      Nonempty (MeshVariationalBridge.Slab (c.model.mesh good)) ∧
      ∀ slab : MeshVariationalBridge.Slab (c.model.mesh good),
        ∀ parameter,c.model.InBox parameter →
          ‖c.model.gradient good ((c.model.problem good).value (c.model.baseStable good slab)
              (c.model.weights parameter)-∑ i,c.model.weights parameter i • states i)‖≤(c.radius : ℝ)

/-- Only finite shape/box/radius arithmetic is asserted here. Actual PDE
coefficient conclusions must be supplied as proved source claims. -/
def Claim.Budget (c : Claim) (radii : Fin (c.model.parameterCount+1) → ℚ) : Prop :=
  c.model.Shape ∧ c.candidate.coefficients.length=c.model.parameterCount+1 ∧
  (∀ j,(c.model.interval j).lower≤(c.model.interval j).upper) ∧
  (∀ i,0≤radii i) ∧ 0≤c.radius ∧ ∑ i,c.model.envelope i*radii i≤c.radius
instance (c : Claim) (radii : Fin (c.model.parameterCount+1) → ℚ) : Decidable (c.Budget radii) := by
  unfold Claim.Budget;infer_instance

/-- Real coefficient PDE certificates supply all state/membership/error
premises. The remaining numerical condition is the exact finite box budget. -/
theorem Claim.compose (c : Claim) {d : Nat} (radii : Fin (c.model.parameterCount+1) → ℚ)
    (budget : c.Budget radii)
    (evidence : ∀ i,(c.coefficient i (radii i)).Holds d) : c.Holds d := by
  classical
  have actual := evidence
  simp only [Claim.coefficient,Source.Claim.Holds] at actual
  choose good shapes nonnegative states source slabs bounds using actual
  let familyGood : c.model.Good d := ⟨budget.1,budget.2.2.1,good⟩
  let familyStates : Fin (c.model.parameterCount+1) → DirichletGraph.Space d (c.model.domain familyGood) :=
    fun i => states i
  refine ⟨familyGood,budget.2.1,shapes,budget.2.2.2.2.1,familyStates,?_,?_,?_⟩
  · exact source
  · exact slabs 0
  · intro slab parameter inside
    have coefficientBounds : ∀ i,
        ‖c.model.gradient familyGood ((c.model.problem familyGood).coefficient
          (c.model.baseStable familyGood slab) i-familyStates i)‖≤(radii i : ℝ) := by
      intro i
      exact bounds i slab
    have positiveRadii : ∀ i,(0 : ℝ)≤(radii i : ℝ) := by
      intro i
      exact_mod_cast budget.2.2.2.1 i
    have uniform := (c.model.problem familyGood).uniform_error
      (c.model.baseStable familyGood slab) (c.model.weights parameter) familyStates
      (c.model.gradient familyGood) (fun i => (radii i : ℝ))
      (fun i => (c.model.envelope i : ℝ)) positiveRadii coefficientBounds
      (c.model.weights_bounded inside)
    apply uniform.trans
    change (∑ i,(c.model.envelope i : ℝ)*(radii i : ℝ))≤(c.radius : ℝ)
    exact_mod_cast budget.2.2.2.2.2

def coefficientClaim (claims : List Source.Claim) (k : Nat) : Source.Claim :=
  (claims[k]?).getD ⟨⟨[],[],[],0⟩,⟨[]⟩,0⟩

def Claim.Compatible (c : Claim) (claims : List Source.Claim) : Prop :=
  claims.length=c.model.parameterCount+1 ∧
  (∀ i,c.coefficient i (coefficientClaim claims i).radius=coefficientClaim claims i) ∧
  c.Budget (fun i => (coefficientClaim claims i).radius)
instance (c : Claim) (claims : List Source.Claim) : Decidable (c.Compatible claims) := by
  unfold Claim.Compatible;infer_instance

theorem Claim.from_coefficients (c : Claim) {d : Nat} (claims : List Source.Claim)
    (compatible : c.Compatible claims)
    (proofs : ∀ k : Fin claims.length,(coefficientClaim claims k).Holds d) : c.Holds d := by
  apply c.compose (fun i => (coefficientClaim claims i).radius) compatible.2.2
  intro i
  let index : Fin claims.length := ⟨i.val,by rw [compatible.1];exact i.isLt⟩
  have actual := proofs index
  change (coefficientClaim claims i).Holds d at actual
  rwa [← compatible.2.1 i] at actual

#print axioms SciCert.FEM.Source.Family.Model.input_nonempty
#print axioms SciCert.FEM.Source.Family.Model.envelope_nonnegative
#print axioms SciCert.FEM.Source.Family.Model.weights_bounded
#print axioms SciCert.FEM.Source.Family.Model.coefficient_mesh
#print axioms SciCert.FEM.Source.Family.Model.coefficient_domain
#print axioms SciCert.FEM.Source.Family.Model.problem_coefficient
#print axioms SciCert.FEM.Source.Family.Model.actual_combined_problem
#print axioms SciCert.FEM.Source.Family.Model.target_independent
#print axioms SciCert.FEM.Source.Family.Model.state_unique
#print axioms SciCert.FEM.Source.Family.Claim.compose
#print axioms SciCert.FEM.Source.Family.Claim.from_coefficients
end
end SciCert.FEM.Source.Family
