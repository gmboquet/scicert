import SciCert.Scientific.UnitScale
import SciCert.Scientific.TypedFEM

/-! Actual unit readings of source-defined PDE quantities and mean coverage.
Unit readings do not change the physical coordinate map or the sampling law. -/
namespace SciCert.Scientific.UnitFEMMean
open SciCert.FEM MeasureTheory
open scoped BigOperators
noncomputable section

structure Bounds where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Claim where
  base : TypedFEM.MeanClaim
  units : Dimensions.Exponents
  energyScale : Bounds
  outputScale : Bounds
  energyRadius : ℚ
  outputRadius : ℚ
  totalRadius : ℚ
  deriving DecidableEq

def Claim.energy (c : Claim) : UnitScale.Claim :=
  ⟨c.units,c.base.declaration.signature.energy,c.energyScale.lower,c.energyScale.upper⟩
def Claim.output (c : Claim) : UnitScale.Claim :=
  ⟨c.units,c.base.declaration.signature.output,c.outputScale.lower,c.outputScale.upper⟩

def Claim.Valid (c : Claim) : Prop :=
  0≤c.energyRadius ∧ 0≤c.outputRadius ∧ 0≤c.totalRadius ∧
  c.base.procedure.base.output.family.radius≤c.energyScale.lower*c.energyRadius ∧
  c.base.procedure.base.output.radius≤c.outputScale.lower*c.outputRadius ∧
  c.base.procedure.base.statistics.totalRadius≤c.outputScale.lower*c.totalRadius
instance (c : Claim) : Decidable c.Valid := by unfold Claim.Valid;infer_instance

def Claim.system (c : Claim) (positive : ∀ i,0<c.units i) : UnitScales.System :=
  (⟨c.units,positive⟩ : UnitScales.RationalSystem).actual

structure OutputReading {d model} (context : FEMContext.Context d model) (system : UnitScales.System) where
  quantity : UnitScales.Reading system context.signature.output

structure IntervalReading {d model} (context : FEMContext.Context d model) (system : UnitScales.System) where
  lower : OutputReading context system
  upper : OutputReading context system

def IntervalReading.Contains {d model} {context : FEMContext.Context d model} {system}
    (interval : IntervalReading context system) (value : OutputReading context system) : Prop :=
  interval.lower.quantity.value ≤ value.quantity.value ∧ value.quantity.value ≤ interval.upper.quantity.value

def readOutput {d model} (context : FEMContext.Context d model) (system : UnitScales.System)
    (value : Dimensions.Difference context.signature.output) : OutputReading context system :=
  ⟨UnitScales.fromReference system value⟩

def Claim.Energy (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) : Prop :=
  ∃ (good : c.base.procedure.base.output.family.model.Good d)
    (states : Fin (c.base.procedure.base.output.family.model.parameterCount+1) →
      FEMContext.Field (c.base.output.context compatible) good),
    (∀ i,DirichletGraph.values (c.base.procedure.base.output.family.model.domain good) (states i).state=
      c.base.procedure.base.output.family.model.candidateValue good c.base.procedure.base.output.family.candidate i) ∧
    Nonempty (MeshVariationalBridge.Slab (c.base.procedure.base.output.family.model.mesh good)) ∧
    ∀ slab parameter,c.base.procedure.base.output.family.model.InBox parameter →
      (UnitScales.fromMagnitude (c.system positive)
        ((FEMContext.target (c.base.output.context compatible) good slab parameter).sub
          ⟨∑ i,c.base.procedure.base.output.family.model.weights parameter i • (states i).state⟩).energy).value≤
            (c.energyRadius : ℝ)

theorem Claim.energy_bound (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (valid : c.Valid) (scale : c.energy.denotation)
    (source : FEMContext.Energy c.base.procedure.base.output.family (c.base.output.context compatible)) :
    c.Energy compatible positive := by
  rcases source with ⟨good,radius,radiusValue,states,correspondence,slabs,bounds⟩
  refine ⟨good,states,correspondence,slabs,?_⟩
  intro slab parameter inside
  change _/c.energy.scale≤(c.energyRadius : ℝ)
  apply c.energy.radius_bound scale _ (c.base.procedure.base.output.family.radius : ℝ) _
    (by exact_mod_cast valid.1) (by exact_mod_cast valid.2.2.2.1)
  have bound := bounds slab parameter inside
  rw [radiusValue] at bound
  exact bound

def Claim.Integral (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) : Prop :=
  ∃ (good : c.base.procedure.base.output.family.model.Good d),
    Nonempty (MeshVariationalBridge.Slab (c.base.procedure.base.output.family.model.mesh good)) ∧
    ∀ slab parameter,c.base.procedure.base.output.family.model.InBox parameter →
      |(readOutput (c.base.output.context compatible) (c.system positive)
          (FEMContext.integral c.base.procedure.base.output (c.base.output.context compatible) good
            (FEMContext.target (c.base.output.context compatible) good slab parameter))).quantity.value-
        (readOutput (c.base.output.context compatible) (c.system positive)
          ⟨c.base.procedure.base.output.predictor d parameter⟩).quantity.value|≤(c.outputRadius : ℝ)

theorem Claim.integral_bound (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (valid : c.Valid) (scale : c.output.denotation)
    (source : FEMContext.Integral c.base.procedure.base.output (c.base.output.context compatible)) :
    c.Integral compatible positive := by
  rcases source with ⟨good,radius,radiusValue,slabs,bounds⟩
  refine ⟨good,slabs,?_⟩
  intro slab parameter inside
  change |_/c.output.scale-_/c.output.scale|≤(c.outputRadius : ℝ)
  rw [← sub_div,abs_div,abs_of_pos (c.output.scale_positive scale)]
  apply c.output.radius_bound scale _ (c.base.procedure.base.output.radius : ℝ) _
    (by exact_mod_cast valid.2.1) (by exact_mod_cast valid.2.2.2.2.1)
  have bound := bounds slab parameter inside
  rw [radiusValue] at bound
  exact bound

def Claim.mean (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (good : c.base.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.base.procedure.base.output.family.model.mesh good)) :
    OutputReading (c.base.output.context compatible) (c.system positive) :=
  readOutput _ _ (c.base.mean compatible good slab).quantity

theorem Claim.mean_integral (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (good : c.base.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.base.procedure.base.output.family.model.mesh good)) :
    (c.mean compatible positive good slab).quantity.value=
      ∫ parameter,c.base.procedure.base.output.target good slab parameter.val/c.output.scale ∂c.base.procedure.base.law good :=
  (integral_div _ _).symm

def Claim.interval (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (sample : Fin c.base.procedure.base.statistics.count → c.base.procedure.base.Input) :
    IntervalReading (c.base.output.context compatible) (c.system positive) :=
  let center := ((∑ i,c.base.procedure.base.output.predictor d (sample i).val)/
    (c.base.procedure.base.statistics.count : ℝ))/c.output.scale
  ⟨⟨⟨center-(c.totalRadius : ℝ)⟩⟩,⟨⟨center+(c.totalRadius : ℝ)⟩⟩⟩

def Claim.Coverage (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) : Prop :=
  ∃ (good : c.base.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.base.procedure.base.output.family.model.mesh good)),
    (c.base.procedure.base.samples good c.base.procedure.base.statistics.count).real
      {sample | ¬ (c.interval compatible positive sample).Contains (c.mean compatible positive good slab)}≤
        (c.base.procedure.base.statistics.risk : ℝ)

theorem Claim.coverage (c : Claim) {d : Nat} (compatible : c.base.output.Compatible d)
    (positive : ∀ i,0<c.units i) (valid : c.Valid) (scale : c.output.denotation)
    (source : c.base.Coverage d compatible) : c.Coverage compatible positive := by
  rcases source with ⟨good,slab,coverage⟩
  refine ⟨good,slab,?_⟩
  exact c.output.coverage_transport scale (c.base.procedure.base.samples good c.base.procedure.base.statistics.count)
    (fun sample => (∑ i,c.base.procedure.base.output.predictor d (sample i).val)/
      (c.base.procedure.base.statistics.count : ℝ)) (c.base.procedure.base.mean good slab)
    (c.base.procedure.base.statistics.totalRadius : ℝ) (c.totalRadius : ℝ) _
    (by exact_mod_cast valid.2.2.1) (by exact_mod_cast valid.2.2.2.2.2) coverage

def Claim.denotation (c : Claim) (d : Nat) : Prop :=
  c.base.denotation d ∧ c.energy.denotation ∧ c.output.denotation ∧ c.Valid ∧
    ∃ (compatible : c.base.output.Compatible d) (positive : ∀ i,0<c.units i),
      c.Energy compatible positive ∧ c.Integral compatible positive ∧ c.Coverage compatible positive

theorem Claim.compose (c : Claim) {d : Nat} (valid : c.Valid) (energy : c.energy.denotation)
    (output : c.output.denotation) (base : c.base.denotation d) : c.denotation d := by
  rcases base.1 with ⟨compatible,energyBound,integralBound⟩
  exact ⟨base,energy,output,valid,compatible,energy.1,
    c.energy_bound compatible energy.1 valid energy energyBound,
    c.integral_bound compatible energy.1 valid output integralBound,
    c.coverage compatible energy.1 valid output (c.base.coverage compatible base.2.1)⟩

#print axioms Claim.energy_bound
#print axioms Claim.integral_bound
#print axioms Claim.mean_integral
#print axioms Claim.coverage
#print axioms Claim.compose
end
end SciCert.Scientific.UnitFEMMean
