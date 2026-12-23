import SciCert.Scientific.FEMContext
import SciCert.Statistics.FEMMean

/-! Scientific types interpreted in the actual reference-coordinate PDE/law.
A declaration defines the mathematical units of the reference model. It is not
a physical chart, calibration, acquisition warrant or a coordinate transport. -/
namespace SciCert.Scientific.TypedFEM
open SciCert.FEM
open scoped BigOperators
noncomputable section

structure Declaration where
  signature : Dimensions.Elliptic
  frame : String
  deriving DecidableEq

structure IntegralClaim where
  base : Source.Integral.Claim
  declaration : Declaration
  energyType : Dimensions.Exponents
  outputType : Dimensions.Exponents
  deriving DecidableEq

def IntegralClaim.Compatible (c : IntegralClaim) (d : Nat) : Prop :=
  c.declaration.signature.spatialDimension=d+1 ∧
  c.energyType=c.declaration.signature.energy ∧ c.outputType=c.declaration.signature.output
instance (c : IntegralClaim) (d : Nat) : Decidable (c.Compatible d) := by
  unfold IntegralClaim.Compatible;infer_instance

def IntegralClaim.context (c : IntegralClaim) {d : Nat} (valid : c.Compatible d) :
    FEMContext.Context d c.base.family.model := ⟨c.declaration.signature,valid.1,c.declaration.frame⟩

def IntegralClaim.denotation (c : IntegralClaim) (d : Nat) : Prop :=
  ∃ valid : c.Compatible d,
    FEMContext.Energy c.base.family (c.context valid) ∧ FEMContext.Integral c.base (c.context valid)

theorem IntegralClaim.compose (c : IntegralClaim) {d : Nat} (valid : c.Compatible d)
    (family : c.base.family.Holds d) (output : c.base.Holds d) : c.denotation d :=
  ⟨valid,FEMContext.energy_certificate _ _ family,FEMContext.integral_certificate _ _ output⟩

/-- The context remains an index of values even if dimensions happen to agree.
Combining values from different models/frames requires an explicit transport. -/
structure Output {d model} (context : FEMContext.Context d model) where
  quantity : Dimensions.Difference context.signature.output

structure Interval {d model} (context : FEMContext.Context d model) where
  lower : Output context
  upper : Output context

def Interval.Contains {d model} {context : FEMContext.Context d model}
    (interval : Interval context) (value : Output context) : Prop :=
  interval.lower.quantity.value ≤ value.quantity.value ∧ value.quantity.value ≤ interval.upper.quantity.value

structure MeanClaim where
  procedure : SciCert.Statistics.FEMMean.BoxClaim
  declaration : Declaration
  energyType : Dimensions.Exponents
  outputType : Dimensions.Exponents
  deriving DecidableEq

def MeanClaim.output (c : MeanClaim) : IntegralClaim :=
  ⟨c.procedure.base.output,c.declaration,c.energyType,c.outputType⟩

def MeanClaim.mean (c : MeanClaim) {d : Nat} (valid : c.output.Compatible d)
    (good : c.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.procedure.base.output.family.model.mesh good)) :
    Output (c.output.context valid) := ⟨⟨c.procedure.base.mean good slab⟩⟩

theorem MeanClaim.mean_value (c : MeanClaim) {d : Nat} (valid : c.output.Compatible d)
    (good : c.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.procedure.base.output.family.model.mesh good)) :
    (c.mean valid good slab).quantity.value=
      ∫ parameter,c.procedure.base.output.target good slab parameter.val ∂c.procedure.base.law good := rfl

def MeanClaim.interval (c : MeanClaim) {d : Nat} (valid : c.output.Compatible d)
    (sample : Fin c.procedure.base.statistics.count → c.procedure.base.Input) :
    Interval (c.output.context valid) :=
  let center := (∑ i,c.procedure.base.output.predictor d (sample i).val)/(c.procedure.base.statistics.count : ℝ)
  ⟨⟨⟨center-(c.procedure.base.statistics.totalRadius : ℝ)⟩⟩,
    ⟨⟨center+(c.procedure.base.statistics.totalRadius : ℝ)⟩⟩⟩

def MeanClaim.Coverage (c : MeanClaim) (d : Nat) (valid : c.output.Compatible d) : Prop :=
  ∃ (good : c.procedure.base.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.procedure.base.output.family.model.mesh good)),
    (c.procedure.base.samples good c.procedure.base.statistics.count).real
      {sample | ¬ (c.interval valid sample).Contains (c.mean valid good slab)}≤
        (c.procedure.base.statistics.risk : ℝ)

def MeanClaim.denotation (c : MeanClaim) (d : Nat) : Prop :=
  c.output.denotation d ∧ c.procedure.denotation d ∧
  ∃ valid : c.output.Compatible d,c.Coverage d valid

theorem MeanClaim.coverage (c : MeanClaim) {d : Nat} (valid : c.output.Compatible d)
    (procedure : c.procedure.denotation d) : c.Coverage d valid := procedure.2

theorem MeanClaim.compose (c : MeanClaim) {d : Nat} (output : c.output.denotation d)
    (procedure : c.procedure.denotation d) : c.denotation d := by
  rcases output with ⟨valid,evidence⟩
  exact ⟨⟨valid,evidence⟩,procedure,valid,c.coverage valid procedure⟩

#print axioms IntegralClaim.compose
#print axioms MeanClaim.mean_value
#print axioms MeanClaim.coverage
#print axioms MeanClaim.compose
end
end SciCert.Scientific.TypedFEM
