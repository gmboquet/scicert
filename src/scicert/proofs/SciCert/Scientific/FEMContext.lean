import SciCert.Scientific.Dimensions
import SciCert.Scientific.VariationalTransport
import SciCert.FEM.SourceIntegral

/-! Interpreted type contexts over the actual source-defined Dirichlet graph.
These are reference-coordinate mathematical models. A unit signature or frame
name is not an empirical coordinate/measurement correspondence or scale map. -/
namespace SciCert.Scientific.FEMContext
open SciCert.FEM
open scoped BigOperators
noncomputable section

/-- The model is an index, independent of numerical candidates and radii.
Dimensions and nominal frame/domain context cannot be mixed implicitly. -/
structure Context (d : Nat) (model : Source.Family.Model) where
  signature : Dimensions.Elliptic
  spatial : signature.spatialDimension=d+1
  frame : String

structure Field {d model} (context : Context d model) (good : model.Good d) where
  state : DirichletGraph.Space d (model.domain good)

def Field.sub {d model} {context : Context d model} {good : model.Good d}
    (first second : Field context good) : Field context good := ⟨first.state-second.state⟩

def Field.energy {d model} {context : Context d model} {good : model.Good d}
    (field : Field context good) : Dimensions.Magnitude context.signature.energy :=
  ⟨‖model.gradient good field.state‖,norm_nonneg _⟩

def Field.l2 {d model} {context : Context d model} {good : model.Good d}
    (field : Field context good) :
    Dimensions.Magnitude (context.signature.state+(1/2 : ℚ) • context.signature.volume) :=
  ⟨‖DirichletGraph.values (model.domain good) field.state‖,norm_nonneg _⟩

def Field.form {d model} {context : Context d model} {good : model.Good d}
    (first second : Field context good) : Dimensions.Difference context.signature.energySquared :=
  ⟨(model.problem good).form first.state second.state⟩

def target {d model} (context : Context d model) (good : model.Good d)
    (slab : MeshVariationalBridge.Slab (model.mesh good))
    (parameter : Fin model.parameterCount → ℝ) : Field context good :=
  ⟨(model.problem good).value (model.baseStable good slab) (model.weights parameter)⟩

theorem target_independent {d model} (context : Context d model) (good : model.Good d)
    (first second : MeshVariationalBridge.Slab (model.mesh good)) (parameter : Fin model.parameterCount → ℝ) :
    target context good first parameter=target context good second parameter := by
  unfold target
  congr 1

theorem energy_value {d model} {context : Context d model} {good : model.Good d}
    (field : Field context good) : field.energy.value=‖model.gradient good field.state‖ := rfl

theorem weak_form_units {d model} (context : Context d model) :
    context.signature.energySquared=context.signature.source+context.signature.state+context.signature.volume :=
  context.signature.weak_form_coherent

theorem output_error_units {d model} (context : Context d model) :
    context.signature.slope+context.signature.energy=context.signature.output :=
  context.signature.output_transport_coherent

/-- Actual source-state correspondence and a typed energy-error bound. -/
def Energy {d : Nat} (claim : Source.Family.Claim)
    (context : Context d claim.model) : Prop :=
    ∃ (good : claim.model.Good d) (radius : Dimensions.Magnitude context.signature.energy),
      radius.value=(claim.radius : ℝ) ∧
      ∃ states : Fin (claim.model.parameterCount+1) → Field context good,
        (∀ i,DirichletGraph.values (claim.model.domain good) (states i).state=
          claim.model.candidateValue good claim.candidate i) ∧
        Nonempty (MeshVariationalBridge.Slab (claim.model.mesh good)) ∧
        ∀ slab parameter,claim.model.InBox parameter →
          ((target context good slab parameter).sub
            ⟨∑ i,claim.model.weights parameter i • (states i).state⟩).energy.value≤radius.value

/-- An actual proved source certificate supplies membership, existence and
source-candidate correspondence. Unit labels alone cannot supply a bound. -/
theorem energy_certificate {d : Nat} (claim : Source.Family.Claim)
    (context : Context d claim.model) (proof : claim.Holds d) : Energy claim context := by
  rcases proof with ⟨good,shape,shapes,nonnegative,states,source,slabs,bounds⟩
  refine ⟨good,⟨(claim.radius : ℝ),by exact_mod_cast nonnegative⟩,rfl,
    fun i => ⟨states i⟩,source,slabs,?_⟩
  exact bounds

def integral {d : Nat} (claim : Source.Integral.Claim) (context : Context d claim.family.model)
    (good : claim.family.model.Good d) (field : Field context good) :
    Dimensions.Difference context.signature.output := ⟨claim.output good field.state⟩

theorem integral_value {d : Nat} (claim : Source.Integral.Claim) (context : Context d claim.family.model)
    (good : claim.family.model.Good d) (field : Field context good) :
    (integral claim context good field).value=claim.output good field.state := rfl

def Integral {d : Nat} (claim : Source.Integral.Claim)
    (context : Context d claim.family.model) : Prop :=
    ∃ (good : claim.family.model.Good d) (radius : Dimensions.Magnitude context.signature.output),
      radius.value=(claim.radius : ℝ) ∧
      Nonempty (MeshVariationalBridge.Slab (claim.family.model.mesh good)) ∧
      ∀ slab parameter,claim.family.model.InBox parameter →
        |(integral claim context good (target context good slab parameter)).value-
          (⟨claim.predictor d parameter⟩ : Dimensions.Difference context.signature.output).value|≤radius.value

theorem integral_certificate {d : Nat} (claim : Source.Integral.Claim)
    (context : Context d claim.family.model) (proof : claim.Holds d) : Integral claim context := by
  rcases proof with ⟨good,shape,nonnegative,slabs,bounds⟩
  exact ⟨good,⟨(claim.radius : ℝ),by exact_mod_cast nonnegative⟩,rfl,slabs,bounds⟩

#print axioms target_independent
#print axioms energy_value
#print axioms weak_form_units
#print axioms output_error_units
#print axioms energy_certificate
#print axioms integral_value
#print axioms integral_certificate
end
end SciCert.Scientific.FEMContext
