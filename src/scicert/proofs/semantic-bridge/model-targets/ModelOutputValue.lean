import OutputFamilies
import ScientificModel

namespace SciCert.Scientific.ModelTargets
open SciCert.Scientific.Shared SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalEnergy

/- A scientific output is defined by the requested MODEL, not by an exact
   rational value supplied by a producer. Existence and uniqueness are explicit.
   A total default outside that domain can never justify a certificate. -/
noncomputable def outputValues (g : OutputGoal) (q : ℝ) : Prop :=
  modelValues (OutputModel.ofGoal g) q

noncomputable def WellDefinedOutput (g : OutputGoal) : Prop := ∃! q,outputValues g q

noncomputable def modelValue (g : OutputGoal) : ℝ := modelOutput (OutputModel.ofGoal g)

noncomputable def modelOutputMeaning (g : OutputGoal) : Prop := outputMeaning g ∧ WellDefinedOutput g

theorem modelValue_spec {g} (defined : WellDefinedOutput g) : outputValues g (modelValue g) := by
  exact modelOutput_spec defined

theorem modelValue_eq {g q} (defined : WellDefinedOutput g) (value : outputValues g q) : modelValue g=q := by
  exact modelOutput_eq defined value

theorem modelValue_numeric_fields_invariant (g : OutputGoal) (candidate : List Objects.RationalLiteral)
    (energyUpper outputUpper reported : Objects.RationalLiteral) :
    modelValue {g with candidate:=candidate,energyUpper:=energyUpper,outputUpper:=outputUpper,reported:=reported}=modelValue g := rfl

theorem certificate_value {data} (certificate : IntervalOutput.Certificate data) :
    outputValues (OutputGoal.ofData data) (certificate.idealRational : ℝ) := by
  let context := contextOfCertificate certificate
  have holds := (outputMeaning_iff context).mp (outputCertificate_meaning certificate)
  obtain ⟨u,weak⟩ := holds.1
  exact ⟨modelContextOfOutput context,u,weak,FiniteStatistics.certificate_any_ideal certificate u weak⟩

theorem certificate_output_unique {data} (certificate : IntervalOutput.Certificate data) {q}
    (value : outputValues (OutputGoal.ofData data) q) : q=(certificate.idealRational : ℝ) := by
  obtain ⟨context,u,weak,identity⟩ := value
  have same := modelContext_unique context (modelContextOfOutput (contextOfCertificate certificate))
  cases same
  exact identity.symm.trans (FiniteStatistics.certificate_any_ideal certificate u weak)

theorem certificate_wellDefined {data} (certificate : IntervalOutput.Certificate data) :
    WellDefinedOutput (OutputGoal.ofData data) :=
  ⟨(certificate.idealRational : ℝ),certificate_value certificate,fun _ value => certificate_output_unique certificate value⟩

theorem certificate_meaning {data} (certificate : IntervalOutput.Certificate data) :
    modelOutputMeaning (OutputGoal.ofData data) :=
  ⟨outputCertificate_meaning certificate,certificate_wellDefined certificate⟩

/- This bound uses only the pure model-output proposition. It does not require
   an exact ideal literal or inspect a solver witness. -/
theorem modelOutputMeaning.bound {g} (proof : modelOutputMeaning g) :
    |(g.reported.value : ℝ)-modelValue g|≤(g.outputUpper.value : ℝ) := by
  obtain ⟨context,u,weak,identity⟩ := modelValue_spec proof.2
  obtain ⟨other,holds⟩ := proof.1
  have same := modelContext_unique context (modelContextOfOutput other)
  cases same
  change nodalOutput other.shape.weightsVector u=modelValue g at identity
  have bound := (holds.2 u weak).2
  rw [identity] at bound
  simpa only [abs_sub_comm] using bound

theorem modelOutputMeaning.range {g} (proof : modelOutputMeaning g) (lower upper : ℝ)
    (lowerBound : lower≤(g.reported.value : ℝ)-(g.outputUpper.value : ℝ))
    (upperBound : (g.reported.value : ℝ)+(g.outputUpper.value : ℝ)≤upper) :
    modelValue g∈Set.Icc lower upper := by
  have bounds := abs_le.mp proof.bound
  constructor <;> linarith [bounds.1,bounds.2]

#print axioms modelValue_spec
#print axioms modelValue_eq
#print axioms modelValue_numeric_fields_invariant
#print axioms certificate_value
#print axioms certificate_output_unique
#print axioms certificate_wellDefined
#print axioms certificate_meaning
#print axioms modelOutputMeaning.bound
#print axioms modelOutputMeaning.range
end SciCert.Scientific.ModelTargets
