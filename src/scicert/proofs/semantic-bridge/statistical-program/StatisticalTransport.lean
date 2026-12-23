import OutputFamilies

namespace SciCert.Scientific.FiniteStatistics
open MeasureTheory SciCert.Scientific.Objects SciCert.Scientific.Shared
open scoped SciCert.Scientific.FiniteStatistics

def FamilyGoal.reports (p : FamilyGoal) := p.outputs.map OutputGoal.reported
def FamilyGoal.errors (p : FamilyGoal) := p.outputs.map OutputGoal.outputUpper
def FamilyGoal.computedAt (p : FamilyGoal) (i : Nat) := rationalAt p.reports i
def FamilyGoal.errorAt (p : FamilyGoal) (i : Nat) := rationalAt p.errors i

theorem FamilyGoal.report_get (p : FamilyGoal) (ω : Fin p.count) :
    p.computedAt ω.val=(p.outputs.get ω).reported.value := by
  simpa [FamilyGoal.computedAt,FamilyGoal.reports] using rationalAt_get (p.outputs.map OutputGoal.reported) ⟨ω.val,by simpa using ω.isLt⟩
theorem FamilyGoal.error_get (p : FamilyGoal) (ω : Fin p.count) :
    p.errorAt ω.val=(p.outputs.get ω).outputUpper.value := by
  simpa [FamilyGoal.errorAt,FamilyGoal.errors] using rationalAt_get (p.outputs.map OutputGoal.outputUpper) ⟨ω.val,by simpa using ω.isLt⟩

theorem familyMeaning.error_nonnegative {p} (proof : familyMeaning p) (ω : Fin p.count) : 0≤p.errorAt ω.val := by
  obtain ⟨context⟩ := proof.1.2.2.2 (p.outputs.get ω) (List.get_mem _ _)
  rw [p.error_get ω]
  exact context.shape.output_nonnegative

noncomputable def familyMeaning.numerical {p : CoverageGoal} (shape : CoverageShape p) {family : FamilyGoal}
    (proof : familyMeaning family) (count : family.count=p.law.outcomes) (identity : p.estimates=family.ideal) :
    General.NumericalApproximation (p.law.experiment shape.1) (p.scope shape) (p.procedure shape) :=
  General.NumericalApproximation.deterministic
    (fun ω => (family.computedAt ω.val : ℝ)) (fun ω => (family.errorAt ω.val : ℝ))
    (by
      intro ω
      have lt : ω.val<family.count := by rw [count];exact ω.isLt
      change (0 : ℝ)≤(family.errorAt ω.val : ℝ)
      exact_mod_cast proof.error_nonnegative ⟨ω.val,lt⟩)
    (by
      intro ω
      have lt : ω.val<family.count := by rw [count];exact ω.isLt
      have bound := proof.pointwise ⟨ω.val,lt⟩
      rw [← family.report_get ⟨ω.val,lt⟩,← family.error_get ⟨ω.val,lt⟩] at bound
      change |(family.computedAt ω.val : ℝ)-(p.estimate ω : ℝ)|≤(family.errorAt ω.val : ℝ)
      simpa only [CoverageGoal.estimate,identity] using bound)

/- Fixed law/scope/target identity is structural. Radii and risk are separate
   requested bounds and may be WIDENED only by an explicit checked inequality. -/
def transportTarget (source : CoverageGoal) (family : FamilyGoal) (radii : List RationalLiteral) (risk : RationalLiteral) : CoverageGoal :=
  {source with estimates:=family.reports,radii:=radii,risk:=risk}

structure TransportCertificate (source : CoverageGoal) (family : FamilyGoal) (target : CoverageGoal) : Type where
  targetShape : CoverageShape target
  targetSource : target=transportTarget source family target.radii target.risk
  outcomes : family.count=source.law.outcomes
  ideal : source.estimates=family.ideal
  radius : ∀ ω : Fin source.law.outcomes,source.radius ω+family.errorAt ω.val≤rationalAt target.radii ω.val
  risk : source.risk.value≤target.risk.value

def certifyTransport (source : CoverageGoal) (family : FamilyGoal) (target : CoverageGoal) : Option (TransportCertificate source family target) := do
  let shape ← readCoverageShape target
  if same : target=transportTarget source family target.radii target.risk then
    if count : family.count=source.law.outcomes then
      if ideal : source.estimates=family.ideal then
        if radius : ∀ ω : Fin source.law.outcomes,source.radius ω+family.errorAt ω.val≤rationalAt target.radii ω.val then
          if risk : source.risk.value≤target.risk.value then some ⟨shape.down,same,count,ideal,radius,risk⟩ else none
        else none
      else none
    else none
  else none

theorem TransportCertificate.meaning {source family target} (certificate : TransportCertificate source family target)
    (statistical : coverageMeaning source) (numerical : familyMeaning family) : coverageMeaning target := by
  let lifted := (generalOfMeaning statistical).transport
    (numerical.numerical statistical.1 certificate.outcomes certificate.ideal)
  have sourceRisk : lifted.risk=(source.risk.value : ℝ) := by
    change min 1 ((source.risk.value : ℝ)+0)=(source.risk.value : ℝ)
    rw [add_zero,min_eq_right]
    exact_mod_cast statistical.1.2.2.2.2.2.2.2.2.2
  let result := transportTarget source family target.radii target.risk
  have shape : CoverageShape result := Eq.mp (congrArg CoverageShape certificate.targetSource) certificate.targetShape
  have proof : coverageMeaning result := by
    refine ⟨shape,?_⟩
    intro θ selected
    letI := source.law.probability statistical.1.1 θ
    have bound := lifted.coverage θ selected
    rw [sourceRisk] at bound
    apply le_trans ?_ (show (source.risk.value : ℝ)≤(target.risk.value : ℝ) by exact_mod_cast certificate.risk)
    apply le_trans ?_ bound
    apply measureReal_mono (h₂:=by change (source.law.measure θ) _ ≠ ⊤;exact measure_ne_top _ _)
    intro ω failure
    change (rationalAt target.radii ω.val : ℝ) < |(family.computedAt ω.val : ℝ)-(source.target θ : ℝ)| at failure
    have budget : (source.radius ω : ℝ)+(family.errorAt ω.val : ℝ)≤(rationalAt target.radii ω.val : ℝ) := by exact_mod_cast certificate.radius ω
    change (source.radius ω : ℝ)+(family.errorAt ω.val : ℝ) < |(family.computedAt ω.val : ℝ)-(source.target θ : ℝ)|
    exact lt_of_le_of_lt budget failure
  exact Eq.mpr (congrArg coverageMeaning certificate.targetSource) proof

#print axioms FamilyGoal.report_get
#print axioms FamilyGoal.error_get
#print axioms familyMeaning.error_nonnegative
#print axioms familyMeaning.numerical
#print axioms TransportCertificate.meaning
end SciCert.Scientific.FiniteStatistics
