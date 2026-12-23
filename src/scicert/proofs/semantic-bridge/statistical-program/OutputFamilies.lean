import FiniteLaw
import OutputGoals
import Mathlib.Data.List.Forall2

namespace SciCert.Scientific.FiniteStatistics
open SciCert.Scientific.Objects SciCert.Scientific.Shared SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalEnergy
open scoped SciCert.Scientific.FiniteStatistics

structure FamilyGoal where
  outputs : List OutputGoal
  ideal : List RationalLiteral
  deriving DecidableEq
abbrev FamilyGoal.count (p : FamilyGoal) := p.outputs.length

def FamilyShape (p : FamilyGoal) : Prop :=
  0<p.count ∧ p.count≤256 ∧ p.ideal.length=p.count ∧ ∀ g∈p.outputs,Nonempty (OutputContext g)

def readContexts : (goals : List OutputGoal) → Option (PLift (∀ g∈goals,Nonempty (OutputContext g)))
  | [] => some ⟨by simp⟩
  | head::tail => do
    let context ← readOutputContext head
    let rest ← readContexts tail
    some ⟨by intro g member;rcases List.mem_cons.mp member with same | member
             · subst g;exact ⟨context⟩
             · exact rest.down g member⟩

def readFamilyShape (p : FamilyGoal) : Option (PLift (FamilyShape p)) := do
  if shape : 0<p.count ∧ p.count≤256 ∧ p.ideal.length=p.count then
    let contexts ← readContexts p.outputs
    some ⟨shape.1,shape.2.1,shape.2.2,contexts.down⟩
  else none

/- The claimed ideal value is part of the PURE proposition, not a field hidden
   in a solver witness. It must equal the requested functional on every actual
   weak solution; existence and error bounds are also required. -/
noncomputable def pairMeaning (goal : OutputGoal) (ideal : RationalLiteral) : Prop :=
  ∃ context : OutputContext goal,context.holds ∧
    ∀ u : DirichletField context.geometry,WeakSolution context.material goal.loadVector u →
      nodalOutput context.shape.weightsVector u=(ideal.value : ℝ)
noncomputable def familyMeaning (p : FamilyGoal) : Prop :=
  FamilyShape p ∧ List.Forall₂ pairMeaning p.outputs p.ideal

theorem rationalAt_get (values : List RationalLiteral) (i : Fin values.length) :
    rationalAt values i.val=(values.get i).value := by
  simp [rationalAt]

theorem pairMeaning.bound {goal ideal} (proof : pairMeaning goal ideal) :
    |(goal.reported.value : ℝ)-(ideal.value : ℝ)|≤(goal.outputUpper.value : ℝ) := by
  obtain ⟨context,holds,identity⟩ := proof
  obtain ⟨u,weak⟩ := holds.1
  have bound := (holds.2 u weak).2
  rw [identity u weak] at bound
  simpa only [abs_sub_comm] using bound

theorem familyMeaning.pointwise {p} (proof : familyMeaning p) (ω : Fin p.count) :
    |((p.outputs.get ω).reported.value : ℝ)-(rationalAt p.ideal ω.val : ℝ)|≤((p.outputs.get ω).outputUpper.value : ℝ) := by
  have lt : ω.val<p.ideal.length := by rw [proof.1.2.2.1];exact ω.isLt
  have bound := (proof.2.get ω.isLt lt).bound
  simpa only [rationalAt_get p.ideal ⟨ω.val,lt⟩] using bound

theorem certificate_any_ideal {p} (certificate : IntervalOutput.Certificate p)
    (u : DirichletField certificate.primal.geometry) (weak : WeakSolution certificate.primal.material certificate.primal.sized.load u) :
    nodalOutput certificate.sized.weights u=(certificate.idealRational : ℝ) := by
  rw [← certificate.output.represents,energyPair_symmetric,weak,p1_load_assembly]
  rfl

structure OutputLink (goal : OutputGoal) (ideal : RationalLiteral) (data : IntervalOutput.Data) where
  certificate : IntervalOutput.Certificate data
  source : OutputGoal.ofData data=goal
  identity : certificate.idealRational=ideal.value

theorem OutputLink.meaning {goal ideal data} (link : OutputLink goal ideal data) : pairMeaning goal ideal := by
  rcases link with ⟨certificate,source,identity⟩
  subst goal
  refine ⟨contextOfCertificate certificate,(outputMeaning_iff _).mp (outputCertificate_meaning certificate),?_⟩
  intro u weak
  exact (certificate_any_ideal certificate u weak).trans (congrArg (fun r : Rat => (r : ℝ)) identity)

inductive Links : List OutputGoal → List RationalLiteral → List IntervalOutput.Data → Type where
  | nil : Links [] [] []
  | cons {g q d gs qs ds} : OutputLink g q d → Links gs qs ds → Links (g::gs) (q::qs) (d::ds)

def certifyLinks : (goals : List OutputGoal) → (ideals : List RationalLiteral) → (data : List IntervalOutput.Data) → Option (Links goals ideals data)
  | [],[],[] => some .nil
  | g::gs,q::qs,d::ds => do
      let certificate ← IntervalOutput.certify d
      if source : OutputGoal.ofData d=g then
        if identity : certificate.idealRational=q.value then
          some (.cons ⟨certificate,source,identity⟩ (← certifyLinks gs qs ds))
        else none
      else none
  | _,_,_ => none

theorem Links.meaning {goals ideals data} (links : Links goals ideals data) : List.Forall₂ pairMeaning goals ideals := by
  induction links with
  | nil => exact .nil
  | cons link rest ih => exact .cons link.meaning ih

structure FamilyCertificate (p : FamilyGoal) (data : List IntervalOutput.Data) where
  shape : FamilyShape p
  links : Links p.outputs p.ideal data

def certifyFamily (p : FamilyGoal) (data : List IntervalOutput.Data) : Option (FamilyCertificate p data) := do
  let shape ← readFamilyShape p
  let links ← certifyLinks p.outputs p.ideal data
  some ⟨shape.down,links⟩

theorem FamilyCertificate.meaning {p data} (certificate : FamilyCertificate p data) : familyMeaning p :=
  ⟨certificate.shape,certificate.links.meaning⟩

#print axioms rationalAt_get
#print axioms pairMeaning.bound
#print axioms familyMeaning.pointwise
#print axioms certificate_any_ideal
#print axioms OutputLink.meaning
#print axioms Links.meaning
#print axioms FamilyCertificate.meaning
end SciCert.Scientific.FiniteStatistics
