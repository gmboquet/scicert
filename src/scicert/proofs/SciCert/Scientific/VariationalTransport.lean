import SciCert.FEM.CoerciveProblem

/-! Actual semantic model/norm transport. A map between nominal
source IDs alone cannot supply these all-test-state form/load identities. -/
namespace SciCert.Scientific.VariationalTransport
open SciCert.FEM.Variational
noncomputable section
variable {V W Z H K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

structure Transport (source : Problem V) (target : Problem W) where
  map : V ≃L[ℝ] W
  formScale : ℝ
  nonzero : formScale≠0
  form : ∀ u v,target.form (map u) (map v)=formScale*source.form u v
  load : ∀ v,target.load (map v)=formScale*source.load v

theorem Transport.solution_iff {p : Problem V} {q : Problem W} (t : Transport p q) (u : V) :
    q.IsSolution (t.map u) ↔ p.IsSolution u := by
  constructor
  · intro h v
    have equation := h (t.map v)
    rw [t.form,t.load] at equation
    exact mul_left_cancel₀ t.nonzero equation
  · intro h w
    obtain ⟨v,rfl⟩ := t.map.surjective w
    rw [t.form,t.load,h v]

theorem Transport.defined {p : Problem V} {q : Problem W} (t : Transport p q) (defined : p.Defined) : q.Defined := by
  rcases defined with ⟨u,solution,unique⟩
  refine ⟨t.map u,(t.solution_iff u).mpr solution,?_⟩
  intro other otherSolution
  have original : p.IsSolution (t.map.symm other) := (t.solution_iff _).mp (by simpa using otherSolution)
  have same := unique _ original
  calc
    other=t.map (t.map.symm other) := (t.map.apply_symm_apply other).symm
    _ =t.map u := congrArg t.map same

theorem Transport.target {p : Problem V} {q : Problem W} (t : Transport p q)
    (sourceDefined : p.Defined) (targetDefined : q.Defined) :
    q.value targetDefined=t.map (p.value sourceDefined) :=
  (q.value_unique targetDefined _ ((t.solution_iff _).mpr (p.value_spec sourceDefined))).symm

def Transport.compose {p : Problem V} {q : Problem W} {r : Problem Z}
    (first : Transport p q) (second : Transport q r) : Transport p r where
  map := first.map.trans second.map
  formScale := second.formScale*first.formScale
  nonzero := mul_ne_zero second.nonzero first.nonzero
  form u v := by
    change r.form (second.map (first.map u)) (second.map (first.map v))=_
    rw [second.form,first.form];ring
  load v := by
    change r.load (second.map (first.map v))=_
    rw [second.load,first.load];ring

theorem Transport.target_composes {p : Problem V} {q : Problem W} {r : Problem Z}
    (first : Transport p q) (second : Transport q r) (defined : p.Defined) :
    r.value ((first.compose second).defined defined)=
      second.map (first.map (p.value defined)) := (first.compose second).target _ _

theorem Transport.norm_error {p : Problem V} {q : Problem W} (t : Transport p q)
    (sourceDefined : p.Defined) (targetDefined : q.Defined)
    (sourceNorm : V →L[ℝ] H) (targetNorm : W →L[ℝ] K)
    (factor radius : ℝ) (nonnegative : 0≤factor)
    (normMap : ∀ v,‖targetNorm (t.map v)‖=factor*‖sourceNorm v‖)
    (candidate : V) (error : ‖sourceNorm (p.value sourceDefined-candidate)‖≤radius) :
    ‖targetNorm (q.value targetDefined-t.map candidate)‖≤factor*radius := by
  rw [t.target sourceDefined targetDefined,← map_sub,normMap]
  exact mul_le_mul_of_nonneg_left error nonnegative

theorem Transport.output_error {p : Problem V} {q : Problem W} (t : Transport p q)
    (sourceDefined : p.Defined) (targetDefined : q.Defined)
    (sourceOutput : V →L[ℝ] ℝ) (targetOutput : W →L[ℝ] ℝ)
    (factor radius : ℝ) (outputMap : ∀ v,targetOutput (t.map v)=factor*sourceOutput v)
    (candidate : V) (error : |sourceOutput (p.value sourceDefined)-sourceOutput candidate|≤radius) :
    |targetOutput (q.value targetDefined)-targetOutput (t.map candidate)|≤|factor| * radius := by
  rw [t.target sourceDefined targetDefined,outputMap,outputMap,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left error (abs_nonneg _)

/-- The model-defined solution set is actual variational semantics, not a
candidate coefficient vector or a nominal source label. -/
def solutionSet (p : Problem V) : Set V := {u | p.IsSolution u}

theorem mem_solutionSet (p : Problem V) (u : V) :
    u ∈ solutionSet p ↔ p.IsSolution u := Iff.rfl

/-- A scalar QoI denotes the image of the whole solution set.  In a nonunique
model this remains set-valued; no default solution is selected. -/
def outputTarget (p : Problem V) (output : V →L[ℝ] ℝ) : Set ℝ :=
  output '' solutionSet p

theorem outputTarget_nonempty (p : Problem V) (output : V →L[ℝ] ℝ)
    (defined : p.Defined) : (outputTarget p output).Nonempty := by
  refine ⟨output (p.value defined), p.value defined, p.value_spec defined, rfl⟩

theorem outputTarget_unique (p : Problem V) (output : V →L[ℝ] ℝ)
    (defined : p.Defined) : ∃! value, value ∈ outputTarget p output := by
  refine ⟨output (p.value defined), ⟨p.value defined, p.value_spec defined, rfl⟩, ?_⟩
  intro other membership
  rcases membership with ⟨u, solution, rfl⟩
  rw [p.value_unique defined u solution]

/-- Form/load transport maps exactly the solution set, not merely names of
source and destination models. -/
theorem Transport.solutionSet {p : Problem V} {q : Problem W} (t : Transport p q) :
    solutionSet q = t.map '' solutionSet p := by
  ext w
  constructor
  · intro targetSolution
    refine ⟨t.map.symm w, ?_, t.map.apply_symm_apply w⟩
    apply (t.solution_iff (t.map.symm w)).mp
    simpa using targetSolution
  · rintro ⟨u, sourceSolution, rfl⟩
    exact (t.solution_iff u).mpr sourceSolution

/-- Compatible scalar outputs preserve the actual model-defined target set.
This is the set-level counterpart of `Transport.output_error`. -/
theorem Transport.outputTarget {p : Problem V} {q : Problem W} (t : Transport p q)
    (sourceOutput : V →L[ℝ] ℝ) (targetOutput : W →L[ℝ] ℝ)
    (outputMap : ∀ v, targetOutput (t.map v) = sourceOutput v) :
    outputTarget q targetOutput = outputTarget p sourceOutput := by
  ext value
  constructor
  · rintro ⟨w, targetSolution, rfl⟩
    refine ⟨t.map.symm w, ?_, ?_⟩
    · apply (t.solution_iff (t.map.symm w)).mp
      simpa using targetSolution
    · rw [← outputMap, t.map.apply_symm_apply]
  · rintro ⟨v, sourceSolution, rfl⟩
    refine ⟨t.map v, (t.solution_iff v).mpr sourceSolution, outputMap v⟩

#print axioms outputTarget_nonempty
#print axioms outputTarget_unique
#print axioms Transport.solutionSet
#print axioms Transport.outputTarget
#print axioms Transport.solution_iff
#print axioms Transport.defined
#print axioms Transport.target
#print axioms Transport.target_composes
#print axioms Transport.norm_error
#print axioms Transport.output_error
end
end SciCert.Scientific.VariationalTransport
