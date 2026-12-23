import IntervalEnergySpace
import VariationalCertificates

namespace SciCert.Scientific.IntervalEnergy
open SciCert.Scientific.General SciCert.Scientific.IntervalFEM
open scoped InnerProductSpace
noncomputable section

/- The load is a continuous extension of the ACTUAL source load on a dense
   class. Its source agreement and uniqueness are proved below, so choosing a
   checked existence witness cannot quietly change the completed problem. -/
def completedLoad {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux) : Space material →L[ℝ] ℝ :=
  innerSL ℝ (embed material poisson.field)

theorem completedLoad_source {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux) (v : DirichletField mesh) :
    completedLoad poisson (embed material v)=loadPair load v := by
  change ⟪embed material poisson.field,embed material v⟫_ℝ = _
  rw [inner_embed];exact poisson.weak_solution v

theorem completedLoad_unique {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux)
    (other : Space material →L[ℝ] ℝ)
    (agreement : ∀ v : DirichletField mesh,other (embed material v)=loadPair load v) : other=completedLoad poisson := by
  apply DFunLike.ext'
  apply (embed_dense material).equalizer other.continuous (completedLoad poisson).continuous
  funext v;change other (embed material v)=completedLoad poisson (embed material v);rw [agreement,completedLoad_source]

def completedProblem {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux) : VariationalProblem (Space material) :=
  ⟨innerₗ (Space material),(completedLoad poisson).toLinearMap⟩

def completedWellPosed {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux) : WellPosed (completedProblem poisson) where
  solution := embed material poisson.field
  equation := fun _ => rfl
  coercivity := 1
  positive := zero_lt_one
  coercive := by intro v;change 1*‖v‖^2≤⟪v,v⟫_ℝ;rw [one_mul,real_inner_self_eq_norm_sq]

theorem weak_solution_embedding {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux)
    (u : DirichletField mesh) (weak : WeakSolution material load u) :
    embed material u=(completedWellPosed poisson).solution := by
  have sameLoad : innerSL ℝ (embed material u)=completedLoad poisson :=
    completedLoad_unique poisson _ (by intro v;change ⟪embed material u,embed material v⟫_ℝ = _;rw [inner_embed];exact weak v)
  apply (completedWellPosed poisson).unique
  intro v
  change innerSL ℝ (embed material u) v=completedLoad poisson v
  rw [sameLoad]

#print axioms completedLoad_source
#print axioms completedLoad_unique
#print axioms completedWellPosed
#print axioms weak_solution_embedding
end
end SciCert.Scientific.IntervalEnergy
