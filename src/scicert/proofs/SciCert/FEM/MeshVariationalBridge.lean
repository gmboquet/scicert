import SciCert.FEM.VariationalFluxBridge

/-! Source-defined mesh diffusion targets and derived equilibrated fluxes.
The domain, material and load define the problem before a flux or stability
witness is supplied. Finite geometry/source checks derive the actual load law. -/
namespace SciCert.FEM.MeshVariationalBridge
open MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal
noncomputable section

def domain {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count) : Set (DirichletGraph.Point d) :=
  (CartesianBridge.chart d) ⁻¹' interior mesh.domain

def loadField {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count) (loads : Fin count → ℚ) :
    SimplexIntegration.Coordinates (d+1) → ℝ := mesh.field (fun i _ => (loads i : ℝ))

theorem load_memLp {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count) (loads : Fin count → ℚ) :
    MemLp (loadField mesh loads) 2 volume := mesh.field_memLp _ (fun _ => continuous_const) 2

def loadValues {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count) (loads : Fin count → ℚ) :
    DirichletGraph.Values d := CartesianBridge.source (load_memLp mesh loads)

def problem {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count)
    (diffusion : ℝ) (loads : Fin count → ℚ) : Variational.Problem (DirichletGraph.Space d (domain mesh)) :=
  DirichletGraph.problem (domain mesh) diffusion (loadValues mesh loads)

def gradient {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count)
    (diffusion : ℝ) (loads : Fin count → ℚ) (positive : 0<diffusion) :
    Variational.Gradient (problem mesh diffusion loads) (DirichletGraph.Gradients d) :=
  DirichletGraph.weightedGradient (domain mesh) diffusion (loadValues mesh loads) positive

/-- A finite exact source-geometry enclosure, padded by one unit on each side
when deriving the open slab. It cannot redefine the domain or the load. -/
structure Slab {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count) where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper
  lower_vertices : ∀ i k,(lower : ℝ) ≤ (mesh.cell i).vertex k 0
  upper_vertices : ∀ i k,(mesh.cell i).vertex k 0 ≤ (upper : ℝ)

theorem Slab.contained {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    (slab : Slab mesh) : ∀ p ∈ domain mesh,(slab.lower : ℝ)-1 < p.1 ∧ p.1 < (slab.upper : ℝ)+1 := by
  intro p hp
  change CartesianBridge.chart d p ∈ interior mesh.domain at hp
  obtain ⟨i,inside⟩ := mem_iUnion.mp (interior_subset hp)
  have lower := (mesh.cell i).covector_ge_of_vertices (ContinuousLinearMap.proj 0) (slab.lower : ℝ)
    (slab.lower_vertices i) _ inside
  have upper := (mesh.cell i).covector_le_of_vertices (ContinuousLinearMap.proj 0) (slab.upper : ℝ)
    (slab.upper_vertices i) _ inside
  change (slab.lower : ℝ) ≤ p.1 at lower
  change p.1 ≤ (slab.upper : ℝ) at upper
  constructor <;> linarith

def Slab.stable {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    (slab : Slab mesh) (diffusion : ℝ) (loads : Fin count → ℚ) (positive : 0<diffusion) :
    Variational.Stable (problem mesh diffusion loads) :=
  DirichletGraph.stable (domain mesh) diffusion (loadValues mesh loads) positive
    (show (slab.lower : ℝ)-1 ≤ (slab.upper : ℝ)+1 from by
      have ordered : (slab.lower : ℝ) ≤ (slab.upper : ℝ) := by exact_mod_cast slab.ordered
      linarith) slab.contained

theorem Slab.target_independent {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    (first second : Slab mesh) (diffusion : ℝ) (loads : Fin count → ℚ) (positive : 0<diffusion) :
    (problem mesh diffusion loads).value (first.stable diffusion loads positive).defined=
      (problem mesh diffusion loads).value (second.stable diffusion loads positive).defined :=
  (problem mesh diffusion loads).value_independent _ _

theorem flux_memLp {d count : Nat} (mesh : SimplexIntegration.SeparatedMesh (d+1) count)
    (constant : Fin count → Fin (d+1) → ℚ) (drift : Fin count → ℚ) :
    MemLp (mesh.flux (SimplexIntegration.rationalRT0Family constant drift)) 2 volume :=
  mesh.flux_memLp (fun _ => (SimplexIntegration.rt0Flux_c1 _ _).continuous) 2

def equilibrated {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    {pairing : SimplexIntegration.FacetPairing mesh} (boundary : SimplexIntegration.MeshBoundary pairing)
    (constant : Fin count → Fin (d+1) → ℚ) (drift loads : Fin count → ℚ)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      SimplexIntegration.rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        SimplexIntegration.rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(loads i : ℝ)+((d+1 : Nat) : ℝ)*(drift i : ℝ)=0)
    (diffusion : ℝ) (positive : 0<diffusion) : Variational.Equilibrated (gradient mesh diffusion loads positive) :=
  CartesianBridge.equilibrated (flux_memLp mesh constant drift) (load_memLp mesh loads)
    (boundary.rational_rt0_source_hdiv constant drift loads traceChecks sourceChecks).2.2 diffusion positive

theorem energy_majorant {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    {pairing : SimplexIntegration.FacetPairing mesh} (boundary : SimplexIntegration.MeshBoundary pairing)
    (slab : Slab mesh) (constant : Fin count → Fin (d+1) → ℚ) (drift loads : Fin count → ℚ)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      SimplexIntegration.rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        SimplexIntegration.rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(loads i : ℝ)+((d+1 : Nat) : ℝ)*(drift i : ℝ)=0)
    (diffusion : ℝ) (positive : 0<diffusion) (candidate : DirichletGraph.Space d (domain mesh)) :
    ‖(gradient mesh diffusion loads positive).map
      ((problem mesh diffusion loads).value (slab.stable diffusion loads positive).defined-candidate)‖ ≤
    ‖(equilibrated boundary constant drift loads traceChecks sourceChecks diffusion positive).flux-
      (gradient mesh diffusion loads positive).map candidate‖ :=
  (equilibrated boundary constant drift loads traceChecks sourceChecks diffusion positive).energy_error
    (slab.stable diffusion loads positive) (slab.stable diffusion loads positive).defined candidate

/-- A zero trial already gives a bound on the unknown solution. The remaining
scalar obligation is a bound on an actual Euclidean flux integral. A public
finite moment decoder is a separate obligation, not assumed by this theorem. -/
theorem zero_trial_radius {d count : Nat} {mesh : SimplexIntegration.SeparatedMesh (d+1) count}
    {pairing : SimplexIntegration.FacetPairing mesh} (boundary : SimplexIntegration.MeshBoundary pairing)
    (slab : Slab mesh) (constant : Fin count → Fin (d+1) → ℚ) (drift loads : Fin count → ℚ)
    (traceChecks : ∀ slot,pairing.mate slot ≠ slot →
      SimplexIntegration.rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
        SimplexIntegration.rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0)
    (sourceChecks : ∀ i,(mesh.cell i).jacobian*(loads i : ℝ)+((d+1 : Nat) : ℝ)*(drift i : ℝ)=0)
    (diffusion : ℝ) (positive : 0<diffusion) (radius : ℝ) (nonnegative : 0≤radius)
    (integralBound : diffusion⁻¹*(∫ x,∑ j,(mesh.flux (SimplexIntegration.rationalRT0Family constant drift) x j)^2)≤radius^2) :
    ‖(gradient mesh diffusion loads positive).map
      ((problem mesh diffusion loads).value (slab.stable diffusion loads positive).defined)‖≤radius := by
  have majorant := energy_majorant boundary slab constant drift loads traceChecks sourceChecks diffusion positive 0
  simp only [sub_zero,map_zero] at majorant
  apply majorant.trans
  apply (sq_le_sq₀ (norm_nonneg _) nonnegative).mp
  exact (CartesianBridge.normalizedFlux_norm_sq diffusion positive (flux_memLp mesh constant drift)).le.trans integralBound

#print axioms SciCert.FEM.MeshVariationalBridge.load_memLp
#print axioms SciCert.FEM.MeshVariationalBridge.Slab.contained
#print axioms SciCert.FEM.MeshVariationalBridge.Slab.stable
#print axioms SciCert.FEM.MeshVariationalBridge.Slab.target_independent
#print axioms SciCert.FEM.MeshVariationalBridge.flux_memLp
#print axioms SciCert.FEM.MeshVariationalBridge.equilibrated
#print axioms SciCert.FEM.MeshVariationalBridge.energy_majorant
#print axioms SciCert.FEM.MeshVariationalBridge.zero_trial_radius
end
end SciCert.FEM.MeshVariationalBridge
