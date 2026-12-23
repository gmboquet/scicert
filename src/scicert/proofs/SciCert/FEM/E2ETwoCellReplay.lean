import SciCert.FEM.AnisotropicSourceWire
import SciCert.General.SolverSource

/-! The selected two-triangle P1 assembly has one free vertex. This module
reconstructs its discrete row and QoI from the very same packet checked by
the bounded RT0 replay. It makes no continuum or refinement assertion. -/
namespace SciCert.FEM.E2ETwoCellReplay
open SciCert.Wire SciCert.Wire.Fields SciCert.FEM.AnisotropicSource
open SciCert.FEM.AnisotropicSource.Wire

def selectedMesh (p : Packet) : Prop :=
  p.model.mesh.vertices = [⟨0,0⟩, ⟨1,0⟩, ⟨0,1⟩, ⟨1,1⟩] ∧
  p.model.mesh.elements = [⟨0,1,2⟩, ⟨1,3,2⟩] ∧
  p.model.dirichlet = [⟨0,0⟩, ⟨1,0⟩, ⟨2,0⟩] ∧
  p.model.candidate = ([0, 0, 0, p.model.candidate[3]!] : List ℚ)

instance (p : Packet) : Decidable (selectedMesh p) := by unfold selectedMesh; infer_instance

def withFreeValue (p : Packet) (value : ℚ) : Packet :=
  { p with model := { p.model with candidate := [0,0,0,value] } }

structure ReducedRow where
  diagonal : ℚ
  rhs : ℚ
  candidate : ℚ
  deriving DecidableEq

def deriveRow (p : Packet) : Option ReducedRow := do
  guard (selectedMesh p)
  let mesh := p.model.mesh
  let basis := (withFreeValue p 1).model
  let diagonal := ((List.range mesh.elements.length).map fun i =>
    let indices := mesh.elements[i]!
    let gradient := candidateGradient basis indices
    determinant (physicalCell mesh indices) / 2 *
      dotVec gradient (meanMaterialApply mesh.materials[i]! gradient)).sum
  -- On the first cell the free basis vanishes. On the second it has
  -- barycentric mean 1/3, so the constant load moment is area/3.
  let rhs := determinant (physicalCell mesh mesh.elements[1]!) * p.model.loads[1]! / 6
  return ⟨diagonal, rhs, p.model.candidate[3]!⟩

def ReducedRow.solver (row : ReducedRow) : SciCert.General.LinearSystem.Packet :=
  ⟨⟨⟨1, [0,1], [0], [row.diagonal]⟩, [row.rhs], [row.candidate], none⟩,
    .dominance row.diagonal, |row.rhs - row.diagonal*row.candidate|⟩

def ReducedRow.exactFree (row : ReducedRow) : ℚ := row.rhs / row.diagonal

theorem unique_free (row : ReducedRow) (positive : 0 < row.diagonal) :
    ∃! u : ℚ, row.diagonal * u = row.rhs := by
  have nonzero : row.diagonal ≠ 0 := ne_of_gt positive
  refine ⟨row.exactFree, ?_, ?_⟩
  · change row.diagonal * row.exactFree = row.rhs
    rw [mul_comm, ReducedRow.exactFree, div_mul_cancel₀ _ nonzero]
  · intro y hy
    apply (eq_div_iff nonzero).mpr
    simpa [mul_comm] using hy

def exactDiscreteQoI (p : Packet) (row : ReducedRow) : ℚ :=
  qoiCenter (withFreeValue p row.exactFree)

private def tick? : Value → Option ℤ
  | .integer n => some n
  | _ => none

private def insideTick (tick : ℤ) (value : ℚ) : Prop :=
  (tick : ℚ) ≤ 8*value ∧ 8*value < (tick : ℚ)+1

private instance (tick : ℤ) (value : ℚ) : Decidable (insideTick tick value) := by
  unfold insideTick
  infer_instance

/-- Check the actual rational remap recorded in the numerical result.
The independent reference interval must lie within the same tick as the producer. -/
def checkRemap (bits : Nat) (p : Packet) (value : Value) : Option Unit := do
  let .object fields := value | none
  literal? "scicert-e2e-affine-to-diffusion-adapter/0.1" (← field? fields "format")
  let remap ← object? ["kind","time","tick_denominator","load_offset","load_scale","free_candidate_divisor"]
    (← field? fields "remap")
  literal? "affine-field-floor-ticks-to-cell-loads/v1" (← field? remap "kind")
  literal? "3/4" (← field? remap "time")
  literal? "2/1" (← field? remap "load_offset")
  literal? "1/4" (← field? remap "load_scale")
  guard ((← natural? 8 (← field? remap "tick_denominator")) = 8)
  guard ((← natural? 12 (← field? remap "free_candidate_divisor")) = 12)
  let producer ← object? ["time","slow","fast"] (← field? fields "producer_field")
  let .object reference ← field? fields "reference_field" | none
  literal? "3/4" (← field? producer "time")
  literal? "3/4" (← field? reference "time")
  let slow ← rational? bits (← field? producer "slow")
  let fast ← rational? bits (← field? producer "fast")
  let [refSlow, refFast] ← array? (rational? bits) (← field? reference "state") | none
  let [errSlow, errFast] ← array? (rational? bits) (← field? fields "reference_truncation_bound") | none
  let [slowTick, fastTick] ← array? tick? (← field? fields "remapped_ticks") | none
  guard (insideTick slowTick slow ∧ insideTick fastTick fast ∧ 0 ≤ errSlow ∧ 0 ≤ errFast)
  guard (insideTick slowTick (refSlow-errSlow) ∧ insideTick slowTick (refSlow+errSlow) ∧
    insideTick fastTick (refFast-errFast) ∧ insideTick fastTick (refFast+errFast))
  let loads := [2+(slowTick : ℚ)/4, 2+(fastTick : ℚ)/4]
  let statedLoads ← array? (rational? bits) (← field? fields "cell_loads")
  guard (p.model.loads = loads ∧ statedLoads = loads ∧ p.model.candidate[3]! = loads[1]! / 12)

def checkRegisteredLoads (bits : Nat) (p : Packet) (value : Value) : Option Unit := do
  let fields ← object? ["format","registration_sha256","cell_loads","free_candidate_divisor","packet_sha256"] value
  literal? "scicert-e2e-registered-cell-loads/1" (← field? fields "format")
  let .string _ ← field? fields "registration_sha256" | none
  let .string _ ← field? fields "packet_sha256" | none
  let [left,right] ← array? (rational? bits) (← field? fields "cell_loads") | none
  guard ((← natural? 12 (← field? fields "free_candidate_divisor")) = 12 ∧ right ≠ 0)
  guard (p.model.loads = [left,right] ∧ p.model.candidate[3]! = right / 12)

private def checkAdapter (bits : Nat) (p : Packet) (value : Value) : Option Unit := do
  let .object fields := value | none
  let .string kind ← field? fields "format" | none
  if kind = "scicert-e2e-registered-cell-loads/1" then
    checkRegisteredLoads bits p value
  else
    checkRemap bits p value

def decodeNumerics (bits : Nat) (value : Value) :
    Option (Packet × Request × SciCert.General.LinearSystem.Packet) := do
  let .object fields := value | none
  literal? "scicert-e2e-two-cell-numerics-result/0.1" (← field? fields "format")
  let packet ← decodePacket bits (← field? fields "packet")
  let request ← decodeRequest bits (← field? fields "request")
  checkAdapter bits packet (← field? fields "adapter")
  let solver ← SciCert.General.SolverSource.decodePacket bits (← field? fields "solver_witness")
  return (packet, request, solver)

private def interval? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower", "upper"] value
  return (← rational? bits (← field? fields "lower"), ← rational? bits (← field? fields "upper"))

private def checkQoi (bits : Nat) (p : Packet) (value : Value) : Option Unit := do
  let some qoi := p.qoi | none
  let .object fields := value | none
  literal? "cellwise-constant-energy-dual/v1" (← field? fields "kind")
  let center ← rational? bits (← field? fields "candidate_value")
  let dualSquared ← rational? bits (← field? fields "dual_norm_squared")
  let radius ← rational? bits (← field? fields "output_radius")
  let enclosure ← interval? bits (← field? fields "enclosure")
  guard (center = qoiCenter p ∧ dualSquared = dualNormSquared p ∧ radius = qoi.outputRadius ∧
    enclosure = (center-radius, center+radius))

/-- Compare duplicated published numerical claims with the same mathematical packet. -/
def checkPublished (bits : Nat) (p : Packet) (row : ReducedRow) (radius : ℚ)
    (value : Value) : Option Unit := do
  let .object fields := value | none
  let .object source ← field? fields "tensor_source" | none
  let .object flux ← field? fields "flux" | none
  let .object solver ← field? fields "solver" | none
  let residual ← rational? bits (← field? source "residual_squared")
  let coercivity ← rational? bits (← field? source "material_coercivity_lower")
  guard (residual = residualSquared p ∧ coercivity = meshCoercivity p.model.mesh)
  checkQoi bits p (← field? source "qoi")
  checkQoi bits p (← field? flux "qoi")
  let actualRadius ← rational? bits (← field? solver "algebraic_radius")
  let [enclosure] ← array? (interval? bits) (← field? solver "coordinate_enclosures") | none
  guard (actualRadius = radius ∧ enclosure = (row.candidate-radius, row.candidate+radius))

#print axioms unique_free

end SciCert.FEM.E2ETwoCellReplay
