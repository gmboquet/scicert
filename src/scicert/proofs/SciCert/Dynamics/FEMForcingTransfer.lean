import SciCert.FEM.MixedSquareQoI
import SciCert.Dynamics.ForcedMultirateContinuous

/-! The registered static affine image of the continuum FEM output is the
actual additive derivative in the coupled ODE. A widened stage interval
must contain both mapped endpoints, regardless of gain sign. -/
namespace SciCert.Dynamics.FEMForcingTransfer

open Set
open SciCert.Wire SciCert.Wire.Fields
open SciCert.Dynamics.ForcedMultirateHistory
open SciCert.FEM.AnisotropicSource (Packet)
open SciCert.FEM.MixedSquareProblem (problem source weak_solution_exists)

abbrev QoI := SciCert.FEM.MixedSquareQoI.Enclosure

structure Registration where
  affineSourceSha256 : String
  loads : List ℚ
  slowForcing : Bool
  offset : ℚ
  gain : ℚ
  tolerance : ℚ
  samplingScale : ℚ
  deriving DecidableEq

def decodeRegistration (bits : Nat) (value : Value) : Option Registration := do
  let .object rawFields := value | none
  let .string format ← field? rawFields "format" | none
  let sampling := format == "scicert-e2e-upstream-fem-forcing/2"
  guard (sampling = true ∨ format = "scicert-e2e-upstream-fem-forcing/1")
  let common := ["format","affine_source_sha256","cell_loads","transfer","output_tolerance"]
  let fields ← object? (if sampling then "reservoir_sampling" :: common else common) value
  let .string affineSource ← field? fields "affine_source_sha256" | none
  let [left,right] ← array? (rational? bits) (← field? fields "cell_loads") | none
  let transfer ← object? ["kind","component","offset","gain"] (← field? fields "transfer")
  literal? "static-affine-qoi-to-additive-derivative/v1" (← field? transfer "kind")
  let .string component ← field? transfer "component" | none
  let offset ← rational? bits (← field? transfer "offset")
  let gain ← rational? bits (← field? transfer "gain")
  let tolerance ← rational? bits (← field? fields "output_tolerance")
  let samplingScale ← if sampling then do
    let law ← object? ["kind","scale"] (← field? fields "reservoir_sampling")
    literal? "scaled-centered-fem-forcing-to-reservoir/v1" (← field? law "kind")
    let scale ← rational? bits (← field? law "scale")
    guard (0 < scale ∧ scale ≤ 1)
    pure scale
  else pure 0
  guard (right ≠ 0 ∧ (component = "slow" ∨ component = "fast") ∧ gain ≠ 0 ∧ 0 < tolerance)
  return ⟨affineSource,[left,right],component == "slow",offset,gain,tolerance,samplingScale⟩

def checkInputLinks (sha : String) (numerical trajectory : Value) : Option Unit := do
  let .object reportFields := numerical | none
  let .object adapter ← field? reportFields "adapter" | none
  literal? "scicert-e2e-registered-cell-loads/1" (← field? adapter "format")
  literal? sha (← field? adapter "registration_sha256")
  let .object historyFields := trajectory | none
  let .object forcing ← field? historyFields "forcing_enclosure" | none
  literal? sha (← field? forcing "source_digest")

/-- Compare strict JSON values, preserving array order and ignoring object member
order. The original byte documents establish that object keys are unique.
Exhausting the depth bound fails the comparison. -/
private def sameSource : Nat → Value → Value → Bool
  | 0, _, _ => false
  | fuel + 1, left, right =>
    match left, right with
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .integer a, .integer b => a == b
    | .string a, .string b => a == b
    | .array a, .array b =>
      (a.length == b.length) && ((a.zip b).all fun (x,y) => sameSource fuel x y)
    | .object a, .object b =>
      (a.length == b.length) && (a.all fun (key,value) =>
        match field? b key with
        | some other => sameSource fuel value other
        | none => false)
    | _, _ => false
termination_by structural fuel _ _ => fuel

/-- The original affine model must equal the source decoded by the trajectory
replay, including its initial conditions, stage schedule, and readout laws. -/
def checkOriginalAffineSource (affine trajectory : Value) : Option Unit := do
  let .object fields := trajectory | none
  let source ← field? fields "source"
  guard (sameSource 129 affine source = true)

def Registration.transfer (reg : Registration) (q : ℚ) : ℚ := reg.offset + reg.gain*q

noncomputable def Registration.transferReal (reg : Registration) (q : ℝ) : ℝ :=
  (reg.offset : ℝ) + (reg.gain : ℝ)*q

def CoversEndpoints (reg : Registration) (lower upper : ℚ) (f : Forcing) : Prop :=
  f.lower ≤ reg.transfer lower ∧ reg.transfer lower ≤ f.upper ∧
  f.lower ≤ reg.transfer upper ∧ reg.transfer upper ≤ f.upper

instance (reg : Registration) (lower upper : ℚ) (f : Forcing) :
    Decidable (CoversEndpoints reg lower upper f) := by
  unfold CoversEndpoints
  infer_instance

def TransferConditions (reg : Registration) (p : Packet) (h : History) (lower upper : ℚ) : Prop :=
  p.model.loads = reg.loads ∧ h.slowForcing = reg.slowForcing ∧ h.tolerance = reg.tolerance ∧
  h.stages.all (fun (_,f) => decide (CoversEndpoints reg lower upper f)) = true

instance (reg : Registration) (p : Packet) (h : History) (lower upper : ℚ) :
    Decidable (TransferConditions reg p h lower upper) := by
  unfold TransferConditions
  infer_instance

theorem affine_image_mem {reg : Registration} {lower upper : ℚ} {f : Forcing} {q : ℝ}
    (bounds : q ∈ Icc (lower : ℝ) (upper : ℝ)) (coverage : CoversEndpoints reg lower upper f) :
    reg.transferReal q ∈ Icc (f.lower : ℝ) (f.upper : ℝ) := by
  obtain ⟨leftLow,leftHigh,rightLow,rightHigh⟩ := coverage
  have castTransfer (x : ℚ) : (reg.transfer x : ℝ) = reg.transferReal (x : ℝ) := by
    simp [Registration.transfer,Registration.transferReal]
  have firstLow : (f.lower : ℝ) ≤ reg.transferReal (lower : ℝ) := by
    rw [← castTransfer]
    exact_mod_cast leftLow
  have firstHigh : reg.transferReal (lower : ℝ) ≤ (f.upper : ℝ) := by
    rw [← castTransfer]
    exact_mod_cast leftHigh
  have secondLow : (f.lower : ℝ) ≤ reg.transferReal (upper : ℝ) := by
    rw [← castTransfer]
    exact_mod_cast rightLow
  have secondHigh : reg.transferReal (upper : ℝ) ≤ (f.upper : ℝ) := by
    rw [← castTransfer]
    exact_mod_cast rightHigh
  rcases le_total 0 (reg.gain : ℝ) with nonnegative | nonpositive
  · exact ⟨firstLow.trans (add_le_add_left (mul_le_mul_of_nonneg_left bounds.1 nonnegative) _),
      (add_le_add_left (mul_le_mul_of_nonneg_left bounds.2 nonnegative) _).trans secondHigh⟩
  · exact ⟨secondLow.trans (add_le_add_left (mul_le_mul_of_nonpos_left bounds.2 nonpositive) _),
      (add_le_add_left (mul_le_mul_of_nonpos_left bounds.1 nonpositive) _).trans firstHigh⟩

def FollowsConstant (m : Model) (slowForcing : Bool) (s : Stage) (solution : ℝ → RealPoint)
    (additive : ℝ) : Prop :=
  ContinuousOn solution (Icc (s.start : ℝ) (s.finish : ℝ)) ∧
  ∀ t ∈ Ico (s.start : ℝ) (s.finish : ℝ),
    HasDerivWithinAt solution (m.forcedField slowForcing additive (solution t)) (Ici t) t

def PublishedTrajectory (h : History) (result : Result) (solution : ℝ → RealPoint) : Prop :=
  dist result.final.value.real (solution (result.final.time : ℝ)) ≤ (result.final.totalError : ℝ) ∧
    ∀ row ∈ result.rows, h.PublishedRowEnclosed solution row

def CoupledEnclosure (reg : Registration) (p : Packet) (h : History) (result : Result) : Prop :=
  match p.qoi with
  | none => False
  | some functional =>
    let q := SciCert.FEM.MixedSquareQoI.output functional
      ((problem (source p)).value (weak_solution_exists (source p)))
    let additive := reg.transferReal q
    ∀ solution : ℝ → RealPoint,
      dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) →
      (∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution additive) →
      PublishedTrajectory h result solution

/-- A real trajectory using the registered output satisfies the per-stage
forcing bounds established from the two continuum enclosure endpoints. -/
theorem constant_stage_laws {reg : Registration} {p : Packet} {h : History} {lower upper : ℚ}
    {q : ℝ} {solution : ℝ → RealPoint}
    (qoiBound : q ∈ Icc (lower : ℝ) (upper : ℝ))
    (checked : TransferConditions reg p h lower upper)
    (laws : ∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q)) :
    ∀ entry ∈ h.stages, FollowsStage h.model h.slowForcing entry.1 entry.2 solution (fun _ => reg.transferReal q) := by
  intro entry member
  have endpointBounds : CoversEndpoints reg lower upper entry.2 :=
    of_decide_eq_true (List.all_eq_true.mp checked.2.2.2 entry member)
  have forcingBound : reg.transferReal q ∈ Icc (entry.2.lower : ℝ) (entry.2.upper : ℝ) :=
    affine_image_mem qoiBound endpointBounds
  obtain ⟨continuous,equation⟩ := laws entry member
  exact ⟨continuous,(by simpa only [checked.2.1] using equation),fun _ _ => forcingBound⟩

/-- Eliminate the assumed forcing band using the actual continuum output,
while retaining the registered ODE and initial-state conditions. -/
theorem couple {reg : Registration} {p : Packet} {h : History} {result : Result} {lower upper : ℚ}
    (fem : QoI p lower upper) (trajectory : h.ContinuousEnclosure result)
    (checked : TransferConditions reg p h lower upper) : CoupledEnclosure reg p h result := by
  cases selected : p.qoi with
  | none => simpa [QoI,SciCert.FEM.MixedSquareQoI.Enclosure,CoupledEnclosure,selected] using fem
  | some functional =>
    let q := SciCert.FEM.MixedSquareQoI.output functional
      ((problem (source p)).value (weak_solution_exists (source p)))
    have qoiBound : q ∈ Icc (lower : ℝ) (upper : ℝ) := by
      simpa only [QoI,SciCert.FEM.MixedSquareQoI.Enclosure,selected,q] using fem
    unfold CoupledEnclosure
    rw [selected]
    intro solution initial laws
    exact trajectory solution _ initial (constant_stage_laws qoiBound checked laws)

#print axioms affine_image_mem
#print axioms constant_stage_laws
#print axioms couple

end SciCert.Dynamics.FEMForcingTransfer
