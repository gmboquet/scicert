import SciCert.Wire.Fields
import Mathlib.Tactic

/-! Original-byte replay for one calibration and one held-out validation
measurement, with bounded exact-rational covariance matrices. Digests identify
declared records. The proof certifies the covariance and discrepancy contract. -/
namespace SciCert.Validation.QuantitativeValidationSource
open SciCert.Wire
open SciCert.Wire.Fields
open scoped BigOperators

abbrev rational? := Fields.rational? 256

inductive Definiteness where
  | positiveDefinite
  | positiveSemidefiniteSingular
  deriving DecidableEq

inductive Origin where
  | real
  | synthetic
  deriving DecidableEq

inductive Partition where
  | calibration
  | validation
  deriving DecidableEq

inductive WorldStatus where
  | compatible
  | contradictory
  | unknown
  deriving DecidableEq

inductive ReviewDecision where
  | accept
  | reject
  deriving DecidableEq

inductive Decision where
  | localDecisionVerified
  | rejected
  | openOutcome
  deriving DecidableEq

structure Protocol where
  version : String
  intendedUse : String
  deriving DecidableEq

structure Covariance where
  matrix : List (List ℚ)
  definiteness : Definiteness
  deriving DecidableEq

structure Measurement where
  id : String
  sourceDigest : String
  origin : Origin
  partition : Partition
  covariance : Covariance
  biasGroups : List String
  deriving DecidableEq

structure WorldAnalysis where
  status : WorldStatus
  deriving DecidableEq

structure Discrepancy where
  bound : ℚ
  threshold : ℚ
  deriving DecidableEq

structure Scope where
  regimes : List String
  observedRegimes : List String
  transportWarrant : Option String
  deriving DecidableEq

structure Review where
  decision : ReviewDecision
  deriving DecidableEq

structure Packet where
  protocol : Protocol
  calibration : Measurement
  validation : Measurement
  world : WorldAnalysis
  discrepancy : Discrepancy
  scope : Scope
  review : Review
  deriving DecidableEq

structure MeasurementResult where
  id : String
  sourceDigest : String
  origin : Origin
  partition : Partition
  definiteness : Definiteness
  deriving DecidableEq

structure ReplayResult where
  status : Decision
  protocolVersion : String
  intendedUse : String
  measurements : List MeasurementResult
  heldOutMeasurementCount : Nat
  syntheticEvidenceOnly : Bool
  extrapolationWarrantRequired : Bool
  discrepancyBound : ℚ
  discrepancyThreshold : ℚ
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def nonEmptyString? (value : Value) : Option String := do
  let text ← string? value
  if text.isEmpty then none else some text

def digest? (value : Value) : Option String := do
  let text ← string? value
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text
  else none

def true? : Value → Option Unit
  | .bool true => some ()
  | _ => none

def strings? : Value → Option (List String) := array? string?

def decodeProtocol (value : Value) : Option Protocol := do
  let fields ← object? ["version", "intended_use", "threshold_digest", "adopted"] value
  let version ← nonEmptyString? (← field? fields "version")
  let intendedUse ← nonEmptyString? (← field? fields "intended_use")
  let _ ← digest? (← field? fields "threshold_digest")
  true? (← field? fields "adopted")
  some ⟨version, intendedUse⟩

def decodePirt (value : Value) : Option Unit := do
  let fields ← object? ["hierarchy", "sensitivity_digest", "identifiability_digest"] value
  let hierarchy ← strings? (← field? fields "hierarchy")
  if hierarchy.isEmpty || !hierarchy.Nodup then none else do
    let _ ← digest? (← field? fields "sensitivity_digest")
    let _ ← digest? (← field? fields "identifiability_digest")

def decodeOrigin : Value → Option Origin
  | .string "real" => some .real
  | .string "synthetic" => some .synthetic
  | _ => none

def decodePartition : Value → Option Partition
  | .string "calibration" => some .calibration
  | .string "validation" => some .validation
  | _ => none

def decodeWorldStatus : Value → Option WorldStatus
  | .string "compatible" => some .compatible
  | .string "contradictory" => some .contradictory
  | .string "unknown" => some .unknown
  | _ => none

def decodeReviewDecision : Value → Option ReviewDecision
  | .string "accept" => some .accept
  | .string "reject" => some .reject
  | _ => none

def covarianceDimensionLimit : Nat := 16

private def pivotSequence : Nat → List (List ℚ) → Option (List ℚ)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, row :: rows => do
    let pivot ← row.head?
    guard (0 ≤ pivot)
    if pivot = 0 then
      guard (row.tail.all (fun entry => decide (entry = 0)))
      let diagonal ← pivotSequence fuel (rows.map List.tail)
      return pivot :: diagonal
    else
      let rest ← rows.mapM fun next => do
        let below ← next.head?
        return List.zipWith (fun entry across => entry - below * across / pivot) next.tail row.tail
      let diagonal ← pivotSequence fuel rest
      return pivot :: diagonal

def matrixEntry (matrix : List (List ℚ)) (i j : Nat) : ℚ :=
  (((matrix[i]?).getD [])[j]?).getD 0

/-- Exact symmetric elimination rejects negative pivots and a coupled zero pivot.
A zero pivot with a zero residual row preserves singular positive semidefiniteness. -/
def decodeCovariance (value : Value) : Option Covariance := do
  let matrix ← array? (array? rational?) value
  let size := matrix.length
  guard (0 < size ∧ size ≤ covarianceDimensionLimit)
  guard (matrix.all (fun row => row.length == size))
  guard (matrix.zipIdx.all fun (row, i) =>
    row.zipIdx.all fun (entry, j) => decide (entry = matrixEntry matrix j i))
  let pivots ← pivotSequence size matrix
  let definiteness := if pivots.contains 0 then Definiteness.positiveSemidefiniteSingular
    else Definiteness.positiveDefinite
  return ⟨matrix, definiteness⟩

def covariance? (value : Value) : Option Definiteness :=
  (decodeCovariance value).map Covariance.definiteness

/-- A rational matrix acts on real coefficient vectors. -/
noncomputable def quadraticForm {n : Nat} (matrix : Fin n → Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (matrix i j : ℝ) * x j

def factorEntry {n : Nat} (lower : Fin n → Fin n → ℚ) (diagonal : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  ∑ k, diagonal k * lower i k * lower j k

private noncomputable def loading {n : Nat} (lower : Fin n → Fin n → ℚ) (x : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  ∑ i, (lower i k : ℝ) * x i

private theorem quadraticForm_factor {n : Nat} {matrix lower : Fin n → Fin n → ℚ}
    {diagonal : Fin n → ℚ} (factor : ∀ i j, matrix i j = factorEntry lower diagonal i j)
    (x : Fin n → ℝ) :
    quadraticForm matrix x = ∑ k, (diagonal k : ℝ) * (loading lower x k)^2 := by
  let term (i k : Fin n) : ℝ := (lower i k : ℝ) * x i
  calc
    quadraticForm matrix x = ∑ i, ∑ j, ∑ k, (diagonal k : ℝ) * term i k * term j k := by
      simp only [quadraticForm, factor, factorEntry, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp [term]
      ring
    _ = ∑ i, ∑ k, ∑ j, (diagonal k : ℝ) * term i k * term j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, (diagonal k : ℝ) * term i k * term j k := by
      rw [Finset.sum_comm]
    _ = ∑ k, (diagonal k : ℝ) * (loading lower x k)^2 := by
      apply Finset.sum_congr rfl
      intro k _
      change (∑ i, ∑ j, (diagonal k : ℝ) * term i k * term j k) =
        (diagonal k : ℝ) * (∑ i, term i k)^2
      calc
        (∑ i, ∑ j, (diagonal k : ℝ) * term i k * term j k) =
            ∑ i, ((diagonal k : ℝ) * term i k) * (∑ j, term j k) := by
          simp only [Finset.mul_sum]
        _ = (∑ i, (diagonal k : ℝ) * term i k) * (∑ j, term j k) := by
          rw [Finset.sum_mul]
        _ = (diagonal k : ℝ) * (∑ i, term i k)^2 := by
          rw [← Finset.mul_sum, pow_two, mul_assoc]

theorem covariance_nonnegative {n : Nat} {matrix lower : Fin n → Fin n → ℚ}
    {diagonal : Fin n → ℚ} (factor : ∀ i j, matrix i j = factorEntry lower diagonal i j)
    (nonnegative : ∀ k, 0 ≤ diagonal k) (x : Fin n → ℝ) : 0 ≤ quadraticForm matrix x := by
  rw [quadraticForm_factor factor x]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (by exact_mod_cast nonnegative k) (sq_nonneg _))

theorem covariance_positive {n : Nat} {matrix lower : Fin n → Fin n → ℚ}
    {diagonal : Fin n → ℚ} (factor : ∀ i j, matrix i j = factorEntry lower diagonal i j)
    (positive : ∀ k, 0 < diagonal k) (unitDiagonal : ∀ k, lower k k = 1)
    (triangular : ∀ i k, i < k → lower i k = 0)
    (x : Fin n → ℝ) (nonzero : ∃ i, x i ≠ 0) : 0 < quadraticForm matrix x := by
  classical
  let active := Finset.univ.filter (fun i => x i ≠ 0)
  have activeAt (i : Fin n) : i ∈ active ↔ x i ≠ 0 := by simp [active]
  obtain ⟨i, hi⟩ := nonzero
  obtain ⟨k, hk, maximum⟩ := Finset.exists_max_image active (fun j => j) ⟨i, (activeAt i).2 hi⟩
  have atLast : loading lower x k = x k := by
    unfold loading
    rw [Finset.sum_eq_single k]
    · simp [unitDiagonal]
    · intro j _ different
      rcases lt_or_gt_of_ne different with before | after
      · simp [triangular j k before]
      · have zero : x j = 0 := by
          by_contra nonzero
          exact (not_le_of_gt after) (maximum j ((activeAt j).2 nonzero))
        simp [zero]
    · simp
  rw [quadraticForm_factor factor x]
  have nonzeroLoading : loading lower x k ≠ 0 := by
    rw [atLast]
    exact (activeAt k).1 hk
  have pos : 0 < (diagonal k : ℝ) * (loading lower x k)^2 :=
    mul_pos (by exact_mod_cast positive k) (sq_pos_of_ne_zero nonzeroLoading)
  have summandNonnegative (j : Fin n) : 0 ≤ (diagonal j : ℝ) * (loading lower x j)^2 :=
    mul_nonneg (by exact_mod_cast (positive j).le) (sq_nonneg _)
  exact pos.trans_le (Finset.single_le_sum
    (fun j _ => summandNonnegative j) (Finset.mem_univ k))

theorem covariance_null_direction {n : Nat} {matrix : Fin n → Fin n → ℚ} {direction : Fin n → ℚ}
    (nonzero : ∃ i, direction i ≠ 0) (annihilated : ∀ i, (∑ j, matrix i j * direction j) = 0) :
    ∃ x : Fin n → ℝ, (∃ i, x i ≠ 0) ∧ ∀ i, (∑ j, (matrix i j : ℝ) * x j) = 0 := by
  refine ⟨fun i => (direction i : ℝ), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := nonzero
    refine ⟨i, ?_⟩
    change (direction i : ℝ) ≠ 0
    exact_mod_cast hi
  · intro i
    have lifted := congrArg (fun q : ℚ => (q : ℝ)) (annihilated i)
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using lifted

def Covariance.MathMeaning (data : Covariance) : Prop :=
  let matrix : Fin data.matrix.length → Fin data.matrix.length → ℚ :=
    fun i j => matrixEntry data.matrix i.val j.val
  (∀ x, 0 ≤ quadraticForm matrix x) ∧
    match data.definiteness with
    | .positiveDefinite => ∀ x, (∃ i, x i ≠ 0) → 0 < quadraticForm matrix x
    | .positiveSemidefiniteSingular =>
      ∃ x : Fin data.matrix.length → ℝ,
        (∃ i, x i ≠ 0) ∧ ∀ i, (∑ j, (matrix i j : ℝ) * x j) = 0

def unit? : Value → Option Unit
  | .array entries => if entries.length = 7 then some () else none
  | _ => none

def censoring? : Value → Option Unit
  | .string "none" | .string "left" | .string "right" | .string "interval" => some ()
  | _ => none

def decodeMeasurement (expected : Partition) (value : Value) : Option Measurement := do
  let fields ← object? ["id", "source_digest", "origin", "partition", "unit",
    "operator_digest", "covariance", "bias_groups", "censoring", "calibration_digest"] value
  let id ← nonEmptyString? (← field? fields "id")
  let sourceDigest ← digest? (← field? fields "source_digest")
  let origin ← decodeOrigin (← field? fields "origin")
  let partition ← decodePartition (← field? fields "partition")
  if partition ≠ expected then none else do
    unit? (← field? fields "unit")
    let _ ← digest? (← field? fields "operator_digest")
    let covariance ← decodeCovariance (← field? fields "covariance")
    let biasGroups ← strings? (← field? fields "bias_groups")
    censoring? (← field? fields "censoring")
    let _ ← digest? (← field? fields "calibration_digest")
    some ⟨id, sourceDigest, origin, partition, covariance, biasGroups⟩

def decodeWorld (value : Value) : Option WorldAnalysis := do
  let fields ← object? ["status", "nonvacuity_digest", "compatibility_digest"] value
  let status ← decodeWorldStatus (← field? fields "status")
  let _ ← digest? (← field? fields "nonvacuity_digest")
  let _ ← digest? (← field? fields "compatibility_digest")
  some ⟨status⟩

def decodeDiscrepancy (value : Value) : Option Discrepancy := do
  let fields ← object? ["method", "bound", "threshold"] value
  let _ ← nonEmptyString? (← field? fields "method")
  some ⟨← rational? (← field? fields "bound"), ← rational? (← field? fields "threshold")⟩

def Scope.extrapolates (scope : Scope) : Bool :=
  !(scope.regimes.all fun regime => scope.observedRegimes.contains regime)

def decodeScope (value : Value) : Option Scope := do
  let fields ← object? ["regimes", "observed_regimes", "transport_warrant"] value
  let regimes ← strings? (← field? fields "regimes")
  let observedRegimes ← strings? (← field? fields "observed_regimes")
  let transportWarrant ← match ← field? fields "transport_warrant" with
    | .null => some none
    | warrant => do some (some (← digest? warrant))
  let scope : Scope := ⟨regimes, observedRegimes, transportWarrant⟩
  if scope.extrapolates then
    if scope.transportWarrant.isSome then some scope else none
  else if scope.transportWarrant.isNone then some scope else none

def decodeReview (value : Value) : Option Review := do
  let fields ← object? ["domain_attestation", "independent", "decision"] value
  let _ ← digest? (← field? fields "domain_attestation")
  true? (← field? fields "independent")
  some ⟨← decodeReviewDecision (← field? fields "decision")⟩

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "protocol", "pirt", "measurements", "world_analysis",
    "discrepancy", "scope", "review"] value
  literal? "scicert-quantitative-validation/0.1" (← field? fields "format")
  let protocol ← decodeProtocol (← field? fields "protocol")
  decodePirt (← field? fields "pirt")
  match ← field? fields "measurements" with
  | .array [calibration, validation] =>
    some ⟨protocol, ← decodeMeasurement .calibration calibration,
      ← decodeMeasurement .validation validation, ← decodeWorld (← field? fields "world_analysis"),
      ← decodeDiscrepancy (← field? fields "discrepancy"), ← decodeScope (← field? fields "scope"),
      ← decodeReview (← field? fields "review")⟩
  | _ => none

def Measurement.disjointBias (calibration validation : Measurement) : Bool :=
  calibration.biasGroups.all fun group => !validation.biasGroups.contains group

def Packet.Valid (packet : Packet) : Prop :=
  packet.calibration.id ≠ packet.validation.id ∧
    Measurement.disjointBias packet.calibration packet.validation = true ∧
    0 ≤ packet.discrepancy.bound ∧ 0 ≤ packet.discrepancy.threshold

instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance

/-- Semantic admission independently rejects invalid covariance, partition drift,
identifier leakage, shared calibration/validation bias, malformed identities,
unsupported extrapolation and negative discrepancy inputs. -/
def decodeValidPacket (value : Value) : Option Packet := do
  let packet ← decodePacket value
  if packet.Valid then some packet else none

def decision (packet : Packet) : Decision :=
  if packet.world.status = .contradictory then .rejected
  else if packet.review.decision = .reject then .rejected
  else if packet.discrepancy.threshold < packet.discrepancy.bound then .rejected
  else if packet.world.status = .unknown then .openOutcome
  else if packet.calibration.origin = .synthetic ∨ packet.validation.origin = .synthetic then
    .openOutcome
  else .localDecisionVerified

def Measurement.result (measurement : Measurement) : MeasurementResult :=
  ⟨measurement.id, measurement.sourceDigest, measurement.origin, measurement.partition,
    measurement.covariance.definiteness⟩

def replayResult (packet : Packet) : ReplayResult :=
  ⟨decision packet, packet.protocol.version, packet.protocol.intendedUse,
    [packet.calibration.result, packet.validation.result], 1,
    packet.calibration.origin = .synthetic || packet.validation.origin = .synthetic,
    packet.scope.extrapolates, packet.discrepancy.bound, packet.discrepancy.threshold⟩

def decodeReplay (value : Value) : Option ReplayResult := do
  let packet ← decodeValidPacket value
  some (replayResult packet)

def decodeCovariances (value : Value) : Option (Covariance × Covariance) :=
  (decodeValidPacket value).map (fun packet => (packet.calibration.covariance, packet.validation.covariance))

abbrev decodeBytes := @Fields.decodeBytes

theorem rational_has_text_meaning {value : Value} {q : ℚ}
    (accepted : rational? value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText 256 text q :=
  Fields.rational_has_text_meaning accepted

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed meaning retains strict grammar/resource acceptance and the full
native semantic replay, rather than merely comparing a source digest. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : ReplayResult) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeReplay source = some requested

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded⟩

def OriginalCovarianceMeaning (packet : List UInt8) (limits : Limits) (calibration validation : Covariance) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeCovariances source = some (calibration, validation) ∧ calibration.MathMeaning ∧ validation.MathMeaning

theorem originalCovariances_sound {packet limits calibration validation}
    (accepted : decodeBytes decodeCovariances packet limits = some (calibration, validation))
    (calibrationSound : calibration.MathMeaning) (validationSound : validation.MathMeaning) :
    OriginalCovarianceMeaning packet limits calibration validation := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded, calibrationSound, validationSound⟩

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : ReplayResult) where
  result : ReplayResult
  packet_decoded : decodeBytes decodeReplay packet limits = some result
  exact_result : result = requested

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  rw [← certificate.exact_result]
  exact decodeReplay_sound certificate.packet_decoded

theorem OriginalCertificate.sound {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := certificate.source_meaning

#print axioms covariance_nonnegative
#print axioms covariance_positive
#print axioms covariance_null_direction
#print axioms originalCovariances_sound
#print axioms rational_has_text_meaning
#print axioms decodeBytes_sound
#print axioms decodeReplay_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.Validation.QuantitativeValidationSource
