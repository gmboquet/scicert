import SciCert.Statistics.ScientificChainObservations
import Mathlib.Data.Nat.Factorial.Basic

namespace SciCert.Statistics.ScientificChainFossil

open SciCert.Wire SciCert.Wire.Fields
open ScientificChainObservations

structure FossilRemap where
  fossilObservationId : String
  identificationObservationId : String
  observed : Band
  deriving DecidableEq

private def uniqueRow (owner : Fields) (roster key name : String) : Option Fields := do
  let rows ← array? fields? (← field? owner roster)
  let [row] := rows.filter (fun row => textField row key == some name) | none
  return row

private def probability (row : Fields) (key : String) : Option ℚ := do
  let p ← rationalField row key
  guard (0 ≤ p ∧ p ≤ 1)
  return p

private def classifierRow (classes : List String) (value : Value) : Option (List (String × ℚ)) := do
  let row ← object? classes value
  let entries ← classes.mapM fun name => do
    return (name, ← probability row name)
  guard ((entries.map Prod.snd).sum = 1)
  return entries

def binomialMass (population count : Nat) (detection : ℚ) : ℚ :=
  ((population.factorial : ℚ) /
    ((count.factorial : ℚ) * ((population - count).factorial : ℚ))) *
      detection ^ count * (1 - detection) ^ (population - count)

-- At zero the registered law includes every physical count below the detection
-- limit and the actual zero count, even when the limit is zero.
def registeredMass (population limit count : Nat) (detection : ℚ) : ℚ :=
  if count = 0 then
    ((List.range (max 1 limit)).map (fun n => binomialMass population n detection)).sum
  else if limit ≤ count ∧ count ≤ population then binomialMass population count detection
  else 0

theorem positive_count_below_limit (population limit count : Nat) (detection : ℚ)
    (positive : 0 < count) (censored : count < limit) :
    registeredMass population limit count detection = 0 := by
  have rejected : ¬ (limit ≤ count ∧ count ≤ population) :=
    fun accepted => (not_le_of_gt censored) accepted.1
  simp [registeredMass, ne_of_gt positive, rejected]

private def checkClassification (document process state observation : Fields) (count : Nat) : Option Unit := do
  let raw ← field? observation "observed_class_distribution"
  if count = 0 then
    let .null := raw | none
    return ()
  let taxonomy ← objectField document "taxonomic_model"
  literal? "explicit-retention/v1" (← field? taxonomy "unknown_class_policy")
  let classes ← array? text? (← field? taxonomy "classes")
  guard (classes.Nodup ∧ "unknown" ∈ classes)
  let confusion ← objectField taxonomy "confusion"
  let prior ← classifierRow classes (← field? confusion (← textField state "taxon_id"))
  let observed ← classifierRow classes raw
  let unknown ← prior.lookup "unknown"
  guard (0 < unknown)
  let error ← probability process "classification_error"
  guard ((prior.zip observed).all fun (expected, acquired) =>
    decide (max 0 (expected.2 - error) ≤ acquired.2 ∧ acquired.2 ≤ min 1 (expected.2 + error)))

private def recoveredCount (document observation : Fields) : Option Nat := do
  let .bool true ← field? observation "recovered" | none
  let point ← object? ["lower", "upper"] (← field? observation "observed_count_interval")
  let count ← natural? 128 (← field? point "lower")
  let upper ← natural? 128 (← field? point "upper")
  guard (count = upper)
  let processId ← textField observation "process_id"
  let process ← uniqueRow document "observation_processes" "process_id" processId
  let stateId ← textField process "state_id"
  let state ← uniqueRow document "latent_states" "state_id" stateId
  let population ← natural? 128 (← field? state "individual_count")
  guard (0 < population)
  let limit ← natural? population (← field? process "detection_limit")
  let names := ["deposition", "transport", "preservation", "diagenesis", "exposure", "collection", "detection"]
  let fields ← object? names (← field? process "stage_probabilities")
  let probabilities ← names.mapM (probability fields)
  let detection := probabilities.foldl (· * ·) (1 : ℚ)
  guard (0 < registeredMass population limit count detection)
  checkClassification document process state observation count
  return count

private def identificationBand (identification : Fields) (observationId : String) : Option (Band × Band) := do
  literal? "scicert-historical-identification/0.1" (← field? identification "format")
  let observation ← uniqueRow identification "discriminating_observations" "observation_id" observationId
  literal? "independent-of-candidate/v1" (← field? observation "dependence")
  let target ← objectField (← objectField identification "model") "target"
  let scale ← rationalField target "unit_scale"
  let offset ← rationalField target "unit_offset"
  let value ← rationalField observation "observed_value"
  let error ← rationalField observation "observation_error"
  guard (0 < scale ∧ 0 ≤ error)
  return ((scale, offset), mapBand scale offset (value - error, value + error))

def reconstructRemap (source : Fields) : Option FossilRemap := do
  let document ← objectField source "fossil_observations"
  literal? "scicert-fossil-observations/0.1" (← field? document "format")
  let mapping ← objectField (← objectField source "scale_maps") "fossil"
  let fossilId ← textField mapping "fossil_observation_id"
  let inferenceId ← textField mapping "identification_observation_id"
  let observation ← uniqueRow document "observations" "observation_id" fossilId
  literal? "withheld" (← field? observation "partition")
  literal? "independent-of-candidate/v1" (← field? observation "dependence")
  let likelihood ← textField observation "observation_likelihood_digest"
  guard (SciCert.Scientific.Measures.digestSyntax likelihood)
  literal? likelihood (← field? mapping "likelihood_digest")
  let count ← recoveredCount document observation
  let scale ← rationalField mapping "scale"
  let offset ← rationalField mapping "offset"
  let structuralError ← rationalField mapping "structural_error"
  guard (0 < scale ∧ 0 ≤ structuralError)
  let center := scale * (count : ℚ) + offset
  let mapped := (center - structuralError, center + structuralError)
  let (chart, inference) ← identificationBand (← objectField source "historical_identification") inferenceId
  guard (mapped = inference ∨ mapBand chart.1 chart.2 mapped = inference)
  return ⟨fossilId, inferenceId, inference⟩

structure Report where
  links : List Link
  chronology : ChronologyReport
  fossil : FossilRemap
  deriving DecidableEq

def reconstruct (value : Value) (materials : Materials) (limits : Limits) : Option Report := do
  let (links, chronology) ← reconstructLinkedChronology value materials limits
  let fossil ← reconstructRemap (← fields? value)
  return ⟨links, chronology, fossil⟩

def replay (source : List UInt8) (materials : Materials) (limits : Limits) : Option Report :=
  decodeBytes (fun value => reconstruct value materials limits) source limits

theorem source_decoded {source materials limits report} (checked : replay source materials limits = some report) :
    ∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
      reconstruct value materials limits = some report :=
  decodeBytes_sound checked

#print axioms positive_count_below_limit
#print axioms source_decoded
end SciCert.Statistics.ScientificChainFossil
