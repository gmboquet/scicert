import SciCert.Statistics.PoissonCountBounds
import SciCert.Wire.Fields

namespace SciCert.Statistics.E2EFossilCounts

open SciCert.Wire SciCert.Wire.Fields
open PoissonCountBounds

abbrev Fields := List (String × Value)

structure CountRow where
  name : String
  partition : String
  ageGroup : String
  classified : String
  count : ℕ
  censor : Censoring
  deriving DecidableEq, Repr

structure OriginalCountRow where
  observation : CountRow
  specimen : String
  preservationGroup : String
  detectionGroup : String
  classificationGroup : String
  deriving DecidableEq, Repr

structure Term where
  observation : CountRow
  history : String
  taxon : String
  rate : ℚ
  weight : ℚ
  deriving DecidableEq, Repr

def Term.Valid (t : Term) : Prop :=
  0 ≤ t.rate ∧ t.rate ≤ 6 ∧ 0 ≤ t.weight ∧
    (if 10 < t.observation.count then t.rate / 66 < 1 ∧ 0 < partialExp 65 t.rate
      else t.rate / 34 < 1 ∧ 0 < partialExp 33 t.rate)

instance (t : Term) : Decidable t.Valid := by
  unfold Term.Valid
  split <;> infer_instance

private def Term.countBounds (t : Term) : ℚ × ℚ :=
  if 32 < t.observation.count then largeCountBand t.rate t.observation.count t.observation.censor
  else if 10 < t.observation.count then extendedCountBand t.rate t.observation.count t.observation.censor
  else countBand t.rate t.observation.count t.observation.censor

def Term.band (t : Term) : ℚ × ℚ :=
  (t.weight * t.countBounds.1, t.weight * t.countBounds.2)

noncomputable def Term.likelihood (t : Term) : ℝ :=
  (t.weight : ℝ) * probability t.rate t.observation.count t.observation.censor

theorem Term.sound (t : Term) (h : t.Valid) :
    (t.band.1 : ℝ) ≤ t.likelihood ∧ t.likelihood ≤ (t.band.2 : ℝ) := by
  obtain ⟨hr, hcap, hw, hexp⟩ := h
  have hscale := countScale_nonneg t.rate t.observation.count t.observation.censor hr
  have checked : (t.countBounds.1 : ℝ) ≤ probability t.rate t.observation.count t.observation.censor ∧
      probability t.rate t.observation.count t.observation.censor ≤ (t.countBounds.2 : ℝ) := by
    by_cases large : 32 < t.observation.count
    · have extended : 10 < t.observation.count := by omega
      have tail : t.rate / 66 < 1 ∧ 0 < partialExp 65 t.rate := by simpa [extended] using hexp
      simpa [Term.countBounds, large] using
        largeCountBand_sound t.rate t.observation.count t.observation.censor large hr hcap tail.1 tail.2 hscale
    · by_cases extended : 10 < t.observation.count
      · have tail : t.rate / 66 < 1 ∧ 0 < partialExp 65 t.rate := by simpa [extended] using hexp
        simpa [Term.countBounds, large, extended] using
          extendedCountBand_sound t.rate t.observation.count t.observation.censor hr tail.1 tail.2 hscale
      · have tail : t.rate / 34 < 1 ∧ 0 < partialExp 33 t.rate := by simpa [extended] using hexp
        simpa [Term.countBounds, large, extended] using
          countBand_sound t.rate t.observation.count t.observation.censor hr tail.1 tail.2 hscale
  have hw' : 0 ≤ (t.weight : ℝ) := by exact_mod_cast hw
  simpa [Term.band, Term.likelihood] using
    And.intro (mul_le_mul_of_nonneg_left checked.1 hw') (mul_le_mul_of_nonneg_left checked.2 hw')

def observedKeys (rows : List Term) : List (String × String) :=
  (rows.map fun t => (t.observation.name,t.history)).eraseDups

private def observedTerms (rows : List Term) (key : String × String) : List Term :=
  rows.filter (fun t => t.observation.name == key.1 && t.history == key.2)

def observationBand (rows : List Term) (key : String × String) : ℚ × ℚ :=
  let selected := observedTerms rows key
  ((selected.map fun t => t.band.1).sum, (selected.map fun t => t.band.2).sum)

noncomputable def observationLikelihood (rows : List Term) (key : String × String) : ℝ :=
  ((observedTerms rows key).map Term.likelihood).sum

def zeroClassification (rows : List Term) (key : String × String) : Bool :=
  (observedTerms rows key).all fun t => decide (t.weight = 0)

theorem zeroClassification_filter (rows : List Term) (key : String × String) (keep : Term → Bool)
    (checked : zeroClassification rows key = true) :
    zeroClassification (rows.filter keep) key = true := by
  unfold zeroClassification observedTerms at checked ⊢
  apply List.all_eq_true.mpr
  intro t member
  obtain ⟨kept, sameKey⟩ := List.mem_filter.mp member
  exact List.all_eq_true.mp checked t (List.mem_filter.mpr ⟨(List.mem_filter.mp kept).1,sameKey⟩)

theorem zeroClassification_sound (rows : List Term) (key : String × String)
    (checked : zeroClassification rows key = true) : observationLikelihood rows key = 0 := by
  have weights (terms : List Term) (hz : ∀ t ∈ terms, t.weight = 0) :
      (terms.map Term.likelihood).sum = 0 := by
    induction terms with
    | nil => simp
    | cons head tail ih =>
      have headZero := hz head (by simp)
      have tailZero := ih (fun t member => hz t (List.mem_cons_of_mem _ member))
      simp [Term.likelihood, headZero, tailZero]
  unfold observationLikelihood
  apply weights (observedTerms rows key)
  intro t member
  unfold zeroClassification at checked
  have hz := List.all_eq_true.mp checked t member
  exact of_decide_eq_true hz

private theorem termSum_sound (terms : List Term) (valid : ∀ t ∈ terms, t.Valid) :
    (((terms.map fun t => t.band.1).sum : ℚ) : ℝ) ≤ (terms.map Term.likelihood).sum ∧
      (terms.map Term.likelihood).sum ≤ (((terms.map fun t => t.band.2).sum : ℚ) : ℝ) := by
  induction terms with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨firstLo,firstHi⟩ := first.sound (valid first (by simp))
    obtain ⟨restLo,restHi⟩ := ih (fun t member => valid t (List.mem_cons_of_mem _ member))
    simpa only [List.map_cons,List.sum_cons,Rat.cast_add] using
      And.intro (add_le_add firstLo restLo) (add_le_add firstHi restHi)

theorem observationBand_sound (rows : List Term) (key : String × String)
    (valid : ∀ t ∈ rows, t.Valid) :
    ((observationBand rows key).1 : ℝ) ≤ observationLikelihood rows key ∧
      observationLikelihood rows key ≤ ((observationBand rows key).2 : ℝ) :=
  termSum_sound (observedTerms rows key) (fun t member => valid t (List.mem_filter.mp member).1)

def uniformObservationBand (taxa : ℕ) (rows : List Term) (key : String × String) : ℚ × ℚ :=
  let raw := observationBand rows key
  ((1 / (taxa : ℚ)) * raw.1, (1 / (taxa : ℚ)) * raw.2)

noncomputable def uniformObservationLikelihood (taxa : ℕ) (rows : List Term) (key : String × String) : ℝ :=
  (1 / (taxa : ℝ)) * observationLikelihood rows key

theorem uniformObservationBand_sound (taxa : ℕ) (rows : List Term) (key : String × String)
    (valid : ∀ t ∈ rows, t.Valid) :
    ((uniformObservationBand taxa rows key).1 : ℝ) ≤ uniformObservationLikelihood taxa rows key ∧
      uniformObservationLikelihood taxa rows key ≤ ((uniformObservationBand taxa rows key).2 : ℝ) := by
  obtain ⟨lower, upper⟩ := observationBand_sound rows key valid
  have weight : 0 ≤ 1 / (taxa : ℝ) := by positivity
  simpa [uniformObservationBand, uniformObservationLikelihood, Rat.cast_mul,
    Rat.cast_div, Rat.cast_natCast] using
    And.intro (mul_le_mul_of_nonneg_left lower weight) (mul_le_mul_of_nonneg_left upper weight)

private def splitByte (separator : UInt8) : List UInt8 → List UInt8 → List (List UInt8)
  | [], saved => [saved.reverse]
  | byte :: rest, saved =>
    if byte = separator then saved.reverse :: splitByte separator rest []
    else splitByte separator rest (byte :: saved)

private def plainText (bytes : List UInt8) : String :=
  String.mk (bytes.map (fun byte => Char.ofNat byte.toNat))

private def columnNames : List String :=
  ["observation_id", "partition", "chronology_id", "specimen_id", "classified_taxon",
   "observed_count", "censoring", "count_lower", "count_upper", "preservation_group",
   "detection_group", "classification_group", "unit", "origin"]

private def readRow (cells : List String) : Option OriginalCountRow := do
  let [name, partition, group, specimen, classified, countText, censorText, lower, upper,
       preservation, detection, classification, unit, origin] := cells | none
  guard (unit = "count" ∧ origin = "controlled" ∧ !name.isEmpty ∧ !group.isEmpty)
  guard ([specimen,preservation,detection,classification].all (fun name => !name.isEmpty))
  let count ← NumericText.decimalNatural? countText
  guard (count ≤ 1024)
  let censor ← match censorText with
    | "none" => do
      guard (NumericText.decimalNatural? lower = some count ∧ NumericText.decimalNatural? upper = some count)
      pure Censoring.uncensored
    | "left" => do
      guard (NumericText.decimalNatural? lower = some 0 ∧ NumericText.decimalNatural? upper = some count)
      pure Censoring.left
    | "right" => do
      guard (NumericText.decimalNatural? lower = some count ∧ upper = "inf")
      pure Censoring.right
    | _ => none
  return ⟨⟨name, partition, group, classified, count, censor⟩, specimen, preservation, detection, classification⟩

def plainCsv (bytes : List UInt8) (columns : List String) : Option (List (List String)) := do
  guard (bytes.length ≤ 16384 ∧ bytes.all (fun b => b == 10 || (32 ≤ b && b ≤ 126)))
  let header :: body := splitByte 10 bytes [] | none
  let cells := fun raw => (splitByte 44 raw []).map plainText
  guard (cells header = columns)
  let body := if body.getLast? = some [] then body.dropLast else body
  guard (1 ≤ body.length ∧ body.length ≤ 64)
  return body.map cells

def readOriginalRoster (bytes : List UInt8) : Option (List OriginalCountRow) := do
  let cells ← plainCsv bytes columnNames
  let rows ← cells.mapM readRow
  guard ((rows.map fun row => row.observation.name).Nodup ∧ (rows.map OriginalCountRow.specimen).Nodup)
  for group in [OriginalCountRow.preservationGroup, OriginalCountRow.detectionGroup,
                OriginalCountRow.classificationGroup] do
    let partitions := (rows.map fun row => (group row,row.observation.partition)).eraseDups
    guard (partitions.map Prod.fst).Nodup
  return rows

def readCsv (bytes : List UInt8) : Option (List CountRow) :=
  (readOriginalRoster bytes).map (List.map OriginalCountRow.observation)

private def fields? : Value → Option Fields
  | .object f => some f
  | _ => none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def numbers (keys : List String) (value : Value) : Option (List (String × ℚ)) := do
  let f ← object? keys value
  keys.mapM fun key => do
    let q ← rational? 256 (← field? f key)
    guard (0 ≤ q)
    return (key, q)

private def candidate (taxa : List String) (value : Value) : Option (String × List (String × ℚ)) := do
  let f ← fields? value
  let history ← text? (← field? f "history_id")
  let .bool true ← field? f "registered_before_outcomes" | none
  return (history, ← numbers taxa (← field? f "poisson_rate"))

private def makeTerms (protocol : Value) (rows : List CountRow) : Option (List Term) := do
  let root ← fields? protocol
  literal? "scicert-e2e-geoscience-protocol/0.1" (← field? root "format")
  literal? "e2e-geoscience-protocol/v1" (← field? root "protocol_id")
  let .bool true ← field? root "frozen_before_outcomes" | none
  let partitions ← fields? (← field? root "partitions")
  let model ← fields? (← field? root "model")
  let law ← fields? (← field? model "fossil_likelihood")
  literal? "Poisson(lambda_history * preservation * detection), independently conditional on shared chronology and group effects"
    (← field? law "count_law")
  literal? "none: P(N=observed); left: P(N<=observed); right: P(N>=observed)"
    (← field? law "censoring")
  literal? "Exact censored Poisson sums include zero counts; no continuity correction."
    (← field? law "zero_count_policy")
  literal? "Observed classified_taxon is generated by the frozen row-stochastic taxon confusion matrix; latent true taxon is summed, not read from outcomes."
    (← field? law "classification")
  let classifier ← fields? (← field? law "classification_matrix")
  let taxa ← array? text? (← field? classifier "taxa")
  guard (1 ≤ taxa.length ∧ taxa.length ≤ 8 ∧ taxa.Nodup)
  let probabilities ← array? (array? (rational? 256)) (← field? classifier "rows_true_taxon")
  guard (probabilities.length = taxa.length ∧ probabilities.all fun row =>
    row.length == taxa.length && row.all (fun q => 0 ≤ q && q ≤ 1) && row.sum == 1)
  let confusion := taxa.zip (probabilities.map (List.zip taxa))
  let preservation ← numbers taxa (← field? law "preservation")
  let detection ← numbers taxa (← field? law "detection")
  let histories ← array? (candidate taxa) (← field? root "candidates")
  guard (2 ≤ histories.length ∧ histories.length ≤ 8 ∧ (histories.map Prod.fst).Nodup)
  for name in ["fit", "calibration", "confirmation"] do
    let partition ← fields? (← field? partitions name)
    let registered ← array? text? (← field? partition "observation_ids")
    let actual := (rows.filter (fun row => row.partition == name)).map CountRow.name
    guard (List.Perm registered actual)
  let terms ← rows.mapM fun row => do
    guard (["fit", "calibration", "confirmation"].contains row.partition)
    let partition ← fields? (← field? partitions row.partition)
    let ages ← array? text? (← field? partition "chronology_ids")
    guard (ages.contains row.ageGroup ∧ (taxa.contains row.classified || row.classified == "unknown"))
    histories.mapM fun (history, rates) => taxa.mapM fun taxon => do
      let nominal ← rates.lookup taxon
      let p ← preservation.lookup taxon
      let d ← detection.lookup taxon
      let rate := nominal * p * d
      guard (0 < rate ∧ rate ≤ 6 ∧ p ≤ 1 ∧ d ≤ 1)
      let weights ← confusion.lookup taxon
      let weight ← if row.classified = "unknown" then pure 0 else weights.lookup row.classified
      return Term.mk row history taxon rate weight
  return terms.flatten.flatten

private def boundedCount (row : CountRow) : Bool := decide (row.count ≤ 128)

/-- Reconstruct source classification weights without computing probability bounds. -/
def reconstructCountTerms (protocol : Value) (fossil : List UInt8) : Option (List Term) := do
  makeTerms protocol (← readCsv fossil)

def reconstructValues (protocol : Value) (fossil : List UInt8) : Option (List Term) := do
  let rows ← readCsv fossil
  guard (rows.all boundedCount)
  makeTerms protocol rows

/-- Reconstruct the full roster and all bounded terms. Only an out-of-profile
confirmation count may have provenance without a count likelihood enclosure. -/
def reconstructWithUnresolvedConfirmation (protocol : Value) (fossil : List UInt8) :
    Option (List Term × List CountRow) := do
  let rows ← readCsv fossil
  let unresolved := rows.filter (fun row => !boundedCount row)
  guard (unresolved.all (fun row => row.partition == "confirmation"))
  let terms ← makeTerms protocol rows
  return (terms.filter (fun term => boundedCount term.observation), unresolved)

def reconstruct (protocol fossil : List UInt8) (limits : Limits) : Option (List Term) :=
  decodeBytes (fun source => reconstructValues source fossil) protocol limits

#print axioms Term.sound
#print axioms observationBand_sound

end SciCert.Statistics.E2EFossilCounts
