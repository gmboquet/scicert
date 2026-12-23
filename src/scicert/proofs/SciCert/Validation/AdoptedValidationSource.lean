import SciCert.Validation.QuantitativeValidationSource

/-! Original-input replay of scalar validation under independently selected
deterministic allowances. The native CSV profile uses bounded unquoted ASCII
tables. Host content-addressed custody selects the bytes; the kernel checks the
calibration, censoring, units, allowances and threshold arithmetic. -/
namespace SciCert.Validation.AdoptedValidationSource

open SciCert.Wire SciCert.Wire.Fields
open QuantitativeValidationSource
  (Decision WorldStatus ReviewDecision string? digest? nonEmptyString?
   decodeProtocol decodeWorld decodeReview decodeScope decodePirt)
open Set

abbrev Band := ℚ × ℚ

inductive Form where
  | point
  | interval
  deriving DecidableEq

def Form.identity : Form → String
  | .point => "scicert-real-quantitative-validation/0.1"
  | .interval => "scicert-interval-quantitative-validation/0.1"

inductive Partition where
  | calibration
  | validation
  | replication
  deriving DecidableEq, BEq

private def decodePartition : Value → Option Partition
  | .string "calibration" => some .calibration
  | .string "validation" => some .validation
  | .string "replication" => some .replication
  | _ => none

structure Sources where
  documents : List (String × Value)
  csv : List (String × List UInt8)

structure Allowances where
  measurement : ℚ
  discrepancy : ℚ
  tolerance : ℚ
  deriving DecidableEq

def Allowances.total (a : Allowances) : ℚ := a.measurement + a.discrepancy + a.tolerance

structure Row where
  name : String
  partition : Partition
  observed : Option Band
  prediction : ℚ
  allowances : Allowances
  deriving DecidableEq

structure Result where
  rows : List Row
  threshold : ℚ
  excess : Option Band
  missingHeldOut : ℕ
  decision : Decision
  deriving DecidableEq

private def number? := Fields.rational? 4096

private def unit? (value : Value) : Option (List Int) := do
  let entries ← array? (fun | .integer exponent => some exponent | _ => none) value
  guard (entries.length = 7)
  return entries

private def nonnegative? (value : Value) : Option ℚ := do
  let q ← number? value
  guard (0 ≤ q)
  return q

private def allow? (fields : List (String × Value)) : Option Allowances := do
  return ⟨← field? fields "measurement_uncertainty" >>= nonnegative?,
    ← field? fields "structural_discrepancy" >>= nonnegative?,
    ← field? fields "tolerance" >>= nonnegative?⟩

private def allowanceKeys := ["measurement_uncertainty", "structural_discrepancy", "tolerance"]

private def basis? (sources : Sources) (value : Value) (subject : String)
    (unit : List Int) : Option (List (String × Value)) := do
  let pin ← digest? value
  let raw ← sources.documents.lookup pin
  let fields ← object? ["format", "subject", "unit", "interpretation", "allowances", "support_digest"] raw
  literal? "scicert-validation-allowance-basis/1" (← field? fields "format")
  literal? subject (← field? fields "subject")
  literal? "deterministic-absolute-bound" (← field? fields "interpretation")
  let _ ← field? fields "support_digest" >>= digest?
  guard ((field? fields "unit" >>= unit?) = some unit)
  let .object allowances ← field? fields "allowances" | none
  return allowances

private def splitBytes (separator : UInt8) : List UInt8 → List UInt8 → List (List UInt8)
  | [], cell => [cell.reverse]
  | b :: rest, cell =>
    if b = separator then cell.reverse :: splitBytes separator rest []
    else splitBytes separator rest (b :: cell)

private def readTable (bytes : List UInt8) : Option (List String × List (List String)) := do
  guard (bytes.length ≤ 65536 ∧ bytes.all (fun b =>
    b == 10 || b == 13 || (32 ≤ b && b ≤ 126 && b != 34)))
  let rawLines := splitBytes 10 bytes []
  let lines := if rawLines.getLast? = some [] then rawLines.dropLast else rawLines
  let clean := lines.map (fun line => if line.getLast? = some 13 then line.dropLast else line)
  guard (clean.all (fun line => !line.contains 13))
  let cell := fun raw => String.mk (raw.map (fun b => Char.ofNat b.toNat))
  let fields := fun raw => (splitBytes 44 raw []).map cell
  let header :: rows := clean.map fields | none
  guard (header.Nodup ∧ !rows.isEmpty ∧ rows.length ≤ 512 ∧ rows.all (fun row => row.length == header.length))
  return (header, rows)

private def cellRow? (source : List UInt8) (keyColumn rowKey : String) :
    Option (List (String × String)) := do
  let (header, rows) ← readTable source
  let key ← (header.zipIdx.find? (fun item => item.1 == keyColumn)).map Prod.snd
  let [row] := rows.filter (fun row => row[key]? == some rowKey) | none
  return header.zip row

private def decimal? (text : String) : Option ℚ := do
  let (neg, digits) := match text.toList with
    | '-' :: digits => (true, digits)
    | digits => (false, digits)
  let whole := digits.takeWhile (· != '.')
  let '.' :: fraction := digits.drop whole.length | none
  guard (0 < whole.length + fraction.length ∧ digits.length ≤ 160 ∧
    (whole ++ fraction).all (fun c => decide ('0' ≤ c ∧ c ≤ '9')))
  let magnitude := (Grammar.DecimalValue whole : ℚ) +
    (Grammar.DecimalValue fraction : ℚ) / (10 ^ fraction.length : ℚ)
  return if neg then -magnitude else magnitude

private def selected? (row : List (String × String)) (locator : List (String × Value))
    (key : String) : Option String :=
  (field? locator key >>= nonEmptyString?).bind (fun name => List.lookup name row)

private def column? (row : List (String × String)) (locator : List (String × Value))
    (key : String) : Option ℚ :=
  selected? row locator key >>= decimal?

private def getTableRow (sources : Sources) (pin : String) (locator : List (String × Value)) :
    Option (List (String × String)) := do
  let column ← field? locator "row_key_column" >>= nonEmptyString?
  let key ← field? locator "row_key" >>= nonEmptyString?
  cellRow? (← sources.csv.lookup pin) column key

private def predictionOperator (value : Value) (study regime : String)
    (unit : List Int) : Option (ℚ × ℚ) := do
  let fields ← object? ["format", "study", "regime", "unit", "scale", "offset"] value
  literal? "scicert-observation-operator/0.1" (← field? fields "format")
  literal? study (← field? fields "study")
  literal? regime (← field? fields "regime")
  guard ((field? fields "unit" >>= unit?) = some unit)
  let scale ← field? fields "scale" >>= number?
  let offset ← field? fields "offset" >>= number?
  guard (scale ≠ 0)
  return (scale, offset)

private abbrev CellKey := String × String × String

private def calibration? (sources : Sources) (value : Value) (study operator : String)
    (unit : List Int) (scale offset : ℚ) (interval : Bool) : Option (List CellKey) := do
  let keys := ["format", "study", "operator_digest", "unit", "method", "partition", "status"]
  let columnKeys := ["source_digest", "row_key_column", "observed_column", "model_output_column", "calibration_rows"]
  let .object raw := value | none
  let form ← field? raw "format" >>= string?
  let fitted := form == "scicert-observation-calibration/0.2"
  let fields ← object? (if fitted then keys ++ columnKeys else keys) value
  literal? study (← field? fields "study")
  literal? operator (← field? fields "operator_digest")
  literal? "adopted" (← field? fields "status")
  literal? "calibration" (← field? fields "partition")
  guard ((field? fields "unit" >>= unit?) = some unit)
  if fitted then
    literal? "two-point-affine/v1" (← field? fields "method")
    let pin ← field? fields "source_digest" >>= digest?
    let source ← sources.csv.lookup pin
    let keyColumn ← field? fields "row_key_column" >>= nonEmptyString?
    let [first, second] ← field? fields "calibration_rows" >>= array? nonEmptyString? | none
    guard (first ≠ second)
    let a ← cellRow? source keyColumn first
    let b ← cellRow? source keyColumn second
    let x₀ ← column? a fields "model_output_column"
    let x₁ ← column? b fields "model_output_column"
    let y₀ ← column? a fields "observed_column"
    let y₁ ← column? b fields "observed_column"
    guard (x₀ ≠ x₁ ∧ scale = (y₁ - y₀) / (x₁ - x₀) ∧ offset = y₀ - scale * x₀)
    return [(pin, keyColumn, first), (pin, keyColumn, second)]
  else
    guard (!interval && form == "scicert-observation-calibration/0.1")
    let _ ← field? fields "method" >>= nonEmptyString?
    return []

private structure Readout where
  series : String
  regime : String
  partition : Partition
  key : CellKey
  observedColumn : String
  observed : Option Band
  model : ℚ

private def legacyReadout (sources : Sources) (pin : String) (fields : List (String × Value)) :
    Option Readout := do
  literal? "real" (← field? fields "origin")
  literal? "none" (← field? fields "missing_data")
  literal? "none" (← field? fields "censoring")
  let locator ← field? fields "source_locator" >>= object? ["row_key_column", "row_key", "column"]
  let row ← getTableRow sources pin locator
  let observed ← column? row locator "column"
  guard ((field? fields "observed_value" >>= number?) = some observed)
  let keyColumn ← field? locator "row_key_column" >>= nonEmptyString?
  let key ← field? locator "row_key" >>= nonEmptyString?
  let column ← field? locator "column" >>= nonEmptyString?
  return ⟨← field? fields "series" >>= nonEmptyString?, ← field? fields "regime" >>= nonEmptyString?,
    ← field? fields "partition" >>= decodePartition, (pin, keyColumn, key), column, some (observed, observed),
    ← field? fields "model_output" >>= number?⟩

private def publicReadout (sources : Sources) (form : Form) (pin : String)
    (fields : List (String × Value)) : Option Readout := do
  let point := decide (form = .point)
  let observedKey := if point then "observed_column" else "observed_lower_column"
  let semantic := ["series_column", "regime_column", "partition_column", "model_output_column",
    "censoring_column", "missing_data_column", observedKey]
  let semantic := if point then semantic else semantic ++ ["observed_upper_column"]
  let locator ← field? fields "source_row" >>= object? (["row_key_column", "row_key"] ++ semantic)
  let columns ← semantic.mapM (fun name => field? locator name >>= nonEmptyString?)
  guard (columns.Nodup)
  let row ← getTableRow sources pin locator
  let keyColumn ← field? locator "row_key_column" >>= nonEmptyString?
  let key ← field? locator "row_key" >>= nonEmptyString?
  let observedColumn ← field? locator observedKey >>= nonEmptyString?
  let series ← selected? row locator "series_column"
  let regime ← selected? row locator "regime_column"
  guard (!series.isEmpty && !regime.isEmpty)
  let partition ← selected? row locator "partition_column" >>= fun role => decodePartition (.string role)
  let missing ← selected? row locator "missing_data_column"
  let censoring ← selected? row locator "censoring_column"
  let lower ← selected? row locator observedKey
  let upper ← selected? row locator (if point then observedKey else "observed_upper_column")
  let observed ← if missing = "unassessed" then do
    guard (!point ∧ partition ≠ .calibration ∧ censoring = "none" ∧ lower = "NA" ∧ upper = "NA")
    pure none
  else do
    guard (missing = "none")
    let lo ← decimal? lower
    let hi ← decimal? upper
    if censoring = "none" then guard (lo = hi)
    else guard (!point ∧ partition ≠ .calibration ∧
      (censoring = "left" ∨ censoring = "right" ∨ censoring = "interval") ∧ lo < hi)
    pure (some (lo, hi))
  let model ← column? row locator "model_output_column"
  return ⟨series, regime, partition, (pin, keyColumn, key), observedColumn, observed, model⟩

private structure Observation where
  result : Row
  readout : Readout
  calibration : String
  fitRoster : List CellKey
  biasGroups : List String

private def checkRow (sources : Sources) (form : Form) (unit : List Int)
    (inventory : List (String × Value)) (measurementPins : List (String × String))
    (value : Value) : Option Observation := do
  let shared := ["format", "id", "study", "source_digest", "operator_digest", "calibration_digest",
    "unit", "covariance", "bias_groups"] ++ allowanceKeys
  let publicFields := shared ++ ["source_row"]
  let legacy := shared ++ ["series", "regime", "partition", "origin", "source_locator", "model_output",
    "observed_value", "censoring", "missing_data"]
  let .object raw := value | none
  let adapter ← field? raw "format" >>= string?
  let isLegacy := adapter == "scicert-real-observation/0.1"
  let fields ← object? (if isLegacy then legacy else publicFields) value
  let name ← field? fields "id" >>= nonEmptyString?
  let adopted ← inventory.lookup name >>= object? ["basis", "partition", "measurement"]
  let pin ← field? adopted "measurement" >>= digest?
  guard (measurementPins.lookup name = some pin)
  let basis ← basis? sources (← field? adopted "basis") name unit
  let given ← allow? fields
  guard (List.Perm (basis.map Prod.fst) allowanceKeys ∧ allow? basis = some given)
  guard ((field? fields "unit" >>= unit?) = some unit)
  let covariance ← field? fields "covariance" >>= array? (array? number?)
  let [[variance]] := covariance | none
  guard (0 < variance)
  let groups ← field? fields "bias_groups" >>= array? nonEmptyString?
  guard (groups.Nodup)
  let study ← field? fields "study" >>= nonEmptyString?
  let source ← field? fields "source_digest" >>= digest?
  let row ← if isLegacy then do
    guard (form = .point)
    legacyReadout sources source fields
  else do
    guard (adapter = (if form = .point then "scicert-public-observation/0.1" else "scicert-public-observation/0.2"))
    publicReadout sources form source fields
  guard ((field? adopted "partition" >>= decodePartition) = some row.partition)
  let operator ← field? fields "operator_digest" >>= digest?
  let (scale, offset) ← predictionOperator (← sources.documents.lookup operator) study row.regime unit
  let calibration ← field? fields "calibration_digest" >>= digest?
  let fitted ← calibration? sources (← sources.documents.lookup calibration) study operator unit scale offset (decide (form = .interval))
  return ⟨⟨name, row.partition, row.observed, scale * row.model + offset, given⟩, row, calibration, fitted, groups⟩

private def partitionsValid (rows : List Observation) : Prop :=
  (rows.map (fun entry => entry.result.name)).Nodup ∧
  (rows.map (fun entry => (entry.readout.key, entry.readout.observedColumn))).Nodup ∧
  (rows.any (fun entry => entry.readout.partition == .calibration)) = true ∧
  (rows.any (fun entry => entry.readout.partition == .validation)) = true ∧
  rows.all (fun entry =>
    rows.all (fun other => decide (entry.readout.series = other.readout.series →
      entry.readout.partition = other.readout.partition)) &&
    (if entry.readout.partition = .validation then
      !(rows.any (fun other => other.fitRoster.contains entry.readout.key ||
        (other.readout.partition == .calibration &&
          entry.biasGroups.any (fun name => other.biasGroups.contains name))))
     else true) &&
    (if entry.fitRoster.isEmpty then true else decide (List.Perm entry.fitRoster
      ((rows.filter (fun other => other.calibration == entry.calibration &&
        other.readout.partition == .calibration)).map (fun other => other.readout.key)).eraseDups))) = true

private instance (rows : List Observation) : Decidable (partitionsValid rows) := by
  unfold partitionsValid
  infer_instance

def excessBand (prediction allowance lower upper : ℚ) : Band :=
  (max (max (max (lower - prediction) (prediction - upper)) 0 - allowance) 0,
   max (max |lower - prediction| |upper - prediction| - allowance) 0)

def Row.excess (row : Row) : Option Band :=
  row.observed.map (fun (lo, hi) => excessBand row.prediction row.allowances.total lo hi)

private def envelope : List Band → Option Band
  | [] => none
  | band :: more => some (more.foldl (fun a b => (max a.1 b.1, max a.2 b.2)) band)

private def nullableNumber? : Value → Option (Option ℚ)
  | .null => some none
  | value => (nonnegative? value).map some

private def published? (form : Form) (value : Value) (threshold : ℚ) (excess : Option Band) : Option Unit := do
  let keys := ["method", "threshold"]
  if form = .point then
    let fields ← object? (keys ++ ["bound"]) value
    literal? "held-out-excess-error/v1" (← field? fields "method")
    guard ((field? fields "threshold" >>= nonnegative?) = some threshold)
    let bound ← field? fields "bound" >>= nonnegative?
    guard (excess = some (bound, bound))
  else
    let fields ← object? (keys ++ ["lower", "upper"]) value
    literal? "held-out-interval-excess-error/v1" (← field? fields "method")
    guard ((field? fields "threshold" >>= nonnegative?) = some threshold)
    let lower ← field? fields "lower" >>= nullableNumber?
    let upper ← field? fields "upper" >>= nullableNumber?
    guard (lower = excess.map Prod.fst ∧ upper = excess.map Prod.snd)

/-- Request and basis observations are selected by the verifier's digest map; the
same original file must yield the row partitions and finite brackets. -/
def replay (packet adopted : Value) (requestPin : String) (sources : Sources)
    (measurementPins : List (String × String)) : Option Result := do
  let target ← object? ["format", "version", "intended_use", "validation_profile", "threshold",
    "threshold_unit", "threshold_basis", "observations"] adopted
  literal? "scicert-validation-allowance-request/1" (← field? target "format")
  let profile ← field? target "validation_profile" >>= string?
  let form : Form ← if profile = Form.identity .point then some .point
    else if profile = Form.identity .interval then some .interval else none
  let fields ← object? ["format", "protocol", "pirt", "observations", "world_analysis",
    "discrepancy", "scope", "review"] packet
  literal? profile (← field? fields "format")
  let protocolValue ← field? fields "protocol"
  let protocol ← decodeProtocol protocolValue
  let .object protocolFields := protocolValue | none
  literal? requestPin (← field? protocolFields "threshold_digest")
  literal? protocol.version (← field? target "version")
  literal? protocol.intendedUse (← field? target "intended_use")
  decodePirt (← field? fields "pirt")
  let _ ← field? fields "scope" >>= decodeScope
  let unit ← field? target "threshold_unit" >>= unit?
  let threshold ← field? target "threshold" >>= nonnegative?
  let basis ← basis? sources (← field? target "threshold_basis") protocol.intendedUse unit
  guard (basis.map Prod.fst = ["threshold"] ∧ (field? basis "threshold" >>= nonnegative?) = some threshold)
  let .object inventory ← field? target "observations" | none
  let observations ← field? fields "observations" >>= array? (checkRow sources form unit inventory measurementPins)
  guard (List.Perm (inventory.map Prod.fst) (observations.map (fun row => row.result.name)))
  guard (partitionsValid observations)
  let rows := observations.map Observation.result
  let heldOut := rows.filter (fun row => row.partition == .validation)
  let excess := envelope (heldOut.filterMap Row.excess)
  let missing := (heldOut.filter (fun row => row.observed.isNone)).length
  published? form (← field? fields "discrepancy") threshold excess
  let world ← field? fields "world_analysis" >>= decodeWorld
  let review ← field? fields "review" >>= decodeReview
  let desc := if world.status = .contradictory ∨ review.decision = .reject ∨
      (excess.any (fun band => decide (threshold < band.1))) then Decision.rejected
    else if missing > 0 ∨ excess.isNone ∨ world.status = .unknown ∨
      (excess.any (fun band => decide (threshold < band.2))) then Decision.openOutcome
    else Decision.localDecisionVerified
  return ⟨rows, threshold, excess, missing, desc⟩

private def changeField (original : Value) (key : String) (replaceWith : Value → Option Value) :
    Option Value := do
  let .object fields := original | none
  let old ← field? fields key
  let replacement ← replaceWith old
  return .object (fields.map (fun (name, value) => (name, if name = key then replacement else value)))

def changeThreshold (packet : Value) (replacement : Value) : Option Value :=
  changeField packet "discrepancy" (fun old => changeField old "threshold" (fun _ => some replacement))

def changeStructural (packet : Value) (id : String) (replacement : Value) : Option Value :=
  changeField packet "observations" fun
    | .array rows => do
      let altered ← rows.mapM fun row => do
        let .object progress := row | none
        if (field? progress "id" >>= string?) = some id then
          changeField row "structural_discrepancy" (fun _ => some replacement)
        else some row
      return .array altered
    | _ => none

theorem excessBand_sound (pred allowed lower upper : ℚ) {x : ℝ}
    (member : x ∈ Icc (lower : ℝ) (upper : ℝ)) :
    max (|x - (pred : ℝ)| - (allowed : ℝ)) 0 ∈
      Icc ((excessBand pred allowed lower upper).1 : ℝ) ((excessBand pred allowed lower upper).2 : ℝ) := by
  have left : (lower : ℝ) - pred ≤ |x - (pred : ℝ)| :=
    (sub_le_sub_right member.1 _).trans (le_abs_self _)
  have right : (pred : ℝ) - upper ≤ |x - (pred : ℝ)| := by
    calc
      (pred : ℝ) - upper ≤ (pred : ℝ) - x := sub_le_sub_left member.2 _
      _ = -(x - (pred : ℝ)) := by ring
      _ ≤ |x - (pred : ℝ)| := neg_le_abs _
  have lowerBound := max_le (max_le left right) (abs_nonneg (x - (pred : ℝ)))
  have upperBound : |x - (pred : ℝ)| ≤ max |(lower : ℝ) - pred| |(upper : ℝ) - pred| := by
    apply abs_le.mpr
    constructor
    · calc
        -max |(lower : ℝ) - pred| |(upper : ℝ) - pred| ≤ -|(lower : ℝ) - pred| :=
          neg_le_neg (le_max_left _ _)
        _ ≤ (lower : ℝ) - pred := neg_abs_le _
        _ ≤ x - (pred : ℝ) := sub_le_sub_right member.1 _
    · exact (sub_le_sub_right member.2 _).trans ((le_abs_self _).trans (le_max_right _ _))
  simpa only [excessBand, Rat.cast_max, Rat.cast_abs, Rat.cast_sub, Rat.cast_zero] using
    (show max (max (max ((lower : ℝ) - pred) ((pred : ℝ) - upper)) 0 - allowed) 0 ≤
        max (|x - (pred : ℝ)| - allowed) 0 ∧
        max (|x - (pred : ℝ)| - allowed) 0 ≤ max (max |(lower : ℝ) - pred| |(upper : ℝ) - pred| - allowed) 0 from
      ⟨max_le_max (sub_le_sub_right lowerBound _) le_rfl, max_le_max (sub_le_sub_right upperBound _) le_rfl⟩)

theorem rowExcess_sound (row : Row) {lower upper : ℚ} {x : ℝ}
    (observed : row.observed = some (lower, upper))
    (member : x ∈ Icc (lower : ℝ) (upper : ℝ)) :
    ∃ band, row.excess = some band ∧
      max (|x - (row.prediction : ℝ)| - (row.allowances.total : ℝ)) 0 ∈
        Icc (band.1 : ℝ) (band.2 : ℝ) := by
  refine ⟨excessBand row.prediction row.allowances.total lower upper, ?_, ?_⟩
  · simp [Row.excess, observed]
  · exact excessBand_sound _ _ _ _ member

#print axioms excessBand_sound
#print axioms rowExcess_sound

end SciCert.Validation.AdoptedValidationSource
