import SciCert.Statistics.E2EFossilCounts
import SciCert.General.TemporalTargetSource
import Mathlib.Tactic

namespace SciCert.Statistics.E2EChronologyObservations

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.E2EFossilCounts (OriginalCountRow plainCsv)
open scoped BigOperators

private def fields? : Value → Option (List (String × Value))
  | .object entries => some entries
  | _ => none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

structure DateGroup where
  name : String
  partition : String
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

structure DateRow where
  name : String
  group : DateGroup
  deriving DecidableEq, Repr

structure Roster where
  rows : List DateRow
  groups : List DateGroup
  deriving DecidableEq, Repr

def DateGroup.size (group : DateGroup) : ℕ := group.upper - group.lower + 1

def DateGroup.ageMass (group : DateGroup) : ℚ := 1 / (group.size : ℚ)

def DateGroup.mean (group : DateGroup) : ℚ := (group.lower : ℚ) + ((group.size : ℚ)-1)/2

def DateGroup.variance (group : DateGroup) : ℚ := ((group.size : ℚ)^2 - 1)/12

def Roster.fittedScale (roster : Roster) : ℚ :=
  ((roster.groups.filter fun group => group.partition != "confirmation").map DateGroup.ageMass).prod

private def dateRow (cells : List String) : Option DateRow := do
  let [name, part, lo, hi, law, unit, group, origin] := cells | none
  guard (law = "uniform_discrete_integer" ∧ unit = "years_BP" ∧ origin = "controlled" ∧
    !name.isEmpty ∧ !group.isEmpty)
  let lower ← NumericText.decimalNatural? lo
  let upper ← NumericText.decimalNatural? hi
  guard (lower ≤ upper ∧ upper ≤ 10000000)
  return ⟨name,⟨group,part,lower,upper⟩⟩

def reconstruct (protocol : Value) (source : List UInt8) : Option Roster := do
  let root ← fields? protocol
  let model ← fields? (← field? root "model")
  let chronology ← object? ["bp_definition","dependence","epoch","law"] (← field? model "chronology")
  literal? "years_BP" (← field? chronology "epoch")
  literal? "uniform_discrete_integer over each inclusive age_min_bp/age_max_bp interval"
    (← field? chronology "law")
  literal? "Records sharing shared_error_group use one common age draw; partitions never share a group."
    (← field? chronology "dependence")
  literal? "Years before the protocol reference epoch; conversion to CE is forbidden without a separately versioned epoch map."
    (← field? chronology "bp_definition")
  let parts ← fields? (← field? root "partitions")
  let cells ← plainCsv source ["chronology_id","partition","age_min_bp","age_max_bp",
    "age_law","unit","shared_error_group","origin"]
  let rows ← cells.mapM dateRow
  guard ((rows.map DateRow.name).Nodup)
  for part in ["fit","calibration","confirmation"] do
    let fields ← fields? (← field? parts part)
    let roster ← array? text? (← field? fields "chronology_ids")
    guard (List.Perm roster ((rows.filter fun row => row.group.partition == part).map DateRow.name))
  guard (rows.all fun row => ["fit","calibration","confirmation"].contains row.group.partition)
  let groups := (rows.map DateRow.group).eraseDups
  guard ((groups.map DateGroup.name).Nodup)
  return ⟨rows,groups⟩

def comesFrom (roster : Roster) (fossils : List OriginalCountRow) : Bool :=
  fossils.all fun fossil => roster.rows.any fun date =>
    date.name == fossil.observation.ageGroup && date.group.partition == fossil.observation.partition

namespace EpochFrame

open SciCert.General.TemporalTargetSource
  (Axis Target decodeTarget decodeInterval digest? timeDimension convert)

private def bpPin := "sha256:55032b0cc6f533ede920ba2dda5ef7a93a68f170047f20f62c8b3c7cf08b445b"
private def bpYear : Axis := ⟨"BP1950-year/v1", .year, .reverse, 1950, bpPin⟩
private def bpKiloyear : Axis := ⟨"BP1950-kyr/v1", .kiloyear, .reverse, 1950, bpPin⟩
private def ceYear : Axis := ⟨"calendar-CE-year/v1", .year, .forward, 0,
  "sha256:cc13c65df120c1e5e898f37952dd06f1837afd77ed1b55fe1fa43d2dd924794d"⟩

def calendarYear (age : ℚ) : ℚ := bpYear.toCanonical age

theorem calendarYear_eq (age : ℚ) : calendarYear age = 1950 - age := by
  simp [calendarYear, bpYear, Axis.toCanonical, Axis.sign, Axis.scale, sub_eq_add_neg]

theorem calendar_order (first second : ℚ) :
    calendarYear first < calendarYear second ↔ second < first := by
  simp only [calendarYear_eq]
  constructor <;> intro h <;> linarith

private def checkEpoch (value : Value) : Option Unit := do
  let fields ← object? ["format", "id", "reference_epoch_ce", "bp_meaning", "canonical_meaning",
    "applies_to", "dimensionless_model_time_calibration_established", "empirical_calibration_established",
    "identity"] value
  literal? "scicert-e2e-bp1950-ce-epoch-map/0.1" (← field? fields "format")
  literal? "BP1950-CE/v1" (← field? fields "id")
  literal? "1950/1" (← field? fields "reference_epoch_ce")
  literal? "years before 1950 CE" (← field? fields "bp_meaning")
  literal? "years-CE/v1" (← field? fields "canonical_meaning")
  literal? "chronology nominal-age targets only" (← field? fields "applies_to")
  let .bool false ← field? fields "dimensionless_model_time_calibration_established" | none
  let .bool false ← field? fields "empirical_calibration_established" | none
  literal? "sha256:ce2ff8747f997fdfe5e30d3799be28fdfc6eb6fbef857a18ef9b73194e1c3884"
    (← field? fields "identity")

private def publishedTarget (value : Value) : Option (Target × String) := do
  let keys := ["id", "kind", "dimension", "scale", "axis", "support", "operator"]
  let fields ← object? (keys ++ ["canonical_support", "identity"]) value
  let target ← decodeTarget (.object (fields.filter fun row => keys.contains row.1))
  let support ← decodeInterval (← field? fields "canonical_support")
  guard (support = target.canonicalSupport)
  return (target, ← digest? (← field? fields "identity"))

private def checkDate (original : DateRow) (value : Value) : Option (String × String) := do
  let row ← object? ["chronology_id", "partition", "shared_error_group", "bp_year", "ce_year",
    "bp_kiloyear", "roundtrip_bp_year", "target_identity", "observation_support_preserved"] value
  literal? original.name (← field? row "chronology_id")
  literal? original.group.partition (← field? row "partition")
  literal? original.group.name (← field? row "shared_error_group")
  let .bool true ← field? row "observation_support_preserved" | none
  let (bp, bpId) ← publishedTarget (← field? row "bp_year")
  let (ce, ceId) ← publishedTarget (← field? row "ce_year")
  let (kyr, kyrId) ← publishedTarget (← field? row "bp_kiloyear")
  let (roundtrip, roundtripId) ← publishedTarget (← field? row "roundtrip_bp_year")
  literal? bpId (← field? row "target_identity")
  let source : Target := ⟨"target:chronology/" ++ original.name, .nominalAge, timeDimension,
    1, some bpYear, ⟨original.group.lower, original.group.upper⟩, none⟩
  guard (bp = source ∧ ceId = bpId ∧ kyrId = bpId ∧ roundtripId = bpId)
  guard (convert bp ceYear = some ce ∧ convert bp bpKiloyear = some kyr)
  let kyrCE ← convert kyr ceYear
  guard (convert kyrCE bpYear = some roundtrip ∧ roundtrip = bp)
  guard (ce.key = bp.key ∧ kyr.key = bp.key)
  return (original.name, bpId)

def replay (context : Value) (roster : Roster) : Option (List (String × String)) := do
  let .object fields := context | none
  literal? "scicert-e2e-scientific-context/0.1" (← field? fields "format")
  literal? "e2e-geoscience/v1" (← field? fields "case_id")
  checkEpoch (← field? fields "epoch_map")
  let .array dates ← field? fields "chronology" | none
  guard (dates.length = roster.rows.length)
  (roster.rows.zip dates).mapM (fun (row, value) => checkDate row value)

end EpochFrame

theorem comesFrom_sound {roster : Roster} {fossils : List OriginalCountRow}
    (bound : comesFrom roster fossils = true) :
    ∀ fossil ∈ fossils, ∃ date ∈ roster.rows,
      date.name = fossil.observation.ageGroup ∧ date.group.partition = fossil.observation.partition := by
  intro fossil member
  unfold comesFrom at bound
  have found := List.all_eq_true.mp bound fossil member
  obtain ⟨date,present,linked⟩ := List.any_eq_true.mp found
  have equalities : date.name = fossil.observation.ageGroup ∧
      date.group.partition = fossil.observation.partition := by simpa using linked
  exact ⟨date,present,equalities⟩

private theorem indexSum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem squareSum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)^2) = (n : ℚ) * ((n : ℚ) - 1) * (2*(n : ℚ) - 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem mean_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, ((group.lower : ℚ) + (i : ℚ))) / (group.size : ℚ) =
      group.mean := by
  have positive : 0 < group.size := by simp [DateGroup.size]
  have nonzero : (group.size : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [Finset.sum_add_distrib,indexSum]
  simp only [DateGroup.mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp [nonzero]
  <;> ring

namespace EpochFrame

theorem calendar_mean_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, calendarYear ((group.lower : ℚ) + (i : ℚ))) / (group.size : ℚ) =
      calendarYear group.mean := by
  have positive : 0 < group.size := by simp [DateGroup.size]
  have nonzero : (group.size : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [calendarYear_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sub_div, mean_formula]
  field_simp [nonzero] <;> ring

#print axioms calendar_order
#print axioms calendar_mean_formula

end EpochFrame

/-- Translation to the first integer leaves the variance unchanged. This sum
is the second centered moment of the uniform draw on the inclusive support. -/
theorem variance_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, ((i : ℚ) - ((group.size : ℚ)-1)/2)^2) /
      (group.size : ℚ) = group.variance := by
  let n := group.size
  let center : ℚ := ((n : ℚ)-1)/2
  have expanded : (∑ i ∈ Finset.range n, ((i : ℚ) - center)^2) =
      ∑ i ∈ Finset.range n, ((i : ℚ)^2 - (2*center)*(i : ℚ) + center^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have positive : 0 < n := by simp [n,DateGroup.size]
  have nonzero : (n : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  change (∑ i ∈ Finset.range n, ((i : ℚ) - center)^2) / (n : ℚ) = ((n : ℚ)^2-1)/12
  rw [expanded,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,indexSum,squareSum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp only [center]
  field_simp [nonzero]
  <;> ring

/-- For a single common age draw the covariance matrix on its copies has
every entry equal to the group variance. Its quadratic form is nonnegative. -/
theorem shared_covariance_psd (group : DateGroup) (coefficients : List ℚ) :
    0 ≤ group.variance * coefficients.sum ^ 2 := by
  rw [← variance_formula]
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)) (sq_nonneg _)

private def DateGroup.centeredIndex (group : DateGroup) (index : ℕ) : ℚ :=
  (index : ℚ) - ((group.size : ℚ) - 1) / 2

private theorem centeredIndex_sum_zero (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, group.centeredIndex i) = 0 := by
  simp only [DateGroup.centeredIndex, Finset.sum_sub_distrib, indexSum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Project the declared uniform product onto two group coordinates. A repeated
coordinate uses the same draw, while distinct coordinates range over their rectangle. -/
def registeredPairCovariance (first second : DateGroup) : ℚ :=
  if first = second then
    (∑ i ∈ Finset.range first.size, (first.centeredIndex i)^2) / (first.size : ℚ)
  else
    (∑ i ∈ Finset.range first.size, ∑ j ∈ Finset.range second.size,
      first.centeredIndex i * second.centeredIndex j) / ((first.size : ℚ) * second.size)

def registeredCovarianceEntry (first second : DateGroup) : ℚ :=
  if first = second then first.variance else 0

theorem registeredPairCovariance_eq (first second : DateGroup) :
    registeredPairCovariance first second = registeredCovarianceEntry first second := by
  by_cases common : first = second
  · subst second
    simpa only [registeredPairCovariance, registeredCovarianceEntry, if_pos rfl, DateGroup.centeredIndex]
      using variance_formula first
  · have zero (i : ℕ) : (∑ j ∈ Finset.range second.size,
        first.centeredIndex i * second.centeredIndex j) = 0 := by
      rw [← Finset.mul_sum, centeredIndex_sum_zero, mul_zero]
    simp [registeredPairCovariance, registeredCovarianceEntry, common, zero]

def registeredCovarianceTable (groups : List DateGroup) : List (List ℚ) :=
  groups.map fun first => groups.map fun second => registeredCovarianceEntry first second

theorem registeredCovarianceTable_eq (groups : List DateGroup) :
    (groups.map fun first => groups.map fun second => registeredPairCovariance first second) =
      registeredCovarianceTable groups := by
  simp only [registeredCovarianceTable, registeredPairCovariance_eq]

#print axioms comesFrom_sound
#print axioms mean_formula
#print axioms variance_formula
#print axioms shared_covariance_psd
#print axioms registeredCovarianceTable_eq

end SciCert.Statistics.E2EChronologyObservations
