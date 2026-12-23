import SciCert.Statistics.BoundedIIDSource

/-! Conditional arithmetic for the fixed storm and no-flood strata.

The cells use the claims decoded from the four bounded-IID requests and
the block bands admitted by the cohort verifier. This calculation checks the
registered inequalities and decision. It does not establish that the bands
cover true discharge or that the cohort satisfies the sampling premises.
-/
namespace SciCert.Statistics.FloodCohortInference

open scoped BigOperators

structure Band where
  lower : Rat
  upper : Rat
  deriving DecidableEq

structure Cell where
  claim : BoundedIIDSource.Claim
  bands : List Band

structure Stratum where
  weight : Rat
  forecast : Cell
  paired : Cell
  radii : List (List Rat)

structure Inputs where
  storm : Stratum
  noFlood : Stratum
  forecastThreshold : Rat
  pairedThreshold : Rat
  forecastAlternative : Rat
  pairedAlternative : Rat
  maximumRisk : Rat
  minimumPower : Rat

structure Plan where
  familyRisk : Rat
  forecastGuard : Rat
  pairedGuard : Rat
  positivePower : Rat
  adequatePower : Bool
  deriving DecidableEq

private def ordered (band : Band) : Bool := decide (band.lower ≤ band.upper)

private def validClaim (c : BoundedIIDSource.Claim) : Bool :=
  decide (0 < c.count ∧ c.lower < c.upper ∧
    0 < c.samplingRadius ∧ c.numericalError = 0 ∧ c.totalRadius = c.samplingRadius ∧
    0 < c.risk ∧ c.risk < 1)

private def validStratum (stratum : Stratum) : Bool :=
  validClaim stratum.forecast.claim && validClaim stratum.paired.claim &&
  decide (0 ≤ stratum.forecast.claim.lower ∧ 0 < stratum.weight ∧
    stratum.radii.length = stratum.forecast.claim.count ∧
    stratum.radii.length = stratum.paired.claim.count) &&
  stratum.radii.all (fun radii => !radii.isEmpty && radii.all (fun radius => decide (0 ≤ radius)))

def mean (values : List Rat) : Rat :=
  let count : Rat := values.length
  values.sum / count

def weighted (inputs : Inputs) (value : Stratum → Rat) : Rat :=
  inputs.storm.weight * value inputs.storm + inputs.noFlood.weight * value inputs.noFlood

private def combinedRisk (stratum : Stratum) : Rat :=
  stratum.forecast.claim.risk + stratum.paired.claim.risk

def measurementRadius (inputs : Inputs) : Rat :=
  weighted inputs (fun s => mean (s.radii.map mean))

def forecastGuard (inputs : Inputs) : Rat :=
  2 * weighted inputs (fun s => s.forecast.claim.samplingRadius) + 2 * measurementRadius inputs

def pairedGuard (inputs : Inputs) : Rat :=
  2 * weighted inputs (fun s => s.paired.claim.samplingRadius) + 4 * measurementRadius inputs

private def bandInventory (cell : Cell) : Prop :=
  cell.bands.length = cell.claim.count ∧ cell.bands.all ordered = true

private instance (cell : Cell) : Decidable (bandInventory cell) := by
  unfold bandInventory
  infer_instance

private def registeredPlan (inputs : Inputs) : Option Plan := do
  guard (validStratum inputs.storm && validStratum inputs.noFlood)
  let risk := combinedRisk inputs.storm + combinedRisk inputs.noFlood
  guard (decide (inputs.storm.weight + inputs.noFlood.weight = 1 ∧
    0 < risk ∧ risk ≤ inputs.maximumRisk ∧ inputs.maximumRisk < 1 ∧
    0 < inputs.minimumPower ∧ inputs.minimumPower ≤ 1))
  guard (decide (weighted inputs (fun s => s.forecast.claim.lower) ≤ inputs.forecastAlternative ∧
    weighted inputs (fun s => s.paired.claim.lower) ≤ inputs.pairedAlternative))
  let forecast := forecastGuard inputs
  let paired := pairedGuard inputs
  let power := if inputs.forecastAlternative + forecast ≤ inputs.forecastThreshold ∧
      inputs.pairedAlternative + paired ≤ inputs.pairedThreshold then 1 - risk else 0
  return ⟨risk, forecast, paired, power, decide (inputs.minimumPower ≤ power)⟩

/-- Check the family allocation and the preregistered power guard. The power
uses both sampling radii and the full observation interval widths. The paired
loss has twice the measurement multiplier of the forecast absolute loss. -/
def plan (inputs : Inputs) : Option Plan :=
  if bandInventory inputs.storm.forecast ∧ bandInventory inputs.storm.paired ∧
      bandInventory inputs.noFlood.forecast ∧ bandInventory inputs.noFlood.paired then
    registeredPlan inputs
  else none

def replaceBands (study : Inputs) (sf sp nf np : List Band) : Inputs :=
  { study with
    storm := { study.storm with
      forecast := { study.storm.forecast with bands := sf }
      paired := { study.storm.paired with bands := sp } }
    noFlood := { study.noFlood with
      forecast := { study.noFlood.forecast with bands := nf }
      paired := { study.noFlood.paired with bands := np } } }

private def clip (claim : BoundedIIDSource.Claim) (band : Band) : Band :=
  ⟨max claim.lower band.lower, min claim.upper band.upper⟩

private def expandedBand (claim : BoundedIIDSource.Claim) (clipped : List Band) : Band :=
  ⟨max claim.lower (mean (clipped.map Band.lower) - claim.samplingRadius),
   min claim.upper (mean (clipped.map Band.upper) + claim.samplingRadius)⟩

/-- Reject any disjoint observed block band before averaging its intersection
with support. Clip the sampling-expanded mean interval back to support. -/
def withinSupport (cell : Cell) : Option Band :=
  let clipped := cell.bands.map (clip cell.claim)
  if clipped.all ordered then some (expandedBand cell.claim clipped) else none

/-- A measurement premise for a realized fixed-count sample. Every band
encloses the loss of the corresponding registered block, in its given order. -/
def BlockEncloses (cell : Cell) (values : Fin cell.claim.count → ℝ) : Prop :=
  ∃ length : cell.bands.length = cell.claim.count, ∀ i : Fin cell.claim.count,
    let observed := cell.bands.get (Fin.cast length.symm i)
    values i ∈ Set.Icc (observed.lower : ℝ) (observed.upper : ℝ)

/-- A bound on the observed loss width of each registered block. The forecast
absolute error uses factor 2 and the paired difference uses factor 4. -/
def BlockWidths (cell : Cell) (radii : List (List Rat)) (factor : Rat) : Prop :=
  if observedLength : cell.bands.length = cell.claim.count then
    if registeredLength : radii.length = cell.claim.count then
      ∀ i : Fin cell.claim.count,
        let observed := cell.bands.get (Fin.cast observedLength.symm i)
        let registered := radii.get (Fin.cast registeredLength.symm i)
        observed.upper - observed.lower ≤ factor * mean registered
    else False
  else False

instance (cell : Cell) (radii : List (List Rat)) (factor : Rat) :
    Decidable (BlockWidths cell radii factor) := by
  unfold BlockWidths
  split
  · split <;> infer_instance
  · infer_instance

private theorem inventory_of_enclosure {cell : Cell} {values : Fin cell.claim.count → ℝ}
    (observed : BlockEncloses cell values) : bandInventory cell := by
  obtain ⟨length, enclosed⟩ := observed
  refine ⟨length, List.all_eq_true.mpr ?_⟩
  intro band member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  let registered := Fin.cast length i
  have index : Fin.cast length.symm registered = i := Fin.ext rfl
  have inside : values registered ∈ Set.Icc ((cell.bands.get i).lower : ℝ)
      ((cell.bands.get i).upper : ℝ) := by simpa only [index] using enclosed registered
  have consistent : (cell.bands.get i).lower ≤ (cell.bands.get i).upper := by
    exact_mod_cast (inside.1.trans inside.2)
  exact decide_eq_true consistent

/-- A new outcome with one ordered enclosing band per registered block
retains the same plan and power guard. -/
theorem plan_replace_bands {study : Inputs} {sf sp nf np : List Band} {registered : Plan}
    {sfValues : Fin study.storm.forecast.claim.count → ℝ}
    {spValues : Fin study.storm.paired.claim.count → ℝ}
    {nfValues : Fin study.noFlood.forecast.claim.count → ℝ}
    {npValues : Fin study.noFlood.paired.claim.count → ℝ}
    (planned : plan study = some registered)
    (sfCovered : BlockEncloses {study.storm.forecast with bands := sf} sfValues)
    (spCovered : BlockEncloses {study.storm.paired with bands := sp} spValues)
    (nfCovered : BlockEncloses {study.noFlood.forecast with bands := nf} nfValues)
    (npCovered : BlockEncloses {study.noFlood.paired with bands := np} npValues) :
    plan (replaceBands study sf sp nf np) = some registered := by
  have staticPlan : registeredPlan study = some registered := by
    unfold plan at planned
    split at planned
    · exact planned
    · simp at planned
  let observed := replaceBands study sf sp nf np
  have inventory : bandInventory observed.storm.forecast ∧ bandInventory observed.storm.paired ∧
      bandInventory observed.noFlood.forecast ∧ bandInventory observed.noFlood.paired :=
    ⟨inventory_of_enclosure sfCovered, inventory_of_enclosure spCovered,
      inventory_of_enclosure nfCovered, inventory_of_enclosure npCovered⟩
  change plan observed = some registered
  unfold plan
  rw [if_pos inventory]
  exact staticPlan

private theorem clip_encloses (claim : BoundedIIDSource.Claim) (band : Band) (x : ℝ)
    (observed : x ∈ Set.Icc (band.lower : ℝ) (band.upper : ℝ))
    (supported : x ∈ Set.Icc (claim.lower : ℝ) (claim.upper : ℝ)) :
    x ∈ Set.Icc ((clip claim band).lower : ℝ) ((clip claim band).upper : ℝ) := by
  simp only [clip, Set.mem_Icc, Rat.cast_max, Rat.cast_min]
  exact ⟨max_le supported.1 observed.1, le_min supported.2 observed.2⟩

/-- When each true block loss belongs to both intervals, clipping admits
every block, so the arithmetic has a result for that realization. -/
theorem withinSupport_exists {cell : Cell} {values : Fin cell.claim.count → ℝ}
    (observed : BlockEncloses cell values)
    (supported : ∀ i, values i ∈ Set.Icc (cell.claim.lower : ℝ) (cell.claim.upper : ℝ)) :
    ∃ band, withinSupport cell = some band := by
  obtain ⟨length, enclosed⟩ := observed
  have passed : (cell.bands.map (clip cell.claim)).all ordered = true := by
    apply List.all_eq_true.mpr
    intro band member
    obtain ⟨raw, rawMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp rawMember
    let registered := Fin.cast length i
    have sameIndex : Fin.cast length.symm registered = i := Fin.ext rfl
    have h : values registered ∈ Set.Icc ((cell.bands.get i).lower : ℝ)
        ((cell.bands.get i).upper : ℝ) := by
      simpa only [sameIndex] using enclosed registered
    have interval := clip_encloses cell.claim (cell.bands.get i) (values registered) h (supported registered)
    have consistent : (clip cell.claim (cell.bands.get i)).lower ≤ (clip cell.claim (cell.bands.get i)).upper := by
      exact_mod_cast (interval.1.trans interval.2)
    exact decide_eq_true consistent
  exact ⟨expandedBand cell.claim (cell.bands.map (clip cell.claim)), by simp [withinSupport, passed]⟩

private theorem cast_mean_map {α : Type*} (xs : List α) {n : ℕ} (length : xs.length = n)
    (score : α → Rat) :
    (mean (xs.map score) : ℝ) =
      (∑ i : Fin n, (score (xs.get (Fin.cast length.symm i)) : ℝ)) / (n : ℝ) := by
  subst n
  have sum_eq : (xs.map score).sum = ∑ i : Fin xs.length, score (xs.get i) :=
    ((congrArg List.sum (List.ofFn_getElem_eq_map xs score)).symm).trans (Fin.sum_ofFn _)
  simp only [mean, List.length_map, sum_eq, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  rfl

private theorem computed_expandedBand {cell : Cell} {band : Band}
    (computed : withinSupport cell = some band) :
    band = expandedBand cell.claim (cell.bands.map (clip cell.claim)) := by
  simp only [withinSupport] at computed
  split at computed
  · exact (Option.some.inj computed).symm
  · simp at computed

/-- The realized interval contains the population mean on the sampling-tail
event. The support and measurement premises concern the same block values. -/
theorem withinSupport_contains {cell : Cell} {band : Band}
    {values : Fin cell.claim.count → ℝ} {population : ℝ}
    (computed : withinSupport cell = some band)
    (observed : BlockEncloses cell values)
    (supported : ∀ i, values i ∈ Set.Icc (cell.claim.lower : ℝ) (cell.claim.upper : ℝ))
    (meanSupported : population ∈ Set.Icc (cell.claim.lower : ℝ) (cell.claim.upper : ℝ))
    (tail : (∑ i, values i) / (cell.claim.count : ℝ) - (cell.claim.samplingRadius : ℝ) ≤ population ∧
      population ≤ (∑ i, values i) / (cell.claim.count : ℝ) + (cell.claim.samplingRadius : ℝ)) :
    population ∈ Set.Icc (band.lower : ℝ) (band.upper : ℝ) := by
  obtain ⟨length, enclosed⟩ := observed
  let clipped := cell.bands.map (clip cell.claim)
  have result : band = expandedBand cell.claim clipped := computed_expandedBand computed
  have blockBounds (i : Fin cell.claim.count) := clip_encloses cell.claim
    (cell.bands.get (Fin.cast length.symm i)) (values i) (enclosed i) (supported i)
  have nonnegative : 0 ≤ (cell.claim.count : ℝ) := Nat.cast_nonneg _
  have sampleLower : (mean (clipped.map Band.lower) : ℝ) ≤ (∑ i, values i) / (cell.claim.count : ℝ) := by
    rw [show clipped.map Band.lower = cell.bands.map (Band.lower ∘ clip cell.claim) by simp [clipped],
      cast_mean_map _ length]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (blockBounds i).1) nonnegative
  have sampleUpper : (∑ i, values i) / (cell.claim.count : ℝ) ≤ (mean (clipped.map Band.upper) : ℝ) := by
    rw [show clipped.map Band.upper = cell.bands.map (Band.upper ∘ clip cell.claim) by simp [clipped],
      cast_mean_map _ length]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (blockBounds i).2) nonnegative
  rw [result]
  simp only [expandedBand, Set.mem_Icc, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_add]
  exact ⟨max_le meanSupported.1 ((sub_le_sub_right sampleLower _).trans tail.1),
    le_min meanSupported.2 (tail.2.trans (add_le_add_right sampleUpper _))⟩

/-- Clipping never raises an observed upper endpoint. Each such endpoint lies
at most its registered width above the corresponding true block loss. -/
theorem withinSupport_upper {cell : Cell} {band : Band} {values : Fin cell.claim.count → ℝ}
    {radii : List (List Rat)} {factor : Rat}
    (computed : withinSupport cell = some band) (observed : BlockEncloses cell values)
    (widths : BlockWidths cell radii factor) :
    (band.upper : ℝ) ≤ (∑ i, values i) / (cell.claim.count : ℝ) + (cell.claim.samplingRadius : ℝ) +
      ((factor * mean (radii.map mean) : Rat) : ℝ) := by
  obtain ⟨length, enclosed⟩ := observed
  have radiiLength : radii.length = cell.claim.count := by
    by_contra different
    simp only [BlockWidths, dif_pos length, dif_neg different] at widths
  have widthAt : ∀ i : Fin cell.claim.count,
      (cell.bands.get (Fin.cast length.symm i)).upper - (cell.bands.get (Fin.cast length.symm i)).lower ≤
        factor * mean (radii.get (Fin.cast radiiLength.symm i)) := by
    simpa only [BlockWidths, dif_pos length, dif_pos radiiLength] using widths
  have upperAt (i : Fin cell.claim.count) :
      ((clip cell.claim (cell.bands.get (Fin.cast length.symm i))).upper : ℝ) ≤
        values i + (factor : ℝ) * (mean (radii.get (Fin.cast radiiLength.symm i)) : ℝ) := by
    let band := cell.bands.get (Fin.cast length.symm i)
    have widthReal : (band.upper : ℝ) - (band.lower : ℝ) ≤
        (factor : ℝ) * (mean (radii.get (Fin.cast radiiLength.symm i)) : ℝ) := by
      exact_mod_cast widthAt i
    have lower : (band.lower : ℝ) ≤ values i := (enclosed i).1
    change ((clip cell.claim band).upper : ℝ) ≤ _
    simp only [clip, Rat.cast_min]
    exact (min_le_right _ _).trans (by linarith only [widthReal, lower])
  let clipped := cell.bands.map (clip cell.claim)
  have avgUpper : (mean (clipped.map Band.upper) : ℝ) ≤ (∑ i, values i) / (cell.claim.count : ℝ) +
      (factor : ℝ) * (mean (radii.map mean) : ℝ) := by
    rw [show clipped.map Band.upper = cell.bands.map (Band.upper ∘ clip cell.claim) by simp [clipped],
      cast_mean_map _ length, cast_mean_map _ radiiLength]
    calc
      _ ≤ (∑ i, (values i + (factor : ℝ) * (mean (radii.get (Fin.cast radiiLength.symm i)) : ℝ))) /
          (cell.claim.count : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => upperAt i) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  rw [computed_expandedBand computed]
  simp only [expandedBand, Rat.cast_min, Rat.cast_add, Rat.cast_mul]
  exact (min_le_right _ _).trans (by linarith only [avgUpper])

def combine (inputs : Inputs) (storm noFlood : Band) : Band :=
  let a := inputs.storm.weight
  let b := inputs.noFlood.weight
  ⟨a * storm.lower + b * noFlood.lower, a * storm.upper + b * noFlood.upper⟩

/-- The confidence procedure uses these same two computed intervals before
assigning its threshold verdict. -/
def computeBands (inputs : Inputs) : Option (Band × Band) := do
  let forecastStorm ← withinSupport inputs.storm.forecast
  let forecastNoFlood ← withinSupport inputs.noFlood.forecast
  let pairedStorm ← withinSupport inputs.storm.paired
  let pairedNoFlood ← withinSupport inputs.noFlood.paired
  return (combine inputs forecastStorm forecastNoFlood, combine inputs pairedStorm pairedNoFlood)

/-- Clip each block to its registered support before averaging, expand each
stratum by its sampling radius, clip again, then apply the registered weights.
The decision codes are 0 for meets, 1 for misses, and 2 for unresolved. -/
def conditional (inputs : Inputs) : Option (Band × Band × Nat) :=
  match plan inputs with
  | none => none
  | some registered =>
    if registered.adequatePower then
      (computeBands inputs).map fun (forecast, paired) =>
        let verdict := if forecast.upper ≤ inputs.forecastThreshold ∧ paired.upper ≤ inputs.pairedThreshold then 0
          else if inputs.forecastThreshold < forecast.lower ∨ inputs.pairedThreshold < paired.lower then 1 else 2
        (forecast, paired, verdict)
    else none

theorem conditional_bands {inputs : Inputs} {forecast paired : Band} {verdict : Nat}
    (accepted : conditional inputs = some (forecast, paired, verdict)) :
    computeBands inputs = some (forecast, paired) := by
  cases planned : plan inputs with
  | none => simp [conditional, planned] at accepted
  | some registered =>
    by_cases powered : registered.adequatePower
    · cases computed : computeBands inputs with
      | none => simp [conditional, planned, powered, computed] at accepted
      | some bounds =>
        obtain ⟨first, second⟩ := bounds
        have projected := congrArg (Option.map fun result : Band × Band × Nat => (result.1, result.2.1)) accepted
        simpa [conditional, planned, powered, computed] using projected
    · simp [conditional, planned, powered] at accepted

theorem conditional_meets {inputs : Inputs} {registered : Plan} {forecast paired : Band}
    (planned : plan inputs = some registered) (powered : registered.adequatePower = true)
    (computed : computeBands inputs = some (forecast, paired))
    (forecastMet : forecast.upper ≤ inputs.forecastThreshold)
    (pairedMet : paired.upper ≤ inputs.pairedThreshold) :
    conditional inputs = some (forecast, paired, 0) := by
  simp [conditional, planned, powered, computed, forecastMet, pairedMet]

#print axioms plan
#print axioms plan_replace_bands
#print axioms withinSupport_exists
#print axioms withinSupport_contains
#print axioms withinSupport_upper
#print axioms conditional
#print axioms conditional_bands
#print axioms conditional_meets

end SciCert.Statistics.FloodCohortInference
