import SciCert.Statistics.E2EChronologyObservations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SciCert.Statistics.E2EAffineLikelihood

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.E2EFossilCounts (plainCsv)
open MeasureTheory

private def fields? : Value → Option (List (String × Value))
  | .object entries => some entries
  | _ => none

structure Line where
  slope : ℚ
  intercept : ℚ
  chronology : ℚ
  deriving DecidableEq, Repr

structure Mode where
  name : String
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Mode.mass (m : Mode) (f : Line) : ℚ :=
  f.chronology * (f.intercept * (m.upper - m.lower) +
    f.slope * (m.upper ^ 2 - m.lower ^ 2) / 2)

theorem Mode.mass_integral (m : Mode) (f : Line) :
    (m.mass f : ℝ) = (f.chronology : ℝ) *
      (∫ u in (m.lower : ℝ)..(m.upper : ℝ), (f.intercept : ℝ) + u * (f.slope : ℝ)) := by
  unfold Mode.mass
  have linearTerm : IntervalIntegrable (fun u : ℝ => u * (f.slope : ℝ)) volume
      (m.lower : ℝ) (m.upper : ℝ) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const linearTerm,
    intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  push_cast
  ring

#print axioms Mode.mass_integral

structure AffineReading where
  name : String
  partition : String
  time : ℚ
  channel : ℕ
  readout : ℚ
  group : String
  deriving DecidableEq, Repr

private def affineReading (cells : List String) : Option AffineReading := do
  let [name, part, time, channel, readout, unit, group, origin] := cells | none
  guard (unit = "normalized_affine_readout" ∧ origin = "controlled" ∧
    !name.isEmpty ∧ !group.isEmpty ∧ (channel = "0" ∨ channel = "1"))
  return ⟨name,part,← NumericText.rational? 4096 time, if channel = "0" then 0 else 1,
    ← NumericText.rational? 4096 readout,group⟩

def readAffineRoster (protocol : Value) (source : List UInt8) : Option (List AffineReading) := do
  let root ← fields? protocol
  let parts ← fields? (← field? root "partitions")
  let assigned ← ["fit","calibration","confirmation"].mapM fun part => do
    let fields ← fields? (← field? parts part)
    let times ← array? (rational? 256) (← field? fields "affine_times")
    return times.flatMap fun time => [(part,time,(0 : ℕ)),(part,time,(1 : ℕ))]
  let data ← plainCsv source ["observation_id","partition","time","channel","value","unit",
    "shared_error_group","origin"]
  let rows ← data.mapM affineReading
  let groups := (rows.map fun row => (row.group,row.partition)).eraseDups
  guard ((rows.map AffineReading.name).Nodup ∧
    (rows.map fun row => (row.time,row.channel)).Nodup ∧ (groups.map Prod.fst).Nodup ∧
    List.Perm (rows.map fun row => (row.partition,row.time,row.channel)) assigned.flatten)
  return rows

private def readAt (rows : List AffineReading) (part : String) (time : ℚ) : Option ℚ := do
  let [row] := rows.filter (fun row => row.channel == 0 && row.time == time && row.partition == part) | none
  return row.readout

def reconstruct (protocol : Value) (dates affine : List UInt8) : Option (Line × List Mode) := do
  let root ← fields? protocol
  let parts ← fields? (← field? root "partitions")
  let fit ← fields? (← field? parts "fit")
  let cal ← fields? (← field? parts "calibration")
  let confirm ← fields? (← field? parts "confirmation")
  let [a] ← array? (rational? 256) (← field? fit "affine_times") | none
  let [b,c] ← array? (rational? 256) (← field? cal "affine_times") | none
  let [d] ← array? (rational? 256) (← field? confirm "affine_times") | none
  guard (a < b ∧ b < c ∧ c < d)
  let chronology ← E2EChronologyObservations.reconstruct protocol dates
  let readings ← readAffineRoster protocol affine
  let ya ← readAt readings "fit" a
  let yb ← readAt readings "calibration" b
  let slope := (yb-ya)/(b-a)
  let intercept := ya-slope*a
  guard ([a,b,c,d].all fun t => 0 ≤ intercept+slope*t)
  return (⟨slope,intercept,chronology.fittedScale⟩,[⟨"early",a,b⟩,⟨"late",c,d⟩])

end SciCert.Statistics.E2EAffineLikelihood
