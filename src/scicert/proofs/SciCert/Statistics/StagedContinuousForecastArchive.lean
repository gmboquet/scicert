import SciCert.Statistics.StagedContinuousArchive
import SciCert.Statistics.StagedContinuousForecastReplay

/-! Bind the forecast proof to the complete original instrument roster, the
checked target archive, and the separately published prospective intervals. -/
namespace SciCert.Statistics.StagedContinuousForecastArchive

open SciCert.Wire SciCert.Wire.Fields
open AffineMeasurementOriginals (read)
open StagedContinuousStudy (Band PlannedProbe Study)
open StagedContinuousArchive (Readout VerifiedWorld)
open StagedContinuousForecastReplay (Forecast ForecastPossible readInstrument)

structure CheckedInstrument {study : Study} (world : VerifiedWorld study) where
  name : String
  instrument : PlannedProbe
  forecast : Forecast world.trace instrument

private def readInstruments {study : Study} (world : VerifiedWorld study)
    (supports published : List (String × Value)) :
    (planned : List (String × PlannedProbe)) →
      Option { outcomes : List (CheckedInstrument world) //
        outcomes.map (fun item => (item.name, item.instrument)) = planned }
  | [] => some ⟨[], rfl⟩
  | item :: rest => do
    let forecast ← readInstrument world.trace item.2 (← field? supports item.1) (← field? published item.1)
    let tail ← readInstruments world supports published rest
    return ⟨⟨item.1, item.2, forecast⟩ :: tail.val, by simp only [List.map_cons, tail.property, Prod.eta]⟩

structure CheckedWorld (study : Study) where
  world : VerifiedWorld study
  instruments : List (CheckedInstrument world)
  rosterMatches : instruments.map (fun item => (item.name, item.instrument)) = world.world.planned

private def readWorlds {study : Study} (supports published : List (String × Value)) :
    (worlds : List (VerifiedWorld study)) →
      Option { outcomes : List (CheckedWorld study) // outcomes.map CheckedWorld.world = worlds }
  | [] => some ⟨[], rfl⟩
  | world :: rest => do
    let names := world.world.planned.map Prod.fst
    let supportsForWorld ← object? names (← field? supports world.name)
    let publishedForWorld ← object? names (← field? published world.name)
    let current ← readInstruments world supportsForWorld publishedForWorld world.world.planned
    let tail ← readWorlds supports published rest
    return ⟨⟨world, current.val, current.property⟩ :: tail.val, by simp only [List.map_cons, tail.property]⟩

structure ForecastReadout (study : Study) where
  worlds : List (CheckedWorld study)
  rosterMatches : worlds.map (fun item => (item.world.name, item.world.world)) = study.worlds

def readForecasts {study : Study} (targets : Readout study) (finding witness : Value) : Option (ForecastReadout study) := do
  let .object w := witness | none
  literal? "scicert-staged-history-affine-witnesses/2" (← field? w "format")
  let names := study.worlds.map Prod.fst
  let byWorld ← object? names (← field? w "forecast_worlds")
  let .object result := finding | none
  let .bool false ← field? result "future_outcomes_used_for_fit" | none
  let forecast ← object? ["status", "worlds"] (← field? result "planned_observation_forecasts")
  literal? "CONDITIONAL_ENCLOSURES" (← field? forecast "status")
  let published ← object? names (← field? forecast "worlds")
  let checked ← readWorlds byWorld published targets.worlds
  return ⟨checked.val, by
    rw [← targets.rosterMatches, ← checked.property, List.map_map]
    rfl⟩

def reconstruct (targets : Option (Sigma Readout)) (finding witness : List UInt8) :
    Option (Sigma ForecastReadout) := do
  let decoded ← targets
  let forecasts ← readForecasts decoded.2 (← read finding) (← read witness)
  return ⟨decoded.1, forecasts⟩

abbrev Summary := List (String × List (String × String × List Band))

def ForecastReadout.summary {study : Study} (reported : ForecastReadout study) : Summary :=
  reported.worlds.map fun world => (world.world.name,
    world.instruments.map fun item => (item.name, item.forecast.status, item.forecast.bands))

def summaries (decoded : Option (Sigma ForecastReadout)) : Option Summary :=
  decoded.map fun checked => checked.2.summary

def Covers (report : Summary) (world instrument : String) (y : ℝ) : Prop :=
  ∃ row ∈ report, row.1 = world ∧
    ∃ sensor ∈ row.2, sensor.1 = instrument ∧ AffineProjection.covers y sensor.2.2

theorem ForecastReadout.encloses {study : Study} (reported : ForecastReadout study)
    {history : String × StagedContinuousStudy.World} (registered : history ∈ study.worlds)
    {sensor : String × PlannedProbe} (enrolled : sensor ∈ history.2.planned) (y : ℝ)
    (physical : ForecastPossible history.2 study.prior sensor.2 y) :
    Covers reported.summary history.1 sensor.1 y := by
  rw [← reported.rosterMatches] at registered
  obtain ⟨world, member, rfl⟩ := List.mem_map.mp registered
  rw [← world.rosterMatches] at enrolled
  obtain ⟨instrument, chosen, rfl⟩ := List.mem_map.mp enrolled
  refine ⟨_, List.mem_map.mpr ⟨world, member, rfl⟩, rfl, _, ?_, rfl, ?_⟩
  · exact List.mem_map.mpr ⟨instrument, chosen, rfl⟩
  · exact instrument.forecast.encloses y physical

theorem enclosed_readings {decoded : Option (Sigma ForecastReadout)} {report : Summary}
    (matches : summaries decoded = some report) :
    ∃ study (checked : ForecastReadout study), decoded = some ⟨study, checked⟩ ∧
      ∀ history ∈ study.worlds, ∀ sensor ∈ history.2.planned, ∀ y,
        ForecastPossible history.2 study.prior sensor.2 y → Covers report history.1 sensor.1 y := by
  cases decoded with
  | none => simp [summaries] at matches
  | some outcome =>
    have same : outcome.2.summary = report := Option.some.inj matches
    refine ⟨outcome.1, outcome.2, rfl, fun _ member _ enrolled y possible => ?_⟩
    rw [← same]
    exact outcome.2.encloses member enrolled y possible

#print axioms ForecastReadout.encloses
#print axioms enclosed_readings
end SciCert.Statistics.StagedContinuousForecastArchive
