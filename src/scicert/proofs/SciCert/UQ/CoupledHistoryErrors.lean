import SciCert.UQ.CoupledHistoryOriginals

/-! Error contributions for the original target and dated observations on a registered
coupled ODE mesh. Each instrument is tied to its reading bytes and calibration curve. -/
namespace SciCert.UQ.CoupledHistoryErrors

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineProjection (Interval)
open CoupledHistoryOriginals (World)

structure ReadingError where
  solver : ℚ
  chronology : ℚ
  structural : ℚ
  calibration : ℚ
  reading : Interval
  readingPin : String
  curvePin : String
  deriving DecidableEq

structure DatedReadingError where
  components : ReadingError
  modeledAge : Interval
  readingAge : Interval
  deriving DecidableEq

structure TargetError where
  state : String
  modeledAge : Interval
  solver : ℚ
  chronology : ℚ
  reduction : ℚ
  structural : ℚ
  deriving DecidableEq

def targetError {n} (w : World n) : TargetError :=
  let p := w.probeTrace w.targetProbe
  ⟨p.state,p.age,p.solver,p.chronology,p.reduction,p.structural⟩

def datedReadingErrors {n} (w : World n) (docs : List (String × Value)) (wrapperPin : String) :
    Option (List (String × DatedReadingError)) := do
  let .object wrapper ← docs.lookup wrapperPin | none
  let .object curves ← field? wrapper "calibrations" | none
  let .string physical ← field? wrapper "physical_model" | none
  let .object model ← docs.lookup physical | none
  let .object channels ← field? model "channels" | none
  let rows ← w.channels.mapM fun c => do
    let .object metadata ← field? channels c.name | none
    let .string readingPin ← field? metadata "source" | none
    let .string curvePin ← field? curves c.name | none
    let error : ReadingError := ⟨c.probe.solverError,c.probe.chronologyError,c.probe.structural,
      c.calibration.discrepancy,c.calibration.readingBand,readingPin,curvePin⟩
    let dated : DatedReadingError := ⟨error,(w.probeTrace c.probe).age,c.calibration.ageBand⟩
    return (c.name,dated)
  return rows.mergeSort (fun a b => a.1 ≤ b.1)

def readingErrors {n} (w : World n) (docs : List (String × Value)) (wrapperPin : String) :
    Option (List (String × ReadingError)) := do
  let rows ← datedReadingErrors w docs wrapperPin
  return rows.map fun (name,error) => (name,error.components)

def errorReport {n} (w : World n) (docs : List (String × Value)) (wrapperPin : String) :
    Option (TargetError × List (String × DatedReadingError)) := do
  let rows ← datedReadingErrors w docs wrapperPin
  return (targetError w,rows)

end SciCert.UQ.CoupledHistoryErrors
