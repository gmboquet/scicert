import SciCert.Flooding.NavierStokesStefan

/-! Exact sparse-rational computation on the normalized unit space--time cell.
This module re-executes the bounded polynomial/PDE/ensemble prediction slice.
It does not decode producer JSON or observation CSV bytes, authenticate sources,
or establish physical validity. Duplicated sparse terms are retained; addition
is concatenation and polynomial zero sums coefficients by exponent tuple. -/
namespace SciCert.Flooding.NavierStokesStefanNative

abbrev Q := ℚ

structure Powers where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving DecidableEq

abbrev Term := Powers × Q
abbrev Poly := List Term

structure Point where
  x : Q
  y : Q
  z : Q
  t : Q
  deriving DecidableEq

def qEq (left right : Q) : Bool := decide (left = right)
def qLe (left right : Q) : Bool := decide (left ≤ right)
def qLt (left right : Q) : Bool := decide (left < right)

def axis (powers : Powers) (index : Nat) : Nat :=
  match index with
  | 0 => powers.x
  | 1 => powers.y
  | 2 => powers.z
  | _ => powers.t

def setAxis (powers : Powers) (index value : Nat) : Powers :=
  match index with
  | 0 => { powers with x := value }
  | 1 => { powers with y := value }
  | 2 => { powers with z := value }
  | _ => { powers with t := value }

def pointAxis (point : Point) (index : Nat) : Q :=
  match index with
  | 0 => point.x
  | 1 => point.y
  | 2 => point.z
  | _ => point.t

def nativeZero : Poly := []
def nativeConstant (value : Q) : Poly := [(⟨0, 0, 0, 0⟩, value)]
def nativeAdd (left right : Poly) : Poly := left ++ right
def nativeNegate (polynomial : Poly) : Poly :=
  polynomial.map fun term => (term.1, -term.2)
def nativeSub (left right : Poly) : Poly := nativeAdd left (nativeNegate right)
def nativeScale (polynomial : Poly) (coefficient : Q) : Poly :=
  polynomial.map fun term => (term.1, coefficient * term.2)

def nativeMultiply (left right : Poly) : Poly :=
  left.flatMap fun leftTerm => right.map fun rightTerm =>
    (⟨leftTerm.1.x + rightTerm.1.x, leftTerm.1.y + rightTerm.1.y,
      leftTerm.1.z + rightTerm.1.z, leftTerm.1.t + rightTerm.1.t⟩,
      leftTerm.2 * rightTerm.2)

def nativeDerivative (polynomial : Poly) (index : Nat) : Poly :=
  polynomial.filterMap fun term =>
    if axis term.1 index == 0 then none
    else some (setAxis term.1 index (axis term.1 index - 1),
      term.2 * (axis term.1 index : Q))

def nativeLaplacian (polynomial : Poly) : Poly :=
  nativeAdd (nativeDerivative (nativeDerivative polynomial 0) 0)
    (nativeAdd (nativeDerivative (nativeDerivative polynomial 1) 1)
      (nativeDerivative (nativeDerivative polynomial 2) 2))

def nativeRestrict (polynomial : Poly) (index value : Nat) : Poly :=
  polynomial.filterMap fun term =>
    if value == 0 && axis term.1 index != 0 then none
    else some (setAxis term.1 index 0, term.2)

def nativeIntegral (polynomial : Poly) : Poly :=
  polynomial.map fun term =>
    (⟨0, 0, 0, 0⟩, term.2 /
      (((term.1.x + 1) * (term.1.y + 1) * (term.1.z + 1) * (term.1.t + 1) : Nat) : Q))

def nativeSum (polynomial : Poly) : Q :=
  polynomial.foldl (fun total term => total + term.2) 0

def nativeEval (polynomial : Poly) (point : Point) : Q :=
  polynomial.foldl (fun total term => total + term.2 *
    point.x ^ term.1.x * point.y ^ term.1.y * point.z ^ term.1.z * point.t ^ term.1.t) 0

def nativeIsZero (polynomial : Poly) : Bool :=
  polynomial.all fun term =>
    qEq (nativeSum (polynomial.filter fun other => other.1 == term.1)) 0

def nativeResidualSquared (polynomial : Poly) : Q :=
  nativeSum (nativeIntegral (nativeMultiply polynomial polynomial))

def nativeRange (polynomial : Poly) : Q × Q :=
  polynomial.foldl (fun bounds term =>
    if term.2 < 0 then (bounds.1 + term.2, bounds.2)
    else (bounds.1, bounds.2 + term.2)) (0, 0)

structure Scenario where
  density : Q
  viscosity : Q
  heatCapacity : Q
  latentHeat : Q
  conductivity : Q
  meltingTemperature : Q
  transitionHalfWidth : Q
  darcyDrag : Q
  dischargeThreshold : Q
  velocity : List Poly
  pressure : Poly
  temperature : Poly
  liquidFraction : Poly
  bodyForce : List Poly
  climateSource : Poly
  climateTopHeatFlux : Poly
  initialVelocity : List Poly
  initialTemperature : Poly
  initialLiquidFraction : Poly
  velocityDirichlet : List (List Poly)
  thermalDirichlet : List Poly
  momentumBounds : List Q
  continuityBound : Q
  energyBound : Q
  phaseBound : Q
  weight : Q
  uncertainty : Q

structure Numerical where
  classical : Bool
  momentumSquared : List Q
  continuitySquared : Q
  energySquared : Q
  phaseSquared : Q
  liquidLower : Q
  liquidUpper : Q
  initialMeanLiquid : Q
  finalMeanLiquid : Q
  meltedVolume : Q
  climateEnergy : Q
  dischargeMean : Q
  dischargeThreshold : Q
  dischargeThresholdExceeded : Bool
  deriving DecidableEq

def vectorComponent (components : List Poly) (index : Nat) : Poly :=
  components.getD index nativeZero

def nativeEnthalpy (scenario : Scenario) : Poly :=
  nativeAdd (nativeScale scenario.temperature scenario.heatCapacity)
    (nativeScale scenario.liquidFraction scenario.latentHeat)

def nativeEnergyResidual (scenario : Scenario) : Poly :=
  let enthalpy := nativeEnthalpy scenario
  let advection := nativeAdd
    (nativeMultiply (vectorComponent scenario.velocity 0) (nativeDerivative enthalpy 0))
    (nativeAdd
      (nativeMultiply (vectorComponent scenario.velocity 1) (nativeDerivative enthalpy 1))
      (nativeMultiply (vectorComponent scenario.velocity 2) (nativeDerivative enthalpy 2)))
  nativeAdd (nativeDerivative enthalpy 3)
    (nativeAdd advection
      (nativeAdd (nativeNegate (nativeScale (nativeLaplacian scenario.temperature)
          scenario.conductivity))
        (nativeNegate scenario.climateSource)))

def nativePhaseResidual (scenario : Scenario) : Poly :=
  nativeSub scenario.liquidFraction
    (nativeScale (nativeAdd scenario.temperature
      (nativeConstant (scenario.transitionHalfWidth - scenario.meltingTemperature)))
      (1 / (2 * scenario.transitionHalfWidth)))

def nativeContinuityResidual (scenario : Scenario) : Poly :=
  nativeAdd (nativeDerivative (vectorComponent scenario.velocity 0) 0)
    (nativeAdd (nativeDerivative (vectorComponent scenario.velocity 1) 1)
      (nativeDerivative (vectorComponent scenario.velocity 2) 2))

def nativeMomentumResidual (scenario : Scenario) (component : Nat) : Poly :=
  let velocity := vectorComponent scenario.velocity component
  let acceleration := nativeAdd (nativeDerivative velocity 3)
    (nativeAdd (nativeMultiply (vectorComponent scenario.velocity 0) (nativeDerivative velocity 0))
      (nativeAdd (nativeMultiply (vectorComponent scenario.velocity 1) (nativeDerivative velocity 1))
        (nativeMultiply (vectorComponent scenario.velocity 2) (nativeDerivative velocity 2))))
  let darcy := nativeMultiply
    (nativeScale (nativeSub (nativeConstant 1) scenario.liquidFraction) scenario.darcyDrag)
    velocity
  nativeAdd (nativeScale acceleration scenario.density)
    (nativeAdd (nativeNegate (nativeScale (nativeLaplacian velocity) scenario.viscosity))
      (nativeAdd (nativeDerivative scenario.pressure component)
        (nativeAdd (nativeScale darcy scenario.density)
          (nativeNegate (nativeScale (vectorComponent scenario.bodyForce component)
            scenario.density)))))

def nativeNumerical (scenario : Scenario) : Numerical :=
  let momentum := (List.range 3).map fun component =>
    nativeResidualSquared (nativeMomentumResidual scenario component)
  let continuity := nativeResidualSquared (nativeContinuityResidual scenario)
  let energy := nativeResidualSquared (nativeEnergyResidual scenario)
  let phase := nativeResidualSquared (nativePhaseResidual scenario)
  let range := nativeRange scenario.liquidFraction
  let initialMean := nativeSum (nativeIntegral (nativeRestrict scenario.liquidFraction 3 0))
  let finalMean := nativeSum (nativeIntegral (nativeRestrict scenario.liquidFraction 3 1))
  let discharge := scenario.density *
    nativeSum (nativeIntegral (nativeRestrict (vectorComponent scenario.velocity 0) 0 1))
  { classical := momentum.all (qEq · 0) && qEq continuity 0 && qEq energy 0 && qEq phase 0
    momentumSquared := momentum
    continuitySquared := continuity
    energySquared := energy
    phaseSquared := phase
    liquidLower := range.1
    liquidUpper := range.2
    initialMeanLiquid := initialMean
    finalMeanLiquid := finalMean
    meltedVolume := finalMean - initialMean
    climateEnergy := nativeSum (nativeIntegral scenario.climateSource)
    dischargeMean := discharge
    dischargeThreshold := scenario.dischargeThreshold
    dischargeThresholdExceeded := qLt scenario.dischargeThreshold discharge }

def nativeBoundaryValid (scenario : Scenario) : Bool :=
  let initialVelocity := (List.range 3).all fun component =>
    nativeIsZero (nativeSub
      (nativeRestrict (vectorComponent scenario.velocity component) 3 0)
      (vectorComponent scenario.initialVelocity component))
  let initialTemperature := nativeIsZero (nativeSub
    (nativeRestrict scenario.temperature 3 0) scenario.initialTemperature)
  let initialPhase := nativeIsZero (nativeSub
    (nativeRestrict scenario.liquidFraction 3 0) scenario.initialLiquidFraction)
  let velocityBoundaries := (List.range 6).all fun face =>
    (List.range 3).all fun component =>
      nativeIsZero (nativeSub
        (nativeRestrict (vectorComponent scenario.velocity component) (face / 2) (face % 2))
        (vectorComponent (scenario.velocityDirichlet.getD face []) component))
  let thermalFaces : List Nat := [0, 0, 1, 1, 2]
  let thermalSides : List Nat := [0, 1, 0, 1, 0]
  let thermalBoundaries := (List.range 5).all fun face =>
    nativeIsZero (nativeSub
      (nativeRestrict scenario.temperature (thermalFaces.getD face 0) (thermalSides.getD face 0))
      (scenario.thermalDirichlet.getD face nativeZero))
  let topFlux := nativeIsZero (nativeSub
    (nativeRestrict (nativeScale (nativeDerivative scenario.temperature 2) scenario.conductivity) 2 1)
    (nativeRestrict scenario.climateTopHeatFlux 2 1))
  initialVelocity && initialTemperature && initialPhase && velocityBoundaries &&
    thermalBoundaries && topFlux

def nativeScenarioValid (scenario : Scenario) : Bool :=
  let numerical := nativeNumerical scenario
  let residualBounds := numerical.momentumSquared.length == 3 &&
    (numerical.momentumSquared.zip scenario.momentumBounds).all fun row =>
      qLe row.1 (row.2 * row.2) &&
    qLe numerical.continuitySquared (scenario.continuityBound * scenario.continuityBound) &&
    qLe numerical.energySquared (scenario.energyBound * scenario.energyBound) &&
    qLe numerical.phaseSquared (scenario.phaseBound * scenario.phaseBound)
  qLt 0 scenario.density && qLe 0 scenario.viscosity && qLt 0 scenario.heatCapacity &&
    qLe 0 scenario.latentHeat && qLe 0 scenario.conductivity &&
    qLt 0 scenario.transitionHalfWidth && qLe 0 scenario.darcyDrag &&
    qLe 0 scenario.dischargeThreshold && qLt 0 scenario.weight && qLe 0 scenario.uncertainty &&
    scenario.velocity.length == 3 && scenario.bodyForce.length == 3 &&
    scenario.initialVelocity.length == 3 && scenario.velocityDirichlet.length == 6 &&
    scenario.thermalDirichlet.length == 5 && scenario.momentumBounds.length == 3 &&
    (scenario.momentumBounds.all (qLe 0)) && qLe 0 scenario.continuityBound &&
    qLe 0 scenario.energyBound && qLe 0 scenario.phaseBound &&
    qLe 0 numerical.liquidLower && qLe numerical.liquidUpper 1 &&
    nativeBoundaryValid scenario && residualBounds && numerical.classical

structure Observation where
  coordinate : Point
  qoi : Nat
  scale : Q
  offset : Q
  value : Q
  measurementUncertainty : Q
  structuralDiscrepancy : Q
  tolerance : Q
  validation : Bool

structure Prediction where
  scenarioPredictions : List Q
  predictiveMean : Q
  observedValue : Q
  absoluteDiscrepancy : Q
  uqAllowance : Q
  measurementUncertainty : Q
  structuralDiscrepancyBound : Q
  tolerance : Q
  totalAllowance : Q
  agreement : Bool
  deriving DecidableEq

def scenarioPolynomial (scenario : Scenario) (qoi : Nat) : Poly :=
  match qoi with
  | 0 => scenario.temperature
  | 1 => scenario.pressure
  | 2 => scenario.liquidFraction
  | 3 => vectorComponent scenario.velocity 0
  | 4 => vectorComponent scenario.velocity 1
  | _ => vectorComponent scenario.velocity 2

def nativePrediction (scenarios : List Scenario) (observation : Observation) : Prediction :=
  let predictions := scenarios.map fun scenario =>
    observation.scale * nativeEval (scenarioPolynomial scenario observation.qoi)
      observation.coordinate + observation.offset
  let mean := (scenarios.zip predictions).foldl
    (fun total row => total + row.1.weight * row.2) 0
  let uncertainty := scenarios.foldl (fun total scenario => total +
    scenario.weight * scenario.uncertainty * abs observation.scale) 0
  let discrepancy := abs (observation.value - mean)
  let allowance := uncertainty + observation.measurementUncertainty +
    observation.structuralDiscrepancy + observation.tolerance
  { scenarioPredictions := predictions
    predictiveMean := mean
    observedValue := observation.value
    absoluteDiscrepancy := discrepancy
    uqAllowance := uncertainty
    measurementUncertainty := observation.measurementUncertainty
    structuralDiscrepancyBound := observation.structuralDiscrepancy
    tolerance := observation.tolerance
    totalAllowance := allowance
    agreement := qLe discrepancy allowance }

def nativePredictions (scenarios : List Scenario) (observations : List Observation) : List Prediction :=
  observations.map (nativePrediction scenarios)

structure Replay where
  numerical : List Numerical
  predictions : List Prediction
  deriving DecidableEq

def nativeReplay (scenarios : List Scenario) (observations : List Observation) : Replay :=
  { numerical := scenarios.map nativeNumerical
    predictions := nativePredictions scenarios observations }

def nativeEmpiricalAgreement (scenarios : List Scenario) (observations : List Observation) : Bool :=
  (nativePredictions scenarios observations).all fun prediction => prediction.agreement

def nativeInputValid (scenarios : List Scenario) (observations : List Observation) : Bool :=
  let coordinatesValid := observations.all fun observation =>
    qLe 0 observation.coordinate.x && qLe observation.coordinate.x 1 &&
    qLe 0 observation.coordinate.y && qLe observation.coordinate.y 1 &&
    qLe 0 observation.coordinate.z && qLe observation.coordinate.z 1 &&
    qLe 0 observation.coordinate.t && qLe observation.coordinate.t 1
  let observationValid := observations.all fun observation =>
    observation.qoi < 6 && !qEq observation.scale 0 &&
    qLe 0 observation.measurementUncertainty && qLe 0 observation.structuralDiscrepancy &&
    qLe 0 observation.tolerance
  scenarios.length > 0 && scenarios.all nativeScenarioValid &&
    qEq (scenarios.foldl (fun total scenario => total + scenario.weight) 0) 1 &&
    observations.length > 0 && coordinatesValid && observationValid &&
    observations.any (fun observation => observation.validation) &&
    observations.any (fun observation => !observation.validation)

structure ReplayCertificate (scenarios : List Scenario) (observations : List Observation)
    (expected : Replay) (agreement : Bool) where
  inputValid : nativeInputValid scenarios observations = true
  replay : nativeReplay scenarios observations = expected
  empirical : nativeEmpiricalAgreement scenarios observations = agreement

namespace ReplayCertificate

theorem sound {scenarios : List Scenario} {observations : List Observation}
    {expected : Replay} {agreement : Bool}
    (certificate : ReplayCertificate scenarios observations expected agreement) :
    nativeInputValid scenarios observations = true ∧
      nativeReplay scenarios observations = expected ∧
      nativeEmpiricalAgreement scenarios observations = agreement :=
  ⟨certificate.inputValid, certificate.replay, certificate.empirical⟩

#print axioms sound

end ReplayCertificate
end SciCert.Flooding.NavierStokesStefanNative
