"""Render owned Lean source for the SciCert-compatible native coupled PDE check."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ...evidence.navier_stokes_stefan_validation import CHANNELS, QOIS
from ...numerics.navier_stokes_stefan_certificates import FACES
from ...numerics.rational import rational


def _q(value: Any) -> str:
    number = rational(value) if not isinstance(value, Fraction) else value
    return f"({number.numerator} : ℚ) / {number.denominator}"


def _powers(values: list[int]) -> str:
    return "⟨" + ", ".join(str(value) for value in values) + "⟩"


def _poly(value: Any) -> str:
    terms = [
        f"({_powers(term['powers'])}, {_q(term['coefficient'])})"
        for term in value["terms"]
    ]
    return "[" + ", ".join(terms) + "]"


def _polys(values: list[Any]) -> str:
    return "[" + ", ".join(_poly(value) for value in values) + "]"


def _rationals(values: list[Any]) -> str:
    return "[" + ", ".join(_q(value) for value in values) + "]"


def _scenario(value: dict[str, Any], uncertainty: Fraction) -> str:
    parameters = value["parameters"]
    fields = value["fields"]
    forcing = value["forcing"]
    initial = value["initial"]
    boundaries = {row["face"]: row["value"] for row in value["velocity_dirichlet"]}
    thermal = {row["face"]: row["value"] for row in value["thermal_dirichlet"]}
    ordered_faces = list(FACES)
    bounds = value["residual_bounds"]
    rows = {
        "density": _q(parameters["density"]),
        "viscosity": _q(parameters["dynamic_viscosity"]),
        "heatCapacity": _q(parameters["heat_capacity"]),
        "latentHeat": _q(parameters["latent_heat"]),
        "conductivity": _q(parameters["thermal_conductivity"]),
        "meltingTemperature": _q(parameters["melting_temperature"]),
        "transitionHalfWidth": _q(parameters["transition_half_width"]),
        "darcyDrag": _q(parameters["darcy_drag"]),
        "dischargeThreshold": _q(parameters["outlet_discharge_threshold"]),
        "velocity": _polys(fields["velocity"]),
        "pressure": _poly(fields["pressure"]),
        "temperature": _poly(fields["temperature"]),
        "liquidFraction": _poly(fields["liquid_fraction"]),
        "bodyForce": _polys(forcing["body_force"]),
        "climateSource": _poly(forcing["climate_source"]),
        "climateTopHeatFlux": _poly(forcing["climate_top_heat_flux"]),
        "initialVelocity": _polys(initial["velocity"]),
        "initialTemperature": _poly(initial["temperature"]),
        "initialLiquidFraction": _poly(initial["liquid_fraction"]),
        "velocityDirichlet": "[" + ", ".join(
            _polys(boundaries[face]) for face in ordered_faces
        ) + "]",
        "thermalDirichlet": "[" + ", ".join(
            _poly(thermal[face]) for face in ordered_faces if face != "z1"
        ) + "]",
        "momentumBounds": _rationals(bounds["momentum"]),
        "continuityBound": _q(bounds["continuity"]),
        "energyBound": _q(bounds["energy"]),
        "phaseBound": _q(bounds["phase"]),
        "weight": _q(value["_weight"]),
        "uncertainty": _q(uncertainty),
    }
    return "{\n    " + "\n    ".join(f"{key} := {item}" for key, item in rows.items()) + " }"


def _point(values: list[Any]) -> str:
    return "⟨" + ", ".join(_q(value) for value in values) + "⟩"


def _observation(value: dict[str, Any]) -> str:
    return (
        "{ coordinate := " + _point(value["coordinate"]) +
        ", qoi := " + str(QOIS.index(value["qoi"])) +
        ", scale := " + _q(value["scale"]) +
        ", offset := " + _q(value["offset"]) +
        ", value := " + _q(value["value"]) +
        ", measurementUncertainty := " + _q(value["measurement_uncertainty"]) +
        ", structuralDiscrepancy := " + _q(value["structural_discrepancy"]["bound"]) +
        ", tolerance := " + _q(value["tolerance"]) +
        ", validation := " + ("true" if value["partition"] == "validation" else "false") + " }"
    )


def _numerical(value: dict[str, Any]) -> str:
    liquid = value["liquid_fraction_range"]
    return (
        "{ classical := " + ("true" if value["classical_solution_verified"] else "false") +
        ", momentumSquared := " + _rationals(value["momentum_residual_squared"]) +
        ", continuitySquared := " + _q(value["continuity_residual_squared"]) +
        ", energySquared := " + _q(value["energy_residual_squared"]) +
        ", phaseSquared := " + _q(value["phase_residual_squared"]) +
        ", liquidLower := " + _q(liquid["lower"]) +
        ", liquidUpper := " + _q(liquid["upper"]) +
        ", initialMeanLiquid := " + _q(value["initial_mean_liquid_fraction"]) +
        ", finalMeanLiquid := " + _q(value["final_mean_liquid_fraction"]) +
        ", meltedVolume := " + _q(value["melted_volume"]) +
        ", climateEnergy := " + _q(value["climate_energy_input"]) +
        ", dischargeMean := " + _q(value["outlet_discharge_time_average"]) +
        ", dischargeThreshold := " + _q(value["outlet_discharge_threshold"]) +
        ", dischargeThresholdExceeded := " +
        ("true" if value["outlet_discharge_threshold_exceeded"] else "false") + " }"
    )


def _prediction(value: dict[str, Any]) -> str:
    return (
        "{ scenarioPredictions := " + _rationals(value["scenario_predictions"]) +
        ", predictiveMean := " + _q(value["predictive_mean"]) +
        ", observedValue := " + _q(value["observed_value"]) +
        ", absoluteDiscrepancy := " + _q(value["absolute_discrepancy"]) +
        ", uqAllowance := " + _q(value["uq_error_allowance"]) +
        ", measurementUncertainty := " + _q(value["measurement_uncertainty"]) +
        ", structuralDiscrepancyBound := " + _q(value["structural_discrepancy_bound"]) +
        ", tolerance := " + _q(value["tolerance"]) +
        ", totalAllowance := " + _q(value["total_allowance"]) +
        ", agreement := " + ("true" if value["agreement"] else "false") + " }"
    )


def render_input_certificate(
    candidate: dict[str, Any], fresh: dict[str, Any], numerical: list[dict[str, Any]],
) -> str:
    """Render host-owned sparse literals and the independently computed expectation."""
    scenario_definitions = []
    for index, scenario in enumerate(candidate["uq"]["scenarios"]):
        value = dict(scenario["candidate"])
        value["_weight"] = scenario["weight"]
        uncertainty = sum(
            (rational(scenario["error_bounds"][channel]["bound"]) for channel in CHANNELS),
            Fraction(0),
        )
        scenario_definitions.append(
            f"def scenario{index} : Scenario :=\n  {_scenario(value, uncertainty)}"
        )
    observation_definitions = [
        f"def observation{index} : Observation :=\n  {_observation(observation)}"
        for index, observation in enumerate(candidate["observations"])
    ]
    scenarios = "[" + ", ".join(
        f"scenario{index}" for index in range(len(scenario_definitions))
    ) + "]"
    observations = "[" + ", ".join(
        f"observation{index}" for index in range(len(observation_definitions))
    ) + "]"
    expected = (
        "{ numerical := [" + ", ".join(_numerical(value) for value in numerical) + "]\n"
        "  , predictions := [" + ", ".join(
            _prediction(value) for value in fresh["predictions"]
        ) + "] }"
    )
    agreement = "true" if fresh["empirical_agreement"] else "false"
    return f"""import SciCert.Flooding.NavierStokesStefanNative

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace SciCert.NavierStokesStefanInput
open SciCert.Flooding.NavierStokesStefanNative

{chr(10).join(scenario_definitions)}

def scenarios : List Scenario := {scenarios}

{chr(10).join(observation_definitions)}

def observations : List Observation := {observations}

def expectedReplay : Replay :=
  {expected}

def expectedAgreement : Bool := {agreement}

theorem native_input_valid : nativeInputValid scenarios observations = true := by
  decide +kernel

theorem native_replay : nativeReplay scenarios observations = expectedReplay := by
  decide +kernel

theorem native_empirical_agreement :
    nativeEmpiricalAgreement scenarios observations = expectedAgreement := by
  decide +kernel

def certificate : ReplayCertificate scenarios observations expectedReplay expectedAgreement :=
  ⟨native_input_valid, native_replay, native_empirical_agreement⟩

theorem conclusion : nativeInputValid scenarios observations = true ∧
    nativeReplay scenarios observations = expectedReplay ∧
    nativeEmpiricalAgreement scenarios observations = expectedAgreement :=
  certificate.sound

#print axioms native_input_valid
#print axioms native_replay
#print axioms native_empirical_agreement
#print axioms conclusion
end SciCert.NavierStokesStefanInput
"""
