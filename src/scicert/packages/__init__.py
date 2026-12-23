"""Installed scientific field packages and reusable scientific methods."""
from . import astronomy, biology, chemistry, dynamics, earth_science, measurement_inference, mixed_argument, notebook_evidence, scientific_methods, source_synthesis, statistical_evidence, stoichiometry
from .catalog import PackageCatalog


# Explicit compatibility spellings for programs written before package namespaces.
# New exports are automatically available by their qualified names.
# earth_science.fossil_history_posterior has a different signature from the
# original language constructor; retain only its qualified package spelling.
_LEGACY = (
    "earth_science.basin_thermal_history",
    "earth_science.calibrated_assemblage_history",
    "earth_science.calibrated_basin_charge",
    "earth_science.calibrated_fossil_history",
    "earth_science.charge_identification",
    "earth_science.dated_horizon_support",
    "earth_science.fossil_climate_comparison",
    "earth_science.fossil_conditioned_charge",
    "earth_science.joint_chronology",
    "earth_science.paleogeographic_charge",
    "earth_science.paleogeographic_separation",
    "earth_science.reservoir_charge",
    "earth_science.tectonic_basin_charge",
    "scientific_methods.acquisition_validation",
    "scientific_methods.block_conformal_validation",
    "scientific_methods.calibrated_nonlinear_observation",
    "scientific_methods.compartment_memory_reduction",
    "scientific_methods.continuous_history",
    "scientific_methods.continuum_observation",
    "scientific_methods.cuboid_enclosure",
    "scientific_methods.executed_block_conformal_validation",
    "scientific_methods.finite_sampling",
    "scientific_methods.first_threshold_time",
    "scientific_methods.grid_average_validation",
    "scientific_methods.guarded_transition",
    "scientific_methods.moving_grid_transfer",
    "scientific_methods.multirate_enclosure",
    "scientific_methods.nonlinear_observation",
    "scientific_methods.parallel_computation",
    "scientific_methods.rectangular_enclosure",
    "scientific_methods.routed_inventory",
    "scientific_methods.scheduled_dae_enclosure",
    "scientific_methods.spatial_enclosure",
    "scientific_methods.swept_receiver_mean",
    "scientific_methods.tetrahedral_transfer",
    "scientific_methods.unstructured_transfer",
    "scientific_methods.vector_validation",
    "scientific_methods.verified_history_reduction",
)

CATALOG = PackageCatalog(
    (astronomy, biology, chemistry, dynamics, earth_science, measurement_inference, mixed_argument, notebook_evidence, scientific_methods, source_synthesis, statistical_evidence, stoichiometry),
    aliases=_LEGACY,
)
