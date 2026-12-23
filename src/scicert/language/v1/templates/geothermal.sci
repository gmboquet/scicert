language "1.0";
module templates.geothermal version "1";

# GC075 pre-operation design. Supply independently calibrated stress scale,
# baseline permeability, operating limits and last pre-operation input clock.
input initial_k: Quantity<"m^2">;
input stress_scale: Quantity<"Pa">;
input pressure_cap: Quantity<"Pa">;
input temperature_floor: Quantity<"K">;
input deformation_cap: Quantity<"m">;
input cutoff: Quantity<"s">;
input latest_input: Quantity<"s">;

question well_pair {
    unknown added_effective_stress, peak_pressure: Quantity<"Pa">;
    unknown lowest_temperature: Quantity<"K">;
    unknown peak_displacement: Quantity<"m">;
    assume compression = initial_k > 0[m^2] and stress_scale > 0[Pa] and added_effective_stress >= 0[Pa];
    constraint pre_operation = latest_input <= cutoff;
    alternative constant = initial_k;
    # Proposed rational response under additional compression only.
    alternative compressed = initial_k / (1 + magnitude_in(added_effective_stress / stress_scale, "1"));
    decision within_limits = compression and pre_operation and peak_pressure <= pressure_cap
        and lowest_temperature >= temperature_floor and peak_displacement <= deformation_cap;

    # Bound extrema across feasible fracture networks at fixed well schedules.
    # Coupled flow, heat and deformation predictions still need a forward model.
    distinguish response between constant, compressed;
    evidence pressure_room via deduction given pre_operation = peak_pressure <= pressure_cap;
}
