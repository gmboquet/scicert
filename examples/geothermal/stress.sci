language "1.0";
module geothermal.inverse.stress version "1";

# Can the well pair deliver the required gross heat in one hour within
# pressure, temperature and motion limits? These are scenario assumptions.
# The injected fluid carries as much heat as the produced fluid, so this
# equilibrium cannot establish net heat extraction or field performance.
question production {
    unknown peak_pressure, pressure_limit: Quantity<"Pa">;
    unknown coldest, required_temp: Quantity<"K">;
    unknown movement, permitted_motion: Quantity<"m">;
    unknown delivered_heat, target_heat: Quantity<"J">;
    decision hydraulic = peak_pressure <= pressure_limit;
    decision thermal = coldest >= required_temp;
    decision mechanical = movement <= permitted_motion;
    decision viable = hydraulic and thermal and mechanical and delivered_heat >= target_heat;
    evidence useful via observation for viable = viable;
    revision fractures using useful = not useful;
    progress safe for viable = hydraulic and thermal and mechanical;
    budget observations = 0;
    budget proposals = 12;
}

investigation reservoir for production {
    schedule = timeline(epoch="UTC", schedule="preoperation_windows", reserve=0[s],
        origin=1767225600[s], issue=3600[s]);
    # Proposed survey registration only. A logged depth is positive down.
    survey = frame(axes="east,north,up", datum="field_survey", unit="m", handedness="right",
        vertical="up", epoch="2026-01-01T00:00:00Z", first=[0,0,0], count=[40,40,100], precision=0.01[m]);
    log_grid = frame(axes="east,north,down", datum="field_survey", unit="cm", handedness="left",
        vertical="down", epoch="2026-01-01T00:00:00Z", first=[1,1,1], count=[40,40,100], precision=1[cm]);
    log_to_survey = transform(frame=log_grid, to=survey, method="signed_axes", parity="reverse",
        shift=[0[m],0[m],0[m]], error=0.02[m]);
    production_point = position(frame=log_to_survey, coordinates=[1250[cm],2250[cm],75500[cm]], error=2[cm]);
    production_cell = cell(frame=log_to_survey, index=[3,5,76], lower=[1000[cm],2000[cm],75000[cm]],
        upper=[1500[cm],2500[cm],76000[cm]], error=2[cm]);
    network = region(frame=survey, clock=schedule, geometry="admissible_fractures", support="well_pair");

    # Opening values are point conditions at the issue time.
    p0: Quantity<"Pa"> = source(asset="opening_pressure", role="initial", on=network,
        origin=1767225600[s], sampling="instant", start=3600[s], stop=3600[s],
        lag=0[s], missing="refuse", samples=[2000000[Pa]]);
    t0: Quantity<"K"> = source(asset="opening_fluid_temperature", role="initial", on=network,
        origin=1767225600[s], sampling="instant", start=3600[s], stop=3600[s],
        lag=0[s], missing="refuse", samples=[350[K]]);
    r0: Quantity<"K"> = source(asset="opening_rock_temperature", role="initial", on=network,
        origin=1767225600[s], sampling="instant", start=3600[s], stop=3600[s],
        lag=0[s], missing="refuse", samples=[350[K]]);
    x0: Rational = source(asset="opening_tracer_fraction", role="initial", on=network,
        origin=1767225600[s], sampling="instant", start=3600[s], stop=3600[s],
        lag=0[s], missing="refuse", samples=[0.1]);
    mass0: Quantity<"kg"> = source(asset="fluid_inventory", role="initial", on=network,
        origin=1767225600[s], sampling="instant", start=3600[s], stop=3600[s],
        lag=0[s], missing="refuse", samples=[10000000[kg]]);

    # The fitted coefficients are hypothetical values at the reference stress.
    total: Quantity<"Pa"> = source(asset="compressive_normal_traction", role="fixed", on=network, samples=[5000000[Pa]]);
    reference: Quantity<"Pa"> = source(asset="reference_stress", role="fixed", on=network, samples=[4000000[Pa]]);
    alpha: Rational = source(asset="biot_coefficient", role="fit", on=network, samples=[0.5]);
    compliance: Quantity<"m/Pa"> = source(asset="constrained_normal_compliance", role="fit", on=network, samples=[0.0000000001[m/Pa]]);
    sensitivity: Quantity<"1/Pa"> = source(asset="stress_sensitivity", role="fit", on=network,
        lower=0[1/Pa], upper=0.00000002[1/Pa], samples=[0.00000001[1/Pa]]);
    k0: Quantity<"m^2"> = source(asset="reference_permeability", role="fit", on=network, samples=[0.000000000001[m^2]]);
    viscosity: Quantity<"Pa*s"> = source(asset="viscosity", role="fixed", on=network, samples=[0.001[Pa*s]]);
    rho: Quantity<"kg/m^3"> = source(asset="fluid_density", role="fixed", on=network, samples=[1000[kg/m^3]]);
    area: Quantity<"m^2"> = source(asset="fracture_section", role="fixed", on=network, samples=[100[m^2]]);
    distance: Quantity<"m"> = source(asset="hydraulic_length", role="fixed", on=network, samples=[100[m]]);
    storage: Quantity<"kg/Pa"> = source(asset="constrained_storage", role="fit", on=network, samples=[1[kg/Pa]]);
    cp: Quantity<"J/(kg*K)"> = source(asset="specific_heat", role="fixed", on=network, samples=[4200[J/(kg*K)]]);
    rock_capacity: Quantity<"J/K"> = source(asset="rock_capacity", role="fixed", on=network, samples=[42000000000[J/K]]);
    exchange: Quantity<"W/K"> = source(asset="exchange_conductance", role="fit", on=network, samples=[4200[W/K]]);
    datum: Quantity<"K"> = source(asset="enthalpy_origin", role="fixed", on=network, samples=[300[K]]);

    # Scheduled inputs are available 300 seconds before issue and cover the hour.
    inlet_temp: Quantity<"K"> = source(asset="injection_temperature", role="issue", on=network,
        origin=1767225600[s], sampling="forecast", start=3600[s], stop=7200[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[350[K]]);
    inlet: Quantity<"kg/s"> = source(asset="scheduled_injection", role="issue", on=network,
        origin=1767225600[s], sampling="forecast", start=3600[s], stop=7200[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[1[kg/s]]);
    outlet: Quantity<"Pa"> = source(asset="production_pressure", role="issue", on=network,
        origin=1767225600[s], sampling="forecast", start=3600[s], stop=7200[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[1000000[Pa]]);
    tag: Rational = source(asset="inlet_tracer", role="issue", on=network,
        origin=1767225600[s], sampling="forecast", start=3600[s], stop=7200[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[0.1]);
    far_heat: Quantity<"W"> = source(asset="external_heat", role="issue", on=network,
        origin=1767225600[s], sampling="forecast", start=3600[s], stop=7200[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[0[W]]);

    p = stock(initial=p0);
    fluid = stock(initial=t0);
    rock = stock(initial=r0);
    fraction = stock(initial=x0);
    effective = law(value=total - alpha * p);
    motion = law(value=compliance * (reference - effective));
    factor = exponential(argument=-magnitude_in(sensitivity * (effective - reference), "1"));
    permeability = law(value=k0 * factor);
    produced = law(value=rho * area * permeability * (p - outlet) / (viscosity * distance));
    inventory = law(value=mass0 + storage * (p - p0));
    heat = law(value=exchange * (rock - fluid));
    power = law(value=produced * cp * (fluid - datum));
    admissible = guard(test=effective > 0[Pa] and alpha >= 0 and alpha <= 1
        and sensitivity >= 0[1/Pa] and k0 > 0[m^2] and p >= outlet and inlet >= 0[kg/s]
        and inventory > 0[kg] and storage > 0[kg/Pa] and rock_capacity > 0[J/K]
        and cp > 0[J/(kg*K)] and distance > 0[m] and viscosity > 0[Pa*s]
        and rho > 0[kg/m^3] and area > 0[m^2] and exchange >= 0[W/K]
        and compliance >= 0[m/Pa] and tag >= 0 and tag <= 1 and fraction >= 0 and fraction <= 1
        and inlet_temp > 0[K] and fluid > 0[K] and rock > 0[K]);

    pressure_budget = balance(field=p, rate=(inlet - produced) / storage);
    fluid_budget = balance(field=fluid, rate=(heat + cp * inlet * (inlet_temp - fluid)) / (inventory * cp));
    rock_budget = balance(field=rock, rate=(far_heat - heat) / rock_capacity);
    tracer_budget = balance(field=fraction, rate=inlet * (tag - fraction) / inventory);

    # Check inventories independently of the four rate equations. Internal
    # exchange cancels in total energy. A one-joule per-step allowance limits
    # the backward Euler product residual cp * delta(mass) * delta(fluid).
    # All three residuals vanish at the specified equilibrium.
    mass_ledger = boundary(on=network, part="fluid_mass", family="ledger",
        inventory=inventory, value=inlet - produced, residual=0[kg]);
    energy_ledger = boundary(on=network, part="thermal_energy", family="ledger",
        inventory=inventory * cp * (fluid - datum) + rock_capacity * (rock - datum),
        value=far_heat + cp * inlet * (inlet_temp - datum) - power, residual=1[J]);
    tracer_ledger = boundary(on=network, part="tracer_mass", family="ledger",
        inventory=inventory * fraction, value=inlet * tag - produced * fraction, residual=0[kg]);
    coupled = method(space="lumped", time="backward_euler", step=900[s], levels=3, tolerance=1/10000);
    path = solve(equations=[pressure_budget, fluid_budget, rock_budget, tracer_budget],
        boundaries=[mass_ledger, energy_ledger, tracer_ledger], guards=[admissible],
        method=coupled, iterations=12);

    # At reference stress the 1 MPa drop gives a 1 kg/s mass flow and
    # 210 kW of gross production above 300 K, or 756 MJ in an hour.
    pressure = summary(solution=path, value=p, mode="maximum", window=3600[s]);
    temperature = summary(solution=path, value=fluid, mode="minimum", window=3600[s]);
    displacement = summary(solution=path, value=motion, mode="max_abs", window=3600[s]);
    energy = summary(solution=path, value=power, mode="integral", window=3600[s]);
    p_cap: Quantity<"Pa"> = source(asset="pressure_limit", role="fixed", on=network, samples=[2100000[Pa]]);
    t_min: Quantity<"K"> = source(asset="minimum_production_temperature", role="fixed", on=network, samples=[340[K]]);
    d_cap: Quantity<"m"> = source(asset="maximum_motion", role="fixed", on=network, samples=[0.001[m]]);
    energy_min: Quantity<"J"> = source(asset="required_delivered_heat", role="fixed", on=network, samples=[750000000[J]]);
    a = answer(target=peak_pressure, value=pressure);
    b = answer(target=pressure_limit, value=p_cap);
    c = answer(target=coldest, value=temperature);
    d = answer(target=required_temp, value=t_min);
    e = answer(target=movement, value=displacement);
    f = answer(target=permitted_motion, value=d_cap);
    g = answer(target=delivered_heat, value=energy);
    h = answer(target=target_heat, value=energy_min);
    hydraulic_goal = requirement(decision=hydraulic, answers=[a,b]);
    thermal_goal = requirement(decision=thermal, answers=[c,d]);
    motion_goal = requirement(decision=mechanical, answers=[e,f]);
    delivery = requirement(decision=viable, answers=[g,h], requires=[hydraulic_goal, thermal_goal, motion_goal]);

    # The pre-issue pressure gauge has a different support from the forecast.
    # No pressure comparison or parameter estimate follows from its declaration.
    historical: Quantity<"Pa"> = source(asset="calibration_pressure", role="fit", on=network,
        origin=1767225600[s], sampling="mean", start=0[s], stop=3600[s],
        lag=0[s], missing="refuse", widths=[1800[s], 1800[s]]);
    training_gauge = sensor(readings=historical, calibration="injection_calibration",
        errors="joint_gauge_error", support="hourly_injection", response="identity",
        calibration_lower=1000000[Pa], calibration_upper=3000000[Pa]);

    # The development thermometer records the same hour as a separate
    # held instrument. Its reading arrives at 7320 s, after the 3600 s
    # issue. Only the retrospective fit at 7400 s can use this value.
    temperature_series = summary(solution=path, value=fluid, mode="mean", window=3600[s]);
    fit_reading: Quantity<"K"> = source(asset="development_temperature", role="fit", use="develop", on=network,
        origin=1767225600[s], sampling="mean", start=3600[s], stop=7200[s],
        lag=120[s], missing="refuse", widths=[900[s], 1800[s], 900[s]],
        fit_at=7400[s], samples=[350[K]]);
    # Assume a bounded independent error of 0.1 K after calibration.
    fit_thermometer = sensor(readings=fit_reading, calibration="development_calibration",
        errors="independent_thermal_error", support="hourly_production", at=production_point,
        response="identity", calibration_lower=300[K], calibration_upper=400[K], noise=0.1[K]);
    fit_match = observe(prediction=temperature_series, sensor=fit_thermometer, operator="well_mean");

    # No reading from this separate instrument enters the fit. Its
    # comparison would need independently established custody and ancestry.
    withheld: Quantity<"K"> = source(asset="withheld_temperature", role="confirm", on=network,
        origin=1767225600[s], sampling="mean", start=3600[s], stop=7200[s],
        lag=120[s], missing="open", widths=[900[s], 1800[s], 900[s]]);
    thermometer = sensor(readings=withheld, calibration="production_calibration",
        errors="thermal_error", support="hourly_production", at=production_point,
        response="identity", calibration_lower=300[K], calibration_upper=400[K]);
    matchup = observe(prediction=temperature_series, sensor=thermometer, operator="well_mean");
    comparison = assess(goal=delivery, observations=[matchup], groups="field_pair_phase",
        protocol="joint_limits", reference="frozen_constant_model");
    # A constant permeability agrees at reference stress. Discrimination
    # requires changing the stress and observing the response independently.
    constant_model = revise(site=permeability, value=k0, trigger=fractures, comparison=comparison,
        expect="unchanged_permeability_under_compression", contrary="independent_pressure_response_disagrees",
        rounds=3, slots=4);
    # Stop crediting assured heat at the first interval with a possible
    # operating limit violation. Preserve the complete integral separately.
    run = simulate(solution=path, goal=delivery, horizon=3600[s], paths=1, work=5000000,
        delivery=0[s], mode="scenario", projections=[fit_match], safe_prefix=energy);

    # At equilibrium, effective stress equals 4000000 Pa. The exponential
    # factor is one for every sensitivity in the declared range. The fit
    # cannot select a coefficient or distinguish either law, even with
    # perfect temperature measurements. The point sample is a scenario.
    # Next, vary effective stress and measure flow and pressure drop
    # together at a controlled viscosity and unchanged fracture geometry.
    # A stress-dependent change in flow per pressure drop beyond the
    # measurement and model error bounds would challenge the constant law.
    passive = rival(site=permeability, value=k0);
    fit_set = infer(variables=[sensitivity], observations=[fit_match], family="feasible_set",
        budget=15, run=run, depth=3, work=12000000, rivals=[passive], held=[matchup]);
}
