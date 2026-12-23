language "1.0";
module hydrology.paired version "1";
import hydrology.flow_library version "1" as hydro only [linear_flux];

# Should the outlet receive a warning with at least one hour of useful lead?
# This development scenario assigns a joint weight to each weather path.
# All numerical inputs are authored assumptions. No held gauge values enter.
question flood {
    unknown risk: Rational;
    unknown action_limit: Rational;
    assume probability = risk >= 0 and risk <= 1;
    constraint fixed_policy = action_limit > 0 and action_limit <= 1;
    decision warn = risk >= action_limit;
    evidence timely via observation for warn = warn;
    revision partition using timely = not timely;
    progress preserve for warn = fixed_policy;
    budget observations = 0;
    budget proposals = 16;
}

investigation watch for flood {
    # UTC offsets are relative to the same origin. Forecast data issued at
    # 3000 arrive at 3300. The warning decision uses information through 3600.
    times = timeline(epoch="UTC", schedule="issue_calendar", reserve=900[s],
        origin=1700000000[s], issue=3600[s]);
    map_grid = frame(axes="east,north", datum="catchment_survey", unit="m");
    basin = region(frame=map_grid, clock=times, geometry="connected_basins", support="catchment");

    # Keep path indices together across rainfall, evaporative demand and
    # probability. The first path is drier, the second has persistent rain.
    rain: Quantity<"m/s"> = source(asset="precipitation", role="issue", on=basin,
        origin=1700000000[s], sampling="forecast", start=3600[s], stop=10800[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[0.0000002[m/s], 0.000004[m/s]]);
    demand: Quantity<"m/s"> = source(asset="potential_evaporation", role="issue", on=basin,
        origin=1700000000[s], sampling="forecast", start=3600[s], stop=10800[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[0.00000006[m/s], 0.00000002[m/s]]);
    weights: Rational = source(asset="weather_path_weights", role="issue", on=basin,
        origin=1700000000[s], sampling="forecast", start=3600[s], stop=10800[s],
        issued=3000[s], lag=300[s], missing="refuse", samples=[0.6, 0.4]);

    # The catchment area converts outlet depth flux to volumetric discharge.
    # The four compartments use the same catchment-equivalent depth convention.
    area: Quantity<"m^2"> = source(asset="basin_area", role="fixed", on=basin, samples=[10000000[m^2]]);
    capacity: Quantity<"m"> = source(asset="capacity", role="fit", on=basin, samples=[0.2[m]]);
    direct: Rational = source(asset="direct_fraction", role="fit", on=basin, samples=[0.5]);
    delivered: Rational = source(asset="delivered_fraction", role="fit", on=basin, samples=[1.0]);
    drain: Quantity<"1/s"> = source(asset="soil_drain", role="fit", on=basin, samples=[0.00001[1/s]]);
    rapid: Quantity<"1/s"> = source(asset="fast_release", role="fit", on=basin, samples=[0.0001[1/s]]);
    base: Quantity<"1/s"> = source(asset="base_release", role="fit", on=basin, samples=[0.00002[1/s]]);
    route: Quantity<"1/s"> = source(asset="channel_release", role="fit", on=basin, samples=[0.0001[1/s]]);

    soil0: Quantity<"m"> = source(asset="opening_soil", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s],
        missing="refuse", samples=[0.05[m]]);
    fast0: Quantity<"m"> = source(asset="opening_fast", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s],
        missing="refuse", samples=[0.001[m]]);
    deep0: Quantity<"m"> = source(asset="opening_deep", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s],
        missing="refuse", samples=[0.01[m]]);
    stream0: Quantity<"m"> = source(asset="opening_channel", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s],
        missing="refuse", samples=[0.001[m]]);

    soil = stock(initial=soil0);
    fast = stock(initial=fast0);
    deep = stock(initial=deep0);
    stream = stock(initial=stream0);
    admissible = guard(test=capacity > 0[m] and soil >= 0[m] and soil <= capacity
        and fast >= 0[m] and deep >= 0[m] and stream >= 0[m] and area > 0[m^2]
        and rain >= 0[m/s] and demand >= 0[m/s] and direct >= 0 and direct <= 1
        and delivered >= 0 and delivered <= 1 and drain > 0[1/s] and rapid > 0[1/s]
        and base > 0[1/s] and route > 0[1/s]);
    saturation = law(value=magnitude_in(soil / capacity, "1"));
    uptake = law(value=(1 - direct) * rain);
    infiltration = law(value=uptake * (1 - saturation));
    overflow = law(value=uptake - infiltration);
    evaporation = law(value=demand * saturation);
    recharge = hydro.linear_flux(depth=soil, rate=drain);
    quick = hydro.linear_flux(depth=fast, rate=rapid);
    slow = hydro.linear_flux(depth=deep, rate=base);
    routed = hydro.linear_flux(depth=stream, rate=route);

    # Internal fluxes cancel when all four rates are summed. The independent
    # ledger checks inventory against rainfall, evaporation and outlet loss.
    soil_budget = balance(field=soil, rate=infiltration - evaporation - recharge);
    fast_budget = balance(field=fast, rate=direct * rain + overflow - quick);
    deep_budget = balance(field=deep, rate=recharge - slow);
    stream_budget = balance(field=stream, rate=quick + slow - routed);
    exterior = boundary(on=basin, part="lumped", family="ledger", value=rain - evaporation - routed,
        inventory=soil + fast + deep + stream, residual=0.0000000001[m]);
    integrator = method(space="lumped", time="euler", step=900[s], levels=3, tolerance=1/1000);
    path = solve(equations=[soil_budget, fast_budget, deep_budget, stream_budget],
        boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);

    # Opening discharge is 1 m^3/s. A hit at the first hourly endpoint
    # would leave less than one hour of lead after the delivery delay.
    discharge = law(value=area * delivered * routed);
    hourly = summary(solution=path, value=discharge, mode="mean", window=3600[s]);
    threshold: Quantity<"m^3/s"> = source(asset="physical_threshold", role="fixed", on=basin, samples=[2.5[m^3/s]]);
    cutoff: Rational = source(asset="frozen_action_limit", role="fixed", on=basin, samples=[0.35]);
    first = crossing(series=hourly, level=threshold, weights=weights, direction="up");
    chance = answer(target=risk, value=first);
    policy = answer(target=action_limit, value=cutoff);
    alert = requirement(decision=warn, answers=[chance, policy], lead=3600[s]);

    # Project the first forecast hour on the registered native support.
    # Actual readings remain withheld for a separate authorized assessment.
    gauge: Quantity<"m^3/s"> = source(asset="withheld_discharge", role="score", on=basin,
        origin=1700000000[s], sampling="mean", start=3600[s], stop=7200[s],
        lag=120[s], missing="open", widths=[900[s], 1800[s], 900[s]]);
    hydrometer = sensor(readings=gauge, calibration="rating_curve", errors="rating_errors",
        support="hourly_outlet", response="identity",
        calibration_lower=0[m^3/s], calibration_upper=12[m^3/s], noise=0.1[m^3/s]);
    matchup = observe(prediction=hourly, sensor=hydrometer, operator="outlet_mean");
    comparison = assess(goal=alert, observations=[matchup], groups="basin_storm",
        protocol="first_crossing", reference="same_issue_forecast");
    nonlinear = revise(site=infiltration, value=uptake * (1 - saturation) * (1 - saturation),
        trigger=partition, comparison=comparison, expect="less_infiltration_at_partial_saturation",
        contrary="no_separation_or_worse_warning", rounds=2, slots=4);
    run = simulate(solution=path, goal=alert, horizon=7200[s], paths=2, work=5000000,
        delivery=120[s], mode="scenario", projections=[matchup]);

    # Preselect one whole sufficient condition and a shared risk budget.
    # These proposed limits still require independent adoption and evidence.
    uncertainty = allowance(binding=chance, center=0.4, tolerance=0.02);
    frozen_policy = allowance(binding=policy, center=0.35, tolerance=0);
    warning_design = allocation(goal=alert, components=[uncertainty, frozen_policy], reserve=0.01);
    joint_event = hazard(components=[uncertainty, frozen_policy], bound=0.03);
    warning = ultimate(goal=alert, designs=[warning_design], hazards=[joint_event],
        population="basin_storm_opportunities", risk=0.03);
    trial = cycle(run=run, change=nonlinear, policy=warning, design=warning_design,
        route=1, work=5000000, memory=12000000);

    # An alternative observation model applies a signed quadratic response
    # on each native interval before averaging on identical time support.
    revised_gauge = sensor(readings=gauge, calibration="quadratic_rating",
        errors="quadratic_error", support="hourly_outlet", response="quadratic",
        scale=2[m^3/s], calibration_lower=0[m^3/s], calibration_upper=12[m^3/s], noise=0.1[m^3/s]);
    curve_change = remeasure(site=matchup, sensor=revised_gauge, trigger=partition, comparison=comparison,
        expect="greater_response_at_high_discharge", contrary="increased_independent_residual",
        rounds=2, slots=4);
    instrument_trial = cycle(run=run, change=curve_change, policy=warning, design=warning_design,
        route=1, work=5000000, memory=12000000);
}
