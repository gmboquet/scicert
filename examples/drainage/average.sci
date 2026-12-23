language "1.0";
module hydrology.measurement.average version "1";
import hydrology.drainage version "1" as hydro only [discharge, marsh_band, discharge_goal];

# Does the physical mean discharge over the next hour meet the marsh outlet limit?
question release {
    unknown mean_outflow: Quantity<"m^3/s">;
    decision acceptable = mean_outflow <= 0.60[m^3/s];
}

investigation drainage_check for release {
    clock = timeline(epoch="UTC", schedule="marsh_average_calendar", reserve=300[s], origin=1700000000[s], issue=3600[s]);
    survey = frame(axes="east,north", datum="district", unit="m");
    basin = region(frame=survey, clock=clock, geometry="marsh_catchment", support="catchment");

    # Times are seconds from the UTC origin. The forecast reaches the planner at 3300.
    opening: Quantity<"m^3"> = source(asset="marsh_opening_volume", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s], missing="refuse");
    inflow: Quantity<"m^3/s"> = source(asset="marsh_inflow_scenario", role="issue", on=basin,
        origin=1700000000[s], sampling="forecast", start=3600[s], stop=7200[s], issued=3000[s], lag=300[s], missing="refuse");
    k: Quantity<"1/s"> = source(asset="marsh_recession_rate", role="fit", on=basin);
    water = stock(initial=opening);
    runoff = hydro.discharge(water=water, rate=k);
    admissible = guard(test=water >= 0[m^3] and inflow >= 0[m^3/s] and k > 0[1/s] and magnitude_in(k * 300[s], "1") <= 1);
    storage_change = balance(field=water, rate=inflow - runoff);
    exterior = boundary(on=basin, part="lumped", family="ledger", value=inflow - runoff);
    integrator = method(space="lumped", time="euler", step=300[s], levels=3, tolerance=1/1000);
    path = solve(equations=[storage_change], boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);
    hourly = summary(solution=path, value=runoff, mode="mean", window=3600[s]);

    # Apply the discharge limit and the proposed allowance to physical flow.
    flow_answer = answer(target=mean_outflow, value=hourly);
    goal = hydro.discharge_goal(verdict=acceptable, estimate=flow_answer);
    budget_band = hydro.marsh_band(estimate=flow_answer);
    margin = allocation(goal=goal, components=[budget_band], reserve=0.01[m^3/s]);

    # The held samples are already in instrument response units.
    held: Quantity<"m^3/s"> = source(asset="marsh_held_response", role="score", on=basin,
        origin=1700000000[s], sampling="mean", start=3600[s], stop=7200[s], lag=120[s], missing="open",
        widths=[900[s], 1800[s], 900[s]]);
    meter = sensor(readings=held, calibration="marsh_response_curve", errors="marsh_response_errors",
        support="hourly_outlet", response="quadratic", scale=1[m^3/s]);
    matchup = observe(prediction=hourly, sensor=meter, operator="outlet_mean");
    comparison = assess(goal=goal, observations=[matchup], groups="marsh_storms", protocol="joint_limits", reference="marsh_response_persistence");
}
