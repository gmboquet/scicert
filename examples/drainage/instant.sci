language "1.0";
module hydrology.measurement.instant version "1";
import hydrology.drainage version "1" as hydro only [discharge, canal_band, discharge_goal];

# Does the canal discharge at the end of the next hour meet the outlet limit?
question release {
    unknown endpoint_outflow: Quantity<"m^3/s">;
    decision acceptable = endpoint_outflow <= 2.4[m^3/s];
}

investigation drainage_check for release {
    clock = timeline(epoch="UTC", schedule="canal_instant_calendar", reserve=300[s], origin=1700000000[s], issue=3600[s]);
    survey = frame(axes="east,north", datum="district", unit="m");
    basin = region(frame=survey, clock=clock, geometry="canal_catchment", support="catchment");

    # Times are seconds from the UTC origin. The forecast reaches the planner at 3300.
    opening: Quantity<"m^3"> = source(asset="canal_opening_volume", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s], missing="refuse");
    inflow: Quantity<"m^3/s"> = source(asset="canal_inflow_scenario", role="issue", on=basin,
        origin=1700000000[s], sampling="forecast", start=3600[s], stop=7200[s], issued=3000[s], lag=300[s], missing="refuse");
    k: Quantity<"1/s"> = source(asset="canal_recession_rate", role="fit", on=basin);
    water = stock(initial=opening);
    runoff = hydro.discharge(water=water, rate=k);
    admissible = guard(test=water >= 0[m^3] and inflow >= 0[m^3/s] and k > 0[1/s] and magnitude_in(k * 300[s], "1") <= 1);
    storage_change = balance(field=water, rate=inflow - runoff);
    exterior = boundary(on=basin, part="lumped", family="ledger", value=inflow - runoff);
    integrator = method(space="lumped", time="euler", step=300[s], levels=3, tolerance=1/1000);
    path = solve(equations=[storage_change], boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);
    endpoint = summary(solution=path, value=runoff, mode="instant", window=3600[s]);

    # Reconsider the candidate band for this instant. A mean bound cannot establish it.
    flow_answer = answer(target=endpoint_outflow, value=endpoint);
    goal = hydro.discharge_goal(verdict=acceptable, estimate=flow_answer);
    budget_band = hydro.canal_band(estimate=flow_answer);
    margin = allocation(goal=goal, components=[budget_band], reserve=0.05[m^3/s]);

    # Withheld end-of-hour rate in calibrated discharge units.
    held: Quantity<"m^3/s"> = source(asset="canal_held_endpoint", role="score", on=basin,
        origin=1700000000[s], sampling="instant", start=7200[s], stop=7200[s], lag=120[s], missing="open");
    meter = sensor(readings=held, calibration="canal_gate_rating", errors="canal_rating_errors",
        support="instant_outlet", response="identity");
    matchup = observe(prediction=endpoint, sensor=meter, operator="outlet_instant");
    comparison = assess(goal=goal, observations=[matchup], groups="canal_storms", protocol="joint_limits", reference="canal_endpoint_persistence");
}
