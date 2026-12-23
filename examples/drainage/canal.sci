language "1.0";
module hydrology.canal version "1";
import hydrology.drainage version "1" as hydro only [discharge, canal_meter, outlet_match, canal_band, discharge_goal];

# Can the next hour of drainage stay below the receiving canal limit?
question release {
    unknown mean_outflow: Quantity<"m^3/s">;
    decision acceptable = mean_outflow <= 2.4[m^3/s];
}

investigation drainage_check for release {
    clock = timeline(epoch="UTC", schedule="canal_issue_calendar", reserve=300[s]);
    survey = frame(axes="east,north", datum="district", unit="m");
    basin = region(frame=survey, clock=clock, geometry="canal_catchment", support="catchment");

    # The issue includes a one-hour inflow scenario and opening active storage.
    opening: Quantity<"m^3"> = source(asset="canal_opening_volume", role="initial", on=basin);
    inflow: Quantity<"m^3/s"> = source(asset="canal_inflow_scenario", role="issue", on=basin);
    k: Quantity<"1/s"> = source(asset="canal_recession_rate", role="fit", on=basin);
    water = stock(initial=opening);
    runoff = hydro.discharge(water=water, rate=k);
    admissible = guard(test=water >= 0[m^3] and inflow >= 0[m^3/s] and k > 0[1/s] and magnitude_in(k * 300[s], "1") <= 1);
    storage_change = balance(field=water, rate=inflow - runoff);
    exterior = boundary(on=basin, part="lumped", family="ledger", value=inflow - runoff);
    integrator = method(space="lumped", time="euler", step=300[s], levels=3, tolerance=1/1000);
    path = solve(equations=[storage_change], boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);
    hourly = summary(solution=path, value=runoff, mode="mean", window=3600[s]);

    # This allocation asks whether a proposed error bound would be sufficient.
    flow_answer = answer(target=mean_outflow, value=hourly);
    goal = hydro.discharge_goal(verdict=acceptable, estimate=flow_answer);
    budget_band = hydro.canal_band(estimate=flow_answer);
    margin = allocation(goal=goal, components=[budget_band], reserve=0.05[m^3/s]);

    # Assessment uses a separate, withheld outlet record.
    held: Quantity<"m^3/s"> = source(asset="canal_held_hourly_discharge", role="score", on=basin);
    meter = hydro.canal_meter(sample=held);
    matchup = hydro.outlet_match(prediction=hourly, instrument=meter);
    comparison = assess(goal=goal, observations=[matchup], groups="canal_storms", protocol="joint_limits", reference="canal_issued_persistence");
}
