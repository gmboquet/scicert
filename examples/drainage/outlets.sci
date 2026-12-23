language "1.0";
module hydrology.outlets version "1";
import hydrology.gates version "1" as gate only [outflow, north_meter, south_meter];

# Can both retention basins use the proposed gate setting after the storm?
# Each receiving channel has a separate limit and reporting window.
# Both forecasts assume no new inflow. Verify that assumption independently.
let gate_setting = 0.90;

question limits {
    unknown north_mean: Quantity<"m^3/s">;
    unknown south_mean: Quantity<"m^3/s">;
    decision north_safe = north_mean <= 2.4[m^3/s];
    decision south_safe = south_mean <= 0.8[m^3/s];
}

investigation release for limits {
    district = frame(axes="east,north", datum="district", unit="m");

    # The same fixed manufacturer coefficient is bound on each local support.
    # Basin volumes, calendars and withheld outlet samples have distinct originals.
    north_clock = timeline(epoch="UTC", schedule="north_calendar", reserve=300[s], origin=1700000000[s], issue=3600[s]);
    north_basin = region(frame=district, clock=north_clock, geometry="north_basin_map", support="catchment");
    north_opening: Quantity<"m^3"> = source(asset="north_storage_at_issue", role="initial", on=north_basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s], missing="refuse");
    north_rate: Quantity<"1/s"> = source(asset="district_gate_coefficient", role="fixed", on=north_basin);
    north_storage = stock(initial=north_opening);
    north_effective = law(value=north_rate * gate_setting);
    north_flow = gate.outflow(storage=north_storage, rate=north_effective);
    north_domain = guard(test=north_storage >= 0[m^3] and north_effective > 0[1/s] and magnitude_in(north_effective * 300[s], "1") <= 1);
    north_balance = balance(field=north_storage, rate=-north_flow);
    north_outlet = boundary(on=north_basin, part="lumped", family="ledger", value=-north_flow);
    north_method = method(space="lumped", time="euler", step=300[s], levels=3, tolerance=1/1000);
    north_path = solve(equations=[north_balance], boundaries=[north_outlet], guards=[north_domain], method=north_method, iterations=1);
    north_average = summary(solution=north_path, value=north_flow, mode="mean", window=3600[s]);
    north_answer = answer(target=north_mean, value=north_average);
    north_goal = requirement(decision=north_safe, answers=[north_answer]);
    north_held: Quantity<"m^3/s"> = source(asset="north_withheld_discharge", role="score", on=north_basin,
        origin=1700000000[s], sampling="mean", start=3600[s], stop=7200[s], lag=120[s], missing="open",
        widths=[900[s], 1800[s], 900[s]]);
    north_gauge = gate.north_meter(sample=north_held);
    north_match = observe(prediction=north_average, sensor=north_gauge, operator="outlet_mean");
    north_check = assess(goal=north_goal, observations=[north_match], groups="north_storms", protocol="joint_limits", reference="north_persistence");

    # The southern channel uses a half-hour mean and two native quarter hours.
    south_clock = timeline(epoch="UTC", schedule="south_calendar", reserve=180[s], origin=1700000000[s], issue=3600[s]);
    south_basin = region(frame=district, clock=south_clock, geometry="south_basin_map", support="catchment");
    south_opening: Quantity<"m^3"> = source(asset="south_storage_at_issue", role="initial", on=south_basin,
        origin=1700000000[s], sampling="instant", start=3600[s], stop=3600[s], lag=0[s], missing="refuse");
    south_rate: Quantity<"1/s"> = source(asset="district_gate_coefficient", role="fixed", on=south_basin);
    south_storage = stock(initial=south_opening);
    south_effective = law(value=south_rate * gate_setting);
    south_flow = gate.outflow(storage=south_storage, rate=south_effective);
    south_domain = guard(test=south_storage >= 0[m^3] and south_effective > 0[1/s] and magnitude_in(south_effective * 180[s], "1") <= 1);
    south_balance = balance(field=south_storage, rate=-south_flow);
    south_outlet = boundary(on=south_basin, part="lumped", family="ledger", value=-south_flow);
    south_method = method(space="lumped", time="euler", step=180[s], levels=3, tolerance=1/1000);
    south_path = solve(equations=[south_balance], boundaries=[south_outlet], guards=[south_domain], method=south_method, iterations=1);
    south_average = summary(solution=south_path, value=south_flow, mode="mean", window=1800[s]);
    south_answer = answer(target=south_mean, value=south_average);
    south_goal = requirement(decision=south_safe, answers=[south_answer]);
    south_held: Quantity<"m^3/s"> = source(asset="south_withheld_discharge", role="score", on=south_basin,
        origin=1700000000[s], sampling="mean", start=3600[s], stop=5400[s], lag=60[s], missing="open",
        widths=[900[s], 900[s]]);
    south_gauge = gate.south_meter(sample=south_held);
    south_match = observe(prediction=south_average, sensor=south_gauge, operator="outlet_mean");
    south_check = assess(goal=south_goal, observations=[south_match], groups="south_storms", protocol="joint_limits", reference="south_persistence");
}
