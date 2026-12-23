language "1.0";
module hydrology.inverse.storage version "1";

# Will storage remain above the operating reserve under controlled drawdown?
# Calibrate the withdrawal rate on one completed development window. A
# later independent comparison still needs its own authorized originals.
question water_supply {
    unknown final_volume: Quantity<"m^3">;
    decision sufficient = final_volume >= 0.75[m^3];
}

investigation drawdown for water_supply {
    clock = timeline(epoch="UTC", schedule="drawdown_clock", reserve=0[s],
        origin=1700000000[s], issue=0[s]);
    survey = frame(axes="east,north", datum="canal_survey", unit="m");
    basin = region(frame=survey, clock=clock, geometry="control_volume", support="tank");
    opening: Quantity<"m^3"> = source(asset="opening_inventory", role="initial", on=basin,
        origin=1700000000[s], sampling="instant", start=0[s], stop=0[s], lag=0[s],
        missing="refuse", samples=[1[m^3]]);
    rate: Quantity<"m^3/s"> = source(asset="withdrawal", role="fit", on=basin,
        lower=0.015[m^3/s], upper=0.025[m^3/s], samples=[0.02[m^3/s]]);
    volume = stock(initial=opening);
    admissible = guard(test=volume >= 0[m^3] and rate >= 0[m^3/s]);
    withdrawal = law(value=rate);
    budget_volume = balance(field=volume, rate=-withdrawal);
    exterior = boundary(on=basin, part="tank_outlet", family="ledger", value=-withdrawal);
    integrator = method(space="lumped", time="euler", step=5[s], levels=2, tolerance=1/100);
    path = solve(equations=[budget_volume], boundaries=[exterior], guards=[admissible],
        method=integrator, iterations=1);
    stock_end = summary(solution=path, value=volume, mode="instant", window=10[s]);
    estimate_volume = answer(target=final_volume, value=stock_end);
    goal = requirement(decision=sufficient, answers=[estimate_volume]);

    # Separate instruments use a common datum with opposite sensitivities.
    # Their calibrations are independent of the later comparison.
    upper_reading: Quantity<"m^3"> = source(asset="upper_volume", role="fit", use="develop", on=basin,
        origin=1700000000[s], sampling="instant", start=10[s], stop=10[s], lag=1[s],
        fit_at=12[s], missing="refuse", samples=[0.8[m^3]]);
    lower_reading: Quantity<"m^3"> = source(asset="lower_volume", role="fit", use="develop", on=basin,
        origin=1700000000[s], sampling="instant", start=10[s], stop=10[s], lag=2[s],
        fit_at=12[s], missing="refuse", samples=[0.8[m^3]]);
    upper_gauge = sensor(readings=upper_reading, calibration="upper_scale", errors="upper_uncertainty",
        support="tank", response="identity", calibration_lower=0[m^3], calibration_upper=1.1[m^3],
        noise=0.01[m^3], shared="survey datum", bias=0.005[m^3]);
    lower_gauge = sensor(readings=lower_reading, calibration="lower_scale", errors="lower_uncertainty",
        support="tank", response="identity", calibration_lower=0[m^3], calibration_upper=1.1[m^3],
        noise=0.01[m^3], shared="survey datum", bias=-0.005[m^3]);
    first = observe(prediction=stock_end, sensor=upper_gauge, operator="outlet_instant");
    second = observe(prediction=stock_end, sensor=lower_gauge, operator="outlet_instant");

    sealed: Quantity<"m^3"> = source(asset="confirmation_inventory", role="confirm", on=basin,
        origin=1700000000[s], sampling="instant", start=10[s], stop=10[s], lag=60[s], missing="open");
    check_gauge = sensor(readings=sealed, calibration="reference_calibration", errors="reference_uncertainty",
        support="tank", response="identity", calibration_lower=0[m^3], calibration_upper=1.1[m^3]);
    confirmation = observe(prediction=stock_end, sensor=check_gauge, operator="outlet_instant");

    # Baseline end volume is 1 - 10 * rate. Only half the flow leaves if
    # a return line diverts half back into the same tank.
    run = simulate(solution=path, goal=goal, horizon=10[s], paths=1, work=100000,
        delivery=0[s], mode="scenario", projections=[first, second]);
    recirculation = rival(site=withdrawal, value=0.5 * rate);
    fit_set = infer(variables=[rate], observations=[first, second], family="feasible_set",
        budget=63, run=run, depth=5, work=5000000, rivals=[recirculation], held=[confirmation]);
}
