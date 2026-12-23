language "1.0";
module hydrology.errors.conflict version "1";

# Does the mean volume in reservoir X over the next ten seconds stay within the limit?
question storage_limit {
    unknown mean_storage: Quantity<"m^3">;
    decision within_limit = mean_storage <= 1.0[m^3];
}

investigation storage_method for storage_limit {
    clock = timeline(epoch="UTC", schedule="ten_second_window", reserve=0[s]);
    survey = frame(axes="east,north", datum="district", unit="m");
    basin = region(frame=survey, clock=clock, geometry="single_reservoir", support="catchment");

    # Point bounds describe the proposed inputs. The named originals still need evidence.
    x0: Quantity<"m^3"> = source(asset="opening_x", role="initial", on=basin, lower=1[m^3], upper=1[m^3]);
    k: Quantity<"1/s"> = source(asset="drain_rate", role="fixed", on=basin, lower=0.01[1/s], upper=0.01[1/s]);

    x = stock(initial=x0);
    drain = law(value=k * x);
    admissible = guard(test=x >= 0[m^3]);
    budget_x = balance(field=x, rate=-drain);
    exterior = boundary(on=basin, part="lumped", family="ledger", value=-drain);

    integrator = method(space="lumped", time="automatic", step=1[s], levels=6, tolerance=1/100, horizon=10[s], work=100000);
    path = solve(equations=[budget_x], boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);
    average = summary(solution=path, value=x, mode="mean", window=10[s]);
    prediction = answer(target=mean_storage, value=average);
    goal = requirement(decision=within_limit, answers=[prediction]);
    band = allowance(binding=prediction, center=0.952[m^3], tolerance=0.02[m^3]);
    margin = allocation(goal=goal, components=[band], reserve=0.005[m^3]);

    # Hypothetical effects on mean storage. The selected method supplies discretization.
    delay = error_term(binding=prediction, cause="timing", effect=0.008[m^3], evidence="clock registration", shared="survey");
    reading = error_term(binding=prediction, cause="measurement", effect=-0.007[m^3], evidence="gauge phase correction", shared="survey");
    rate_shift = error_term(binding=prediction, cause="parameter", effect=0.014[m^3], evidence="drain rate calibration", shared="calibration");
    opening_shift = error_term(binding=prediction, cause="initial_state", effect=-0.013[m^3], evidence="opening volume calibration", shared="calibration");
    rounding = error_term(binding=prediction, cause="approximation", effect=0.002[m^3], evidence="volume reporting resolution");
    discrepancy = error_term(binding=prediction, cause="structural", effect=0.006[m^3], evidence="unmodeled leakage bound");

    # Substitute a benchmark with an incompatible calibration to isolate a conflict.
    reference = reference_band(binding=prediction, center=0.927[m^3], radius=0.001[m^3], basis="archived benchmark integral");
    audit = error_budget(design=margin, terms=[delay, reading, rate_shift, opening_shift, rounding, discrepancy],
        references=[reference], probe="Reconstruct the benchmark clock and drain coefficient independently before comparing means.");
}
