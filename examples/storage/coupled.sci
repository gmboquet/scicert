language "1.0";
module hydrology.methods.coupled version "1";

# Does the mean volume in reservoir X over the next ten seconds stay within the limit?
question storage_limit {
    unknown mean_storage: Quantity<"m^3">;
    decision within_limit = mean_storage <= 2[m^3];
}

investigation storage_method for storage_limit {
    clock = timeline(epoch="UTC", schedule="ten_second_window", reserve=0[s]);
    survey = frame(axes="east,north", datum="district", unit="m");
    basin = region(frame=survey, clock=clock, geometry="linked_reservoirs", support="catchment");

    # Point bounds describe the proposed inputs. The named originals still need evidence.
    x0: Quantity<"m^3"> = source(asset="opening_x", role="initial", on=basin, lower=1[m^3], upper=1[m^3]);
    y0: Quantity<"m^3"> = source(asset="opening_y", role="initial", on=basin, lower=0[m^3], upper=0[m^3]);
    k: Quantity<"1/s"> = source(asset="exchange_rate", role="fixed", on=basin, lower=0.01[1/s], upper=0.01[1/s]);
    d: Quantity<"1/s"> = source(asset="loss_rate", role="fixed", on=basin, lower=0.001[1/s], upper=0.001[1/s]);

    x = stock(initial=x0);
    y = stock(initial=y0);
    exchange = law(value=k * (x - y));
    loss_x = law(value=d * x);
    loss_y = law(value=d * y);
    admissible = guard(test=x >= 0[m^3] and y >= 0[m^3]);
    budget_x = balance(field=x, rate=-exchange - loss_x);
    budget_y = balance(field=y, rate=exchange - loss_y);
    # Exchange is internal and cancels when the two balances are added.
    exterior = boundary(on=basin, part="lumped", family="ledger", value=-loss_x - loss_y);

    integrator = method(space="lumped", time="automatic", step=1[s], levels=6, tolerance=1/100, horizon=10[s], work=100000);
    path = solve(equations=[budget_x, budget_y], boundaries=[exterior], guards=[admissible], method=integrator, iterations=1);
    average = summary(solution=path, value=x, mode="mean", window=10[s]);
    prediction = answer(target=mean_storage, value=average);
    goal = requirement(decision=within_limit, answers=[prediction]);
    band = allowance(binding=prediction, center=1[m^3], tolerance=0.2[m^3]);
    margin = allocation(goal=goal, components=[band], reserve=0.05[m^3]);
}
