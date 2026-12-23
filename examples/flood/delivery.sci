language "1.0";
module hydrology.warning_delivery version "1";

question delivery {
    unknown queue, routing, radio, siren: Quantity<"s">;
    decision ready = queue <= 180[s];
    decision broadcast = queue + routing + radio <= 900[s];
    decision local = queue + routing + siren <= 900[s];
    decision timely = ready and (broadcast or local);
}

investigation warning_service for delivery {
    clock = timeline(epoch="UTC", schedule="issue_calendar", reserve=900[s]);
    survey = frame(axes="east,north", datum="service_area", unit="m");
    district = region(frame=survey, clock=clock, geometry="warning_district", support="population");
    waiting: Quantity<"s"> = source(asset="dispatch_queue", role="fixed", on=district);
    calculation: Quantity<"s"> = source(asset="computation_delay", role="fixed", on=district);
    remote: Quantity<"s"> = source(asset="broadcast_delay", role="fixed", on=district);
    onsite: Quantity<"s"> = source(asset="siren_delay", role="fixed", on=district);
    q = answer(target=queue, value=waiting);
    r = answer(target=routing, value=calculation);
    b = answer(target=radio, value=remote);
    s = answer(target=siren, value=onsite);
    service = requirement(decision=timely, answers=[q, r, b, s]);
    early = allowance(binding=q, center=90[s], tolerance=10[s], shared="clock_offset", sensitivity=5[s]);
    solve_time = allowance(binding=r, center=420[s], tolerance=30[s], shared="clock_offset", sensitivity=-5[s]);
    fast_radio = allowance(binding=b, center=180[s], tolerance=30[s]);
    slow_radio = allowance(binding=b, center=600[s], tolerance=30[s]);
    fast_siren = allowance(binding=s, center=160[s], tolerance=20[s]);
    slow_siren = allowance(binding=s, center=600[s], tolerance=20[s]);
    broadcast_design = allocation(goal=service, components=[early, solve_time, fast_radio, slow_siren], reserve=30[s]);
    local_design = allocation(goal=service, components=[early, solve_time, slow_radio, fast_siren], reserve=30[s]);
    delayed = allocation(goal=service, components=[early, solve_time, slow_radio, slow_siren], reserve=30[s]);
    queue_only = allocation(goal=service, components=[early], reserve=30[s]);
    timing_risk = hazard(components=[early, solve_time], bound=0.01);
    broadcast_risk = hazard(components=[fast_radio, slow_radio], bound=0.02);
    local_risk = hazard(components=[fast_siren, slow_siren], bound=0.015);
    warning = ultimate(goal=service, designs=[broadcast_design, local_design, delayed, queue_only], hazards=[timing_risk, broadcast_risk, local_risk], population="scheduled_warnings", risk=0.03);
}
