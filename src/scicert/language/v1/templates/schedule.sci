language "1.0";
module templates.schedule version "1";

# One machine, two uninterrupted jobs, common release at hour zero.
# Take durations and directional setup times from the same job calendar.
input hours_a: Integer;
input hours_b: Integer;
input setup_ab: Integer;
input setup_ba: Integer;
input deadline: Integer;

question allocation {
    unknown start_a, start_b, incumbent: Integer;
    assume calendar = hours_a > 0 and hours_b > 0 and setup_ab >= 0 and setup_ba >= 0;
    constraint release = start_a >= 0 and start_b >= 0;
    constraint serial = start_a + hours_a + setup_ab <= start_b
        or start_b + hours_b + setup_ba <= start_a;
    minimize finish = max([start_a + hours_a, start_b + hours_b]);
    decision on_time = release and serial and finish <= deadline;

    # The lower bound needs a proof before it can justify pruning.
    evidence room via deduction given calendar, release, serial =
        hours_a + hours_b + min([setup_ab, setup_ba]) <= deadline;
    revision prune using room = not room;
    progress shorter for finish = on_time and finish < incumbent;
}
