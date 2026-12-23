# First study · When does the downstream reservoir fill to 2 m³?

Two reservoirs start empty and drain in sequence. Each outlet flows at
a rate of 0.25 per minute times its current storage. Can we predict the
first time the downstream reservoir holds 2 m³ **within 10 seconds** of
a timer reading?

Use the [installed command](../README.md#install-and-run) from the repository
root. The [model](../examples/balances/routing.sci) and synthetic
[timer](../examples/balances/arrival.csv) are included. The timer
comes from the [analytic solution](../examples/balances/README.md)
for an inflow of 2 m³/min, rounded to 3.845 min with an assigned uncertainty
of ±0.01 min. This example can test the calculation. Field performance
would require independent observations.

## Predict, compare and replay

Run each command separately. The first reads only the model. The second
reconstructs the forecast and compares it with the timer. The third
recomputes the study and checks the full receipt.

```sh
dir=examples/balances
out=$(mktemp -d)
scicert language predict-study "$dir/routing.sci" --output "$out/forecast.json" --summary
scicert language check-study "$dir/routing.sci" --forecast "$out/forecast.json" \
  --data arrival="$dir/arrival.csv" --output "$out/review.json" --summary
scicert language replay-study "$dir/routing.sci" --forecast "$out/forecast.json" \
  --data arrival="$dir/arrival.csv" --receipt "$out/review.json" --summary
```

Expect `status` to read `VERIFIED` for the prediction. The model conserves
water and requests a state error bound of 0.01 m³ and a crossing window
at most 8 seconds wide. The midpoint solver starts with four steps and
can double the count six times. The expected window at 64 steps is
[225, 232.5] seconds. The summary writes these endpoints as fractions
in `first_passage.interval_s`, namely `["225/1", "465/2"]`.

The timer covers [230.1, 231.3] seconds. Even the farthest endpoints
differ by only 6.3 seconds. Expect both `claims.accuracy` and
`claims.arrival_time` in the review summary to read `SUPPORTED`.
Keep both JSON files. The summary rounds some values for display.

## Change only the inflow

Run the two alternatives in a temporary directory. The replacements
below change only inflow. Keep the solver, measurement and tolerance
fixed. The review and replay deliberately return 1 and 3 for the two
outcomes. The loop accepts those codes.

```sh
dir=examples/balances
out=$(mktemp -d)
for name in fast near; do
  if [ "$name" = fast ]; then
    rate=3
    expected=1
  else
    rate=2.1
    expected=3
  fi
  sed "s/inflow: 2 /inflow: $rate /" "$dir/routing.sci" > "$out/$name.sci"
  scicert language predict-study "$out/$name.sci" --output "$out/$name-forecast.json" --summary
  scicert language check-study "$out/$name.sci" --forecast "$out/$name-forecast.json" \
    --data arrival="$dir/arrival.csv" --output "$out/$name-review.json" --summary || test "$?" -eq "$expected"
  scicert language replay-study "$out/$name.sci" --forecast "$out/$name-forecast.json" \
    --data arrival="$dir/arrival.csv" --receipt "$out/$name-review.json" --summary || test "$?" -eq "$expected"
done
```

| File | Source line | Expected crossing (s) | Possible absolute difference (s) | Review and replay status | Exit |
| --- | --- | --- | --- | --- | --- |
| `routing.sci` | `inputs = {inflow: 2 [m^3/min]};` | 225–232.5 | 0–6.3 | `SUPPORTED` | 0 |
| `fast.sci` | `inputs = {inflow: 3 [m^3/min]};` | 172.5–180 | 50.1–58.8 | `REFUTED` | 1 |
| `near.sci` | `inputs = {inflow: 2.1 [m^3/min]};` | 217.5–225 | 5.1–13.8 | `INCONCLUSIVE` | 3 |

In all three cases the numerical claim should remain supported. The
faster inflow predicts an arrival at least 50.1 seconds too early. The
last interval straddles the 10-second tolerance. Try reducing `max_width`
in a fresh copy of `near.sci`. A tighter crossing window might resolve
the comparison. If the solver exhausts its budget, keep that result open.

Replay returns the original scientific outcome, including exits 1 and 3.
Exit 2 indicates a command or input error. If you see
`STUDY_FORECAST_MISMATCH`, pair the edited source with its own forecast.
For a real site, check the inflow record, initial storage and clock
alignment before revising the discharge law.
