# Conservation and measurements

[All examples](../README.md) · [Installation](../../README.md#install-and-run) · [Change the inflow](../../docs/first-study.md)

**When will the downstream reservoir first contain 2 m³?**
Water enters the first of two empty reservoirs at 2 m³/min for eight
minutes. Its outlet feeds the second reservoir. Each discharges
one quarter of its storage per minute. Change the inflow and you can
still solve the equations accurately while missing the timer reading.

## Predict, compare and replay

Run this block from the repository root. It uses the first row below.
To repeat with another model, change both `model` and `data` in the block.

| Model | Data | Quantity checked |
| --- | --- | --- |
| [routing](routing.sci) | [arrival](arrival.csv) | Time to 2 m³ within 10 s |
| [exchange](exchange.sci) | [station](station.csv) | Aquifer volume at four times within 0.1 m³ |
| [reversible](reversible.sci) | [assay](assay.csv) | Product at four times within 0.002 mol |

```sh
dir=examples/balances
model=routing
data=arrival
out=$(mktemp -d)
scicert language predict-study "$dir/$model.sci" --output "$out/forecast.json" --summary
scicert language check-study "$dir/$model.sci" --forecast "$out/forecast.json" \
  --data "$data=$dir/$data.csv" --output "$out/review.json" --summary
scicert language replay-study "$dir/$model.sci" --forecast "$out/forecast.json" \
  --data "$data=$dir/$data.csv" --receipt "$out/review.json" --summary
```

Expect `VERIFIED` for the forecast and `SUPPORTED` for both claims in
each original study. Prediction uses the model alone. The checker
reconstructs the forecast before scoring the CSV. The first number in
each row is time. The uncertainty in the last column is an absolute
bound in the units declared by the source.

Replay checks the original sources, measurements, implementation and
registry against the receipt. It cannot establish when someone first saw
the observations. These synthetic data come from known solutions with
assigned uncertainty. The arrival time is rounded to 3.845 ± 0.01 min.

## Where the prediction comes from

Let `U` and `D` be upstream and downstream storage, `q` the entering
flow and `k` the discharge rate. The only flows are entry, transfer
and discharge. Continuity gives

```text
U' = q − k U         entered' = q
D' = k U − k D       exited'  = k D
U + D + exited = entered
```

The code checks the initial balance and substitutes all four derivatives
into its time derivative. Every coefficient and the constant must vanish.
The two lumped stores have no spatial coordinates. The specified inflow
and the outlet law supply the boundary flows. There is no bed geometry,
backwater, rainfall uncertainty or overbank flow in these equations.

The source asks for at most 0.01 m³ of numerical error and an arrival
bracket at most 8 seconds wide. These are separate accuracy requirements.

| Steps | Timestep (s) | Upper bound on state error (m³), rounded up |
| ---: | ---: | ---: |
| 4 | 120 | 1.238 |
| 8 | 60 | 0.250 |
| 16 | 30 | 0.05654 |
| 32 | 15 | 0.01347 |
| 64 | 7.5 | 0.003287 |

The first crossing is enclosed in **[225, 232.5] seconds**. The observation
interval is [230.1, 231.3] seconds. The largest possible absolute difference
is 6.3 seconds, below the specified 10 seconds. An independent calculation
for this model gives `D(t) = 8 [1 − (1 + t/4) exp(−t/4)]` m³ for time in
minutes. A regression test brackets this function at both reported endpoints.

## Try a different boundary condition

Copy [routing.sci](routing.sci) to a new file. Change `inputs = {inflow: 2 [m^3/min]}`
to `inputs = {inflow: 3 [m^3/min]}`. Repeat the commands with the new
source path and fresh output names. Preserve the old prediction for comparison.

| Change in the source | Numerical check | Comparison |
| --- | --- | --- |
| Original | Verified | Supported within 10 seconds |
| Inflow of 3 m³/min | Verified, crossing in [172.5, 180] seconds | Refuted, minimum discrepancy 50.1 seconds |
| Zero inflow | Continuous upper bound excludes a crossing | Refuted by an observed crossing |
| Remove `- rate * downstream` from the channel equation only | Balance fails | No comparison |
| Limit the bracket to 0.1 seconds | Bound unresolved after 256 steps | No comparison |

A refutation identifies a discrepancy. Even here the data alone cannot
tell whether the inflow, discharge law, initial storage or instrument is
at fault. Reusing a measurement to choose a better rate makes that
measurement calibration data. Reserve fresh observations for validation.

## Author a different study

The same commands accept new systems of 1–12 states of one physical
dimension. Use a bounded time interval, constant parameters and forcings,
one initial condition and one affine first-order equation per state, and
at least one linear invariant involving the observed state. The equations
may couple the states. The study chooses a single target component,
`"euler"` or `"midpoint"`, initial steps and a maximum number of doublings.
The finest mesh has at most 256 steps. Overlarge exact intermediates or
a growth factor outside the supported bound stop the run.

Two observation protocols are available.

* For first passage, specify `first_at_or_above` above the initial state,
  `max_width` and `tolerance` in time units. Supply one `time,uncertainty`
  record with an observed event in the model window.
* For scheduled measurements, list `times` on the initial grid after the
  start and specify `tolerance` in the target units. Supply exactly those
  `time,value,uncertainty` records in increasing order, using the units of
  the declared schema. Measurements and uncertainties are decimal values.
  Uncertainty is an absolute bound. The whole discrepancy interval must
  fit the tolerance at every time. A lower bound above tolerance refutes
  the claim. An overlapping interval leaves it inconclusive.

## Measure at fixed times

For [exchange](exchange.sci), the surface starts at 8 m³ and the aquifer
at 2 m³. A constant 1 m³/s enters the surface. Adding both stores and
subtracting cumulative input should always give 10 m³. For time `t` in
seconds, aquifer volume is `6 + t − 4 exp(−t/4)` m³. At four seconds
this is about 8.52848 m³. Compare it with 8.528 ± 0.02 m³ in the
[station record](station.csv).

For the [reversible reaction](reversible.sci), the reactant and product
sum to one mole. With turnover `k`, the exact product is
`(2/3)(1 − exp(−3kt))` mol. At 4 s with `k = 0.125/s` this gives about
0.517913 mol. Compare the [assay](assay.csv) at all four times.

**Try a change.** Double the turnover to 0.25/s. The mass balance still
holds, but all four product readings contradict the faster reaction.
A conservation check cannot identify a reaction rate on its own.

## What bounds the error

In reference units the equations are `y′ = Ay + b`. For an invariant
`c + Cy = 0`, the sufficient test is `c + Cy₀ = 0`, `CA = 0` and `Cb = 0`.
Failure of this test leaves the claimed invariant uncertified.

For step size `h` and order `m` (1 or 2), set `f = Ayₙ + b`. The continuous
Euler or midpoint polynomial `p` has residual
`p′(s) − A p(s) − b = −sᵐ Aᵐ f / m!`. Integrating the residual in the
linear error equation yields the following enclosure for the entire step.

```text
E₀ = 0
Eₙ₊₁ = (Eₙ + ‖Aᵐ f‖ h^(m+1)/(m+1)!) / (1 − h μ)
```

Choose the smaller logarithmic matrix norm from the induced 1 and infinity
norms, and use its corresponding vector norm throughout. For each column
(or row) sum the signed diagonal and absolute off-diagonal entries, then
take the maximum. Clamp the chosen value at zero to obtain μ. For `h μ < 1`,
`exp(s μ) ≤ 1/(1 − h μ)` for all `0 ≤ s ≤ h`. Either norm bounds each
component. Arithmetic in this check is rational.

To rule out an earlier crossing, bound the step polynomial above by the
maximum of `p(0)`, `p(0) + h p′(0)/2` and `p(h)`, its quadratic Bernstein
control values, then add the error enclosure. The first step that could
reach the level supplies the lower time limit. The first endpoint whose
lower bound reaches it supplies the upper limit by continuity. A possible
interior peak can keep the result unresolved even when the endpoints
are below threshold. This avoids assuming monotonicity.

These are host computations conditional on exact inputs and the written
ODE. They do not prove positivity, field applicability or operational lead
time. The CLI exits with 0 for verified predictions and supported reviews,
1 for balance failure or refutation, 2 for invalid input or failed replay,
and 3 for an inconclusive comparison, unresolved budget or prediction
without a crossing. Inspect the status for the specific decision.
