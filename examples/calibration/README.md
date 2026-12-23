# Fit a model and test a second reading

[All examples](../README.md) · [Installation](../../README.md#install-and-run)

A fit tells us which parameter choices could explain a reading. What
can those choices predict at a different time? Each source contains the
equations, sensor calibration, proposed parameter values, fit reading
and confirmation reading. Their roles are separate, but both readings
are visible in the file. These examples use constructed measurements.

## Run and replay

Run this block from the repository root. Set `name` to any row below.

```sh
name=transfer
file="examples/calibration/$name.sci"
out=$(mktemp -d)
scicert language study "$file" --output "$out/$name.json"
scicert language study "$file" --receipt "$out/$name.json"
```

| Study | Fit using | Check against |
| --- | --- | --- |
| [transfer](transfer.sci) | Upper tank at 1 s | Lower tank at 2 s, minimum 0.5 m³ |
| [renamed_transfer](renamed_transfer.sci) | The same reading with different state names and units | The same lower volume |
| [thermal](thermal.sci) | Hot body at 1 s | Cold body at 2 s, minimum 321 K and agreement within 1.5 K |
| [moving](moving.sci) | Tracer mean at 1 s | Upstream half of a moving reach at 2 s |

The four original studies each report `SUPPORTED`. Look for the fit
results and prediction interval below the first line. In the moving
reach, `UNRESOLVED` on a coarse mesh shows why refinement was necessary.
The thermal study also explains why a theorem about tank volumes does
not apply to temperatures. Its numerical assessment has a separate scope.

## Check the tank calculation by hand

With 1 m³ initially in the upper tank and a quadratic outflow, its
volume in cubic metres is `1/(1 + kt)`. At one second the gauge reads
0.50 ± 0.01 m³. Of the three candidates 0.8, 1.0 and 1.2 per second,
only **1.0** fits. At two seconds the lower tank holds **2/3 m³**,
above the 0.5 m³ minimum.

Compare the two transfer programs. The second uses 1,000,000 cm³,
an alias for the rate and a different multiplication order. Compare
the physical predictions. Both report approximately **0.665838 to
0.667514 m³** and match the analytic tank theorem's assumptions. The
source bytes differ, so keep separate receipts. Neither command produces
a kernel proof.

## Follow the moving boundary

In the [tracer study](moving.sci), a speed of 1 m/s predicts 6/17 kg/m³
at one second. The exact mean at two seconds is **1 kg/m³**. The
finest grid predicts about 0.99892 kg/m³. The [mass balance and refinement
table](moving.md) explain why a smaller time step alone can worsen a
prediction even when total mass is conserved.

## Fit heat transfer and test a separate reading

Two insulated bodies start at 400 K and 300 K. Each has a heat capacity
of 1 J/K. The only flux is across their common contact. If the temperature
difference is Δ, the assumed flux in watts is `G Δ (1 + Δ / (100 K))`.
Equal and opposite rates preserve the initial 700 J. The program
declares this invariant separately from the two evolution equations.

The hot reading at one second constrains G to a subset of the initial
0.08–0.12 W/K range. Eight parameter intervals survive. Six have a
midpoint that satisfies the fit. The other two still contribute to the
prediction. The cold reading at two seconds has no role in fitting.

For the synthetic reference with G = 0.1 W/K, subtraction of the
two rate equations gives `dΔ/dt = −0.2 Δ (1 + Δ/100)` in kelvin and
seconds. Separation gives `Δ(t) = 100 / (2 exp(0.2 t) − 1)`. The mean
stays at 350 K. The exact model therefore gives a cold temperature
of approximately 324.794 K at two seconds. SciCert encloses it in
324.30–325.29 K. The probe reads 324.79 ± 0.20 K.

Change only `324.79 [K]` to `327.20 [K]` and run again with a new
receipt. The fitted inputs and prediction stay fixed. The minimum of
321 K becomes inconclusive because the discrepancy exceeds the assigned
budget. The 1.5 K agreement requirement is refuted. Even the top of
the prediction lies more than 1.5 K below the lowest plausible reading.

For a verification failure, reverse the sign of `heat` in the equation
for `dt(cold)`. The derivative of the total energy no longer cancels.
The checker reports `STUDY_CONSERVATION` at the inventory equation.
These synthetic readings test the implementation. Validation of the
contact law would require independently obtained measurements.
