# When will a better solver help?

[All examples](../README.md) · [Installation](../../README.md#install-and-run)

A tank starts at 1 m³ and drains at 1% of its volume per second. The
decision concerns **mean storage over ten seconds**. Four exercises separate
the forward calculation, the solver, the uncertainty and a different
inverse problem. Run each block from the repository root.

## 1. Predict the mean

```sh
file=examples/storage/mean_volume.sci
out=$(mktemp -d)
scicert language simulate "$file" --binding run --output "$out/volume.json"
scicert language simulate "$file" --binding run --replay "$out/volume.json"
```

For the [forward model](mean_volume.sci), integrating `exp(−0.01t)`
gives a ten-second mean of about **0.951626 m³**. The final volume is
only 0.904837 m³. Expect `CONDITIONAL` and `decision true` on both grids. The modeled mean
is below the 1 m³ limit. The drain coefficient still needs independent
field evidence.

## 2. Inspect the numerical method

```sh
for name in scalar coupled insufficient_steps nonlinear; do
  scicert language explain --source "examples/storage/$name.sci"
done
```

The first two designs report `CONDITIONAL_CHOICE` with Euler steps of
0.5 s on the fine grid. The other two report `BLOCKED_METHOD`. These
files declare numerical problems. They have no `simulate` binding.

| Declaration | What to look for |
| --- | --- |
| [Scalar](scalar.sci) | A conditional method choice for one linear balance |
| [Coupled](coupled.sci) | An internal transfer that cancels when the two balances are added |
| [Too few refinements](insufficient_steps.sci) | `NO_ADMISSIBLE_GRID` identifies a state tolerance of 10⁻⁸ that the available grids cannot establish |
| [Nonlinear loss](nonlinear.sci) | `NONLINEAR` identifies the extra factor of storage in the quadratic drain. A linear error argument no longer applies. |

More refinements could help the third case. They cannot change the
mathematical assumptions that fail in the fourth.

## 3. Diagnose an error budget

```sh
for name in separate_errors shared_errors unknown_leakage conflicting_reference; do
  scicert language diagnose "examples/storage/$name.sci"
done
```

All four designs compare mean storage against a proposed **0.952 ± 0.020 m³**
band. Account for the distance from its center and the numerical bound
as well as physical errors. A successful diagnostic command may report
an unresolved result.

| Design | Why it matters |
| --- | --- |
| [Separate errors](separate_errors.sci) | `MISSED_ALLOWANCE` and `OPEN_THRESHOLD`. The six absolute effects already total 0.050 m³ before discretization. |
| [Shared errors](shared_errors.sci) | `NO_FINDINGS` assumes the stated grouping. Combining the clock and calibration effects with opposite signs reduces the proposed contribution to 0.010 m³. This requires evidence of shared causes. |
| [Unknown leakage](unknown_leakage.sci) | `UNIDENTIFIED_EFFECT` flags an unspecified leakage bound. Measure inflow, outflow and inventory independently. |
| [Conflicting reference](conflicting_reference.sci) | `CONFLICTING_REFERENCE` flags the 0.927 ± 0.001 m³ benchmark. Check its time window and drain coefficient. |

**Try a change.** Compare the first two files. Remove one shared cause
in a copy and inspect how much of the error allowance remains. The
[error calculation](../../docs/methods.md#how-much-accuracy-is-enough)
shows the signed sums.

## 4. Fit a withdrawal rate

[Controlled drawdown](drawdown.sci) switches to constant withdrawal
and tests **final** volume. Two constructed gauges respond with opposite
signs to one common datum error.

```sh
file=examples/storage/drawdown.sci
out=$(mktemp -d)
scicert language estimate "$file" --binding fit_set --output "$out/fit.json"
scicert language estimate "$file" --binding fit_set --replay "$out/fit.json"
```

With no return line, `1 − 10r` gives 0.80 m³ at `r = 0.020` m³/s,
above the 0.75 m³ reserve. Returning half the flow gives at least
0.875 m³ throughout the proposed rate range. That conflicts with both
0.80 m³ gauges even allowing 0.015 m³ for noise and datum error.
The baseline returns `RETAINED` with six remaining regions. The
recirculation model returns `EMPTY`. The fit leaves a separate
confirmation observation unused.

**Next** · [See a fit that cannot distinguish the alternatives](../geothermal/README.md).
