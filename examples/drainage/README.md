# What does the gauge measure?

[All examples](../README.md) · [Installation](../../README.md#install-and-run)

Two outlets can share a discharge law while keeping different limits,
calibrations and reporting windows. These files **describe proposed
investigations**. They contain no completed forecast or field readings.
Use `check` to resolve the imports and inspect the declarations.

## Check the designs

Run from the repository root. Each `--dependency` names the source that
supplies a library. The libraries are inputs to the studies.

```sh
dir=examples/drainage
for name in canal marsh instant average; do
  scicert language check "$dir/$name.sci" --dependency "$dir/drainage_library.sci"
done
scicert language check "$dir/outlets.sci" --dependency "$dir/gates.sci"
```

Look for `TYPED_QUESTIONS` and the unknowns. Add `--json` to a check
to see `execution_established`. The declarations can be consistent even
when the proposed error margin is too small to support a decision.

## Compare two receiving waters

[Canal](canal.sci) and [marsh](marsh.sci) reuse the
[discharge law and instruments](drainage_library.sci). To see what
their proposed allowances buy, add the center, tolerance and reserve.
All values below are in m³/s.

| Outlet | Proposed upper value | Limit | Implication |
| --- | ---: | ---: | --- |
| Canal | 2.20 + 0.10 + 0.05 = 2.35 | 2.40 | The proposal leaves 0.05 of headroom. |
| Marsh | 0.58 + 0.05 + 0.01 = 0.64 | 0.60 | The proposal cannot establish compliance. |

The marsh calculation does not demonstrate flooding. A tighter forecast
or independent bound could still settle the question.

## Change what the sensor reports

The [instantaneous reading](instant.sci) samples the canal at the end of
a window. The [marsh instrument](average.sci) transforms each interval
before averaging. The location and limit also change between files.

To isolate the instrument, use the same hypothetical flows 0.2, 0.6
and 1.0 m³/s for 15, 30 and 15 minutes. The mean flow is **0.60**.
A quadratic gauge with scale 1 m³/s gives a mean reading of **0.44**.
Applying the rating curve once to the mean would give **0.36**.
[Work through the weights](../../docs/methods.md#a-gauge-that-changes-the-answer).

**Try a change.** In [two outlets](outlets.sci), trace each call to
the [gate library](gates.sci). Compare the north limit of 2.4 m³/s
over an hour with the south limit of 0.8 m³/s over half an hour.
Would a short surge affect both reported means equally?

**Next** · [Compare an instrument change with a process change](../flood/README.md).
