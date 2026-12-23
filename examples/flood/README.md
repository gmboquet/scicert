# Does the warning change if the gauge changes?

[All examples](../README.md) · [Installation](../../README.md#install-and-run) · [Revision and RSI](../../docs/revising-a-model.md)

A high gauge reading could reflect less infiltration or a different
instrument response. Start with two constructed weather paths and a
fixed warning rule. All commands run from the repository root.

## Separate the policy from delivery

```sh
scicert language check examples/flood/warning.sci
scicert language check examples/flood/delivery.sci
```

[Warning policy](warning.sci) asks whether the event probability reaches
an action threshold. [Delivery](delivery.sci) asks whether the queue
takes at most 180 s and at least one route can deliver within 900 s.
These are separate designs. Neither command issues a forecast.

## Issue a scenario forecast

```sh
dir=examples/flood
out=$(mktemp -d)
scicert language simulate "$dir/forecast.sci" --dependency "$dir/flow_library.sci" \
  --binding run --output "$out/forecast.json"
```

The [forecast](forecast.sci) uses a [linear reservoir law](flow_library.sci).
Add the storage equations to check that internal exchanges cancel.
Track the event at **2.5 m³/s** of hourly mean discharge. Only the wetter path crosses. Its weight gives
`chance = 2/5`, above `policy = 7/20`. The forecast reports `CONDITIONAL`
and `decision true` on all three grids. The decision is shared across
the weather paths. It does not mean both paths flooded.

A warning and adequate lead time are separate outcomes. An
event at the first hourly endpoint would leave only 3,480 s after the
120 s delivery delay.

## Compare one change at a time

The [paired comparisons](revisions.sci) include their own baseline.
Both use the same weather and flow library. No observed gauge result
selects a winner.

```sh
dir=examples/flood
out=$(mktemp -d)
for change in trial instrument_trial; do
  scicert language cycle "$dir/revisions.sci" --dependency "$dir/flow_library.sci" \
    --binding "$change" --output "$out/$change.json"
done
scicert language cycle "$dir/revisions.sci" --dependency "$dir/flow_library.sci" \
  --binding trial --replay "$out/trial.json"
```

| Binding | Change | Result | What could discriminate? |
| --- | --- | --- | --- |
| `trial` | Square the unsaturated fraction in the infiltration law | `OPEN` | A storm with intermediate soil saturation and tighter runoff bounds |
| `instrument_trial` | Apply a quadratic gauge response | `CONTRAST` | An independent calibration at high flow |

Both arms of each comparison issue the same warning. The second
comparison separates predicted readings. It does not establish which
gauge model is right. Inspect `diagnosis` and `adopted` in each receipt.

**Try a change.** At half saturation, compare the uptake fractions 1/2
and 1/4. Repeat at zero and full saturation. Which initial state could
distinguish the laws? To test an improved rule for choosing the next
measurement, [compare the procedures on fresh questions](../../docs/revising-a-model.md#does-the-editing-procedure-improve).
