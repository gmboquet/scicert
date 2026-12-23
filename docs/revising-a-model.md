# Revising a model when the answer is unknown

[Flood examples](../examples/flood/README.md) · [All examples](../examples/README.md)

Suppose a warning must reach the outlet at least one hour before a flood.
A high reading might mean that less rain infiltrated the soil. It might
also reflect a gauge whose response grows more rapidly at high discharge.
A good change to the model depends on which explanation the available
evidence can distinguish.

The [warning scenario](../examples/flood/revisions.sci) and its
[flow library](../examples/flood/flow_library.sci) use
constructed weather paths, clock settings and error assumptions. They
let you investigate the consequences of each explanation without seeing a
later gauge result.

## Compare two changes

Let `u` be available uptake and `s` the fraction of the soil that is
saturated. The initial infiltration rate is `u(1 − s)`. The first
revision uses `u(1 − s)²`. At half saturation, the rates are `u/2` and
`u/4`. The revised rate leaves an extra `u/4` for surface flow at that
instant. At zero or full saturation the two rates agree. Those extremes
alone cannot identify which rule is better.

The second revision keeps the process equations and changes the gauge
response. It asks whether a different calibration alters the comparison
with the same predicted hourly flow. Check the response domain and
observation interval before comparing the readings. A nonlinear response
applied to a mean can differ from the mean of individually transformed
readings.

From the repository root, run the two declared comparisons and replay the
first. Both read the same source and library.

```sh
dir=examples/flood
out=$(mktemp -d)
scicert language cycle "$dir/revisions.sci" --dependency "$dir/flow_library.sci" \
  --binding trial --output "$out/process.json"
scicert language cycle "$dir/revisions.sci" --dependency "$dir/flow_library.sci" \
  --binding instrument_trial --output "$out/gauge.json"
scicert language cycle "$dir/revisions.sci" --dependency "$dir/flow_library.sci" \
  --binding trial --replay "$out/process.json"
```

The declaration `revise` changes the value at `infiltration`. The
declaration `remeasure` changes the sensor at `matchup`. For each
comparison, inspect `edit`, `arms`, `cost`, `diagnosis` and `rollback`.
Look for changes in the predicted action and in the proposed observable.
Keep the old version and the original record, including any refused arm.

* `CONTRAST` identifies a distinction under the declared scenario.
  It leaves the choice between explanations open.
* `INDISTINGUISHABLE` means this comparison has no separation. Seek
  intermediate saturation, a separately calibrated high-flow reading
  or a different viewing window.
* `OPEN` means the comparison has unresolved requirements. Read the
  diagnosis before expanding the search or requesting another measurement.

The infiltration trial returns `OPEN`. The instrument trial returns
`CONTRAST`. Both arms of both trials issue a warning. Exit 0 means that
the comparison ran. Check `status` and `diagnosis` to learn what it found.
Both records have `authority.improvement` set to false.

The scenario retains `adopted` as null. It supplies no independent gauge
test. Replaying it cannot establish whether the warning would have been
correct.

## Locate a discrepancy

| Candidate cause | Discriminating comparison | What to keep fixed |
| --- | --- | --- |
| Numerical truncation | Refine the step and compare an enclosure or independent calculation with the original allowance. | Physical equations, inputs, event definition |
| Approximation assumption | Replace the lumped outlet approximation for a regime with a known sub-hour pulse. | Inflow volume and the gauge support |
| Observation uncertainty | Compare with a separately calibrated reading on the same averaging interval. | Trajectory, units and datum |
| Parameter uncertainty | Propagate the admissible range of uptake through the same forecast. | Fit window, observation law and solver |
| Structural discrepancy | Compare infiltration laws on storms spanning intermediate saturation. | Available information, fitted parameter protocol and measurement method |

An error can have several causes. Record which comparisons were possible,
which were prevented by missing inputs and what would distinguish the
remaining alternatives. Never pay for unexplained disagreement by silently
enlarging a tolerance.

## Does the editing procedure improve?

Freeze the original and revised procedures before selecting independent
problems. A procedure includes the rule for proposing an edit, information
it may read, stopping conditions and what it does when evidence is weak.
Record the original trigger, expected change, contrary outcome and cost.
A person and an automated author need the same visibility and accounting.

Reserve unfamiliar problems and observations outside the editing history.
Give each procedure matched information, work, memory, time and observation
budgets. Retain all attempts, including failures, abandoned revisions,
refusals and unresolved decisions. Count source edits, additional inputs,
reviewer interventions and time spent interpreting diagnostics. Compare
both decision quality and author effort. A smaller error on the problem
that motivated an edit can arise from fitting that problem alone.

Where a direct score is unavailable, state in advance which independent
observations or physical constraints would reject an explanation. If
nothing accessible can separate the alternatives, report that limit.
Only a separate prospective comparison can support a claim of improvement
on new problems.
