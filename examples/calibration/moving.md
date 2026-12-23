# Predict tracer concentration in a moving reach

[Calibration examples](README.md) · [All examples](../README.md)

[The complete study](moving.sci) fits a constant flow speed to a sensor
reading at one second and predicts the mean concentration over the
upstream half at two seconds. All inputs are in the source. From the
repository root, choose a fresh receipt path.

```sh
out=$(mktemp -d)
file=examples/calibration/moving.sci
scicert language study "$file" --output "$out/reach.json"
scicert language study "$file" --receipt "$out/reach.json"
```

## Physical model

The initial reach is four metres long with area 1 m². The left end moves
at 0.25 m/s and the right at 0.5 m/s. Fluid passes through both moving
boundaries. Initially the upstream half has no tracer and the downstream
half contains 0.5 kg/m³. The inlet supplies 1 kg/m³ for one second and
then 2 kg/m³ for one second. The outflow carries the interior concentration.

The scalar conservation equation is `∂c/∂t = −∂(u c)/∂x`. The fluid speed
`u` is constant and the tracer is passive. The model omits dispersion,
reaction, lateral inflow and variation across the section. The operator
`reach.mean` measures a volume average over moving cells. A point sensor
would require a different operator.

For `u = 1 m/s` the speed relative to the inlet is 0.75 m/s. At one
second the entered mass of 0.75 kg lies in the first 2.125 m³, giving
6/17 kg/m³. Only this velocity among the three choices agrees with
0.353 ± 0.005 kg/m³. At two seconds the entered mass is 2.25 kg, all in
the first 2.25 m³. The exact mean there is 1 kg/m³. The outlet has
exported 0.5 kg of the original tracer. The remaining mass in the full
reach is 1 + 2.25 − 0.5 = 2.75 kg.

## Verification

For area `A`, mesh face speed `v` and time step `Δt`, the mass crossing
a face is `F = A Δt (u − v) c_upwind`. The sign of the relative speed
determines the upwind side. A cell gains its left flux and loses its
right flux, with each internal flux shared between neighbours. Dividing
the updated mass by the **new** volume gives the next concentration.
Every step checks the following conditions with exact rational arithmetic.

- All cells retain positive width. The change in each width equals
  `Δt (v_right − v_left)`, which preserves a uniform concentration.
- The summed outward swept volume of a cell cannot exceed its old volume.
  This Courant condition keeps the updated inventory nonnegative.
- Total mass equals initial mass plus inflow minus outflow.

Conservation alone cannot detect numerical spreading of a front. A
second calculation constructs the exact weak solution in the coordinate
`y = x − u t`, measuring time from the start and distance from the initial
inlet. The initial segments occupy positive `y`. Inlet concentrations
occupy negative `y` in reverse chronological order. Integrating across
every jump inside each cell gives the spatial mean absolute error at
every update. Integrating over the sampler and the swept outlet gives
independent references for the reported quantities.

The numerical concentration stays constant inside each moving cell
between updates. At step `n` let `E` be the measured spatial mean absolute
error, `L` the reach length, `V` the sum of absolute jumps of the reference
profile and `a = u − v` the relative speeds of the faces. Define

```text
sweep  = Δt (max(0, max a) − min(0, min a))
growth = max(1, max over cells of (new width / new L) / (old width / old L))
bound  = growth (E + V sweep / L)
```

For a fixed fraction inside a cell, the reference value can change
only when its trajectory crosses a jump. For each jump the initial
positions that could cross it occupy length at most `sweep`. Summing
over jumps bounds the extra integrated error by `V sweep`. The
normalized cell widths are ratios of positive affine functions of time,
so their maximum growth is attained at a step endpoint. This gives the
stated bound throughout the step. The final checkpoint is checked
separately. The bound is on the **spatial mean** of the absolute error.
Pointwise errors at sharp fronts may be much larger.

| Cells | Steps | All-time bound at 1 m/s, kg/m³ | Predicted second mean, kg/m³ |
| ---: | ---: | ---: | ---: |
| 8 | 8 | 0.30873 | 0.97720 |
| 8 | 16 | 0.28655 | 0.96478 |
| 16 | 16 | 0.20933 | 0.99322 |
| 16 | 32 | 0.20088 | 0.98813 |
| 32 | 32 | 0.14962 | 0.99892 |

Shortening the time step alone can worsen the sampled prediction.
Each refinement first doubles the time steps and then the cells. Every
candidate on the finest grid must meet `max_mean_error` before fitting
or confirmation. Fitting uses the exact characteristic averages. For
each retained velocity the confirmation interval is centred on the
finite-volume value and widened by its absolute error against that
reference. The claim charges the width from centre to endpoint to
`enclosure` and the distance from centre to the corrected reading to
`discrepancy`. The instrument errors have their own allocations.

## Change the inputs

- Set `refinements` to 0. The coarse grid misses the error budget and
  blocks confirmation. Changing only the later reading to 1.4 kg/m³ in
  the original study instead refutes agreement without altering the fit.
- Change `motion` to `{left: 0.25 [m/s], interior: [0.375 [m/s]], right: 0.5 [m/s]}`
  to specify the same affine motion explicitly. Other interior speeds
  deform the mesh. Speeds interpolate between initially equally spaced
  knots. The sampler follows its labelled mesh faces through this motion.
- The initial concentrations apply on equal lengths and the inlet history
  on equal durations. Either end can be the inlet. Supply `"outflow"`
  at the other end. Both end velocities relative to the fluid must be
  consistent with this choice. Interior faces may overtake the fluid.
- Align initial segments, motion knots and sampler edges with the base
  cells. Align inlet changes and observations with the base time grid.
  Observe `mean` in kg/m³, or `mass` and cumulative `exported` in kg.

The study uses synthetic observations. It exercises host arithmetic
and calibration rules. Independent measurements, justification of the
transport law and a kernel proof of this solver remain separate work.
