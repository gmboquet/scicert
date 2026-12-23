# Can heat delivery distinguish two permeability laws?

[All examples](../README.md) · [Installation](../../README.md#install-and-run)

A well pair must supply at least **750 MJ in one hour** while meeting
pressure, temperature and displacement limits. The example couples
flow, heat and mechanical response. Can a successful hour of operation
also identify the law governing permeability?

## Inspect the design and simulate equilibrium

Run from the repository root. The [design](design.sci) names the
quantities to assess. The [forecast](forecast.sci) supplies a constructed
equilibrium with a stress-dependent permeability.

```sh
dir=examples/geothermal
scicert language check "$dir/design.sci"
out=$(mktemp -d)
scicert language simulate "$dir/forecast.sci" --binding run --output "$out/hour.json"
```

Check the energy independently. With 1 kg/s, heat capacity
4,200 J/(kg K), temperature 350 K and a 300 K datum, gross thermal
power is **210 kW**. Multiplying by 3,600 s gives **756 MJ**.
The injected fluid carries the same heat in this equilibrium. Gross
delivery alone cannot establish net heat extraction.

The simulation reports `CONDITIONAL` and `decision true` on three grids.
Read the pairs of labels in the output as follows. The CLI uses SI
units, so the table converts pressure and energy for readability.

| Labels | Quantity | Prediction | Requirement |
| --- | --- | ---: | ---: |
| `a`, `b` | Peak pressure | 2 MPa | ≤ 2.1 MPa |
| `c`, `d` | Lowest temperature | 350 K | ≥ 340 K |
| `e`, `f` | Displacement | 0 m | ≤ 0.001 m |
| `g`, `h` | Delivered energy | 756 MJ | ≥ 750 MJ |

A single failed operating condition can invalidate the decision. The
model also tracks energy delivered before the first possible violation.

## Fit and compare

```sh
dir=examples/geothermal
out=$(mktemp -d)
scicert language estimate "$dir/stress.sci" --binding fit_set --output "$out/fit.json"
scicert language cycle "$dir/revision.sci" --binding trial --output "$out/pair.json"
```

The [fit](stress.sci) varies stress sensitivity and considers a constant
rival. The [revision](revision.sci) starts with constant permeability
and proposes a stress-dependent alternative. Both ask what can be
learned at the same operating point.

Effective stress is `5 − 0.5 × 2 = 4` MPa, exactly the reference value.
The exponential factor is one at every proposed sensitivity. Even a
perfect thermometer cannot identify the sensitivity at that point.
Both models return `RETAINED` in the fit. The comparison returns
`INDISTINGUISHABLE` with the same 350 K reading and operating decision
under both laws.

**Try a different experiment.** Vary effective stress while controlling
viscosity. Measure pressure drop and flow together. A change in their
ratio beyond the combined error bounds could challenge a constant law.

**Compare** · [A drawdown experiment that separates two laws](../storage/README.md#4-fit-a-withdrawal-rate).
