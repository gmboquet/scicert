# Change log

## 0.2.0b2 · Contributor preview

### Reproducing a calculation

- Git preserves LF line endings for inputs whose exact bytes enter a
  receipt. The optional Lean project pins its public dependencies.
- The verifier uses cryptography 51.0.1. Keep earlier environments and
  receipts together when comparing results across builds.

### Worked comparisons

- Explore [eight sets of examples](examples/README.md) organized by scientific
  question. Run the commands from the repository root. Each guide explains
  the expected result and a change that can challenge it.
- Trace a Poisson problem through finite-element error estimates, two coupled
  reservoirs and [conditional statistical validation](docs/diffusion-validation.md).
- Compare two [flood warning revisions](docs/revising-a-model.md) and see
  how a change can separate predictions without changing the decision.

### Checking scientific results

- Check both local flux updates and total mass in a periodic two-cell
  system. Verify means and seasonal amplitudes using observation counts.
- Compare paired losses with an exact blockwise sign-flip test. Keep
  shared calibration offsets and training errors coupled across forecasts
  when bounding mean absolute error.
- Integrate a piecewise linear profile over a common measurement interval
  and calculate trend weights at uneven observation times.
- Refine a triangular mesh, transfer material properties and solve small
  diffusion problems with homogeneous boundary conditions. Check a
  mixed-boundary Poisson output against an independent spectral enclosure.
- Bound the residual of a Taylor approximation for coupled affine systems
  and propagate initial and forcing uncertainty to the final state.
- Check candidate equation records against GeoLean source inventories.
  External review metadata grants no local proof or certificate.

See [Python examples and assumptions](docs/api.md#reusable-checks-on-scientific-inputs)
and the [scientific tests](tests/).

### Language and studies

- Express units, physical frames, measurement support, uncertainty and
  applicability conditions in reusable scientific declarations.
- Specify instantaneous or interval-averaged measurements, reporting
  delays, missing observations and information available at prediction time.
- Use ordered scans, tensor inputs, weighted operations, parameter
  estimation and rival model comparisons in scientific programs.
- Inspect refinement, numerical error and the effect of a source edit on
  downstream results. Save receipts for replay.

The [reservoir study](docs/first-study.md) demonstrates supported, refuted
and inconclusive timing claims. It uses a constructed observation. See
[known limitations](docs/known-limitations.md) for the scope of this beta.
