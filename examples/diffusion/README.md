# Is the mesh good enough to validate a prediction?

[All examples](../README.md) · [Installation](../../README.md#install-and-run) · [Derivation and assumptions](../../docs/diffusion-validation.md)

A diffusion equation drives two coupled reservoirs. At time 1, can we
support a **mean absolute error of at most 0.20** for the downstream
state? The prediction must first meet a numerical allowance of 0.01.

Run the [Python example](validation.py) from the repository root. It
uses SciCert's numerical and statistical APIs. The calculation needs
no external data or proof compiler.

```sh
python examples/diffusion/validation.py
```

## Read the output in order

1. **Discretization.** `packet` builds a piecewise linear trial and
   an equilibrated flux. Refining from two to eight triangles reduces
   the squared residual from 5/36 to 1/16. The finer result alone still
   gives a downstream error radius of about 0.05285. It misses the
   numerical allowance.
2. **Propagation.** `diffusion` intersects the mesh bounds with an
   independent spectral bound for this same problem. `downstream` then
   encloses the coupled response in approximately [0.034634, 0.050253].
   Its midpoint meets the 0.01 allowance.
3. **Decision.** `assess` adds the numerical allowance once to a
   sampling radius of 0.125. The following constructed controls use
   that combined radius of 0.135.

| Shift in readings | Mean loss interval, rounded | Decision |
| ---: | ---: | --- |
| 0 | [0, 0.167557] | `SUPPORTED` |
| 0.15 | [0.047557, 0.317557] | `INCONCLUSIVE` |
| 0.40 | [0.297557, 0.567557] | `REFUTED` |

## Break the independence assumption

Read `dependence_check`. For this prediction and independent fair
binary readings, exact enumeration gives a **0.0996%** chance of
missing the true mean. Copy one random reading into 128 rows and
that chance becomes **100%**. The row count no longer measures the number of independent
experimental units.

**Try a change.** In a copy, add a 0.10 shift to the loop in `report`.
Predict which side of 0.20 each interval endpoint falls on. Keep the
numerical allowance fixed. Use the [regression cases](../../tests/test_diffusion_validation.py)
to see why the checker also rejects an unbalanced flux and an unjustified
error bound.

## What is proved?

The [worked Lean file](../../src/scicert/proofs/Examples/DiffusionValidation.lean)
proves the coarse mesh enclosure and gives conditional results for
coupling and statistical coverage. The refined mesh, spectral calculation
and Taylor propagation run in Python. The statistical guarantee assumes
bounded independent losses with a common mean and uniform numerical
accuracy. The synthetic readings do not establish field performance.

[Proof dependencies and build command](../../docs/building.md#check-formal-claims) ·
[Full equations and scope of each theorem](../../docs/diffusion-validation.md#what-the-proofs-cover)
