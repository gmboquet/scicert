# SciCert examples

**Start with the [reservoir study](balances/README.md).** Predict when
the downstream tank will hold 2 m³, compare with a timer, then change
the inflow. All three versions solve the equations accurately. Only one
clearly agrees with the timer.

[Install SciCert](../README.md#install-and-run) from a checkout or the source
archive. Keep the environment active and run each shell block **from the
repository root**, where `pyproject.toml` lives. The wheel supplies the verifier.
The source tree supplies these examples and the data. After installation,
the calculations below run offline with the supplied inputs.

## Choose a question

| Question | Start here | What you get |
| --- | --- | --- |
| What does a short SciCert program return? | [Exact arithmetic](basics/README.md) | A sample variance, a complex amplitude and a separate probability claim to inspect |
| Can a numerically accurate solution disagree with a sensor? | [Conservation and measurements](balances/README.md) | A prediction, a CSV comparison and a replay |
| Which parameters agree with one reading and predict another? | [Calibration](calibration/README.md) | Heat transfer, nonlinear drainage and a tracer on a moving mesh |
| Does the instrument measure the quantity in the decision? | [Drainage and gauges](drainage/README.md) | Outlet designs, shared laws and sampling windows to inspect |
| Will a smaller time step settle the decision? | [Storage and uncertainty](storage/README.md) | A forward calculation, method diagnostics, error bounds and a fitted withdrawal rate |
| Should we revise the physics or the gauge? | [Flood warnings](flood/README.md) | Two proposed revisions, their predictions and the evidence still needed |
| Can heat delivery distinguish permeability laws? | [Geothermal production](geothermal/README.md) | A coupled simulation, a fit and a comparison at equilibrium |
| Is the mesh accurate enough to validate a prediction? | [Diffusion and statistics](diffusion/README.md) | A Python calculation, Lean theorems and a sampling assumption that fails |

## How to read a result

- **Inspect a design.** `check`, `explain` and `diagnose` can expose a
  missing premise or an unsuitable method before there is a forecast.
  A successful command can still report an unresolved scientific question.
- **Calculate and compare.** A `.sci` file names its inputs and operations.
  `--dependency` supplies an imported library, `--binding` selects one
  operation and `--data` associates a source name with a CSV. The guides
  give the exact combinations. Keep the original sources, data and JSON
  receipts together for replay.
- **Challenge a conclusion.** Change one assumption in a copy. Predict
  the effect before running it, then compare the result with the guide.
  Keep tolerances fixed. An inconclusive comparison tells you what
  information or accuracy is missing.

Each `mktemp -d` creates a fresh directory. Use `echo "$out"` in the
same shell to find its files. Replays read the full receipt. A printed
summary alone cannot reproduce a calculation.

The readings are constructed. Agreement here checks the example under its
assumptions. Evidence of improvement requires a separate comparison on
fresh problems with matched resources and independent observations.

[Contribute an example](../CONTRIBUTING.md#contribute-an-example) ·
[Scientific methods](../docs/methods.md) · [Language reference](../docs/language-reference.md) ·
[Python API](../docs/api.md)
