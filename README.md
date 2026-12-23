<img src="docs/assets/logos/scicert-logo.png" alt="SciCert logo" width="300">

# SciCert Core

**SciCert is a programming language and verifier for scientific claims.**
Write the equations, units, measurement rules and error tolerances in a
`.sci` file. SciCert computes a prediction, checks the claims you declared
and saves a **receipt** that identifies the inputs and records the
assumptions and results. Keep the original inputs so another reader can
replay the calculation.

It separates two questions that often get confused. **Was the equation
solved accurately enough?** And **does the model agree with the observation
closely enough to guide a decision?** A calculation can pass the first
check and fail the second.

For **recursive self-improvement (RSI)**, SciCert lets a researcher or
agent compare a proposed change with a baseline, record why it worked
or failed, and test a revised procedure on fresh problems.

**0.2.0b2 · Contributor preview · Python 3.12**

The examples use constructed data. They demonstrate calculations and
how to challenge them. [Known limitations](docs/known-limitations.md)
describe what still requires independent scientific evidence.

[Run a study](#install-and-run) · [Browse examples](examples/README.md) · [RSI](#how-scicert-enables-rsi) · [PDEs and statistics](#from-a-pde-to-a-statistical-decision) · [Contribute](#start-contributing)

## Install and run

Start in the root of a checkout or unpacked source archive. These commands
use a POSIX shell. The numerical examples run without Lean or external data.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -c constraints.lock '.[test]'
```

**Can a reservoir model predict arrival within ten seconds?** Water flows
through two stores in series. Each outlet's instantaneous flow is the
stored volume times 0.25 per minute. The [model](examples/balances/routing.sci)
asks when the second store will first contain 2 m³. These three lines
describe the flow and the conservation check.

```sci
equation headwater = dt(upstream) == inflow - rate * upstream;
equation channel = dt(downstream) == rate * upstream - rate * downstream;
equation continuity = upstream + downstream + exited == entered;
```

Run the complete file, compare it with a synthetic timer reading of
230.7 ± 0.6 seconds, then replay the review. Each run writes to a fresh
directory so that earlier results stay intact.

```sh
case_dir=examples/balances
out=$(mktemp -d)
scicert language predict-study "$case_dir/routing.sci" \
  --output "$out/forecast.json" --summary
scicert language check-study "$case_dir/routing.sci" \
  --forecast "$out/forecast.json" --data arrival="$case_dir/arrival.csv" \
  --output "$out/review.json" --summary
scicert language replay-study "$case_dir/routing.sci" \
  --forecast "$out/forecast.json" --data arrival="$case_dir/arrival.csv" \
  --receipt "$out/review.json" --summary
```

Look for `SUPPORTED` on both `accuracy` and `arrival_time`. The forecast uses
only the model. The checker recomputes that forecast and rejects a mismatch
before evaluating the timer. Keep the source, CSV and both JSON files.
The summary alone is insufficient for replay.

In the [first study](docs/first-study.md), change only the inflow. All three
runs meet the numerical accuracy requirement.

| Inflow (m³/min) | Predicted arrival (s) | Agreement within 10 s | Why |
| ---: | ---: | --- | --- |
| 2 | 225–232.5 | Supported | Largest possible difference is 6.3 s |
| 3 | 172.5–180 | Refuted | Smallest possible difference is 50.1 s |
| 2.1 | 217.5–225 | Inconclusive | Possible differences span 5.1–13.8 s |

For these comparisons, exit codes 0, 1 and 3 indicate those three findings.
Exit 2 indicates a command, input or replay error. The
[analytic solution](examples/balances/README.md) provides an
independent numerical check. Field validation requires independent observations.

## How SciCert enables RSI

The part that changes from one round to the next is the rule for
proposing and testing revisions. A person or agent can start even when
nobody knows the correct answer and there is no direct score. SciCert
records the proposed change, evidence, costs and failures for the next
revision.

For example, a high discharge reading could reflect a poor infiltration
law or a gauge calibration error. The [flood study](docs/revising-a-model.md)
compares each explanation against the same baseline before revealing any
new observation.

```sh
study=examples/flood
out=$(mktemp -d)
for change in trial instrument_trial; do
  scicert language cycle "$study/revisions.sci" --dependency "$study/flow_library.sci" \
    --binding "$change" --output "$out/$change.json"
done
```

| Proposed change | Result | What to do with it |
| --- | --- | --- |
| Change the infiltration law | `OPEN` | The predictions overlap. Look for a more informative storm or tighter error bounds. |
| Change the gauge response | `CONTRAST` | At least one predicted reading separates. Test it against independent calibration data. |

Both comparisons retain the same warning decision. Neither change is
adopted. The distinction tells the investigator **what to measure next**.
The receipt records both predictions, the edit, work used and the digest
of the original source. **Keep the baseline file and its imports** so you
can replay the comparison or restore the original.

In each comparison, `cycle` keeps one copy of the baseline unchanged
and applies one declared edit to the other. A person or agent chooses
the edit. For example, an investigator might start checking calibration
before revising a flow law whenever the alternatives give overlapping
predictions.

To test whether that strategy improves the investigation, freeze both
procedures and compare them on unfamiliar problems. Give them the same
information, time, work and memory budgets. Keep failed attempts and
record human effort separately. SciCert's [independent comparison API](docs/api.md#independent-comparison-on-fresh-questions)
distinguishes gains, ties, tradeoffs and unresolved evidence. The flood
example trains no model and establishes no gain on unseen problems.

## From a PDE to a statistical decision

[Diffusion, coupled reservoirs and statistical validation](docs/diffusion-validation.md)
follows a Poisson equation from a triangular finite-element mesh through
an error bound on the continuous solution to a downstream prediction.
Try the [calculation](examples/diffusion/validation.py) and read the
[Lean proofs](src/scicert/proofs/Examples/DiffusionValidation.lean).

```sh
python examples/diffusion/validation.py
```

The example shows why a smaller mesh error can still exceed a decision's
numerical allowance. It also shows why counting repeated copies of one
measurement as independent samples can invalidate a confidence interval.

## Start contributing

Run the shipped tests from the repository root.

```sh
python -m pytest -q
```

- **First experiment.** Take the 2.1 m³/min case above. Tighten only
  `max_width` and explain why the time comparison stays inconclusive.
  The [contribution guide](CONTRIBUTING.md#make-your-first-contribution)
  gives the control values and a concrete change to try.
- **Scientific review.** Find an assumption that changes a decision.
  Give the smallest reproducible case, an independent calculation or
  observation, and the expected and actual outcomes.
- **Code or documentation.** Add a failing case or improve an example.
  Include the command, SciCert version and what you checked in your
  issue, patch or pull request. [How to submit](CONTRIBUTING.md#submit-a-small-patch)

## Explore the project

- [Examples by scientific question](examples/README.md) · [Methods](docs/methods.md) · [Language reference](docs/language-reference.md) · [Grammar](src/scicert/spec/scientific-language.ebnf) · [Glossary](docs/glossary.md)
- [Python API](docs/api.md) · [Supported features](docs/features.md) · [Migration](docs/migration.md) · [Build and test](docs/building.md)
- [Known limitations](docs/known-limitations.md) · [Support](docs/support.md) · [Versions](docs/version-policy.md) · [Recovery](docs/rollback.md)
- [Change log](CHANGELOG.md) · [Distribution and credits](docs/distribution-scope.md) · [License](LICENSE) · [Third-party notices](LICENSES/)
