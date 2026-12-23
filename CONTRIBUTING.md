# Contributing to SciCert Core

A useful contribution can be a counterexample, a clearer explanation,
a reproducible discrepancy or a new scientific method. You can start
with a single [scientific source file](examples/balances/routing.sci).
A small case can isolate a numerical defect. Evidence about field
performance requires an appropriate field comparison.

## Make your first contribution

Start with the [reservoir study](README.md#install-and-run). The case with
inflow 2.1 m³/min is sensitive to the time grid. Can the comparison be
resolved without changing the measurement, the model or its tolerance?

Run the following from the repository root with your environment active.
Each copy varies only the requested width after setting the same inflow.
For these three runs, exit 3 from the review means **inconclusive**.
Unexpected exit codes deserve investigation.

```sh
case_dir=examples/balances
out=$(mktemp -d)
for width in 8 4 2; do
  sed -e 's/inflow: 2 /inflow: 2.1 /' -e "s/max_width: 8 /max_width: $width /" \
    "$case_dir/routing.sci" > "$out/near-$width.sci"
  scicert language predict-study "$out/near-$width.sci" \
    --output "$out/forecast-$width.json" --summary
  scicert language check-study "$out/near-$width.sci" \
    --forecast "$out/forecast-$width.json" --data arrival="$case_dir/arrival.csv" \
    --output "$out/review-$width.json" --summary || test "$?" -eq 3
done
```

| Requested width | Steps | Predicted arrival (s) | Worst timing difference (s) |
| ---: | ---: | ---: | ---: |
| 8 s | 64 | 217.5–225 | 13.8 |
| 4 s | 128 | 221.25–225 | 10.05 |
| 2 s | 256 | 221.25–223.125 | 10.05 |

The lower endpoint stays fixed on the last doubling. Subtract it from
the timer's upper limit of 231.3 s. The worst case still exceeds the
ten-second tolerance. The solver has used all six allowed doublings.

**A first patch** could add a test in [test_reader_studies.py](tests/test_reader_studies.py)
for a 1 s width. Check that the accuracy claim becomes `INCONCLUSIVE` and
the time comparison is `NOT_EVALUATED` at the work limit. Explain why
that differs from a refuted model. Keep the synthetic timer fixed.

For a Python change, reinstall your modified source in a fresh environment,
repeat the affected example and add a small public reproducer. See
[Support](docs/support.md) before reporting a sensitive issue.

## Contribute an example

Choose the closest [scientific question](examples/README.md) and keep the
source, any small shareable inputs and its explanation together. Add a
link in that topic's README. If the question needs a new topic, link it
from the example index too.

Give readers one command block to run from the repository root, the
expected result with units, and a calculation or observation that can
challenge it. Name any required imports. Show one controlled change and
explain what would refute the claim or leave it unresolved. Identify
constructed data and any assumptions about independence.

Use a fresh temporary directory for receipts. Keep generated output and
local paths out of the example. If the source describes a proposed
experiment, show how to inspect its assumptions and name the missing
observations. Include a regression case for any new executable claim.

## Run the scientific tests

In the [Python 3.12 environment](docs/building.md#run-the-scientific-tests),
run these commands from the project root.

```sh
python -m pip install -c constraints.lock '.[test]'
python -m pytest -q
```

The [tests](tests/) include independent calculations, counterexamples
and rejected inputs. They use constructed observations and require no
external corpus.

## Submit a small patch

1. Fork the repository on GitHub if you need your own copy. In a checkout,
   create a branch for one change. If you started from a source archive,
   keep an unchanged copy for comparison.
2. Create a Python 3.12 environment and install your edited checkout with
   `python -m pip install -c constraints.lock '.[test]'`. Repeat the affected
   example and its regression tests. If you change a registry component,
   update its declared digest. Keep source files in LF format so Git
   checkouts and installed packages preserve the same evidence bytes.
3. Review `git diff` and `git status`. Commit only source, documentation and
   intended reproducers. Leave `.venv/`, build products, forecasts,
   reviews and receipts out of the patch.
4. Open a pull request from your branch or fork and link any related issue.
   Alternatively, export a local patch with `git format-patch -1 --stdout`
   after committing your change. From an archive, supply the changed files
   and a short description. Include the command, versions, expected result,
   observed result and any checks still outstanding.

Other useful starter issues are an independently checked error bound for one
of the [constructed examples](docs/methods.md), a clearer diagnostic with a
minimal rejected source, or a tutorial correction tested against the documented
commands. Include a specific expected outcome so a maintainer can reproduce it.

## Report a scientific discrepancy

1. State the decision, quantity, units, observation window and tolerance.
   Explain what the model assumes and what would change your conclusion.
2. Give a redistributable example or the smallest permitted description.
   Identify constructed values and explain their derivation. Keep restricted
   originals in their authorized environment.
3. Describe the expected result and its independent basis. Examples include
   a conservation law, limiting case, independently derived interval or
   documented measurement uncertainty.
4. Record the actual result, version, command, diagnostic and work limit.
   Preserve the original failure before trying a correction. State what
   the correction changed and which assumptions remain untested.

Use the [reporting guidance](docs/support.md). A reader should be able to
understand the issue without access to the original computer.

## Propose a method or language change

Start with a question for which the existing methods cannot distinguish
the alternatives. Show why another author would benefit. Describe the
operator, its dimensions, prerequisites, permitted effects, failure modes
and numerical work. Include one example within scope, one at the boundary
and one that should fail or remain inconclusive.

If the method can be expressed with existing scientific declarations,
provide the reusable module and its callers. Include a second use with
different names, units or observations to expose accidental assumptions.
A new primitive also needs parsing, type and execution rules, resource
bounds, evidence, replay, diagnostics and [discovery](docs/features.md).
Document migrations before changing a saved format.

| Area | Source |
| --- | --- |
| Language and scientific declarations | [Language modules](src/scicert/language/v1/) |
| Numerical approximations and bounds | [Numerical methods](src/scicert/numerics/) |
| Verification rules | [Core](src/scicert/core/) and [proofs](src/scicert/proofs/) |
| Evidence and uncertainty | [Evidence readers](src/scicert/evidence/) |
| Author workflows | [Language reference](docs/language-reference.md) and [API](docs/api.md) |

## Make a change easy to evaluate

Keep unrelated edits separate. State what a reviewer should repeat and
what you actually ran. Add precise regression cases and preserve prior
behavior where the contract is unchanged. If an experiment fails, include
the cause when known and a test that could distinguish your proposed
explanation from another one. Keep inconclusive outcomes visible.

Use plain text, describe quantities in words and include units in headings.
Explain any figure without relying on color. Preserve attribution,
licenses and applicable notices for every copied or adapted source.
Supply the provenance and permitted use of each example input separately.

## Contribution terms

Submit only work you may share publicly. By submitting a contribution, you agree
to license it under the [project MIT license](LICENSE). Identify copied or
adapted third-party material, retain its notices and confirm that its terms are
compatible; do not relicense someone else's work. Do not submit credentials,
private datasets, internal development records or links to private services.
