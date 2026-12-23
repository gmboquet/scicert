# SciCert scientific API

Use the [scientific language](language-reference.md) to express the
experiment. The Python interface lets an application supply exact source
bytes, select a supported operation and retain its result. The [command guide](migration-commands.md) describes the operations
that also have a command-line interface.
Run these snippets from the repository root after installation. Reuse
the imports in the first snippet for the later examples.
See the [example index](../examples/README.md) for the inputs and expected results.

## First call

```python
from pathlib import Path
from scicert.language.v1 import api, compiler

source = Path("examples/basics/moments.sci").read_bytes()
program = compiler.compile_source(source)
receipt = compiler.run_compiled(source, program)
if receipt["format"] == compiler.RECEIPT_FORMAT and receipt["outcome"] == "SUCCESS":
    print(receipt["value"])
saved = compiler.canonical(receipt)
reconstructed = compiler.replay_source(source, saved)
```

Keep the original bytes, ordered dependencies, inputs, limits, bindings
and implementation with each receipt. A record identity covers its defined
body. A selected file digest covers the complete original encoding.
Use the [migration rules](migration.md) before moving a result to a
different implementation.

## Reusable checks on scientific inputs

Use these Python functions when a complete study or field dataset is
unavailable. Each result is limited to the inputs supplied to the function.
For the three request-based checks below, rationals are reduced strings
such as `"3/2"`. The optional `budget=` parameter limits exact arithmetic
and counts intermediate work, including terms that later cancel.

```python
from scicert.numerics.scoped_earth_workflow_invariants import verify_two_group_weighted_mean

result = verify_two_group_weighted_mean({
    "format": "scicert-two-group-weighted-mean-request/1",
    "first_mean": "3/2", "first_count": "2/1",
    "second_mean": "5/4", "second_count": "4/1",
    "claimed_mean": "4/3",
})
assert result["mean"] == "4/3"
assert not result["full_scicert_certificate"]
```

[More request examples](../tests/test_scoped_earth_workflow_invariants.py)
exercise `verify_periodic_two_cell_balance` (both local updates and total mass)
and `verify_monthly_seasonal_aggregation` (12 positive observation counts,
count-weighted mean and 100 times the range divided by the positive mean).
A conserved total alone cannot establish that either local flux is correct.

For example, the same calibration shift applies to both readings below.
Throughout the range −1 to 1, decreasing one absolute error increases
the other by the same amount.

```python
from scicert.numerics.paired_absolute_losses import shared_offset_mae_band

lower, upper = shared_offset_mae_band([-2, 2], offset=1, residual=0)
assert lower == upper == 2
```

| Question | Python entry point under `scicert` | Interpretation |
| --- | --- | --- |
| Did the candidate reduce loss? | [`evidence.paired_losses.evaluate_paired_comparison`](../tests/test_paired_losses.py) | Provide encoded scores, design and request. Flip signs by block under the declared symmetry null. Missing pairs withhold the test. A small conditional p-value cannot establish independence or general improvement. |
| Can a common calibration shift account for the error? | `numerics.paired_absolute_losses.shared_offset_mae_band` | Give signed differences, one shared offset radius and a local residual radius. Returns the exact lower and upper mean absolute error. |
| How does uncertainty in training measurements affect forecasts? | `numerics.observation_support.linear_trend_weights` and `fitted_mae_support` | Fit an intercept and slope on supplied times. Preserve shared training errors when signs are fixed. A missing witness flags a conservative outer bound. |
| What is the integral across an overlapping survey interval? | `numerics.observation_support.integrate_linear_profile` | Supply increasing coordinate/value pairs and two limits. Integrates the clipped linear interpolant without extrapolating. |
| Can I independently check a mixed-boundary Poisson calculation? | `numerics.mixed_square_reference.mixed_square_output_reference` | Give the two triangular loads on the unit square. Compare the functional with spectral enclosures at four and eight modes per axis, including the omitted modes. |
| How far can a Taylor solution drift under time-varying forcing? | `numerics.dynamics_certificates.affine_taylor_enclosure` | Provide the matrix, offset, initial state, duration and polynomial degree for an affine system. The returned defect bounds the residual. The state radius also includes initial error and bounded additive forcing, both in the infinity norm. |
| Can I check a small diffusion solve? | `numerics.fem_refinement.solve_p1_diffusion` | Supply a mesh and one rational load string per cell. Returns the trial and fixed nodal values with a zero residual on at most 64 free nodes, for zero Dirichlet data and zero Neumann flux. This checks the discrete equation only. |
| Can I generate a finer mesh? | `numerics.fem_refinement.midpoint_refinement` | Supply a conforming triangular P1 mesh. Check the generated child with `verify_fem_refinement`. Equal covered area alone says nothing about convergence. |

[Worked numerical controls](../tests/test_scientific_references.py) use
integers or `fractions.Fraction` for scalar arguments. Mesh documents keep
the rational strings of the FEM format.

### Triage candidate equations

```sh
python -m scicert.evidence.earth_challenge_math_claim_intake \
  --geolean-root "$GEOLEAN_ROOT" --corpus-root "$CORPUS_ROOT"
```

The [intake reader](../src/scicert/evidence/earth_challenge_math_claim_intake.py)
compares GeoLean's index, summary and routes against the caller's recovery,
reuse and equation inventories. It checks whether referenced PDFs exist
and compares recorded identities without reading their content. Review
identifiers reported by GeoLean remain external metadata. No permissions,
proofs or SciCert certificates are granted. The [constructed example](../tests/test_earth_challenge_math_claim_intake.py)
shows both supported record layouts and needs no external corpus.

## Source checking and computation

The following functions belong to `scicert.language.v1.compiler`.
Use a tuple of module byte strings for `dependencies`. A single bytes
object is one source, so wrap a single dependency as `(library,)`.

| Call | Result and constraints |
| --- | --- |
| `compile_source(source, dependencies=(), *, bindings=None, expected_lock=None)` | A typed artifact with original source identity, module lock, representation, execution plan, implementation identities and explicit authority limits. |
| `validate_compilation(source, artifact, dependencies=(), *, bindings=None)` | Reconstructs the artifact from the original closure. A mismatch raises `LanguageError` with code `COMPILED_SOURCE_MISMATCH`. |
| `run_source(source, *, dependencies=(), inputs=None, binding="result", limits=None, bindings=None)` | Compiles and evaluates the selected binding. Supplies a receipt, including on a recorded execution failure. |
| `run_compiled(source, artifact, *, dependencies=(), inputs=None, binding="result", limits=None, bindings=None)` | Checks correspondence before evaluating. `binding` selects a result. `bindings` supplies any independently admitted foreign implementations. |
| `replay_source(source, receipt, *, dependencies=(), inputs=None, bindings=None)` | Reconstructs the recorded attempt and checks the original content. Resupply original typed inputs for a refusal that could retain only their identities. |
| `canonical(value)`, `digest(value)` | Encode a bounded exact artifact as bytes or compute its canonical digest. Use `decode_compilation(raw)` and `decode_receipt(raw)` for the respective envelope types. |

Use exact input values, including `fractions.Fraction` for rationals.
The `scicert.language.v1.runtime.Limits` defaults and compiler ceilings
are separate.

| Limit | Default | Ceiling |
| --- | ---: | ---: |
| `max_steps` | 100,000 | 1,000,000 |
| `max_depth` | 64 | 128 |
| `max_elements` | 65,536 | 65,536 |
| `max_bits` | 16,384 | 16,384 |
| `max_calls` | 10,000 | 100,000 |
| `max_trace_events` | 100,000 | 100,000 |

The ordinary execution format distinguishes `SUCCESS`, `FAILED` and
`RESOURCE_LIMIT`. A separate `scicert-source-execution-refusal/1` retains
a bounded terminal account when the complete receipt cannot be recorded.
Inspect the format before accessing a value. The ordinary compiler wire
limit is 16,000,000 bytes. Preserve an over-budget result before changing
limits for a fresh attempt.

## Integrated workflows

Unless qualified, names below belong to `scicert.language.v1.api`.

```python
workflow = api.run_workflow(source)
summary = api.inspect_workflow(workflow)
fresh = api.replay_workflow(source, workflow)
print(fresh["layers"]["replay"])
```

`run_workflow(source, *, dependencies=(), source_packages=(),
source_package_policy=None, inputs=None, binding=None, limits=None,
request=None, requests=None, attachments=None, producer_host=None,
proof_backend=None, host_selection=None, module_lock=None,
module_lock_sha256=None)` returns a dictionary with separate `author`,
`admit`, `compile`, `execute`, `verify` and `replay` layers. Inspect each
layer's status, verdict and any diagnostic. Ordinary invalid inputs and
open obligations can be returned within this structure.

* Pair a selected module lock with the independently retained digest of
  the original lock bytes. A package snapshot needs its applicable
  admission policy. See [module selection](migration-locks.md).
* `request` selects a scalar claim request. `requests` maps scientific
  block names to original request bytes. `attachments` maps SHA-256
  identifiers to evidence bytes. Use only the inputs the profile admits.
* `producer_host`, `proof_backend` and `host_selection` belong to the
  independently configured host. A retained verdict cannot supply them.
* `replay_workflow(source, workflow, **options)` recovers the recorded
  binding and limits. Omit `binding` and `limits`. Resupply original
  dependencies, selections, requests and attachments. A rejected replay
  can return `REPLAY_REJECTED` with a diagnostic in the replay layer.
* `inspect_compatibility(raw, *, expected_sha256, expected_format)`
  reads a selected record without replay or authority. See the
  [disposition table](migration.md) for next actions.

`verify_compiled(source, artifact, *, dependencies=(), request=None,
requests=None, attachments=None, bindings=None, backend="exact-rational",
proof_backend=None)` checks source correspondence and verifies the
scientific payload within its profile. Statically admitting a source
does not prove semantic preservation. A native theorem applies only to
its exact hypotheses, selected proof environment and original inputs.

## Plans and studies

```python
folder = Path("examples/drainage")
library = (folder / "drainage_library.sci").read_bytes()
canal = (folder / "canal.sci").read_bytes()
plan = api.study_source(canal, dependencies=(library,), plan=True)

heat = Path("examples/calibration/thermal.sci")
review = api.study_file(heat)
replay = api.study_file(heat, receipt=review)
```

Use `study_source(source, *, asset=None, plan=False, parent=None,
receipt=None, dependencies=None, parent_dependencies=None, **controls)`
for in-memory sources. `asset(key, node)` supplies an authorized original
on demand. Plan inspection takes no asset reader. Use `study_file(path,
*, plan=False, parent=None, receipt=None, dependencies=None,
parent_dependencies=None, data_root=None, **controls)` for a file and its
permitted adjacent inputs. `data_root` selects a single directory for an
unpacked evidence study's declared data.

For a plan comparison supply the previous source as `parent`. With
in-memory sources, omitted parent dependencies inherit the supplied
current dependencies. An explicit empty tuple selects none. Pair
`module_lock` and `parent_module_lock` with their respective
`module_lock_sha256` and `parent_module_lock_sha256` for graph plans.
Use an unchanged `receipt` for replay.

For a staged evidence study, keep `adopted_plan` and `adopted_plan_sha256`
together through issuance, assessment and replay. Use `issue_only=True`
for issuance and `issued` to bind the issued prediction in assessment.
Consult [study compatibility](migration-studies.md) for phase restrictions.
The separate `scicert.language.v1.studies` interface offers
`predict_study(source)`, `check_study(source, *, data=None, forecast=None,
inputs=None, provider=None)` and `replay_study(source, receipt, **options)`.
A prediction replay takes no confirmation observations.

## Simulation, fitting and revision

```python
root = Path("examples")
volume = (root / "storage/mean_volume.sci").read_bytes()
result = api.simulate(volume, binding="run")
repeat = api.simulate(volume, binding="run", receipt=result)

drawdown = (root / "storage/drawdown.sci").read_bytes()
fit = api.estimate(drawdown, binding="fit_set")

flood = (root / "flood/revisions.sci").read_bytes()
flow = (root / "flood/flow_library.sci").read_bytes()
pair = api.cycle(flood, dependencies=(flow,), binding="trial")
```

A binding selects one named operation. Omit it only where selection is
unambiguous. Replay takes the full receipt dictionary and unchanged
sources. Each result includes the status and costs of its own operation.

| Function | Interpretation |
| --- | --- |
| `simulate(source, *, dependencies=(), binding=None, inventory=None, access=None, directory=None, resume=None, pause_after=None, segment_size=32, receipt=None)` | `CONDITIONAL` gives a Boolean decision under the declared assumptions. `INCONCLUSIVE` lists unresolved reasons. `REFUSED` identifies a failure. `PAUSED` gives a checkpoint. |
| `estimate(source, *, dependencies=(), binding=None, inventory=None, access=None, receipt=None)` | `RETAINED` leaves feasible alternatives, `EMPTY` excludes the search domain under the model, `TRUNCATED` leaves incomplete work, and `INCONCLUSIVE` leaves unresolved comparisons. A `REFUSED` result records failure. Read the individual models and the outer-set decision. |
| `cycle(source, *, dependencies=(), binding=None, receipt=None)` | An authored paired scenario can return `NO_CHANGE`, `INDISTINGUISHABLE`, `CONTRAST`, `OPEN` or `ROLLBACK`. Inspect both arms and the diagnosis. No automatic adoption follows. |

For a segmented simulation choose a fresh `directory`, positive
`segment_size` and optionally `pause_after` measured in new segments.
Resume using the checkpoint identity, original sources, directory and
segment size. A replay of a retained trace uses the original directory
and receipt without a pause or resume request. Logical work includes
the reconstructed prefix. Inspect `accounting` for reconstructed and
newly executed events. Custody mode requires host-selected `inventory`
and `access` with fresh reads. A source scenario needs neither.

## Changes and diagnostics

`api.registry(*, profile=None, command=None, parser=None)` gives implemented scope.
`api.editor_metadata(*, profile=None, command=None, parser=None)` provides discovery for editors.
`api.diagnose_source(source, *, dependencies=(), expected_lock=None)`
examines the selected source without executing it. Follow the first
affected expression and its related locations before changing a method
or an input.

```python
marsh = (folder / "marsh.sci").read_bytes()
options = dict(before_dependencies=(library,), after_dependencies=(library,))
change = api.diff_sources(canal, marsh, preview=True, **options)
impact = change["evidence_impact"]
rebuilt = api.reconstruct_impact(impact, canal, marsh, **options)
```

Use `explain_change(impact, address)` with an address from `impact["nodes"]`
to follow a dependency path and its reasons. A preview does not authorize
reuse. `replay_edit_impact(history, *, expected)` reconstructs a retained
transition including rejected work. The host can create
`author_session(journal, source, dependencies=(), **policy)` for bounded
questions about an authorized revision. The default budget is 32. The
host selects the journal, allowed edit sites and released information.
This session cannot execute the scientific source.

Individual language operations may raise
`scicert.language.v1.ast.LanguageError`. Retain `code`, `message` and
`span` along with the selected source. Host evidence checks may raise
`scicert.core.errors.VerificationError`. Preserve `code` and the
`diagnostic()` report. Keep file I/O errors separate from physical
contradictions. A normal function return can still report a refusal,
an open scientific question or a false decision.

For an installed example of checking a scientific chain, see the
[replay guide](../src/scicert/docs/usage-quickstart.md). It requires an
independently supplied trust snapshot. The reservoir and flood examples
run without that external input.

## Independent comparison on fresh questions

The host records a complete population and decision-time information
before comparing procedures. The author-facing `cycle` computes only
the paired scenario. The flood and geothermal examples use
`mode="scenario"`. Independent registration requires `mode="custody"`,
separately adopted commitments, original records and authorized
observations. A local comparison receipt cannot stand in for those
records. Track time spent authoring and reviewing changes separately
from the automatic work and memory counts.

The following interfaces belong to the independent evaluation
environment under `scicert.language.v1`.

1. `graph_registration.registration_request(source, binding, *, population,
   trial, dependencies=())` constructs the request. `review_registration`
   requires separate adoption, current trust and the original commitments.
2. `graph_cycle_host.CycleHost` binds the registration, clock, inventories
   and store. The host checks the expected journal head at registration,
   issue, assessment and reporting. It retains failed attempts. Complete
   all slots before reducing the comparison.
3. `graph_transfer.transfer_design(development, population, *, procedures,
   frozen_at, limits)` freezes the procedures and budgets before the
   fresh opportunities. Preserve blinded identities and disjoint ancestry.
4. `graph_transfer.compare(development, transfers, *, registration,
   expected_registration, expected_history)` consumes independently
   selected design and history pins. It reports finite-population counts,
   costs and a verdict. Unresolved opportunities remain inconclusive.
   Mixed wins indicate a tradeoff. Directional improvement requires weak
   dominance and a strict gain somewhere on the registered population.

No comparison here authenticates external originals or grants a deployment,
training or generalization claim.

See [the first study](first-study.md), [methods and topics](methods.md),
[features](features.md), [glossary](glossary.md) and [SciCert Core](../README.md).
