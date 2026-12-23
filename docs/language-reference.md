# SciCert 1.0 scientific source reference

Suppose two catchments have the same storage law and different outlet
gauges. A higher reading at one outlet could mean faster drainage, a
different instrument response or a different averaging interval. Which
change would affect the release decision? SciCert lets you describe these
possibilities independently, compare their consequences and record what
remains unknown.

This reference covers the implemented source paths used by the accompanying
examples. The language header selects syntax. The selected scientific
profile determines what can be executed, bounded, replayed or proved.
See the [feature tables](features.md) for scope, the [first study](first-study.md)
for a short experiment and the [glossary](glossary.md) for terminology.

## Choose a source form

| Scientific purpose | Declarations | Entry point under `scicert language` |
| --- | --- | --- |
| Evaluate an exact expression or reusable function | `input`, `let`, `fn`, `record` | `check`, `compile`, `run`, `replay` |
| Check a model against a specified measurement protocol | `model`, `observation`, `claim`, `study` | `study` for a source study. Use `predict-study`, `check-study` and `replay-study` for a separate forecast and confirmation table where supported. |
| Describe what could alter a decision | `question` and `investigation`, optionally importing `component` declarations | `study --plan` for structure and premises |
| Run a declared scenario, search parameter ranges or compare revisions | A named `simulate`, `infer` or `cycle` member inside the investigation | `simulate`, `estimate` or `cycle`, respectively |

A checked declaration can describe a task whose evidence is still missing.
A plan can identify why execution would fail before any measurement is
requested. A conditional simulation answers the question for the stated
case. A claim about field skill needs an independent assessment.

## Modules, values and functions

Each example below is either a complete module or an excerpt from the linked
source. Files use UTF-8. Write the language header first, followed by the
module name, its quoted version and any imports. Use `#` to comment through
the end of a line. Each assignment ends in a semicolon. Named declarations use
braces. The language version and a module's version serve different purposes.

```text
language "1.0";
module hydrology.volume version "1";

fn release(flow: Quantity<"m^3/s">, elapsed: Quantity<"s">) -> Quantity<"m^3"> {
    return flow * elapsed;
}

let result = release(2[m^3/s], 300[s]);
```

The product is 600 m³ under a constant flow assumption. To represent
variable flow, integrate over a stated support or supply successive flows
with durations. Changing a type annotation cannot correct a mismatch
between a point sample and a time integral.

* Integer, rational and Boolean values have distinct types. Write `1/100`
  for an exact ratio. The decimal literal `0.01` also represents an exact
  rational value. The precision of a recorded measurement is a separate
  scientific assumption.
* Use `Quantity<"m^3/s">` as a type and `2[m^3/s]` as a value.
  Multiplication and division combine dimensions. Give a threshold the
  units of its target. For a dimensionless ratio such as storage depth
  over capacity, `magnitude_in(soil / capacity, "1")` makes the scalar
  conversion explicit.
* `let` binds a value. Inside a function `var` and `:=` introduce and
  update a local variable. [Sample moments](../examples/basics/moments.sci)
  combines a typed array, a loop and a named record. The sample variance
  divides by the count minus one. Require at least two samples before
  applying that formula to other data.
* [Complex quantities](../examples/basics/exact_complex.sci) shows
  conjugation, squared norm and phase comparison. A phasor in metres
  has a squared norm in square metres.
* Import a particular module version under an alias. An `only` list
  restricts the visible exports. Supply the original dependency sources
  explicitly when required. Keep the exact module graph with each result.
  [Library and lock rules](migration-locks.md) describe source selection,
  installed interfaces and changes to a lock.

See the packaged [source grammar](../src/scicert/spec/scientific-language.ebnf)
and [type definitions](../src/scicert/spec/scientific-language-types.json).
Parsing, type checking and the profile's semantic checks are distinct.

## Scientific components

The [drainage library](../examples/drainage/drainage_library.sci)
contains a shared closure for storage above the outlet datum.

```text
component discharge(water: Quantity<"m^3">, rate: Quantity<"1/s">) -> Quantity<"m^3/s"> {
    operation = law(value=water * rate);
    applies = water >= 0[m^3] and rate > 0[1/s];
    frame = "district";
    support = "catchment";
    missing = "refuse";
    uncertainty = "calibration";
    authority = "prediction";
    requires = ["storage_balance"];
}
```

Declare 1–64 distinct named ports and all eight properties. The result
type describes the scientific payload. Each property has a separate role.

| Property | Meaning |
| --- | --- |
| `operation` | A `law` defines a constitutive relation. A `sensor` describes an instrument. An `observe` matches a prediction to that instrument. An `allowance` states a proposed error band. A `requirement` connects answers to a Boolean decision. |
| `applies` | Boolean domain condition. Explain how it is maintained throughout the relevant interval. |
| `frame` and `support` | Identify the reference datum and physical support. Matching units alone cannot align two locations. |
| `missing` | `"open"` retains an unresolved obligation. `"refuse"` requires the absent information before the operation can proceed. |
| `uncertainty` | Name the relevant error source. Quantify its effect separately. |
| `authority` | Use `"fit"` or `"assessment"` for sensors and observation matches. Other operations use `"prediction"`. A label grants no data access. |
| `requires` | List 1–32 distinct evidence identifiers. Each call carries the obligations of its definition. |

In the [canal study](../examples/drainage/canal.sci),
`hydro.discharge(water=water, rate=k)` binds both ports to named
investigation members. The [marsh study](../examples/drainage/marsh.sci)
uses the same law with a different instrument and threshold. A sensor
and a physical flow can have identical units while serving different roles.
Use `observe` to compare them. Inlining an instrument reading as the
predicted flow would erase the distinction the study needs to test.

## Connect the equations to a decision

The [affine reservoir](../examples/storage/mean_volume.sci) asks
about a mean volume, with a specified time window and physical limit.

```text
question storage_limit {
    unknown mean_storage: Quantity<"m^3">;
    decision within_limit = mean_storage <= 1.0[m^3];
}
```

An `investigation storage_method for storage_limit { ... }` body holds
named operations. The following sequence explains how to read that file.

1. `timeline`, `frame` and `region` define the clock and physical support.
   Each `source` names an asset, role and region. The opening range and
   rate bounds define the domain for the method argument. The `samples`
   supply the constructed scenario. Bounds alone do not supply a sample.
2. `x = stock(initial=x0);` creates a state in m³. The law
   `drain = law(value=k * x);` produces m³/s. A `guard` states where
   the closure applies. `balance(field=x, rate=-drain)` gives the
   signed rate of change. A `boundary` with `family="ledger"` states
   the external contribution to the inventory.
3. `method` declares a step, scheme, tolerance and refinement policy.
   `solve` names the equations, boundaries, guards, method and iterations.
   For multiple stocks, check that internal transfers cancel when the
   balances are added. The external ledger must explain the remainder.
4. `summary(solution=path, value=x, mode="mean", window=10[s])` selects
   the observable. Other supported modes include `instant`, `integral`,
   `minimum`, `maximum` and `max_abs`. An integral introduces a time
   factor. A window average preserves the units of the physical value.
5. `answer(target=mean_storage, value=average)` binds the question's unknown.
   `requirement(decision=within_limit, answers=[prediction])` identifies
   the decision and the assignments it uses. A requirement can depend on
   other goals. A warning can include a minimum lead time.
6. `allowance` and `allocation` propose a range and reserve. An `error_budget`
   explains how the terms could fit that allowance. A named `simulate`
   member selects the solution, goal, horizon, paths, delivery delay, work,
   mode and any budgets or observation projections.

Here the declared equation is $dx/dt=-kx$. With opening volume $x_0$
and positive constant $k$, the exact ten-second mean is

$$
  \bar{x}=x_0\frac{1-\exp(-kT)}{kT},\qquad T=10\ \mathrm{s}.
$$

For `x0 = 1 m³` and `k = 0.01 /s` the mean is approximately
0.95162582 m³. The final value is about 0.90483742 m³. Comparing a
terminal value with a mean would therefore create a discrepancy of
about 0.04679 m³ even with exact arithmetic. The independent formula
assumes the same drain law, no inflow and constant rate. It tests the
numerical treatment of that law. It cannot establish that a real outlet
has constant conductance.

## Space, clocks and measurement operators

The abbreviated `frame(axes="east,north", datum="district", unit="m")`
names a chart. A coordinate operation needs a complete frame. Specify
`handedness`, `vertical`, a whole-second UTC `epoch`, `first` and `count`
for every indexed axis, and `precision`. Use `position` for point
coordinates and `cell` for an indexed region with lower and upper
coordinates. Both carry location error. The `signed_axes` transform admits
axis permutations, sign changes and translations with an explicit
orientation parity, shift and error. Its datum and epoch must agree.
A datum change needs its own justified registration.

On an explicit UTC timeline, `origin` is the Unix time in seconds and
`issue` is an offset from it. Timed sources repeat the origin and declare
`sampling`, `start`, `stop`, `lag` and `missing`.

| Support | Required relationship |
| --- | --- |
| Point | `sampling="instant"` has equal endpoints. The opening state is a point at issue. |
| Mean | `sampling="mean"` has positive duration. Successive native `widths` must sum to the complete interval. |
| Forecast | `sampling="forecast"` has an `issued` time no later than the decision. Validity begins at or after the decision. The issuance plus lag must be available by issue. |
| Retrospective fit | A `role="fit"` observation with `use="develop"` may have a later `fit_at` deadline. Its complete interval and reporting delay must fit the deadline. This cannot move the prediction cutoff. |
| Assessment | `score` and `confirm` describe reserved observations. Keep them out of the prediction and development inputs. |

Compare the [point](../examples/drainage/instant.sci)
and [average](../examples/drainage/average.sci)
declarations. For a nonlinear sensor let the response be
`q × abs(q) / scale` with a positive scale in flow units. Apply the
response to each native sample before taking the duration-weighted mean.
For two equal intervals with flows 1 and 3 m³/s and scale 1 m³/s, the
mean response is 5 m³/s. Applying the response to the mean flow gives
4 m³/s. This difference cannot be reduced by refining the time integrator.
Preserve native support, calibration range, missing intervals and error
bounds when changing a sensor.

## Method selection and accuracy

For a bounded affine investigation, `time="automatic"` asks the selector
to consider `euler` and `backward_euler`. A manual choice can also request
the bounded analysis. Specify both `horizon` and `work`, 2–16 nested
levels and a base step that divides the horizon. State bounds need a
nonzero opening scale for a relative tolerance.

The selector handles one to eight same-dimension affine balances with
a lumped representation, ledger boundaries and one simultaneous update
per step. It checks stability, state error, projected target error and
the cost of a stable pair of successive grids. It ranks admissible pairs
by work, endpoint error, scheme priority and level. The bound assumes the
declared coefficient ranges and validity of the invariant region.
The relative tolerance is scaled by the largest absolute endpoint of
the opening state bounds.

* `CONDITIONAL_CHOICE` identifies an admissible pair within that scope.
  Inspect the retained candidates, especially the rejected coarser grids.
* `BLOCKED_METHOD` records why no selection is justified. A missing scale,
  insufficient work or a nonlinear law needs a different remedy. Compare
  the [coupled](../examples/storage/coupled.sci),
  [insufficient](../examples/storage/insufficient_steps.sci) and
  [unsupported](../examples/storage/nonlinear.sci) cases.
* A manual scheme without this analysis still requires a stability and
  error argument. Smaller successive differences can coexist with a common
  bias. Inspect the continuous enclosure and its difference from the grid.

A simulation checks that the grids tile the horizon and projected windows.
The runtime allows up to 4,096 steps per grid and 65,536 total steps
across the selected paths and grids. The work limit also covers arithmetic
and intermediate operations. Other scientific profiles have their own
method families and bounds.

## What can make a decision uncertain?

Give each `error_term` a named answer, cause and evidence basis. A signed
`effect` is in the answer's units. The essential causes are
`discretization`, `timing`, `measurement`, `parameter`, `initial_state`,
`approximation` and `structural`. Keep applicable iteration and roundoff
errors explicit. A missing effect leaves the bound open. A selected
method supplies its own discretization term where applicable.

A `shared` label means that all contributions with that label multiply
the same perturbation in [−1, 1]. Sum signed effects for that factor
before taking its absolute value. Sum the resulting radii across factors.
This is a worst-case bound. In the
[shared example](../examples/storage/shared_errors.sci), the two
survey effects are +0.008 and −0.007 m³. Their total radius is 0.001 m³
if the common factor is justified. Distinct unrestricted factors would
give 0.015 m³. Record what would establish the dependence before taking
credit for cancellation.

A `reference_band` compares a reference interval against the relevant
numerical bound. Investigate `CONFLICTING_REFERENCE` by checking the
observable and units, deriving the reference uncertainty independently
and varying the step while holding the physics fixed. If refinement
cannot account for the discrepancy, reconsider the model and instrument.
`CONDITIONAL_COVERAGE` and `CONDITIONAL_EXCLUSION` apply to the stated
decision and assumptions. `INCONCLUSIVE` keeps the decision open.

## Inference and competing explanations

The [drawdown study](../examples/storage/drawdown.sci)
starts from 1 m³. The baseline gives `final volume = 1 − 10 × rate` in SI
units. A rival diverts half the flow back to the reservoir. At a withdrawal
rate of 0.02 m³/s the two equations predict 0.8 and 0.9 m³ respectively.
The parameter interval, signed datum errors and two measurements determine
which alternatives can still fit. A third reading is reserved for
confirmation.

Use `infer` with `family="feasible_set"`, bounded variables, observation
matches, the named run, a search budget, depth and work. Optional `rivals`
name alternative laws. Optional `held` matches preserve the confirmation
design. Only development evidence can narrow the fit. A closed search
cell can remain because it agrees within the model, because its bound
overlaps the evidence or because work ran out. Counts of remaining cells
are neither probabilities nor a measure of posterior support. Inspect
`decision_on_outer_set` and `unresolved_models`. A decision can agree
across all remaining cases even when a parameter is poorly identified.

## Revision, validation and transfer

The [warning revision](../examples/flood/revisions.sci) compares
`uptake × (1 − saturation)` with `uptake × (1 − saturation)²`. The laws
coincide at zero and full saturation. Partial saturation is more
informative. A separate `remeasure` proposal changes the gauge. Compare
these proposals separately to identify what changed.

A `cycle` compares a baseline and one declared change using common
inputs and budgets. It retains both attempts, a diagnosis and a rollback
identity. Separated forecasts make an experiment informative. They do
not identify the better law without additional evidence. If the
forecasts overlap, select an observation that can discriminate between
them, or retain both alternatives.

A comparison on a fresh problem needs independently chosen opportunities,
sealed procedures, matched information and budgets, a decision-time
cutoff, independent measurements and the full history of failed attempts.
Keep the evidence for a particular physical improvement separate from
the evidence for an improved editing procedure. The [API reference](api.md)
describes the separate host operations.

## Model and study declarations

The [thermal study](../examples/calibration/thermal.sci)
illustrates a different source form. A `model` declares a time domain,
input conductance, fixed heat capacity, energy states, initial conditions
and outputs. Two `dt` equations have opposite heat rates. The algebraic
equality for the total energy supplies a separate conservation check.
The `probe` model defines a calibration interval, resolution, accuracy
and drift. Each `observation` has a role, original sample identity, target,
raw value, time and sensor.

The hot observation plays the fit role. The cold observation has the
`confirmation` role. One `claim` asks for a minimum temperature and
another for agreement within a tolerance. Each has an allocation. The
`study` names the assurance profile, model, parameter ranges, resource
limits, claims and use. A supported lower bound and a failed agreement
test can coexist. Inspect the predicate of each claim before interpreting
the result. These readings are constructed, so they exercise the logic
of separation without establishing empirical independence.

For more study families see [methods and topics](methods.md). Use
[study migration](migration-studies.md) to distinguish prediction,
assessment, plan and replay records. The [API](api.md) and
[command reference](migration-commands.md) give complete invocation
patterns. Return to [SciCert Core](../README.md).
