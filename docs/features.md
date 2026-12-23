# What can this installation do?

Start from a question, then choose a route that can produce the evidence
you need. A time series from a reservoir solver gives predictions. To
compare against a timer, select an observation rule and tolerance as in
the [first study](first-study.md). A proof of a translation can address
a defect in a compiler. It cannot establish a correct outlet law.

These tables use the declarations in the [language registry](../src/scicert/language/v1/registry.py),
[study registry](../src/scicert/language/v1/studies/profile_registry.py) and
[proof adapters](../src/scicert/language/v1/compiler_native.py). Ask the
installed checker about a specific version or option before relying on it.

```sh
scicert language capabilities --profile affine-balance/v1 --manual
scicert language capabilities --command estimate --manual
scicert language capabilities --editor
```

The manual separates parsing, type checks, lowering, execution, bounds,
replay and proof. Read the conditions, exclusions and evidence alongside
the defaults. For example, a source plan grants no data access. Dedicated
`simulate`, `estimate` and `cycle` commands request different operations
on admitted investigation declarations. The [language reference](language-reference.md)
explains the inputs for each.

## Calculations and questions

| Profile | Intended operation | Limit or scope |
| --- | --- | --- |
| `exact-computation/1` | Evaluate a finite calculation on exact inputs. | Per-run ceilings {"max_bits":16384,"max_calls":100000,"max_depth":128,"max_elements":65536,"max_steps":1000000,"max_trace_events":100000}. These are resource limits. |
| `owned-scientific-denotations/v1` | Bind scientific declarations and evaluate the admitted checks. | Constructor-specific premises and uncertainty support. |
| `scalar-linear-bounded-mean/v1` | Check a scalar linear claim paired with a bounded-mean claim. | Declared support, sampling assumptions and exact bounds. |
| `symbolic-questions/1` | State a question with alternatives, evidence obligations and an edit policy. | Declared budgets and feasibility obligations. |

## Studies and investigation plans

| Profile | Scientific purpose | Limit or scope |
| --- | --- | --- |
| `affine-balance/v1` | Forecast an affine balance and compare confirmation measurements. | At most 256 finest steps. A defect enclosure bounds the continuous solution. |
| `enclosed-study/v1` | Enclose trajectories for interval inputs and review end-use claims. | Declared integration resources and interval bounds. Native traces allow 8192 component steps. |
| `moving-transport/v1` | Compare moving-mesh transport against a characteristics solution. | Courant number at most one and a declared numerical error allowance on the finest mesh. |
| `finite-inverse/v1` | Search a finite parameter space using a typed forward model. | Finite Cartesian domain and per-call limits of the inverse evaluator. |
| `bounded-inverse/v1` | Issue feasible parameter families and optionally compare later evidence. | Declared work and refinement limits. Unresolved boxes remain uncertain. |
| `ordered-history/v1` | Compare admissible event histories with dated and censored observations. | Bounded event, ancestry, clock and alternative rosters. |
| `survey-design/v1` | Choose feasible measurements or abstain when a survey cannot resolve the decision. | Finite survey choices and bounded response calls under the declared survey budget. |
| `discrepancy/v1` | Attribute discrepancies on exposed development support. | Finite case and probe sets with bounded calls to the effect function. |
| `catchment-forecast/v1` | Forecast catchment ensembles and score time-separated actions. | Integral substeps dividing an hour and up to six refinements. Physical discrepancy remains open without a separate bound. |
| `stage-archive/1` | Review exposed historical stage records against a fixed issue census. | At most 20000 scheduled origins, 16 MiB per asset and 64 MiB overall. |
| `scientific-workflow/v1` | Run a scientific workflow with explicit requests and originals. | Bounded originals and the selected workflow's own computational limits. |
| `registered-method/v1` | Check a registered method against its named inputs. | Input decoder limited to 131072 bytes, depth 32 and 16384 nodes. |
| `documentary-review/1` | Compare existing records without opening a forecast or assessment. | An explicit budget of 1 to 1000000 steps is required. |
| `evidence-study/1` | Separate prediction, exposed assessment and revision in one scientific program. | Exact arithmetic under the study step budget and per-unit series limits. |
| `scientific-rsi/1` | Schedule scientific dependencies and run only enrolled scientific operations. | Graph, module and operation budgets. A schedule leaves unmet obligations open. |
| `scicert-scientific-investigation/1` | Plan a scientific investigation without opening data or running a solver. Use simulate for numerical scenarios, estimate for bounded inverse searches and cycle to compare a proposed change against its baseline. | Bounded graph and module closure only. No runtime budget is granted. |

## Registered methods

The `registered-method/v1` route also checks the selected method's
dataset contract. The same observations can support different claims
under different sampling and censoring assumptions.

| Method | Claim examined |
| --- | --- |
| `cluster-randomization` | Check a finite one-sided cluster survival test. |
| `closed-conversion` | Compare a closed, well-mixed conversion with an end-time assay. |
| `flat-spacetime` | Check one rational boost and event pair with the pinned logic provider. |
| `interval-intersection` | Check a contradiction in the declared interval bounds. |
| `joint-search` | Calibrate the fixed search against a finite joint count law. |
| `polynomial-squares` | Check a sum-of-squares witness by rational polynomial arithmetic. |
| `shared-chronology` | Compare finite histories conditional on a common clock offset and recovery. |

## Compiler proof fragments

Select a fragment only if its expression, types and input contract match.
The table groups fragments by the additional originals needed at the proof
boundary. Every group needs the original program, an independently selected
proof environment, a reconstructed term and a successful kernel check.
Preserve the declaration and its mathematical premises with the result.

| Profile | Original input boundary |
| --- | --- |
| `canonical-bounded-workers/1` | request |
| `canonical-closed-bounded-iteration/1` | source |
| `canonical-closed-exact-array-bindings/1` | source |
| `canonical-closed-exact-complex-bindings/1` | source |
| `canonical-closed-immutable-bindings/1` | source |
| `canonical-closed-pure-expression/1` | source |
| `canonical-closed-pure-function-graphs/1` | source |
| `canonical-closed-typed-immutable-bindings/1` | source |
| `canonical-concrete-record-function-graphs/1` | request |
| `canonical-concrete-record-input-request/1` | request |
| `canonical-locked-concrete-record-modules/1` | modules |
| `canonical-locked-pure-function-global-modules/1` | source |
| `canonical-locked-pure-module-bindings/1` | source |
| `canonical-locked-pure-module-input-request/1` | inputs |
| `canonical-pure-concrete-record-bindings/1` | source |
| `canonical-pure-direct-function-call/1` | source |
| `canonical-pure-exact-input-request/1` | inputs |
| `canonical-pure-function-pipeline/1` | source |
| `canonical-pure-functions-lazy-globals/1` | source |
| `original-layout-locked-concrete-record-modules/1` | modules |

* `source` uses the original source text.
* `inputs` also uses the exact original input values.
* `request` also binds the request specifying how to use those inputs.
* `modules` requires the selected module originals, lock and any applicable
  inputs and requests.

An unavailable proof route leaves an obligation open. An invalid
premise calls for revising the scientific claim or obtaining evidence
for the premise. Never silently switch to a weaker conclusion.
