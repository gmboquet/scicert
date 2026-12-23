# Scientific glossary

[Methods and worked examples](methods.md) · [Language reference](language-reference.md) · [API](api.md)

## What is being decided?

| Term | Meaning in a study |
| --- | --- |
| **Question** | The uncertainty that matters to a decision. For example, will mean discharge reach the warning level in time to act? |
| **Hypothesis** | A proposed mechanism or observation model with consequences that can be challenged. |
| **Observable** | The quantity a model predicts for comparison, such as the mean outlet flow over a specified hour. |
| **Decision rule** | A criterion fixed before interpreting the evidence. It specifies the relevant threshold, direction and consequences of unresolved cases. |
| **Assumption** | A condition taken as given within a result. Its truth in a field setting requires separate justification. |
| **Premise** | A condition needed by a mathematical argument. A physical law, sign restriction or boundary condition can be essential even when the numerical answer looks plausible. |
| **Guard** | An explicit condition on admissible states or inputs. A violated guard can terminate a calculation before a scientific comparison is possible. |
| **Scope** | The population, regime, time horizon, assumptions and intended use for which a conclusion is claimed. |

## What did the instrument observe?

| Term | Meaning in a study |
| --- | --- |
| **Frame and datum** | The coordinate axes, units and reference used to interpret a position, direction or elevation. |
| **Support** | The region, population or interval represented by a value. A point, cell mean, hourly mean and cumulative total have different support. |
| **Observation operator** | The mapping from physical state to a comparable reading. It can include location, integration, response and sampling order. |
| **Calibration** | Evidence relating a reading to a physical quantity over a specified range and period. |
| **Event time** | When the physical event occurs or the sampling interval ends. |
| **Availability time** | When the result can first be used after acquisition, processing and communication. |
| **Issue time** | The cutoff for the information that can influence a forecast. A late reading can help assess it later. |
| **Useful lead** | Time remaining between delivery of the warning and the event, after accounting for delays. |
| **Censoring** | A reporting rule that preserves only partial information, such as a count below a detection limit. |
| **Fit and confirmation** | Fit inputs help choose parameters or hypotheses. Confirmation inputs independently challenge the frozen choice. Reusing a confirmation result to guide an edit changes its role for the next study. |

## What limits accuracy?

| Term | Meaning in a study |
| --- | --- |
| **Invariant** | A relation that should persist, such as total storage plus cumulative loss minus cumulative inflow. |
| **Residual** | The mismatch in a stated equation, balance or observation. Its units and measurement support determine how to interpret it. |
| **Enclosure** | A set guaranteed to contain the stated target if its assumptions and bounds hold. An enclosure alone assigns no probability within the set. |
| **Numerical error** | Error from discretization, finite iteration or arithmetic. A smaller step addresses only some of these contributions. |
| **Approximation error** | The effect of a stated simplification, such as replacing a time-varying input with a constant or rounding a reported volume. Record each effect once. |
| **Measurement uncertainty** | Limits from calibration, resolution, bias, timing and sampling of the observation. |
| **Parameter uncertainty** | The effect of uncertain coefficients within a chosen model. Initial-state uncertainty concerns the starting values. |
| **Structural discrepancy** | A difference caused by the model's description of the process, such as omitted leakage. An unknown magnitude must stay visible. |
| **Shared factor** | One disturbance acting on several terms. Combine signed responses to that disturbance before computing its worst-case amplitude. |
| **Allowance and reserve** | An allowance gives an admissible deviation around a proposed value. A reserve preserves extra margin for the decision. |
| **Error budget** | A calculation of how identified effects consume the allowance. Keep unknown terms, common causes and the shift from the proposed center explicit. |
| **Stability and convergence** | Stability controls how disturbances propagate. Convergence concerns approach to a defined target under refinement. Agreement at two resolutions can occur with a common bias. |

## What does the evidence establish?

| Term | Meaning in a study |
| --- | --- |
| **Feasible set** | Parameter values consistent with specified constraints. A bounded search can leave regions unresolved. |
| **Identifiability** | Whether the available measurements can distinguish the competing values or mechanisms under the stated errors. |
| **Posterior** | A probability distribution conditional on a prior, likelihood and observations. Its interpretation depends on the sampling and model assumptions. |
| **Verification** | Checking that a computation, proposition or implementation satisfies its declared mathematical contract. |
| **Validation** | Comparing predictions with relevant independent evidence for a specific intended use. |
| **Supported, contradicted, unresolved** | Interpretations relative to the selected decision rule. Failure to establish support alone cannot justify a contrary conclusion. See the [study migration guide](migration-studies.md) for exact labels. |
| **Refusal** | A record that a required condition, resource or input was unavailable or invalid. It leaves the physical question undecided. |
| **Digest and lock** | A digest identifies encoded content. A module lock records the selected sources, imports and linked structure. Neither establishes independent provenance by itself. |
| **Receipt and replay** | A receipt retains the outcome and evidence of an attempt. Replay reconstructs it from the required originals and compares the resulting record. |
| **Invalidation** | Withdrawal of reuse from results affected by a change to their inputs, assumptions or dependencies. Keep the historical results. |
| **Recursive self-improvement** | Improvement of the procedure that proposes, checks and learns from revisions. Evaluate on fresh problems under matched information, memory, work and author effort. A successful edit to one model is evidence about that case. |
