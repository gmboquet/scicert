# Moving a study between SciCert 1.0 implementations

Start with one decision. Suppose a revised reservoir calculation crosses a
warning level 20 minutes earlier. An altered solver step, a new gauge
averaging interval and a different storage law are three possible causes.
Keep a separate copy of the original study and change one of these at a
time. A file that still parses can represent a different experiment.

## Preserve the baseline

Keep the original bytes and independently recorded file digest, source
language header, dependency bytes and order, original module lock, package
identities, platform and checker build, command options, data support,
evidence selections, budget, result and complete trace. Preserve a failed
attempt as carefully as a successful one. An object identity describes
its encoded body. A file digest also covers the original whitespace and
final newline. Neither value establishes who supplied the record.

Use the [command guide](migration-commands.md) for stable import names,
flags, exit codes and aliases, the [lock guide](migration-locks.md) for
source dependencies and the [study guide](migration-studies.md) for phase
and decision rules. Restore separate host integrations only in their own
authorized installations.

## Identify the reader

The two earlier implementations can be distinguished by their features.
Column A refers to the line with ordered scans and projections. Column B
refers to the line with adopted plans and investigation records. Use the
producing implementation's retained identity to resolve ambiguity. A shared
version string cannot identify an implementation.

| Original | A | B | Current reader and consequence |
| --- | --- | --- | --- |
| `language "1.0"` plus an exact module version | 1.0 | 1.0 | Parse and check the unchanged program. Retain original identifiers and byte positions for replay. New source requires new evidence. |
| `scicert-v1-local-module-lock/1` and `scicert-v1-module-identity/1` | 1 | 1 | `modules.validate_lock` reconstructs the graph. A module name or a resolved object alone cannot select a source. |
| `scicert-source-package/1` and `scicert-source-package-host/1` | 1 | 1 | `source_package.load_source_package` reads the exact manifest and explicit source roots. Remeasure host identity separately. |
| `scicert-typed-source/1` | 1 | 1 with optional investigation | `compiler.validate_compilation` recompiles. Preserve the original type table, questions, input addresses, bindings and denotations when present. |
| `scicert-reference-execution-plan/1`, `scicert-language-scientific-compilation/1`, `scicert-language-claim-compilation/1` | 1 | 1 | Inspect within the parent compilation. A detached fragment cannot establish source correspondence. |
| `scicert-source-execution/1` | 1 | 1 | `compiler.replay_source` reconstructs inputs, outcome, trace and budgets. A diagnostic or a resource limit can be the correct historical outcome. |
| `scicert-source-execution-refusal/1` | Absent | Absent | The current reader preserves the terminal refusal. Replay with the same limits. An enlarged budget starts a new attempt. |
| `scicert-language-public-workflow/1` | 1 | 1 | `api.inspect_workflow` reads the layers. `api.replay_workflow` additionally requires the original selections and support. |
| `scicert-language-certificate/1` and `scicert-language-request/1` | 1 | 1 | `certificates.decode_artifact` reads the certificate. Verify again against its separately selected request, declaration and proof environment. |
| `scicert-language-scientific-inspection/1` and `scicert-language-scientific-verification/1` | 1 | 1 | Rebind the unchanged source. Reopen the same requests, attachments and checker for verification. An admission alone cannot close a claim. |
| `scicert-scientific-answer-comparison/1` and `/2` | Both | Both | `api.inspect_answers` and `api.replay_answers` retain the original task and both answers. Preserve the native scope of version 2. |
| `scicert-composed-workflow-native-review/1` | 1 | 1 | Inspect the conditional proof record. Recheck its premise set and each selected native input before reuse. |
| `scicert-study-prediction/1` and `scicert-study-review/1` | 1 | 1 | Replay the original phase. An evidence plan and its assessment can share a wrapper but have different authority. See the study guide for the earlier decision vocabularies. |
| Simulation, inference and paired change | Separate earlier interfaces | Earlier investigation declarations | Use `api.simulate`, `api.estimate` or `api.cycle` with the corresponding current receipt. Historical summaries cannot substitute for a full execution. |

## Inspect an unchanged original

For a saved execution, use the digest from the original inventory. Replace
`RECORD_PIN` with the selected `sha256:` value. A digest recomputed from
a disputed copy cannot settle which bytes were selected.

```sh
scicert language inspect run.json --record-format scicert-source-execution/1 \
    --record-sha256 "$RECORD_PIN"
```

The same operation is available as
`scicert.language.v1.api.inspect_compatibility(raw, expected_format=..., expected_sha256=...)`.
It reads one bounded document. It performs no source execution, new proof,
approval, host selection or observation access. The return code 0 means a
record disposition is available. Read `status` and `next_action`. An
unmatched type, digest, incomplete pair or malformed envelope exits 2.
Plain `inspect` retains the original display and status conventions.

| Disposition | What to do |
| --- | --- |
| `ORIGINAL_ENVIRONMENT_REQUIRED` | Restore the recorded frontend for historical replay. Keep a current compilation separate. |
| `SOURCES_REQUIRED` or `RECONSTRUCTION_REQUIRED` | Supply the exact imports in the original order and reconstruct the binding or program. |
| `REPLAY_REQUIRED` | Use the appropriate replay reader with complete inputs, original support and unchanged limits. |
| `REVIEW_REQUIRED` | Re-establish the external proof, host or scientific selection before using the result. |
| `REFUSAL_RETAINED` | Preserve the failed stage, resource costs and recorded reason. Check the original refusal first. |

Inspection checks selected fields, bindings and internal identities where
the format provides them. A maliciously resealed record can be internally
consistent. Only reconstruction against independent originals tests its
correspondence. The reader never infers a format from spare fields, rewrites
a version, selects another checker, strips a failed branch or fills in a
missing observation. For a solver publication supply the selected solver
packet and request. A published mathematical certificate needs its preparation
and independent proof environment. Dedicated readers remain necessary for
these records.

## Decide whether earlier evidence still applies

1. Reconstruct the original before comparing results. Keep the same data
   cutoff, uncertainty model, budgets and decision rule. A missing original
   leaves the comparison unresolved.
2. Keep physics and observations fixed and refine the solver. Compare the
   crossing interval and mass balance with an independent reference or
   a justified error bound. A changed crossing outside that bound calls
   for an investigation of stability, event location and convergence.
3. Restore the original numerical settings. Change only the gauge support,
   then compare like intervals in the same units. Independent information
   is needed to distinguish observation bias from model discrepancy.
4. Change the physical law in a new version. Select a fresh fit, prediction
   and independent evaluation. Retain unresolved alternatives when the
   observations cannot distinguish them. Recheck dependent theorem premises
   even when the arithmetic result is unchanged.

A narrower computed interval alone cannot establish lower physical error.
One better warning supplies no evidence of a reusable improvement procedure
without a separate comparison on new problems.
