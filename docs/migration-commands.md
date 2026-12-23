# Migrating commands and Python calls

A changed benchmark result may reflect a different model, data window,
numerical setting or checker. Retain enough information to tell them apart.
Keep the original installation, source bytes, imports, data, compiler identity,
limits, requests, receipts and original command line together. Record a
second run separately. If you cannot reconstruct the first one, describe
the comparison as unresolved.

## Pick the correct entry point

| Operation | Command | Equivalent entry point |
| --- | --- | --- |
| Scientific language | `scicert language` | `scicert-language`, `python -m scicert.language.v1` |
| Root verifier and evidence tools | `scicert` | `python -m scicert`, `python -m scicert.cli` |
| Signed validation records | `scicert campaign` | `python -m scicert campaign` |
| Training and release ancestry | `scicert training` | `python -m scicert training` |

Both earlier 1.0 implementations use these entry points. The word
`language` matters. For example, `scicert replay` takes a bundle.
`scicert language replay` takes scientific source and an execution
receipt. A workflow needs `replay-workflow`. A study review uses
`study --receipt` or `replay-study`, depending on how it was created.
Do not switch readers to get a more favorable result.

Use the installed command definitions to resolve argument order, defaults
and supported profiles. These queries require no scientific evidence.

```sh
scicert profiles
scicert-language capabilities --command study
scicert-language capabilities --profile exact-computation/1
scicert-language capabilities --manual
```

For an editor, `capabilities --editor` gives structured metadata.
If a command needs a separately installed checker, preserve the original
installation and ask the evidence custodian to select the appropriate
environment. A general command cannot confer that checker's authority.

## Which 1.0 interface did you use?

The source header alone cannot distinguish the two earlier distributions.
The following table uses recognizable options in the original help or
recorded command. Keep the original build identity as the authoritative
reference.

| Earlier interface | Current route | What to carry forward |
| --- | --- | --- |
| Both had `compile`, `run`, `run-compiled`, `replay`, `certify` and `replay-certificate` | Keep the same names | Preserve exact source, each `--dependency`, binding, input encodings, limits, artifact and receipt. Supply the independent request again for certification. |
| Both had `workflow`, `replay-workflow`, `inspect-scientific` and `verify-scientific` | Keep the same names and distinguish inspection, execution and verification | Keep named `--request BINDING=PATH` and repeated `--attachment PATH` inputs separate from the single workflow `--certificate-request PATH`. Retain host selections and proof environment when required. |
| The interface with `project-tensors`, `project-inquiry`, `project-calibration` and `ordered-scan` | All four commands are retained | Pass the corresponding plan and its selected digest together. Preserve exposed inputs, slot names and ordering. For scans keep `--inputs-sha256`, each `--column`, `--width`, `--max-blocks` and `--max-steps`. Use `--review-manifest` for a complete archive. |
| The interface with `study --adopt-plan` | Keep `--adopt-plan FILE --adopt-plan-sha256 DIGEST` | Reuse the exact reviewed plan bytes and independently selected digest through issue, assessment and replay. Replan after changing the equations or imports. |
| Both had `study --dependency` and `--parent-dependency` | Repeat each option once per selected module | For `--plan --parent OLD.sci`, omitted parent modules inherit the supplied current modules. Explicitly select earlier modules if they changed. Use `--no-parent-dependencies` for a parent that used no supplied modules. |
| Both recognized retained execution records | `inspect FILE` still reads supported records. The optional pair `--record-format FORMAT --record-sha256 DIGEST` selects a particular original for compatibility guidance. | Supply the original raw digest from an independent record. Changing whitespace changes that digest. A successful inspection leaves all execution and proof claims to the relevant replay. |

### New investigation and trace routes

Use `diagnose SOURCE --json` to find unresolved requirements and
`diff BEFORE AFTER --why ADDRESS` to trace the effect of an edit.
An authored investigation can have separate `simulate`, `estimate` and
`cycle` requests. Preserve the source, imported equations and selected
`--binding` for each. Save a full receipt with `--output`. Use `--replay
FILE` to reconstruct that request. A plan alone establishes no execution.

For lengthy exact calculations use `trace-run` with a fresh `--directory`.
Retain the original input map, binding, execution limits and
`--segment-events`. Use `trace-checkpoint --directory DIR` for discovery.
For a checkpointed ordered scan add `--ordered-scan` to the discovery
command. Discovery cannot approve a checkpoint. Once selected independently,
a trace prefix uses `trace-resume --resume DIGEST` or its `--checkpoint`
alias. A complete trace uses `trace-replay --review-manifest DIGEST`.
Ordered scans use `ordered-scan --checkpointed` on the first run and
`ordered-scan --resume DIGEST` with the same inputs and cumulative limits.
Preserve the separate reconstruction charges with `--accounting FILE`.

## Preserve a calculation while changing installations

For a pure, self-contained source declaring `result` with no external
inputs, run the following sequence in a fresh working directory containing
`model.sci`. Repeat `--dependency PATH` on every source operation when the
program imports other supplied modules.

```sh
scicert-language check model.sci --json
scicert-language compile model.sci --output current.typed.json
scicert-language validate-compilation model.sci --artifact current.typed.json
scicert-language run-compiled model.sci --artifact current.typed.json --output current.run.json
scicert-language replay model.sci --receipt current.run.json
```

Use `--inputs FILE` on execution for a program with declared inputs.
Use exact tagged values and retain the original map. Keep the full
artifact from `--output` separately from the compilation summary on
standard output. `HOST_SOURCE_CORRESPONDENCE_MATCH` means the current
compiler reconstructed the same artifact. A formal compilation proof
requires its own evidence.

If the modules were independently locked, pass both `--module-lock FILE`
and `--module-lock-sha256 DIGEST` to `check` and `compile`. The same pair
is available for `workflow` and `replay-workflow`. A lock describes
originals, so you must still supply those sources. `lock-modules` creates
a proposal. A reviewer selects the exact bytes separately. Plan comparisons
have separate `--parent-module-lock` and `--parent-module-lock-sha256`
controls. Never use a current pin to describe an earlier import graph.

### Python callers

| Import | Supported uses |
| --- | --- |
| `from scicert.language.v1 import compiler` | `compile_source`, `validate_compilation`, `run_source`, `run_compiled`, `replay_source` |
| `from scicert.language.v1 import api` | `run_workflow`, `inspect_workflow`, `replay_workflow`, `verify_compiled`, `study_source`, `study_file` |
| `from scicert.language.v1 import api` | `simulate`, `estimate`, `cycle`, `inspect_compatibility` for the newer requests |
| `from scicert import api` | `verification_profiles`, `verification_result_schema` and `verify` for bundles |
| `from scicert import sdk` | `migrate_legacy_receipt` for retained declaration metadata |

Pass bytes when the exact source representation matters.
`compiler.compile_source(source, dependencies, expected_lock=lock)`
accepts original lock bytes. `api.run_workflow` and `api.replay_workflow`
use `module_lock` with `module_lock_sha256`. They return structured layer
outcomes. Preserve the original request separately from the recorded
result. In `api.study_source`, `parent_dependencies=None` inherits the
current explicit module selection and `parent_dependencies=()` selects
no supplied parent modules. Use `adopted_plan` and `adopted_plan_sha256`
for the reviewed study plan. `api.study_file` supports file-based inputs.
The byte API takes a supplied asset reader when needed.

## Interpret each response in its own scope

Read standard output, standard error, saved evidence and the process
status together. Exit 0 describes the requested operation. It can coexist
with inconclusive results, open obligations or a failed physical hypothesis.

| Command family | Exit 0 | Exit 1 | Exit 2 | Exit 3 |
| --- | --- | --- | --- | --- |
| `run`, `run-compiled`, `replay` | Successful computation | Retained failure or terminal refusal | Invalid input, failed replay or output error | — |
| `workflow`, `replay-workflow` | Replayed exact computation or established verification | Execution failure or completed adverse verification | Malformed evidence, earlier rejection or replay error | Unsupported scope or completed replay with an unestablished verification |
| `verify-scientific` | Host verified | Rejected | Input or receipt error | Open or resource limited |
| `certify`, `replay-certificate` | Accepted or established | — | Command or evidence error | Well-formed but unestablished verification |
| `check-study`, `replay-study` | Supported or verified | Balance failed or refuted | Invalid input or replay error | Other retained scientific status |
| `simulate`, `estimate`, `cycle` | Completed analysis, including conditional, empty, truncated, inconclusive, open or rollback outcomes | Refused | Usage, file or replay error | Simulation paused |
| `trace-run`, `trace-resume`, `trace-replay` | Successful computation | Other retained terminal outcome | Invalid selection or error | Paused |

For `study`, a successful plan, documentary inspection or prediction can
exit 0 before observations are assessed. `SUPPORTED` exits 0, `REFUTED`
and `BALANCE_FAILED` exit 1. Preserve unresolved outcomes and inspect
the full report. At the root, an open scientific-chain preview exits 3.
A root `assess` call exits 0 only for `QUALIFIED_FOR_USE`. Do not apply
language execution codes to the root verifier.

### Recovery without changing history

* For `CLI_USAGE`, supply exactly the required arguments. For
  `MODULE_LOCK_SELECTION` or `MIGRATION_SELECTION`, recover the missing
  member of the pair or obtain the original selected bytes and digest.
* For `COMPILED_SOURCE_MISMATCH`, compare byte identities, dependencies,
  bindings, evidence and compiler. Rebuild into a fresh path and keep the
  old artifact.
* For `RECEIPT_IDENTITY` or `REPLAY_MISMATCH`, retain the original failure,
  inputs, budgets and underlying trace. Reproduce with the original checker.
  If the original is unavailable, keep the claim unconfirmed.
* A terminal execution refusal can retain the failing stage and work
  counters. A later write failure can also leave `terminal` in the error
  report on standard error. Preserve that report and any existing file.
  Replay a refusal with the original inputs when required.
* `scicert migrate-receipt RECEIPT --source-version VERSION --target-version
  scicert-scientific-types/0.1` accepts the legacy metadata fields
  `source`, `request`, `conclusion`, `authority` and `assumptions` for
  `scicert-bundle/0.2`, `scicert-common/0.3`, `scicert-common/0.4` and
  `scicert-model-mean/0.1`. It preserves the assumptions and authority
  and records `NOT_ADMITTED`. Keep complete execution receipts with their
  own replay commands. `rebind` is an explicit edit that requires fresh
  verification.
