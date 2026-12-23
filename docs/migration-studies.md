# Moving a scientific study between versions

Start with the question that the earlier record answered. For example,
replacing an instantaneous gauge with an interval mean can change whether
a flood warning arrived on time even if the computed discharge stays
identical. Retain the old prediction and its observation window. Issue the
revised prediction before inspecting the comparison measurements. If those
measurements are already known, describe the comparison as an exposed
analysis. An independent test needs new evidence.

## Identify the document

Keep the original bytes, including whitespace, with the source and library
bytes, module versions, selected lock and plan files, numerical settings,
data identities, proof materials, checker, registry and original reviewer
selection. Retain the full record even if its summary is easier to read.

| Retained record | How to recognize it | Operation |
| --- | --- | --- |
| Affine prediction | `format = scicert-study-prediction/1` | `predict-study`, then `replay-study --receipt` without confirmation inputs |
| Affine comparison or registered method | `format = scicert-study-review/1` and the original scientific profile | `check-study` and `replay-study --receipt` with the original `--data NAME=CSV` and `--forecast`, or the method's `--inputs` and required `--provider` |
| Authored plan | `format = scicert-study-review/1`, `profile = scicert-author-study-plan/1` and a `target` | `study --plan`. Replay with `--plan --receipt` and the same parent and dependencies |
| Evidence prediction, checkpoint or assessment | `format = scicert-study-review/1`, `profile = evidence-study/1`, `issuance` and `specification` | `study` with the original phase and `--receipt` for comparison |
| Standalone typed prediction | Review profile `scicert-typed-study-prediction/1` | `study --issue-only --original` with the exact typed input map. Repeat with `--receipt` for replay |
| Documentary study | Review profile `documentary-review/1` | `study` for the original records. `DOCUMENTARY_ONLY` leaves accuracy and authenticity open |

The first two records use `predict_study`, `check_study` and `replay_study`
from `scicert.language.v1.studies`. For an authored program, use `study_file`
or `study_source` from `scicert.language.v1.api`. These names preserve the
distinction between a file-based study and one supplied entirely as bytes.
The CLI examples here are subcommands of `scicert-language` or
`scicert language`. Use `--output` with a new location to keep the full result.

## Evidence study editions

Both earlier producers used the same outer label. Determine edition from
the retained contract under `contract` in a plan or `specification` in a
receipt. A version on the study's own module names a scientific source
revision. It cannot identify a producer.

| Edition | Source and lock representation | Decision interpretation |
| --- | --- | --- |
| Earlier support reader, `support/1` | Installed `science.*` modules or supplied originals. With imports the document has `libraries`, `prediction_lock` and `assessment_lock`. The last two are digests. | A gap can follow from support alone. A legacy contrary criterion could depend on that gap. The recorded terms include `SUPPORTED`, `CONTRADICTED` and `CONFLICTING_CRITERIA`. |
| Earlier staged reader, `staged/1` | `module_locks` stores the complete prediction and assessment locks for imported equations. Staged fields can include a cohort, checkpoints, unit series, standard-source selections or an explicit resolution gate. | An explicit gap requires the measured effect. The signed outcomes are `POSITIVE`, `NEGATIVE` and `CONFLICT`. A resolution gate may leave either direction open. |
| Current, `scicert-evidence-contract/2` | `contract_format` and `gap_basis` are explicit. Imported equations retain both full locks and digest projections. A registered block predictor also retains its own lock. | `disposition` and `contrast_disposition` preserve the two vocabularies. A gap can concern support or effect. The contrary test must be independent of the gap and verdict. |

For a support-only criterion, failing to establish support leaves the result
unresolved. A signed contrary conclusion needs either an explicit criterion
or an applicable resolution rule. An evidence gap takes precedence over
the sign. A true support test and true contrary test together indicate
conflict. The earlier readers also treated whitespace in a gap message
differently. Inspect the original string and decision before revising it.

The read-only functions live in
`scicert.language.v1.studies.evidence_contract`.

* `read_contract(document, edition=...)` accepts the inner specification.
  Supply original bytes to retain their spelling. Supplying a decoded
  mapping yields its canonical encoding.
* `read_retained_study(raw, original_sha256=..., edition=...)` accepts an
  entire evidence plan or receipt. Supply its previously recorded byte
  digest in `sha256:` notation. The result preserves `original`, the original
  checker and registry, source identity, edition, phase, decision rule,
  lock digests and any plan identity. It never opens a measurement.
* Omit `edition` when the tag or the fields identify one version. For an
  untagged common subset, select `support/1` or `staged/1` **only** when
  independent records identify the producer. Leave the edition unresolved
  otherwise. Mixing both lock representations in an untagged document,
  deleting a required field or changing a lock's authority is grounds for
  refusal. Preserve the original and request the complete record.

Inspection checks the supplied identities and selected structural
relationships. Confirming the computation requires replay with the
original implementation, original proof environment and authorized inputs.
Editing a version label or recalculating a digest on edited content cannot
recover that evidence. A proof for the predictor concerns only its stated
bindings, premises and scope. Keep empirical qualification, use permission,
training eligibility and transfer to another problem separate.

## Resume or revise

1. Inspect the source with `study model.sci --plan`. For a revision, add
   `--parent earlier.sci`. Repeat `--dependency` for the selected current
   originals and `--parent-dependency` for the earlier ones. By default the
   earlier source inherits the explicit current originals. Choose
   `--no-parent-dependencies` or `parent_dependencies=()` for a parent that
   needs no supplied modules. Resolve installed imports for each source
   independently.
2. The program may select version 1 of `science.rates`, `science.scores`,
   `science.comparison` or the `scicert.standard` modules `support`,
   `comparison` and `scores`. Supply exact original bytes for a recognized
   retired edition. Select names explicitly for standard or adjacent
   imports. `study_file` can resolve adjacent modules where the source
   opts in with `libraries = "adjacent"`. `study_source` takes its originals
   explicitly. Keep equation modules separate from observational inputs.
3. For a native evidence prediction using imported equations, use a
   separately reviewed plan made without a parent comparison. Supply
   `--adopt-plan` with `--adopt-plan-sha256`, or `adopted_plan` bytes and
   `adopted_plan_sha256`. The file digest includes all bytes. The plan's
   own `identity` covers its content before the identity field was added.
   Repeat the selection for issue, assessment and replay. Keep the same
   proof backend and selected original materials.
4. Save a prediction with `--issue-only`. Supply its complete result to
   `--issued` before opening measurements. For ordered checkpoints, use
   each saved checkpoint as the next predecessor. Reopening the same
   phase requires its predecessor **and** the result selected by `--receipt`.
   Keep observations beside the source or explicitly choose `--data-root`
   for an unpacked evidence study. A different physical path cannot
   excuse a change in the original data.
5. Review `change.prior_receipts_stale`, `change.evidence_impact` and
   `change.paired_comparison_requires_readoption`. Changing the control,
   support criterion, score, observation operator or procedure can change
   the comparison itself. Freeze the new comparison and retain evidence
   of what information was available at issue. Reusable definitions do
   not confer access to prior observations.

## Scientific graphs

A `scientific-rsi/1` study and a `scicert-scientific-investigation/1`
investigation support graph planning. With `study --plan` use
`--module-lock` and `--module-lock-sha256` together to select the exact
`scicert-v1-local-module-lock/1`. A parent selection uses the corresponding
`--parent-module-lock` and `--parent-module-lock-sha256` with `--parent`.
Supply all sources independently. A phase digest from an evidence study
cannot reconstruct a graph lock. Changing selected lock bytes can make a
prior receipt stale even if the graph has the same visible equations.

Use the following operations for calculations declared in an investigation.
Each accepts `--binding`, repeated `--dependency` and a saved result with
`--replay`. The matching API in `scicert.language.v1.api` takes the decoded
`receipt` and original bytes.

| Operation | Format | Interpretation |
| --- | --- | --- |
| `simulate` | `scicert-investigation-simulation/1` | Restore the trace selection for replay. A paused trace needs `--trace-directory` and the checkpoint identity under `--resume`. |
| `estimate` | `scicert-investigation-inference/1` | An empty feasible set is a scientific result. Truncation leaves unexplored alternatives. |
| `cycle` | `scicert-graph-cycle/1` | Compare the baseline and the declared change under the same scenario. A contrast can motivate another study. It cannot establish improvement on unseen problems. |

## Refusals and exit codes

* `STUDY_SCHEMA` indicates an unidentified or inconsistent evidence
  edition, lock, scope or phase. `MODULE_LOCK_SELECTION` requires the
  exact selected lock and its independent digest. A mismatched reconstructed
  lock calls for the original imports, order, symbols and linked source.
* `STUDY_PHASE` indicates incompatible controls. `STUDY_CONTRACT` can flag
  a changed selection, predecessor or original. `STUDY_REPLAY_MISMATCH`
  indicates an incompatible or changed saved result. Identify the first
  difference and keep the failed record before issuing any replacement.
* For `study`, exit 0 includes a completed plan, prediction, checkpoint,
  documentary review or supported result. Exit 1 covers a refutation
  or failed balance, 2 an invocation or contract error, and 3 a remaining
  unresolved outcome. For `predict-study`, `check-study` and `replay-study`,
  exit 0 means `VERIFIED` or `SUPPORTED`, 1 means `BALANCE_FAILED` or
  `REFUTED`, and 3 covers other returned statuses.
* For `simulate`, `estimate` and `cycle`, exit 1 means `REFUSED` and 2
  indicates an invocation or replay error. A paused simulation exits 3.
  Other returned outcomes exit 0, including `INCONCLUSIVE`, `OPEN` and
  `ROLLBACK` where applicable. Read the outcome and uncertainty bounds
  before acting on the process exit code.
