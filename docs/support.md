# Support and reporting

SciCert Core is research software. The scientific language is versioned
separately from the package, checker, study profiles and evidence records.
An accepted input under one build can need new verification under another.
Keep the exact producing installation available for historical work.

## Determine the supported scope

Use `scicert language capabilities --manual` to read the available
operations. Narrow the selection with `--command` or `--profile`.
The [feature reference](features.md) gives the scope of each family.
A listed feature is available for its stated inputs and assumptions.
It carries no blanket guarantee of accuracy or scientific qualification.

Use Python 3.12 for the contributor preview. The package metadata permits
Python 3.11 or later, but other versions have no preview compatibility claim.
Native proof requests also need the declared proof dependencies and selected
checker environment. A missing checker, unavailable original or expired
selection can prevent verification.
Retain the resulting diagnostic. A fallback calculation cannot establish
the unavailable proof.

## Decide what to report

| Situation | Useful next action |
| --- | --- |
| Rejected source | Reduce it to the smallest declaration that exhibits the issue. Keep the source span, units and exact error code. |
| Unexpected numerical result | Supply an independent estimate or limiting case, the step sequence, requested bound and observed discrepancy. |
| Contradicted observation | Report the model, support, datum and uncertainty of the measurement. Identify any data used in fitting. |
| Inconclusive comparison | State which alternatives remain and what measurement or narrower bound could distinguish them. |
| Replay mismatch | Follow the [migration guide](migration.md) to compare versions, original bytes, dependency and input selections. |
| Possible disclosure or sensitive defect | Contact the distribution maintainer through a private reporting channel. Withhold secrets, credentials and protected data. |

Use the public issue channel for ordinary bugs, scientific discrepancies and
documentation fixes. Include the version, command, expected and observed
behavior, information available at decision time and the smallest shareable
example. Report changes to the procedure separately from changes in a single
result. A redacted copy may help describe the problem. Keep the original
privately for exact replay.

For a credential, private-data disclosure or security vulnerability, do not open
a public issue. On GitHub, use the repository's **Security → Report a
vulnerability** channel. If that channel is unavailable, use the repository
owner's listed private contact and wait for instructions before sending
sensitive material.

## Updating an installation

Install a new version in a separate environment. Keep the old receipt and
installation until you have reconstructed the result and understood any
difference. For incompatible formats, restore the original reader and
create a separate current record. Preserve any failed attempt. Do not
rewrite an old receipt to make it acceptable to a new checker.

Read the [contribution guide](../CONTRIBUTING.md) for examples of useful
scientific reports and source changes.
