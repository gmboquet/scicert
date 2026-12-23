# Known limitations

SciCert Core 0.2.0b2 is a research preview.

## Evidence and scientific scope

- Distribution, mathematical verification, empirical qualification and
  recursive self-improvement are separate claims. A receipt or successful
  example establishes only its recorded scope.
- Constructed readings in the examples are not independent field
  observations. They can exercise a numerical or evidence rule but cannot
  establish predictive skill at a field site.
- An indistinguishable pair of physical explanations, an exhausted resource
  bound or missing independent evidence leaves a result unresolved. A point
  estimate or agent vote must not conceal that uncertainty.
- Passing the included checks does not establish general field accuracy,
  production readiness or improvement on previously unseen problems.

## Language and numerical methods

Use `scicert language capabilities --manual` and the [feature tables](features.md)
for the actual registered operations. Support is limited to the stated
profiles, types, units, method premises and resource bounds. A method listed
for one equation structure is not automatically valid for a changed law,
discontinuity, frame or measurement operator. Refinement limits and
inconclusive threshold crossings are explicit outcomes, not successful
approximations.

The examples include constructed measurements. For a field study, supply
your own observations, rights information and evidence of independence.
The equation reader checks metadata. It never reads the original papers or
certifies their claims.

## Platforms and proof checking

The preview uses Python 3.12 on macOS. The package declares Python 3.11 or
later. The included scientific checks do not establish compatibility on
every interpreter or platform.

Native proof checking requires Lean 4.24.0, the Lake dependencies and the
corresponding proof sources. The Python package includes the sources.
Supply the compiler and dependencies separately. A missing proof backend,
missing premise or changed import leaves the corresponding formal claim
open.

## Reporting and recovery

Report unsupported behavior with the smallest shareable reproducer and its
scientific context through the [support guide](support.md). Keep the original
installation, inputs and receipts. Use a separate environment for an upgrade
or [recovery](rollback.md). Keep a copy of each failed or interrupted run.
