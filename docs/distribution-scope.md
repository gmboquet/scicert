# SciCert Core distribution scope

SciCert checks a scientific claim against its stated equations, measurements
and assumptions. An accepted calculation can still describe the wrong
physical process. Keep the observations, alternatives and limits of each
conclusion with the study.

## What the files contain

* The `scicert` package supplies the scientific language, numerical methods,
  uncertainty and evidence tools and a general interface for proof checking.
  The source includes Lean declarations. The declarations alone establish
  no kernel result on your installation.
* The scientific programs are independent examples. Select one program
  and the libraries it imports. Names can recur across studies.
* The demonstration readings are constructed values for studying the effects
  of a change in assumptions. They do not measure predictive skill in the
  field. A stored example approval of `null` grants no authority.
* A trust snapshot or independent evidence must come from its custodian.
  No such authority accompanies the distribution. A missing prerequisite
  should leave the corresponding scientific claim open.

## Source credits

The [MIT license](../LICENSE) covers SciCert contributions. The Python
distribution also includes Apache-2.0 Mathlib sources. Its package
metadata lists both licenses. The GeoLean
support routines retain shared project attribution. Keep the [third-party
notices](../LICENSES/) with the source. Dependencies installed separately
have their own terms.

### Mathlib source and changes

The 78 included Mathlib files come from mathlib4 revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. References to the upstream
license in their headers refer to the [Mathlib Apache 2.0 license](../LICENSES/mathlib-Apache-2.0.txt).
Each file retains its upstream author credits.

* [EnergyCompletion.lean](../src/scicert/proofs/semantic-bridge/energy-spaces/EnergyCompletion.lean)
  is the unchanged `Mathlib/Analysis/InnerProductSpace/Completion.lean`
  by Zhouhang Zhou, Sébastien Gouëzel and Frédéric Dupuis. SciCert uses a
  [local module name](../src/scicert/spec/model-graph-source-alias.json).
* In the [Foundation sources](../src/scicert/proofs/SciCert/Foundation/),
  SciCert redirected imports in 49 calculus, analysis and related modules.
  Another 25 files match the upstream source.
* SciCert adapted the namespaces and theorem references in `PolynomialExp.lean`,
  `SmoothTransition.lean` and `LaxMilgram.lean` to avoid collisions. These
  adaptations include explicit applications, local import paths and named
  axiom reports. The local source identity alone provides no proof of
  mathematical equivalence.

Every modified Mathlib file carries a modification notice next to its retained
upstream copyright and author header. The 25 byte-identical Foundation files and
`EnergyCompletion.lean` retain their original bytes without such an added notice.

### Mixle adapters

The six [Mixle adapters](../src/scicert/adapters/) provide interfaces for
discrete models, inference, PDEs, physics, simulation and statistics. They
share the same [MIT notice](../LICENSES/mixle-MIT.txt), including the
copyright attribution to Grant Boquet. The distribution includes the
adapters only. Separately installed dependencies retain their own terms.

### Shared sources

The [flood forecast](../examples/flood/forecast.sci) and
[paired revisions](../examples/flood/revisions.sci) import one
[flow library](../examples/flood/flow_library.sci). Two Lean modules
also appear under separate import paths. The
[proof manifest](../src/scicert/spec/model-graph-native.json) selects
those paths for the independent proof checker.

### External verification inputs

Historical model-mean replay needs its original decoder and selected
environment. The shallow-water input selection names a separate proof
renderer in the replay record. These external tools are outside this
distribution. The corresponding selection alone establishes no native
proof. Keep the original verifier and all inputs to reproduce an earlier
record.

## Finding the source behind a result

| Location | Why it is here |
| --- | --- |
| [Language](../src/scicert/language/) and [frontend](../src/scicert/frontend/) | Parse scientific declarations, check units and dependencies, and run studies and revisions. |
| [Numerics](../src/scicert/numerics/) | Evaluate operators, error estimates and enclosures under explicit assumptions. |
| [Core](../src/scicert/core/) and [specifications](../src/scicert/spec/) | Bind claims to input formats, checkers, limits and registry identities. Some formats describe external evidence with no bundled reader. |
| [Evidence](../src/scicert/evidence/), [campaigns](../src/scicert/campaign/) and [policy](../src/scicert/policy/) | Separate predictions from assessment, record attempts and check which evidence can support a decision. |
| [Packages](../src/scicert/packages/) and [proof support](../src/scicert/_vendor/geolean/) | Handle reusable scientific inputs and bounded proof replay. |
| [Lean sources](../src/scicert/proofs/) and [Lake project](../lean/) | State the mathematical premises and conclusions. The separate proof bridge uses its own module paths for selected sources. |
| [Examples](../examples/README.md), [guides](./) and [tests](../tests/) | Give runnable calculations, independent comparisons, failure cases and contributor guidance. |

This is a research implementation. Distribution, successful execution,
mathematical verification, validation for an intended use and evidence of
improvement on new problems each require separate decisions.
