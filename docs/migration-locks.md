# Migrating module locks and source libraries

Imagine that a warning calculation uses a local runoff law. The library
keeps its version string, but a change to a measuring interval now changes
the predicted peak. Keep the old calculation reproducible. Preserve its
source, all imported bytes, the exact selected lock, any package manifests,
the original implementation and its independent evidence. Give the changed
law a new version and evaluate it as a separate candidate.

## Which records can be read

Both earlier language 1.0 implementations use the formats below. The
current readers reconstruct the selected record under the current rules.
A matching version tag alone cannot show that two linked programs agree.

| Record | Format in both earlier implementations | Current interpretation |
| --- | --- | --- |
| Module | `scicert-v1-module-identity/1` | Exact language, declared name and version, original source SHA-256 |
| Complete graph | `scicert-v1-local-module-lock/1` | Root identity, dependency-first module inventory, import edges, retained symbols with spans, linked syntax digest and two false authority flags |
| Source library | `scicert-source-package/1` | Entry module, inventory and the canonical lock digest. The host separately selects the manifest bytes |
| Reviewed host | `scicert-source-package-host/1` | Identity of the selected installed implementation. A change needs a new review |
| Native graph report | `scicert-v1-module-native-report/1` | Historical evidence about exactly the predicates checked in the original environment |

The earlier linkers differed in their reserved primitives, scan bindings
and investigation scopes. The combined linker reserves both sets of
primitive names. Rename a conflicting declaration and its references in a
new source version. Check the resulting symbol table, local bindings and
source positions before trusting the revised model. The linker now also
supports typed component ports and selective component imports. Earlier
selective imports could resolve even where the native checker could not
verify their declaration closure. Keep any such refusal. A new claim needs
a new proof against the exact source graph and a report with
`original_selective_closure_checked` set to true.

## Restore or change a library

1. Restore the exact root and imported files, including original whitespace,
   line endings and unused declarations. The graph binds every supplied
   source. A selective import also binds its `only` list. A library can move
   to another root if names, versions and bytes still match.
2. Distinguish the digest of raw lock bytes, the canonical lock digest inside
   a source package and the digest of the raw package manifest. Reformatting
   JSON may preserve a parsed view and still break the raw selection.
3. Use `workflow` or `replay-workflow` with `--module-lock` and
   `--module-lock-sha256` for a separately selected lock. Repeat
   `--dependency` for explicit sources. For each local package use
   `--source-package MANIFEST SHA256` and provide its `--package-root`.
   Supply the original receipt for replay. Where package policy applies,
   retain the independent review, trust and material selections. A manifest
   cannot authorize its own activation.
4. For an intentional edit, create a separate proposal. For example,
   `scicert-language lock-modules warning.sci --dependency response.sci --output revised.json`
   proposes a lock. The `LOCK_PREPARED` result grants no qualification.
   `scicert-language package-manifest basin.response 2 --package-root libraries --output library-v2.json`
   proposes a package for the versioned library at
   `libraries/basin/response/2.sci`. Have the host select the intended bytes.
5. Repeat affected calculations, proofs and comparisons with independent
   observations. Keep the original and new receipts separate even when
   both programs return the same number.

The local graph allows 128 modules, up to 1,000,000 bytes per source,
4,000,000 aggregate source bytes and 16,384 linked declarations. Each lock
or source manifest is limited to 16,000,000 bytes. These are admission
limits. Native verification has additional bounds.

## Stable Python interfaces

`scicert.language.v1.modules.resolve(source, dependencies)` consumes explicit
bytes. `validate_lock(source, artifact, dependencies)` reconstructs a lock
from those bytes and compares a dict, JSON text or JSON bytes. An equal
view is returned independently. `Resolution.validate(artifact)` and
`validate_resolution(resolution, artifact)` rebuild from the cached original
sources. Retain the original files for later use. A serialized lock cannot
supply missing sources. `ModuleLoader` is the explicit local filesystem
reader.

`scicert.language.v1.source_package.author_manifest` and
`load_source_package` keep their name, version and digest contracts.
`SourcePackage` stores original bytes in dependency-first order with the
entry module last. `package_dependencies` merges exact shared modules.
`SourcePackagePolicy` also checks that the reviewed roster and installed
build match. An installed interface imported under `scicert.packages` has
its own identity. A local source cannot replace that interface.

## Refusal and recovery

| Diagnostic | First action |
| --- | --- |
| `MODULE_ARTIFACT_FORMAT` or `SOURCE_PACKAGE_MANIFEST` | Recover the original reader and matching version. Do not edit a format tag to force acceptance |
| `MODULE_ARTIFACT_INVALID` | Recover unambiguous JSON from the producer. Duplicate fields and non-exact JSON numbers are invalid |
| `MODULE_LOCK_SELECTION` or `SOURCE_PACKAGE_DIGEST` | Compare the selected raw bytes with the custodian's original. Preserve the failed selection |
| `MODULE_ARTIFACT_MISMATCH` or `SOURCE_PACKAGE_CLOSURE` | Inspect the named root, module position, interface, import list, symbol table or linked tree. Restore the original or obtain a new selection for a separate revision |
| `MODULE_IDENTITY_CONFLICT` or `SOURCE_PACKAGE_CONFLICT` | Separate conflicting releases. Search order cannot resolve different content with one identity |
| `MODULE_VERSION_MISMATCH`, `MISSING_MODULE` or `STUDY_LIBRARY` | Supply the original version and recognized bytes, or revise the import explicitly |
| `SOURCE_PACKAGE_BUILD` or `SOURCE_PACKAGE_ADMISSION` | Have the host review the exact package roster and installed implementation again |

A valid lock establishes source correspondence. The lock carries
`semantic_preservation_proved` and `scientific_qualification_established`
as false. Even a successful bounded native graph check leaves filesystem
admission and digest computation with the host. A new lock provides no
evidence that a runoff law or an instrument model is physically adequate.
