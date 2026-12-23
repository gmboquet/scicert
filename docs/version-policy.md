# Versions and reproducibility

The SciCert Core package version is **0.2.0b2**. The examples use language
version **1.0**. These numbers identify different parts of a study.

| Identity | What it identifies |
| --- | --- |
| Package version | The Python distribution and its declared dependencies |
| Language and module versions | The syntax, typing rules and scientific declarations used by a source file |
| Study profile | The operations, limits and evidence required for a study |
| Checker and registry identities | The implementation and capabilities used to check a result |
| Receipt | The original source, inputs, limits, evidence and outcome of one execution |

## Package versions

Package versions follow PEP 440. The `b2` suffix denotes a second beta.
The command below prints the version of the installed Python distribution.

```sh
python -c 'from importlib.metadata import version; print(version("scicert"))'
```

## Comparing results across versions

Keep the original source, dependency versions, input files, receipt and
checker identity together. For native proofs, also record the Lean
toolchain, imports and proof environment. Verify the archive digest when
restoring a saved installation.

A new reader may accept an old document even when the calculation,
evidence requirements or proof premises have changed. Compare the original
and new outcomes in separate directories. Preserve both results if they
disagree. The [migration guide](migration.md) describes compatible formats
and the [recovery guide](rollback.md) explains how to restore a study.
