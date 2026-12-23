# Build and test SciCert Core

Use Python 3.12 for this preview. Run the commands from the directory
containing `pyproject.toml`. The examples use a POSIX shell.

## Run the scientific tests

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -c constraints.lock '.[test]'
python -m pip check
python -m pytest -q
```

The tests use constructed inputs. They check local conservation, error
bounds, mesh refinement, paired comparisons and the treatment of evidence.
The [first study](first-study.md) exercises the installed command and
replays a forecast against an observation.

## Optional weather data

The [GRIB2 reader](../src/scicert/language/v1/studies/forecast_grib.py)
uses ecCodes to decode selected forecast messages. Install the Python
bindings with `python -m pip install '.[grib]'` and supply a compatible
native ecCodes library for that operation. The examples and tests do
not use this optional decoder.

## Build a wheel

```sh
python -m pip wheel --no-deps --wheel-dir dist .
```

The build uses the backend version in [pyproject.toml](../pyproject.toml).
The wheel contains the Python package, scientific specifications and proof
sources. Use the source archive for the tutorials, tests and example data.

For an offline build, point pip at a local directory containing the build,
runtime and test dependencies before running these commands.

```sh
export PIP_NO_INDEX=1
export PIP_FIND_LINKS="$HOME/wheels"
```

[Dependency constraints](../constraints.lock) specify versions. Retain the
archive hashes as well if you need to reproduce an exact installation.

## Check formal claims

The numerical examples run without Lean. For the optional
[worked proof](../src/scicert/proofs/Examples/DiffusionValidation.lean),
use Git and Lean 4.24.0 with Lake. The [toolchain](../lean/lean-toolchain)
selects the Lean release. The [Lake project](../lean/lakefile.toml) pins
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)
at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Its eight
companion revisions are in the [manifest](../lean/lake-manifest.json).

From the repository root, run the command in a subshell. A first
build needs access to the public dependencies or a compatible local
cache. Keep the manifest unchanged when reproducing this example.

```sh
(cd lean && lake build Examples.DiffusionValidation)
```

Look for the axiom reports for `output`, `coupled`, `loss_stability`
and `lossCoverage`. The [scope table](diffusion-validation.md#what-the-proofs-cover)
lists their assumptions. This target checks the worked statements and
their imports. It does not issue a certificate for a particular Python
run or establish an observation's origin.

A native claim requires a successful check of the relevant proof and its
premises. See [known limitations](known-limitations.md) for the scope of
this preview.
