# Restore a previous installation

To investigate a changed result, keep the current installation and the
original evidence intact. Restore the earlier version in a separate
environment. Record the Python version, package version, source or wheel
digest and any native proof dependencies used for the original run.

## Install a retained version

Check the archived source against the digest saved with the study. Unpack
it into a new directory and run these commands at its root with the
original Python version. This example uses Python 3.12.

```sh
python3.12 -m venv .venv-restore
. .venv-restore/bin/activate
python -m pip install -c constraints.lock .
python -m pip check
```

If you retained the original dependencies, use the
[offline installation settings](building.md#build-a-wheel) before installing.
A matching package version alone cannot identify all the original bytes.
Record missing dependencies or changed versions as limits on the comparison.

## Compare the two runs

Use a copy of the original inputs. Keep each forecast paired with its
source and receipt. Record the replay output in a fresh directory and compare
the scientific claim, numerical bounds, evidence and diagnostic messages.
The [first study](first-study.md) shows how a small change can affect a
threshold decision.

If the older result cannot be reproduced, keep both outcomes and the
commands that produced them. Describe any consequences for downstream
results in a [discrepancy report](support.md). A restored installation
can reproduce an error as faithfully as a correct answer.
