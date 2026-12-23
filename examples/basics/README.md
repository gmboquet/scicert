# Exact calculations and a probability claim

[All examples](../README.md) · [Installation](../../README.md#install-and-run)

Start here to see how a value in a `.sci` file becomes a result you can
replay. Run the following from the repository root. The first two programs end
with a binding named `result`.

```sh
out=$(mktemp -d)
for name in moments exact_complex; do
  file="examples/basics/$name.sci"
  scicert language run "$file" --output "$out/$name.json" > /dev/null
  python -c 'import json, sys; print(json.load(sys.stdin)["value"])' < "$out/$name.json"
  scicert language replay "$file" --receipt "$out/$name.json" > /dev/null
done
```

The commands save the full JSON records and print only the values.
Inspect them alongside the last lines of each source.

## Why divide by three?

[Sample moments](moments.sci) uses a loop to sum squared departures of
1, 2, 3 and 4 from their mean, 5/2. The sum is 5. Dividing by the sample
size minus one gives sample variance **5/3**. The calculation uses exact
rationals. It says nothing about whether those four readings were sampled
independently.

**Try a change.** Add 10 to every observation in a copy. The mean should
increase by 10 and the variance should remain unchanged.

## Which operations preserve phase?

[Complex amplitude](exact_complex.sci) starts with `(3 + 4i) m`. The
stored phasor is its conjugate, `(3 − 4i) m`. The squared magnitude is
**25 m²**. The phase comparison is true because it compares the original
with twice itself. It does not compare the original with its conjugate.

## Inspect an ideal measurement sequence

[Ordered measurements](ordered_measurements.sci) declares a probability
claim. Parse it from the repository root to inspect the order of the
operations.

```sh
scicert language parse examples/basics/ordered_measurements.sci
```

A state pointing along positive z is unchanged by a z measurement whose
outcome is discarded. Discarding the next x outcome removes the remaining
z component. The final positive z probability is **1/2**. Conditioning on
an outcome would describe a different experiment.

Parsing only displays syntax. The separate `prove-qubit-claim` command
requires a selected source digest, a trusted proof environment with its
manifest and dependencies, and fresh proof and receipt files. Use
`scicert language prove-qubit-claim --help` to inspect the requirements.
The claim concerns an ideal model. It supplies no experimental shot data.

**Next** · [Compare a prediction with a reading](../balances/README.md).
