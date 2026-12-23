# Scientific usage quickstart

## Installed scientific-chain replay

The wheel includes the two controlled calibrated-history inputs and their
exact detached claims. From a fresh directory, package the compatible
input and use a current trust snapshot supplied by the host.

```sh
scicert package-scientific-chain --example compatible --output-dir case
scicert verify case/packet.json --backend exact-rational \
  --request case/selection.json --attachment-store case/store \
  --trust-snapshot host-trust.json --max-trust-age 300 --output report.json
```

The scoped host preview exits 3 and writes an `OPEN` receipt. Inspect
`outcome.scientific_result` for the checked enclosure, chronology mapping and
uncertainty channels. `outcome.proof_coverage` lists the open native branches.
`outcome.observed_host_wall_ns` records observed elapsed time for this process.
The outer receipt keeps empirical qualification and training eligibility open.

To change the withheld observations, package the separately pinned
`contradictory` input into a new directory and repeat the command with that
directory. The reported chronology obligation identifies incompatibility in the
joint dating offset. Each packet retains its own source and claim identities.

Select the raw SHA-256 of the saved report to prepare a portable copy.
The inspection command writes `report.html` and a replay request pinned to
the saved scientific result. The inspection describes the recorded preview.
The subsequent replay checks the originals again under current trust.

```sh
scicert inspect-scientific-chain case/packet.json --selection case/selection.json \
  --report report.json --report-sha256 "$report_sha256" --attachment-store case/store \
  --output-dir inspected
scicert replay inspected/packet.json --backend exact-rational \
  --request inspected/replay-selection.json --attachment-store inspected/store \
  --trust-snapshot host-trust.json --max-trust-age 300 --output replayed.json
```

Move the whole inspection directory to replay it elsewhere. Inspection exits
0 after opening the saved receipt and matching its original bytes. A matching
host replay exits 3 and keeps the same scientific digest even if elapsed time
changes.

A changed or missing original, withdrawn input, expired trust snapshot, resource
limit, or unsupported request for full native coverage exits 2. For your own
investigation, use `--source`, `--claim` and repeat `--observation` for
each detached raw input. Review the selected packet and claim before using the
receipt.
