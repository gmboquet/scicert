"""Prepare or compare the exact cell-averaged dry-bed benchmark."""

import argparse
from pathlib import Path

from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.cli import read, write_bytes_new
from ..numerics.dry_bed_reference import LIMITS, review_dry_bed
from ..numerics.lake_rest_reference import review_lake_at_rest


def main(argv=None):
    return _review(argv, __doc__, review_dry_bed, "W42_DRY_BED_REFERENCE_CANDIDATE_PIN")


def lake_at_rest(argv=None):
    return _review(argv, "Prepare or compare the cell-averaged lake-at-rest benchmark.",
                   review_lake_at_rest, "W42_EMERGED_BUMP_CANDIDATE_PIN")


def _review(argv, description, review, pin_error):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--candidate-sha256")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        require((args.candidate is None) == (args.candidate_sha256 is None), pin_error)
        report = review(
            read(args.selection, LIMITS.bytes), selection_sha256=args.selection_sha256,
            candidate=read(args.candidate, LIMITS.bytes) if args.candidate is not None else None,
            candidate_sha256=args.candidate_sha256,
        )
        output = canonical(report, LIMITS)
        write_bytes_new(args.output, output)
    except (OSError, LanguageError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(raw_digest(output))
    return int(report["status"] in ("UNRESOLVED", "OUTSIDE_TOLERANCE"))


if __name__ == "__main__":
    raise SystemExit(main())
