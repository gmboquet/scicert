"""Score only issued interval images. No integration or optimization capabilities."""
import csv
from fractions import Fraction as Q
from io import StringIO

from scicert.core.codec import raw_digest
from ..exact_wire import parse_rational
from ..types import unit_info
from . import encoded
from .balance import require, bounded
from .inverse import exact


def confirm(expected, supplied, read, study):
    require(encoded(expected) == encoded(supplied),
            "The frozen family, model or prediction schedule changed", study)
    cells = expected["predictions"]["cells"]
    require(cells and any("ranges_si" in row for row in cells),
            "No comparable predictions. Keep confirmation closed", study)
    search = expected["frozen"]["search"]
    require(search["witnesses"] or any(c["state"] == "inner" for c in search["cells"]),
            "No feasible inverse witness. Keep confirmation closed", study)
    filename = expected["confirmation_source"]
    rows = expected["reserved"]
    raw = read(filename, study)
    try:
        table = list(csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True))
    except (UnicodeError, csv.Error) as exc:
        raise ValueError("Malformed independent readings") from exc
    header = "sample,original,lineage,target,at_s,unit,value,radius".split(",")
    require(len(table) == 1+len(rows) and table[0] == header,
            "Supply the complete independent schedule", study)
    assessment = {}
    remaining = set(range(len(cells)))
    for fields in table[1:]:
        require(len(fields) == len(header), "Wrong confirmation row width", study)
        sample, original, lineage, target, epoch, unit, measured, radius = fields
        require(sample in rows and sample not in assessment, "Unknown or repeated confirmation", study)
        row = rows[sample]
        dimension, scale = unit_info(unit)
        require((original, lineage, target, parse_rational(epoch), list(dimension))
                == (row["original"], row["lineage"], row["target"], Q(row["at"]), row["dimension"]),
                "Confirmation differs in source, lineage, support, quantity or unit", study)
        value, uncertainty = (bounded(parse_rational(x)*scale) for x in (measured, radius))
        require(uncertainty >= 0, "Negative confirmation uncertainty", study)
        tol = Q(row["tolerance"])
        outside, inside, unresolved = [], [], []
        for cell in cells:
            i = cell["cell"]
            if "ranges_si" not in cell:
                unresolved.append(i)
                continue
            a, b = map(Q, cell["ranges_si"][sample])
            if a > value+uncertainty+tol or b < value-uncertainty-tol:
                outside.append(i)
                remaining.discard(i)
            elif max(abs(a-value), abs(b-value)) + uncertainty <= tol:
                inside.append(i)
            else:
                unresolved.append(i)
        decision = ("REFUTED" if len(outside) == len(cells) else
                    "WITHIN_ENVELOPE" if len(inside) == len(cells) else "INCONCLUSIVE")
        assessment[sample] = dict(decision=decision, inside=inside, outside=outside, open_cells=unresolved,
                                  value_si=value, radius_si=uncertainty, tolerance_si=tol, line=row["line"])
    outcome = ("REFUTED" if not remaining else "WITHIN_ENVELOPE" if
               all(row["decision"] == "WITHIN_ENVELOPE" for row in assessment.values()) else "INCONCLUSIVE")
    return exact(dict(profile=expected["profile"], status=outcome, confirmation=assessment,
                      frozen_issue_sha256=raw_digest(encoded(expected)), fit_result_sha256=expected["fit_result_sha256"],
                      possible_common_cells=sorted(remaining), use=expected["use"],
                      scope="Frozen comparison only. Overlap does not establish a common point, "
                            "authenticated custody, sensor validity or independent field skill."))
