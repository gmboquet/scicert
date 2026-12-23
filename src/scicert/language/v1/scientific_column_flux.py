"""One shared first-order transport flux per interior physical face."""

from fractions import Fraction as Q

from .ast import export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_support import _coordinate, elements, fields, label, need
from .types import unit_info


def _dim(base, power):
    return [v - power*l for v, l in zip(base, unit_info("m")[0], strict=True)]


def regularity(node, law):
    dims = {"gradient": _dim(law["storage_unit"]["dimension"], 4),
            "curvature": _dim(law["storage_unit"]["dimension"], 5),
            "source_gradient": _dim(law["rate_dimension"], 4),
            "lateral_gradient": _dim(law["rate_dimension"], 3)}
    spec = fields(node, set(dims))
    result = {}
    for key, dim in dims.items():
        value = spec[key]
        if value.kind == "string":
            need(label(value) == "open", "COLUMN_REGULARITY", "use a derivative bound or explicitly leave it open", value)
            result[key] = None
        else:
            upper = _coordinate(value, dim)
            need(upper >= 0, "COLUMN_REGULARITY", "an absolute derivative bound must be nonnegative", value)
            result[key] = upper
    return result


def _product(weight, bound):
    if weight == 0:
        return Q(0)
    return None if bound is None else weight*bound


def _sum(values):
    return None if None in values else sum(values, Q(0))


def show(x):
    return None if x is None else wire(x)


def _audit(node, law, faces, cells):
    """An author's diagnostic probe cannot replace observed or independently computed traces."""
    if node is None:
        return None
    spec = fields(node, {"means", "outward"})
    means = [_coordinate(n, _dim(law["storage_unit"]["dimension"], 3)) for n in elements(spec["means"])]
    traces = elements(spec["outward"])
    need(len(means) == len(cells) and len(traces) == len(faces), "COLUMN_PROBE",
         "one hypothetical mean per active cell and one pair of independent outward rates per internal face", node)
    rows = []
    for i, (face, trace) in enumerate(zip(faces, traces, strict=True)):
        values = elements(trace)
        need(len(values) == 2, "COLUMN_PROBE", "supply the left and right outward rates", trace)
        left, right = (_coordinate(v, law["rate_dimension"]) for v in values)
        nominal = sum(read(w) * c for w, c in zip(face["coefficients_si"], means[i:i+2], strict=True))
        rows.append({"face": face["identity"], "cells": [i, i+1], "flux_si": wire(nominal),
                     "imbalance_si": wire(left+right), "outward_defects_si": [wire(left-nominal), wire(right+nominal)],
                     "cancels": left == -right, "matches_operator": left == nominal == -right, "at": export(trace.span)})
    return {"status": "HYPOTHETICAL_STENCIL_PROBE", "evidence": False, "rows": rows}


def operators(law, boundary, cells, box, velocity, diffusion, bound, diagnostic):
    area, length = box["area"], box["last"] - box["first"]
    faces = []
    incidence = [[] for _ in cells]
    errors = [[] for _ in cells]
    depletion = [Q(0) for _ in cells]
    for i, (left, right) in enumerate(zip(cells, cells[1:])):
        a, b = read(left["width_m"]), read(right["width_m"])
        distance = (a+b)/2
        positive = area * (max(velocity, 0) + diffusion/distance)
        negative = area * (min(velocity, 0) - diffusion/distance)
        adv = _product(area*abs(velocity)*(a if velocity >= 0 else b)/2, bound["gradient"])
        diff = _product(area*diffusion*(a*a+b*b)/(6*distance), bound["curvature"])
        error = _sum([adv, diff])
        body = {"law": law["identity"], "position_m": left["end_m"], "cells": [i, i+1],
                "centroid_gap_m": wire(distance), "coefficients_si": [wire(positive), wire(negative)],
                "rate_dimension": law["rate_dimension"], "upwind_error_si": show(adv),
                "diffusive_error_si": show(diff), "rate_error_si": show(error),
                "incidence": [-1, 1], "symbolic_sum": 0, "realization": "OPEN_INDEPENDENT_FACE_RESIDUAL"}
        face = {**body, "identity": digest(body)}
        faces.append(face)
        for j, sign, outgoing in ((i, -1, positive), (i+1, 1, -negative)):
            incidence[j].append({"shared_flux": face["identity"], "coefficient": sign})
            errors[j].append(error)
            depletion[j] += outgoing
    by_id = {f["face"]: f for f in boundary["faces"]}
    sources, unknown = [], []
    for term in law["terms"]:
        field = term.get("face")
        side = by_id.get(field)
        axial = side and side["outward_cartesian_axis"] == box["axis"]
        resolved = (term.get("status") in {"SOURCE_PRESCRIBED_OUTWARD_RATE", "SOURCE_PRESCRIBED_EXTERNAL_RATE"}
                    or (not side and "operator" in term))
        if not resolved:
            unknown.append({"face": field, "port": term.get("port"), "reason": term["status"]})
        zero = term.get("rate_calendar") and all(seg["value_si"] == ["0/1", "0/1"] for seg in term["rate_calendar"])
        weights = []
        for i, cell in enumerate(cells):
            width = read(cell["width_m"])
            if axial:
                selected = 0 if side["outward_cartesian_sign"] == -1 else len(cells)-1
                if i != selected:
                    continue
                weight = Q(1)
                error = Q(0) if resolved else None
            else:
                weight = width / length
                if side:
                    side_area = read(cell["volume_m3"]) / box["widths"][side["outward_cartesian_axis"]]
                    error = _product(side_area * length / 2, bound["lateral_gradient"])
                else:
                    error = _product(read(cell["volume_m3"]) * length / 2, bound["source_gradient"])
                if not resolved:
                    error = None
            if zero:
                error = Q(0)
            coefficient = term["coefficient"] * weight
            weights.append(weight)
            errors[i].append(error)
            incidence[i].append({"port": term.get("port"), "coefficient": wire(coefficient),
                                 "kind": term["kind"], "face": field, "local_rate_error_si": show(error),
                                 "status": term["status"], "operator": term.get("operator")})
        sources.append({"port": term.get("port"), "face": field, "weight_sum": wire(sum(weights)),
                        "rule": "end_flux" if axial else "lateral_area" if side else "volume_mean",
                        "at": term["at"]})
    for i, cell in enumerate(cells):
        cell.update(amount_rhs=incidence[i], rate_error_si=show(_sum(errors[i])),
                    transport_only_max_explicit_step_s=(wire(read(cell["volume_m3"])/depletion[i]) if depletion[i] else None))
    return {"cells": cells, "shared_fluxes": faces, "external": sources, "open_terms": unknown,
            "probe": _audit(diagnostic, law, faces, cells),
            "spatial_rate_l1_si": show(_sum([_sum(e) for e in errors])),
            "status": "OPEN_SPATIAL_PREMISES_AND_REALIZATION"}
