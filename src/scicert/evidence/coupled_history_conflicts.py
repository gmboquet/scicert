"""Classify individual readings after a shared coupled trajectory has been excluded."""
from . import affine_worlds, forward_worlds


def _prior_point(value, lower, upper, budget):
    """Interpolate the two certified assignments on their common convex prior."""
    lo, x, _ = lower
    hi, y, _ = upper
    if value == lo:
        return tuple(x)
    if value == hi:
        return tuple(y)
    weight = budget.fraction(budget.fraction(value - lo) / budget.fraction(hi - lo))
    return tuple(budget.fraction(a + budget.fraction(weight * budget.fraction(b - a)))
                 for a, b in zip(x, y, strict=True))


def _single(response, projected, zero_defect, budget):
    prior = projected["prior_projection"]
    lower, upper = prior["lower"], prior["upper"]
    lo, hi = lower[0], upper[0]
    record = {"nominal_input_range": (lo, hi)}
    for index, (left, right) in enumerate(projected["nominal_bands"]):
        budget.tick()
        if hi < left:
            break
        if right < lo:
            continue
        value = max(lo, left)
        # The enlarged inverse calibration bands include the original bounded
        # output discrepancy. With an exact physical probe, membership gives
        # an admissible reading on the actual zero-defect trajectory.
        attainable = zero_defect and response.reduction_error == response.structural_error == 0
        return {**record, "status": "attainable" if attainable else "relaxation-only",
                "nominal_input": value, "band_index": index,
                "point": _prior_point(value, lower, upper, budget)}
    return {**record, "status": "incompatible"}


def _diagnose(channels, projection, zero_defect, axes, budget):
    raw, wire = {}, {}
    for name, (response, _) in sorted(channels.items()):
        budget.tick()
        reading = _single(response, projection["channels"][name], zero_defect, budget)
        raw[name] = reading
        item = {"status": reading["status"], "nominal_input_range":
                [affine_worlds._wire_fraction(v, budget) for v in reading["nominal_input_range"]]}
        if "point" in reading:
            item.update(nominal_input=affine_worlds._wire_fraction(reading["nominal_input"], budget),
                        band_index=reading["band_index"], point=forward_worlds._point(axes, reading["point"], budget))
        wire[name] = item
    statuses = {row["status"] for row in raw.values()}
    if "incompatible" in statuses:
        status = "single-reading-incompatibility"
    elif "relaxation-only" in statuses:
        status = "inconclusive-individual-attainability"
    else:
        status = "individually-attainable-jointly-incompatible"
    return {"status": status, "channels": raw}, {"status": status, "channels": wire}


class ConflictProjections:
    """Capture diagnostics once per law as its original projection becomes available."""

    def __init__(self, axes, zero_defect, budget, raw_projections):
        self.axes = axes
        self.zero_defect = zero_defect
        self.budget = budget
        self.raw_projections = raw_projections
        self.by_law = {}

    def __setitem__(self, pin, material):
        _, _, channels, projection, _, _ = material
        if not projection["conditioned_intervals"]:
            raw, wire = _diagnose(channels, projection, self.zero_defect[pin], self.axes, self.budget)
            self.by_law[pin] = wire
            if self.raw_projections is not None:
                projection["joint_fit_diagnostic"] = raw
        if self.raw_projections is not None:
            self.raw_projections[pin] = material
