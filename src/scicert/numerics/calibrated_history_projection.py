"""Project shared affine histories through disconnected calibration inverse images."""
from ..core.errors import require
from . import affine_feasibility, affine_projection
from .closed_intervals import union


def _radius(response, budget):
    require(response.reduction_error >= 0 and response.structural_error >= 0,
            "CALIBRATED_HISTORY_RESPONSE_RADIUS")
    return budget.fraction(response.reduction_error + response.structural_error)


def _expanded(interval, radius, budget):
    lo, hi = interval
    return budget.fraction(lo - radius), budget.fraction(hi + radius)


def _target_range(projection, radius, budget):
    return _expanded((projection["lower"][0], projection["upper"][0]), radius, budget)


def band_rows(response, lo, hi, budget):
    """Linear inequalities representing one closed band on the nominal sensor response."""
    return ((tuple(-v for v in response.coefficients), budget.fraction(response.constant - lo)),
            (response.coefficients, budget.fraction(hi - response.constant)))


def subset_witness(prior, dimension, channels, selected, budget):
    """Find a common prior assignment and one band index per selected instrument."""
    rows = list(prior)
    indices, alternatives = {}, []
    for name in sorted(selected, key=lambda k: (len(channels[k][1]), k)):
        response, bands = channels[name]
        if not bands:
            return None
        negative = tuple(-v for v in response.coefficients)
        choices = []
        for lo, hi in bands:
            choices.append(((negative, budget.fraction(response.constant - lo)),
                            (response.coefficients, budget.fraction(hi - response.constant))))
        if len(choices) == 1:
            indices[name] = 0
            rows.extend(choices[0])
        else:
            alternatives.append((name, choices))

    def search(depth):
        certificate = affine_feasibility.solve(rows, dimension, budget=budget)
        if "multipliers" in certificate:
            return None
        if depth == len(alternatives):
            return dict(indices), certificate["point"]
        name, choices = alternatives[depth]
        for index, constraints in enumerate(choices):
            indices[name] = index
            rows.extend(constraints)
            witness = search(depth + 1)
            del rows[-2:]
            if witness is not None:
                return witness
        del indices[name]
        return None

    return search(0)


def subset_feasible(prior, dimension, channels, selected, budget):
    """Decide whether the selected readings jointly fit the supplied affine bands."""
    return subset_witness(prior, dimension, channels, selected, budget) is not None


def project(prior_rows, axes, target, channels, budget):
    """Return prior and conditioned interval unions and their raw rational certificates.

    The row labels for prior projections occur in the supplied dictionary order.
    Each branch records its chosen indices into the channels' nominal bands, the
    original row labels for its certificates, and the expanded target interval.
    Endpoint assignments and dual bounds always concern the nominal objective.
    An error-expanded branch describes an outer relaxation of the physical model.
    """
    dimension = len(axes)
    prior = tuple(prior_rows.values())
    prior_projections = {}

    def prior_projection(response):
        objective = response.constant, response.coefficients
        if objective not in prior_projections:
            projection = affine_projection.project_or_exclude(prior, dimension, *objective, budget=budget)
            require("lower" in projection, "FINITE_WORLD_EMPTY_PRIOR")
            prior_projections[objective] = projection
        return prior_projections[objective]

    target_prior = prior_projection(target)
    target_radius = _radius(target, budget)
    prior_interval = _target_range(target_prior, target_radius, budget)
    probes = {}
    for name, (response, curve, measured) in sorted(channels.items()):
        projection = prior_projection(response)
        radius = _radius(response, budget)
        extent = _target_range(projection, radius, budget)
        require(curve.domain[0] <= extent[0] and extent[1] <= curve.domain[1],
                "UNRESOLVED_OBLIGATION", f"Calibration domain does not cover the prior input enclosure for {name}")
        preimage = curve.preimage(measured, budget)
        # The preimage already accounts for calibration error in output units.
        # Physical response errors expand these bands in input units.
        bands = union(_expanded(band, radius, budget) for band in preimage)
        probes[name] = {"prior_projection": projection, "prior_enclosure": extent,
                        "preimage": preimage, "nominal_bands": bands}

    branches, exclusions = [], []
    result = {"prior_interval": prior_interval, "prior_projection": target_prior,
              "conditioned_intervals": [], "channels": probes, "branches": branches, "exclusions": exclusions}
    if not channels:
        branches.append({"bands": {}, "row_labels": tuple(prior_rows), "projection": target_prior,
                         "interval": prior_interval})
        result["conditioned_intervals"] = [prior_interval]
        return result

    responses = {name: inputs[0] for name, inputs in channels.items()}
    bands = {name: p["nominal_bands"] for name, p in probes.items()}
    for selected, labels, certificate in project_branches(prior_rows, dimension, target, responses, bands, budget):
        witness = {"bands": selected, "row_labels": labels}
        if "multipliers" in certificate:
            exclusions.append({**witness, "multipliers": certificate["multipliers"]})
        else:
            branches.append({**witness, "projection": certificate,
                             "interval": _target_range(certificate, target_radius, budget)})

    result["conditioned_intervals"] = union(branch["interval"] for branch in branches)
    return result


def project_branches(prior_rows, dimension, target, responses, bands, budget):
    """Yield certificates for feasible leaves and infeasible prefixes of the supplied bands.

    With no target, feasible leaves need only a point.
    """
    # Work on channels with few alternatives first. A contradiction on any
    # prefix excludes all its descendants, including when a preimage is empty.
    names = sorted(responses, key=lambda k: (len(bands[k]), k))
    def leaf(system):
        if target is None:
            return affine_feasibility.solve(system, dimension, budget=budget)
        return affine_projection.project_or_exclude(
            system, dimension, target.constant, target.coefficients, budget=budget)

    if not names:
        yield {}, tuple(prior_rows), leaf(tuple(prior_rows.values()))
        return
    if not bands[names[0]]:
        return
    for name in names:
        require(all(("channel", name, side) not in prior_rows for side in ("lower", "upper")),
                "CALIBRATED_HISTORY_PRIOR_LABEL")

    rows = dict(prior_rows)
    selected = {}
    stack = [iter(enumerate(bands[names[0]]))]
    stored_nodes = 0
    while stack:
        budget.tick()
        depth = len(stack) - 1
        name = names[depth]
        lower_label, upper_label = ("channel", name, "lower"), ("channel", name, "upper")
        alternative = next(stack[-1], None)
        if alternative is None:
            stack.pop()
            del selected[name], rows[lower_label], rows[upper_label]
            continue

        index, (lo, hi) = alternative
        response = responses[name]
        selected[name] = index
        rows[lower_label], rows[upper_label] = band_rows(response, lo, hi, budget)
        system = tuple(rows.values())
        if depth + 1 == len(names):
            certificate = leaf(system)
        else:
            certificate = affine_feasibility.solve(system, dimension, budget=budget)
            if "point" in certificate:
                stack.append(iter(enumerate(bands[names[depth + 1]])))
                continue

        # Account for persistent branch selections, row labels, endpoint
        # assignments and dual vectors in addition to each solver's work budget.
        stored_nodes += len(selected) + len(rows) + 1
        stored_nodes += len(rows) if "multipliers" in certificate else 2 * (len(rows) + dimension + 1)
        require(stored_nodes <= budget.limits.nodes, "RESOURCE_LIMIT", "Calibrated history branch certificates")
        yield dict(selected), tuple(rows), certificate
