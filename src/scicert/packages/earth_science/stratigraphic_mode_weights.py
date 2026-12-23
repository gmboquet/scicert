"""Normalize selected physical masses across the original labelled history mixture."""
from scicert.evidence import continuous_history as history


def hull(values):
    values = list(values)
    if not values or any(value is None for value in values):
        return None
    return history._wire((min(p[0] for p in values), max(p[1] for p in values)))


def summarize(totals, priors, budget, *, mass_field, normalizer_field):
    """Normalize prior-weighted masses over the complete original archive and world roster."""
    named = {}
    archive_bands, world_bands = {}, {}
    for name, prior in priors.items():
        weights, groups = {}, {}
        full = history.ZERO
        for (archive, world), weight in prior.items():
            budget.tick()
            part = history._scale(totals[archive, world][mass_field], weight)
            weights[archive, world] = part
            groups[archive] = history._add(groups.get(archive, history.ZERO), part)
            full = history._add(full, part)

        def conditional(part):
            others = tuple(budget.fraction(total - selected) for total, selected in zip(full, part, strict=True))
            return history._probability(part, others)

        worlds, archives = None, None
        if full[0] > 0:
            status = "BOUNDED"
            archives = {}
            worlds = {}
            for archive, part in groups.items():
                probability = conditional(part)
                archives[archive] = history._wire(probability)
                archive_bands.setdefault(archive, []).append(probability)
            for (archive, world), part in weights.items():
                probability = conditional(part)
                worlds.setdefault(archive, {})[world] = history._wire(probability)
                world_bands.setdefault((archive, world), []).append(probability)
        else:
            status = "ZERO_EVIDENCE" if full[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"

        named[name] = {"status": status, normalizer_field: history._wire(full),
                       "archive_probabilities": archives, "archive_and_world_probabilities": worlds}

    archive_hulls, world_hulls = None, None
    if all(row["status"] == "BOUNDED" for row in named.values()):
        archive_hulls = {archive: hull(bands) for archive, bands in archive_bands.items()}
        world_hulls = {}
        for (archive, world), bands in world_bands.items():
            world_hulls.setdefault(archive, {})[world] = hull(bands)
    return named, archive_hulls, world_hulls



def result_kind(reports):
    if not reports or any(row["status"] != "BOUNDED" for row in reports.values()):
        return "unresolved"
    bands = (band for row in reports.values()
             for modes in (row["archive_probabilities"], *row["archive_and_world_probabilities"].values())
             for band in modes.values())
    return "exact-posterior-quantities" if all(lo == hi for lo, hi in bands) else "outer-enclosure"
