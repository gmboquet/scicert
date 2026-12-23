"""Condition a propagated history on registered affine discriminator laws."""

from ..core.errors import require
from ..numerics.rational import rational
from .statistical_procedures import _digest, _fields


METHOD = "affine-inverse-parameter-bands/v1"


def verify_roster(raw, source, identification):
    """Bind every law to the corresponding nominal prediction and its source."""
    worlds = {row["world_id"]: row for row in identification["worlds"]}
    source_worlds = {row["world_id"]: row for row in source["worlds"]}
    histories = {row["history_id"]: row for row in identification["historical_uq_replay"]["history_results"]}
    raw = _fields(raw, worlds.keys(), "SCIENTIFIC_DISCRIMINATOR_WORLDS")
    roster = {}
    for name, world in worlds.items():
        checks = {row["observation_id"]: row for row in world["constraint_checks"]}
        branches = _fields(raw[name], checks.keys(), "SCIENTIFIC_DISCRIMINATOR_ROSTER")
        anchor = histories[world["history_id"]]["uplift"]
        laws = []
        for observation_id, check in checks.items():
            law = _fields(branches[observation_id], {
                "slope", "offset", "error", "parameter_support", "source_digest", "error_witness_digest",
            }, "SCIENTIFIC_DISCRIMINATOR_LAW")
            require(law["source_digest"] == source_worlds[name]["predictions"][observation_id]["source_digest"],
                    "SCIENTIFIC_DISCRIMINATOR_SOURCE")
            _digest(law["error_witness_digest"], "SCIENTIFIC_DISCRIMINATOR_ERROR_WITNESS")
            slope, offset, error = (rational(law[key]) for key in ("slope", "offset", "error"))
            support = _fields(law["parameter_support"], {"lower", "upper"}, "SCIENTIFIC_DISCRIMINATOR_SUPPORT")
            lower, upper = rational(support["lower"]), rational(support["upper"])
            require(lower <= anchor <= upper, "SCIENTIFIC_DISCRIMINATOR_SUPPORT")
            nominal = check["prediction_interval"]
            center = slope * anchor + offset
            require(2 * center == nominal["lower"] + nominal["upper"]
                    and 2 * error >= nominal["upper"] - nominal["lower"],
                    "SCIENTIFIC_DISCRIMINATOR_NOMINAL_BINDING")
            laws.append({"observation_id": observation_id, "slope": slope, "offset": offset, "error": error,
                         "support": (lower, upper), "observed": check["observed_interval"]})
        roster[name] = sorted(laws, key=lambda law: law["observation_id"])
    return roster


def _intersection(left, right):
    lower, upper = max(left["lower"], right["lower"]), min(left["upper"], right["upper"])
    return {"lower": lower, "upper": upper} if lower <= upper else None


def condition(domain, laws):
    """Intersect all observation constraints on a single inverse parameter."""
    domain_after = domain
    checks = []
    for law in laws if domain is not None else ():
        lower, upper = law["support"]
        require(lower <= domain["lower"] <= domain["upper"] <= upper, "SCIENTIFIC_DISCRIMINATOR_DOMAIN_COVERAGE")
        slope, offset, radius = law["slope"], law["offset"], law["error"]
        observed = law["observed"]
        first, last = sorted(slope * endpoint + offset for endpoint in domain.values())
        prediction = {"lower": first - radius, "upper": last + radius}
        if slope == 0:
            permitted = domain if _intersection(prediction, observed) is not None else None
        else:
            left, right = sorted(((observed["lower"] - radius - offset) / slope,
                                  (observed["upper"] + radius - offset) / slope))
            permitted = _intersection(domain, {"lower": left, "upper": right})
        if domain_after is not None:
            domain_after = None if permitted is None else _intersection(domain_after, permitted)
        checks.append({"observation_id": law["observation_id"], "predicted_enclosure": prediction,
                       "permitted_parameter_enclosure": permitted})
    return {"discriminator_checks": checks, "discriminator_conditioned_parameter_enclosure": domain_after,
            "discriminators_compatible": domain_after is not None}
