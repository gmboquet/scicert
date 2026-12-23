"""Time and space support for a regional catchment with issued boundaries.

Weather is gross precipitation in liquid-equivalent units. Snow is a
separate inventory. Liquid inflow reaches the four-store source. Channel
volumes are ordered impulses, never implicit continuous discharge.
"""
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..runtime import Quantity
from ..types import unit_info
from . import encoded
from .balance import wire
from .forecast_data import _ID, _need, _quantity, _rows, _stamp
from .forecast_polynomial import OpenBound

PROFILE = "regional-catchments/v2"
MASK = ("site", "cell", "cell_area_m2", "fraction", "available_at",
        "grid_sha256", "mask_sha256", "design_sha256")
SUPPORT = ("mask_sha256", "aggregation_sha256")
STAGE = ("free_stage_m", "tailwater_m", "blocking_stage_m", "stage_sha256", "datum_sha256")
PACK = ("swe_m", "swe_error_m", "snow_state_sha256")
SNOW = ("snow_fraction", "fraction_error", "melt_m_s", "melt_error_m_s",
        "sublimation_m_s", "sublimation_error_m_s")
SIDE = ("lateral_m3", "lateral_error_m3", "seepage_m3", "seepage_error_m3")
CONTROL = ("upstream_m3", "upstream_error_m3", "release_m3", "release_error_m3",
           "withdrawal_m3", "withdrawal_error_m3")
SLAB = (*SNOW, *SIDE, "phase_sha256", "lateral_sha256", "loss_sha256")
ISSUED = (*SLAB, *CONTROL, "upstream_sha256", "operation_sha256", "permission_sha256")


def columns():
    from .forecast_history import FORWARD, HISTORY, RESTARTS
    from .forecast_regional import REGIONAL, TARGETS, NETWORK
    return dict(basins=TARGETS+SUPPORT, partitions=NETWORK, masks=MASK,
                evidence=REGIONAL+STAGE, restarts=RESTARTS+SUPPORT+PACK,
                antecedent=HISTORY+SUPPORT+SLAB, checkpoints=FORWARD+SUPPORT+ISSUED)


def stage_parameters(static, row, params):
    """Evaluate a declared reach law once for a frozen joint scenario."""
    from .forecast_regional import _invoke, _physical
    free, level, stop = (_quantity(row[k]) for k in STAGE[:3])
    _need(free <= level < stop, "Static downstream condition cannot represent reversal or a blocked outlet")
    rate = params["channel_release"]
    result = _invoke(static, "stage_release", free_rate=_physical(rate, "1/s"),
                     free_level=_physical(free, "m"), tailwater=_physical(level, "m"),
                     blocking_level=_physical(stop, "m"))
    _need(type(result) is Quantity and result.dimension == unit_info("1/s")[0]
          and 0 < result.reference_value <= rate, "Invalid stage-dependent release")
    params["channel_release"] = result.reference_value
    return dict(free_level_m=wire(free), tailwater_m=wire(level), blocking_level_m=wire(stop),
                free_rate_per_s=wire(rate), rate_per_s=wire(result.reference_value),
                stage_sha256=row["stage_sha256"], datum_sha256=row["datum_sha256"])


def bind_masks(basins, raw, freeze):
    from .forecast_regional import _pin_fields
    totals = dict.fromkeys(basins, Q(0))
    cells = {k: {} for k in basins}
    areas, grids = {}, {}
    for row, line in _rows(raw, MASK, 1_000_000):
        site, key = row["site"], row["cell"]
        _need(site in cells and _ID.fullmatch(key) and key.casefold() not in cells[site],
              "Unknown target or duplicate mask cell")
        b = basins[site]
        if "mask_sha256" not in b["origin"]:
            continue
        issues = []
        _pin_fields(row, issues, "mask")
        if _stamp(row["available_at"]) > freeze:
            issues.append("late_mask_cell")
        if issues or b["origin"]["mask_sha256"] == "-" or b["origin"]["design"] == "-":
            b["unavailable"].extend(issues)
            continue
        for field in ("design_sha256", "mask_sha256"):
            source = b["origin"]["design" if field == "design_sha256" else field]
            _need(row[field] == source, "Mask does not match the declared basin design")
        grid = row["grid_sha256"]
        _need(grids.setdefault(site, grid) == grid, "Mixed grid in catchment mask")
        a, f = _quantity(row["cell_area_m2"]), _quantity(row["fraction"])
        _need(a > 0 and 0 < f <= 1 and areas.setdefault((grid, key.casefold()), a) == a,
              "Cell needs one area and a positive occupied fraction at most one")
        cells[site][key.casefold()] = line
        b["available_at"] = max(b["available_at"], _stamp(row["available_at"]))
        totals[site] += a*f
        _need(totals[site].denominator.bit_length() <= 4096, "Excessive mask area precision")
    for site, b in basins.items():
        orig = b["origin"]
        orig.update(mask_cells=len(cells[site]), grid_sha256=grids.get(site),
                    active_area_m2=wire(totals[site]), footprint_sha256=raw_digest(encoded(cells[site])))
        if not cells[site] or b["area"] != totals[site]:
            b["unavailable"].append("missing_or_incomplete_mask")
        stages = [s["stage"] for s in b["alternatives"].values() if s.get("stage")]
        if len({s["tailwater_m"] for s in stages}) < 2:
            b["unavailable"].append("missing_downstream_alternative")
        _need(len({(s["free_level_m"], s["blocking_level_m"], s["datum_sha256"]) for s in stages}) <= 1,
              "Downstream alternatives require a common reach and vertical datum")
        slopes = {}
        for s in stages:
            h = Q(s["tailwater_m"])
            slope = Q(s["rate_per_s"])/Q(s["free_rate_per_s"])
            _need(slopes.setdefault(h, slope) == slope, "Inconsistent attenuation at one stage")
        levels = sorted(slopes)
        _need(all(slopes[a] > slopes[c] for a, c in zip(levels, levels[1:])),
              "Downstream alternatives must impose distinguishable increasing backwater")


def support(row, basin):
    for k in SUPPORT:
        _need(row[k] == basin["origin"][k], "Changed catchment footprint or averaging operator")


def pack(row):
    x, e = _quantity(row["swe_m"]), _quantity(row["swe_error_m"])
    return {"depth": x, "radius": e}


def _pair(row, key):
    stem, unit = key.rsplit("_", 1)
    return _quantity(row[key]), _quantity(row[stem+"_error_"+unit])


def snow(inventory, rain, error, row, span):
    """Constant partition within a slab. No melt borrowed from future snow."""
    f, df = _quantity(row["snow_fraction"]), _quantity(row["fraction_error"])
    _need(0 <= f-df <= f+df <= 1, "Snow fraction band outside [0,1]")
    melt, dm = _quantity(row["melt_m_s"]), _quantity(row["melt_error_m_s"])
    vapor, dv = _quantity(row["sublimation_m_s"]), _quantity(row["sublimation_error_m_s"])
    x, r = inventory["depth"], inventory["radius"]
    if span*(melt+dm+vapor+dv) > max(Q(0), x-r):
        raise OpenBound("snow_removal_exceeds_supported_water")
    # |f'P' - fP| <= f dP + df (P + dP), including the interaction.
    product = df * (rain+error)
    liquid = (1-f)*rain + melt
    width = (1-f)*error + product + dm
    depth = x + span*(f*rain-melt-vapor)
    radius = r + span*(f*error+product+dm+dv)
    _need(depth-x+span*(liquid+vapor-rain) == 0 and depth >= 0, "Snow budget failed")
    scale = 1 << 96
    center = Q(round(depth * scale), scale)
    radius += abs(center-depth)
    return (dict(depth=center, radius=Q(-(-radius * scale // 1), scale),
                 snowfall_m=span*f*rain, melt_m=span*melt, sublimation_m=span*vapor,
                 projection_m=center-depth), liquid, width)


def lateral(row, volumes, widths):
    side, side_error = _pair(row, "lateral_m3")
    loss, loss_error = _pair(row, "seepage_m3")
    u, v, w = volumes
    a, b, c = widths
    return (u+side, v, w+loss), (a+side_error, b, c+loss_error)


def schedule(row, basin):
    """All six hourly vectors must be available together for this issue."""
    ops = basin["origin"]["operations"]
    if ops == "unknown":
        raise OpenBound("unknown_control_schedule")
    series = {}
    for k in SNOW+SIDE+CONTROL:
        if row[k] == "-":
            raise OpenBound("missing_schedule_"+k)
        values = row[k].split("|")
        if len(values) < 6 or "-" in values:
            raise OpenBound("incomplete_schedule_"+k)
        _need(len(values) == 6, "Six hourly entries required for "+k)
        series[k] = values
    result = []
    for i in range(6):
        item = {k: seq[i] for k, seq in series.items()}
        if ops == "none":
            _need(not any(_quantity(item[k]) for k in CONTROL[2:]), "Unregulated site has managed flows")
        result.append(item)
    return tuple(result)


def hourly(member, state, issued):
    """Pair the same frozen schedule with every weather and parameter path."""
    current = state["snow"]
    output = []
    for block in member["blocks"]:
        for start in range(block["start"], block["end"], 3600):
            row = issued[len(output)]
            current, p, dp = snow(current, block["precipitation"], block["precipitation_error"], row, 3600)
            v, e = lateral(row, *zip(*(_pair(row, k) for k in CONTROL[::2]), strict=True))
            output.append(dict(block, start=start, end=start+3600, duration=Q(3600),
                               precipitation=p, precipitation_error=dp, snow=current,
                               volumes=v, volume_errors=e))
            if len(output) == 6:
                return dict(member, blocks=tuple(output))
    raise OpenBound("incomplete_forward_condition_support")


def jump(x, radius, area, volumes, errors):
    u, v, w = volumes
    a, b, c = errors
    minimum = max(Q(0), x["channel"]-radius)*area + max(Q(0), u-a) + max(Q(0), v-b)
    if minimum < w+c:
        raise OpenBound("withdrawal_exceeds_supported_stock")
    return dict(x, channel=x["channel"]+(u+v-w)/area)
