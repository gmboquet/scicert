"""Bind source-declared forecast and scorer inputs without opening data in the wrong phase."""
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..physical_source import _record, _text
from . import encoded, portable
from .balance import require
from .experiment import fields
from .forecast_policy import ArchiveClock, GaugeRules, LEGACY_GAUGE, StormAllocation
from .workflow import literal


def _names(node):
    require(node.kind == "array" and node["items"], "Supply a nonempty file roster", node)
    return [_text(n) for n in node["items"]]


def _shares(node):
    shares = {}
    for name, entry in _record(node).items():
        value = literal(entry)
        require(entry.kind in ("number", "binary") and type(value) in (str, int) and 0 <= Q(value) <= 1,
                "Use exact fractions of each six-hour depth for the first three hours", entry)
        shares[name] = Q(value)
    return shares


def _format(node):
    entries = _record(node)
    require("format" in entries, "Name the archive format", node)
    return _text(entries["format"])


def _gauge_config(node):
    profile = _format(node)
    require(profile in ("camels-gb-uk-flow15/v1", "camels-gb-uk-flow15/v2"),
            "Expected the paired CAMELS-GB v2 and UK-Flow15 archive", node)
    return fields(node, "format clocks samples rules" if profile.endswith("/v2") else "format clocks samples")


def gauge_rules(props):
    events = props["events"]
    if events.kind == "string":
        return None
    config = _gauge_config(events)
    if "rules" not in config:
        return LEGACY_GAUGE
    rules = GaugeRules.from_source(config["rules"])
    from .forecast_archive import HOUR, HOURS, ORIGIN
    labels = rules.calibration_start, rules.calibration_end, rules.evaluation_start
    require(all(ORIGIN <= stamp < ORIGIN + HOURS * HOUR and (stamp - ORIGIN) % HOUR == 0 for stamp in labels),
            "Calibration and evaluation must use actual native hourly labels", config["rules"])
    return rules


def paths(props, sites):
    """Resolve names only. No forecast may depend on the existence of a label file."""
    holdout = {}
    if props["basins"].kind == "string":
        forecast = {"basins": _text(props["basins"])}
    else:
        from .forecast_regional import configuration
        forecast, _ = configuration(props["basins"])
        require(props["weather"].kind != "string", "Regional scenarios require the native accumulation archive",
                props["weather"])
    if "processes" in props:
        from .forecast_process import contract
        require("masks" in forecast, "Process comparisons require explicit masks and schedules", props["processes"])
        forecast["eligibility"] = contract(props["processes"])["eligibility"]
    shares = None
    weather = props["weather"]
    if weather.kind == "string":
        forecast["weather"] = _text(weather)
    else:
        profile = _format(weather)
        require(profile in ("gfs-basin-totals/v1", "gfs-basin-totals/v2"), "Expected GFS six-hour basin totals", weather)
        if profile == "gfs-basin-totals/v1":
            data = fields(weather, "format accumulations checkpoints first_half_share")
            shares = _shares(data["first_half_share"])
        else:
            data = fields(weather, "format accumulations checkpoints clock storm_allocation")
            shares = StormAllocation.from_source(data["storm_allocation"], ArchiveClock.from_source(data["clock"]))
        forecast["checkpoints"] = _text(data["checkpoints"])
        for index, path in enumerate(_names(data["accumulations"])):
            forecast[f"rain_{index}"] = path
    events, observations = props["events"], props["observations"]
    if events.kind == "string":
        holdout.update(events=_text(events), observations=_text(observations))
    else:
        config = _gauge_config(events)
        folders = _names(observations)
        require(len(folders) == len(sites), "Give one hourly data directory per site in site order", observations)
        samples = _text(config["samples"])
        holdout.update(clocks=_text(config["clocks"]), metadata=f"{samples}/sources.json")
        for folder, site in zip(folders, sites, strict=True):
            name = f"camels_gb_v2_hydromet_hourly_timeseries_{site}_19901001-20221001.csv.gz"
            holdout[f"hourly_{site}"] = f"{folder}/{name}"
            holdout[f"samples_{site}"] = f"{samples}/{site}.npz"
    for name in ("operational", "gauge_bounds"):
        if name in props:
            holdout[name] = _text(props[name])
    names = [*forecast.values(), *holdout.values()]
    require(len({p.casefold() for p in names}) == len(names) <= portable.COUNT_LIMIT, "Name each original once", weather)
    for role, path in {**forecast, **holdout}.items():
        endings = (".csv", ".csv.gz") if role in ("basins", "checkpoints", "weather", "partitions", "evidence", "restarts", "antecedent", "masks") else (".csv",)
        if role.startswith("hourly_"):
            endings = (".csv.gz",)
        if role.startswith("samples_"):
            endings = (".npz",)
        if role == "metadata":
            endings = (".json",)
        require(path.endswith(endings) and portable.valid_path(path[:-4] + ".csv"
                if path.endswith(".npz") else path.removesuffix(".gz")), f"Invalid original for {role}", weather)
    return forecast, holdout, shares


def issue_inputs(asset, props, forecast, sites, cycles, ungauged, shares, *, model=None):
    from .forecast_data import basins_from_bytes, normalized_windows

    from .forecast_regional import FILES, configuration, derive_basins
    def block(key):
        if key == "eligibility":
            return props["processes"]
        return props["basins" if key in FILES or key == "masks" else "weather"]
    data = {key: asset(path, block(key)) for key, path in forecast.items()}
    originals = {forecast[name]: raw_digest(raw) for name, raw in data.items()}
    history = None
    if "partitions" in data:
        from .forecast_history import Histories
        require(model is not None and shares is not None, "Missing regional model or storm", props["basins"])
        basins = derive_basins(model, data, sites, cycles, ungauged)
        if "eligibility" in data:
            from .forecast_process import bind
            bind(model, props["processes"], basins, data["eligibility"], cycles[0])
        history = Histories(model, basins, data, configuration(props["basins"])[1], ungauged)
    else:
        basins = basins_from_bytes(sites, cycles, data["basins"], ungauged=ungauged)
    if shares is None:
        windows = normalized_windows(sites, cycles, basins, data["weather"], ungauged)
        digest = originals[forecast["weather"]]
    else:
        from .forecast_gfs import windows as gfs_windows
        archives = {forecast[k]: raw for k, raw in data.items() if k.startswith("rain_")}
        args = {} if history is None else {"history": history}
        windows = gfs_windows(sites, cycles, basins, archives, data["checkpoints"], shares, ungauged, **args)
        digest = raw_digest(encoded({k: originals[k] for k in archives}))
    return basins, windows, originals, digest


def labels(asset, props, holdout, sites, cycles, *, rules=None):
    def read(key):
        prop = "observations" if key.startswith("hourly_") or key == "observations" else "events"
        return asset(holdout[key], props[prop])

    if "events" in holdout:
        return read("events"), read("observations"), None
    from .forecast_archive import reconstruct
    if rules is None:
        rules = gauge_rules(props)
    return reconstruct(sites, cycles, lambda site: read("hourly_" + site),
                       lambda site: read("samples_" + site), read("metadata"), read("clocks"), rules=rules)
