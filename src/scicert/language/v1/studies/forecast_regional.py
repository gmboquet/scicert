"""Source-derived catchment parameters and physical warning level.

This archive adapter enforces the typed support and declared information
boundary. Historical custody, independent warrants and completeness of the
declared connected components are separate requirements.
"""
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..checker import check
from ..parser import parse
from ..physical_source import _record, _text
from . import forecast_conditions as conditions
from ..runtime import Limits, Quantity, RecordValue, _execute_checked
from ..types import RATIONAL, quantity_type, unit_info
from . import encoded
from .balance import require, wire
from .experiment import fields
from .forecast_data import (_ID, _identity, _need, _pairs, _partitions, _pin, _quantity,
                            _rows, _stamp, STAGES, PARAMETERS)
from .forecast_model import _FIELDS

PROFILE = "regional-catchments/v1"
FILES = {"basins": "targets", "partitions": "partitions", "evidence": "evidence",
         "restarts": "restarts", "antecedent": "antecedent"}
NETWORK = ("site", "partition", "available_at", "network_sha256")
TARGETS = ("site", "area_m2", "section_m2", "speed_m_s", "members", "scenarios", "operator",
           "operations", "available_at", "basin_sha256", "threshold_sha256", "operator_sha256",
           "operations_sha256", "design_sha256")
# Units and projection in the closed typed prefix, before any dynamic inputs.
EVIDENCE = {
    "rooting_depth_m": ("rooting_depth", "m"),
    "field_fraction": ("field_fraction", None),
    "wilting_fraction": ("wilting_fraction", None),
    "paved_fraction": ("paved_fraction", None),
    "paved_runoff": ("paved_runoff", None),
    "pervious_runoff": ("pervious_runoff", None),
    "drain_time_s": ("drain_time", "s"),
    "fast_time_s": ("fast_time", "s"),
    "aquifer_time_s": ("aquifer_time", "s"),
    "reach_length_m": ("reach_length", "m"),
    "wave_speed_m_s": ("wave_speed", "m/s"),
    "bypass_fraction": ("bypass_fraction", None),
}
REGIONAL = ("site", "scenario", "basis", "source_site", *STAGES, "through", "available_at",
            *EVIDENCE, "soil_sha256", "runoff_sha256", "recession_sha256", "routing_sha256",
            "transfer_sha256", "uncertainty_sha256", "design_sha256")


def configuration(node):
    source = _record(node)
    require("format" in source, "Declare a regional catchment profile", node)
    profile = _text(source["format"])
    require(profile in (PROFILE, conditions.PROFILE), "Expected regional-catchments/v1 or v2", node)
    inputs = FILES if profile == PROFILE else {**FILES, "masks": "masks"}
    spec = fields(node, "format spinup_seconds maximum_step_seconds "+" ".join(inputs.values()))
    result = {"format": profile}
    for name, high in (("spinup_seconds", 10*366*86400), ("maximum_step_seconds", 3600)):
        value = spec[name]
        require(value.kind == "number" and value["text"].isdecimal() and len(value["text"]) <= 9
                and 0 < int(value["text"]) <= high, f"Declare positive {name} up to {high}", value)
        result[name] = int(value["text"])
    return {key: _text(spec[operand]) for key, operand in inputs.items()}, result


def _physical(q, unit):
    return Quantity(q, unit_info(unit)[0])


def _prefix(model):
    # Removing all dynamic declarations is stronger than evaluating a
    # coefficient function with a dummy opening or checking one point.
    module = model._checked.module
    end = min(n.span.start for n in module.declarations if n.kind == "input")
    static = check(parse(module.source[:end]))
    expected = {field: RATIONAL if unit is None else quantity_type(unit_info(unit)[0])
                for field, unit in EVIDENCE.values()}
    for name, schema in (("RegionalEvidence", expected), ("Parameters", _FIELDS["Parameters"])):
        _need(name in static.inline_records and dict(static.record_fields(static.records[name])) == schema,
              f"Wrong {name} fields or units in regional prefix")
    _need(not static.input_types and all(any(n.kind == "function" and n["name"] == name
                                             for n in static.module.declarations)
                                        for name in ("regionalize", "warning_level")),
          "Declare regionalize and warning_level before the dynamic inputs")
    return static


def _invoke(static, name, **arguments):
    return _execute_checked(static, {}, name, Limits(), arguments).value


def _coefficients(static, row):
    values = {}
    for column, (key, unit) in EVIDENCE.items():
        q = _quantity(row[column])
        _need(q <= 1 if unit is None else q > 0, f"Invalid physical input {column}")
        values[key] = q if unit is None else _physical(q, unit)
    _need(values["field_fraction"] > values["wilting_fraction"], "No available soil water")
    result = _invoke(static, "regionalize", e=RecordValue("RegionalEvidence", values))
    _need(type(result) is RecordValue and result.name == "Parameters" and not result.type_arguments
          and result.fields.keys() == set(PARAMETERS), "Expected regionalize to return Parameters")
    parameters = {}
    for k, t in _FIELDS["Parameters"].items():
        v = result.fields[k]
        if t == RATIONAL:
            _need(type(v) in (int, Q) and 0 <= v <= 1, f"Invalid fraction {k}")
            parameters[k] = Q(v)
        else:
            _need(type(v) is Quantity and v.dimension == t.args[0] and v.reference_value > 0,
                  f"Invalid positive {k}")
            parameters[k] = v.reference_value
    return parameters


def _roster(text, limit):
    roster = {key: _quantity(q) for key, q in _pairs(text, "=").items()}
    _need(0 < len(roster) <= limit and min(roster.values()) > 0 and sum(roster.values()) == 1,
          "Freeze a complete positive unit-weight roster")
    return roster


def _stations(raw):
    lookup = {}
    pin = None
    for row, line in _rows(raw, NETWORK, 65536):
        site, part = row["site"], row["partition"]
        _need(_ID.fullmatch(site) and _ID.fullmatch(part) and _identity(site) not in lookup,
              "Missing or repeated station identity in partition register")
        group = _pin(row["network_sha256"])
        _need(pin is None or group == pin, "Conflicting network versions")
        pin = group
        lookup[_identity(site)] = (site, part, _stamp(row["available_at"]), line)
    return lookup, pin


def _members(row, lookup):
    # Resolve ALL named ancestry through one network, never through the
    # transfer row's assertion of donor independence.
    entries, absent = {}, []
    for stage in STAGES:
        entries[stage] = {}
        for label in ([] if row[stage] == "-" else row[stage].split("|")):
            _need(_ID.fullmatch(label) and label not in entries[stage],
                  "Invalid or repeated station in transfer ancestry")
            key = _identity(label)
            if key not in lookup:
                absent.append(label)
                entries[stage][label] = None
                continue
            _need(lookup[key][0] == label, "Aliased station in transfer ancestry")
            entries[stage][label] = lookup[key][1]
    src, mode = row["source_site"], row["basis"]
    _need(mode in ("physical", "regional", "local_discharge"), "Unknown parameter basis")
    if mode == "physical":
        _need(src == row["site"] and not any(entries.values()), "Physical operands exclude discharge ancestry")
    else:
        _need(src in entries["training_sites"] and (src == row["site"]) == (mode == "local_discharge"),
              "Declare the actual discharge donor and assistance")
    return entries, sorted(set(absent))


def _pin_fields(row, issues, label):
    for name, value in row.items():
        if not name.endswith("_sha256"):
            continue
        if value == "-":
            issues.append(f"missing_{label}_{name.removesuffix('_sha256')}")
        else:
            _pin(value)


def derive_basins(model, data, sites, cycles, ungauged):
    """Freeze all target, graph and parameter selections before the first cycle."""
    _need(sites and all(_ID.fullmatch(s) for s in sites) and len({_identity(s) for s in sites}) == len(sites),
          "Invalid or duplicate target site")
    _need(type(ungauged) is bool and cycles and cycles[0] >= 0, "Invalid regional clock or role")
    static = _prefix(model)
    lookup, network_pin = _stations(data["partitions"])
    basins = {}
    conditioned = "masks" in data
    targets = TARGETS + conditions.SUPPORT if conditioned else TARGETS
    for row, line in _rows(data["basins"], targets, len(sites)):
        site = row["site"]
        _need(site in sites and site not in basins, "Unknown or duplicate target")
        station = lookup.get(_identity(site))
        _need(station is not None and station[0] == site, "Target missing from common partition register")
        _, part, group_at, group_row = station
        area = None if row["basin_sha256"] == "-" else _quantity(row["area_m2"])
        _need(area is None or area > 0, "Nonpositive catchment area")
        threshold = None
        if row["threshold_sha256"] != "-" and _stamp(row["available_at"]) <= cycles[0]:
            section, speed = _quantity(row["section_m2"]), _quantity(row["speed_m_s"])
            _need(min(section, speed) > 0, "Nonpositive threshold operands")
            level = _invoke(static, "warning_level", section=_physical(section, "m^2"), speed=_physical(speed, "m/s"))
            _need(type(level) is Quantity and level.dimension == unit_info("m^3/s")[0]
                  and level.reference_value > 0, "Expected a positive physical discharge threshold")
            threshold = level.reference_value
        _need(row["operator"] in ("hourly_mean", "quarter_hour_point", "unknown")
              and row["operations"] in ("known", "none", "unknown"), "Unknown forecast operator or boundary")
        issues = []
        _pin_fields(row, issues, "target")
        ready = max(group_at, _stamp(row["available_at"]))
        if ready > cycles[0]:
            issues.append("late_target_design")
        origin = dict(site=site, partition=part, operator=row["operator"], operations=row["operations"],
                      threshold_basis="physical", operator_known=row["operator"] != "unknown",
                      design=row["design_sha256"], target_row=line, network=network_pin,
                      network_row=group_row, parameter_rule=model.source_sha256,
                      assistance_mode="ungauged" if ungauged else "assisted",
                      **{stage: {} for stage in STAGES})
        if conditioned:
            origin.update({k: row[k] for k in conditions.SUPPORT})
        basins[site] = dict(area=area, threshold=threshold, weights=_roster(row["members"], 32),
                            available_at=ready, origin=origin, scenarios=_roster(row["scenarios"], 8),
                            alternatives={}, unavailable=issues)
    # Even an unmeasured site stays on the roster and excludes all its
    # connected donors. Without the common graph that exclusion is impossible.
    for site in sites:
        station = lookup.get(_identity(site))
        _need(station is not None and station[0] == site and station[2] <= cycles[0],
              "Missing target in the pre-cycle partition register")
        if site not in basins:
            origin = dict(site=site, partition=station[1], operator="unknown", operations="unknown",
                          design=None, network=network_pin, network_row=station[3],
                          threshold_basis="unknown", operator_known=False,
                          assistance_mode="ungauged" if ungauged else "assisted",
                          **{stage: {} for stage in STAGES})
            basins[site] = dict(area=None, threshold=None, weights={}, scenarios={}, alternatives={},
                                available_at=station[2], origin=origin, unavailable=["missing_target"])

    inputs = REGIONAL + conditions.STAGE if conditioned else REGIONAL
    for row, line in _rows(data["evidence"], inputs, 8*len(sites)):
        site, case = row["site"], row["scenario"]
        _need(site in basins, "Unknown transfer target")
        b = basins[site]
        if not b["scenarios"]:
            continue
        _need(case in b["scenarios"] and case not in b["alternatives"], "Unexpected or duplicate scenario")
        origin = b["origin"]
        _need(row["design_sha256"] == origin["design"], "Transfer design differs from target")
        stages, absent = _members(row, lookup)
        _need(not ungauged or row["basis"] != "local_discharge", "Ungauged transfer excludes local discharge")
        stamps = [_stamp(row["available_at"])]
        _need(_stamp(row["through"]) <= stamps[0], "Parameter evidence postdates its availability")
        for stage, names in stages.items():
            present = {s: part for s, part in names.items() if part is not None}
            origin[stage].update(present)
            stamps.extend(lookup[_identity(s)][2] for s in present)
        ready = max(stamps)
        b["available_at"] = max(b["available_at"], ready)
        missing = ["missing_donor_partition:"+name for name in absent]
        _pin_fields(row, missing, "regional")
        if ready > cycles[0]:
            missing.append("late_parameter_evidence")
        b["unavailable"].extend(f"{reason}:{case}" for reason in missing)
        parameters = None if missing else _coefficients(static, row)
        extra = {}
        if conditioned and parameters is not None:
            extra["stage"] = conditions.stage_parameters(static, row, parameters)
        b["alternatives"][case] = dict(
            parameters=parameters, **extra,
            transfer=line, source=row["source_site"], basis=row["basis"], ancestry=stages, available_at=ready,
            weight=b["scenarios"][case])
    if conditioned:
        conditions.bind_masks(basins, data["masks"], cycles[0])
    _partitions(basins, ungauged)
    for b in basins.values():
        for case in b["scenarios"]:
            if case not in b["alternatives"]:
                b["unavailable"].append(f"missing_regional_scenario:{case}")
        if b["origin"]["uses_connected_holdouts"]:
            b["origin"]["assistance_mode"] = "assisted_connected_discharge"
        b["origin"]["partition_register_sha256"] = raw_digest(data["partitions"])
        b["origin"]["parameter_sources"] = {
            case: {**a, "parameters": None if a["parameters"] is None else
                   {k: wire(q) for k, q in a["parameters"].items()}, "weight": wire(a["weight"])}
            for case, a in b["alternatives"].items()}
        b["origin"]["parameters_sha256"] = raw_digest(encoded([
            b["origin"]["parameter_sources"], b["origin"]["partition_register_sha256"],
            b["origin"].get("target_row"), b["origin"]["assistance_mode"], model.source_sha256,
            *([b["origin"]["footprint_sha256"]] if conditioned else [])]))
    return basins
