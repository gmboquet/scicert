"""Compile typed regional parameter and opening-state inference without data access."""

import re

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import digest
from scicert.numerics.regional_inverse_support import REQUEST

from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_schedule import ExactInterval, quantity_bounds
from .scientific_support import _coordinate, budget, elements, fields, label, need, space, support, unit


METHOD = "regional_affine_cover/1"
_RULE = "joint_lipschitz_feasible_family"
_NAME = re.compile(r"[A-Za-z0-9_.-]{1,96}")
_FIT_ROLES = {"training", "calibration"}
_CONFIG_ROLES = _FIT_ROLES | {"issue"}
_DIMENSIONLESS = [0] * 7


def _local_id(node):
    name = label(node)
    need(_NAME.fullmatch(name) is not None, "REGIONAL_ID", "use a regional identifier with at most 96 ASCII characters", node)
    return name


def _group(spec):
    if "group_original" not in spec:
        return {}
    pin = label(spec["group_original"])
    need(is_pin(pin), "REGIONAL_GROUP", "select an exact independently enrollable physical group pin", spec["group_original"])
    return {"group_original": pin}


def _rows(node, minimum, maximum):
    roster = elements(node)
    need(minimum <= len(roster) <= maximum, "REGIONAL_ROSTER", "the regional declaration exceeds its roster limits", node)
    return roster


def _wire(value, node):
    need(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
         "REGIONAL_RATIONAL", "the regional quantity exceeds the exact rational input limit", node)
    return wire(value)


def _select(node, rows, category):
    path = _expression_path(node)
    value = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(value.get("category") == category, "REGIONAL_REFERENCE", f"select one declared {category}", node)
    return path[0], value


def _selected_source(node, rows, roles, kinds, cutoff):
    _, row = _select(node, rows, "dataset")
    declaration = row.get("source_contract")
    need(declaration is not None and row["data_role"] in roles, "REGIONAL_SOURCE_ROLE",
         "select a versioned original from an allowed regional data role", node)
    source = Source.from_wire(declaration)
    need(source.role in roles and source.kind in kinds, "REGIONAL_SOURCE_ROLE",
         "the original must have the registered role and kind for this operand", node)
    readiness = [clock.latest for clock in (source.event, source.publication, source.version_available)
                 if clock is not None]
    need(all(latest <= cutoff for latest in readiness), "REGIONAL_SOURCE_CLOCK",
         "the declared event and version clocks must fit the applicable cutoff", node)
    return row, source


def _source_binding(row, source):
    return {"dataset": row["identity"], "source": source.identity, "original": source.original,
            "family": source.family, "role": source.role, "kind": source.kind}


def _configuration(node, rows, cutoff, bindings, *, target=False):
    row, source = _selected_source(node, rows, {"issue"} if target else _CONFIG_ROLES, {"configuration"}, cutoff)
    previous = bindings.setdefault(source.original, row["identity"])
    need(previous == row["identity"], "REGIONAL_SOURCE_ALIAS",
         "one configuration original must use one graph dataset throughout the regional request", node)
    return _source_binding(row, source)


def _features(node):
    features = {}
    for item in _rows(node, 1, 12):
        feature = fields(item, {"id", "unit", "scale"})
        name = _local_id(feature["id"])
        dimension = unit(feature["unit"])["dimension"]
        scale = _coordinate(feature["scale"], dimension)
        need(name not in features and scale > 0, "REGIONAL_FEATURE",
             "use each descriptor axis once with a positive physical scale", item)
        features[name] = {"id": name, "unit": dimension, "scale_si": _wire(scale, feature["scale"])}
    return features


def _feature_values(node, features):
    result = {}
    for item in _rows(node, len(features), len(features)):
        spec = fields(item, {"id", "value"})
        name = _local_id(spec["id"])
        need(name in features and name not in result, "REGIONAL_FEATURE",
             "bind each registered descriptor coordinate exactly once", spec["id"])
        result[name] = _wire(_coordinate(spec["value"], features[name]["unit"]), spec["value"])
    return result


def _port(node, model_name, ports):
    path = _expression_path(node)
    name = path[1] if path and len(path) == 2 and path[0] == model_name else None
    port = ports.get(name)
    need(port is not None and port["unit"] is not None and port["role"] in {"parameter", "state"},
         "REGIONAL_PORT", "select a dimensioned parameter or opening state in the same model", node)
    return name, port


def _quantities(node, model_name, model):
    ports = {port["name"]: port for port in model["ports"]}
    parameters = {entry["port_name"]: entry for entry in model.get("parameter_contracts", ())}
    openings = model.get("boundary_contract", {}).get("opening", {})
    quantities, bindings = {}, {}
    for item in _rows(node, 1, 16):
        spec = fields(item, {"port", "prior", "lipschitz"})
        name, port = _port(spec["port"], model_name, ports)
        need(name not in quantities and _NAME.fullmatch(name) is not None, "REGIONAL_PORT",
             "bind each selected parameter or opening state once", spec["port"])
        need(port["support"] == model["space_time"], "REGIONAL_PORT_SUPPORT",
             "the selected parameter or opening state must have the full target-model support", spec["port"])
        opening = port["role"] == "state"
        declaration = (openings if opening else parameters).get(name)
        need(declaration is not None, "REGIONAL_PORT_DOMAIN",
             "declare the model admissible range before assigning a regional prior", spec["port"])
        need(opening or declaration.get("value_status") != "SOURCE_SCHEDULE_IN_RANGE", "REGIONAL_PARAMETER_TIME",
             "the regional projection selects one time-independent scalar parameter", spec["port"])
        admissible = list(map(read, declaration["admissible_si"]))
        dimension = port["unit"]["dimension"]
        prior = quantity_bounds(spec["prior"], dimension, "REGIONAL_PRIOR")
        lipschitz = _coordinate(spec["lipschitz"], dimension)
        need(admissible[0] <= prior[0] <= prior[1] <= admissible[1] and lipschitz >= 0, "REGIONAL_PRIOR",
             "use a prior within the model range and a nonnegative derivative bound per normalized distance", item)
        quantities[name] = {"id": name, "kind": "opening_state" if opening else "parameter", "unit": dimension,
                            "prior_si": [_wire(q, spec["prior"]) for q in prior],
                            "lipschitz_si": _wire(lipschitz, spec["lipschitz"])}
        bindings[name] = {"port": port["contract_identity"], "support": port["support"],
                          "model_admissible_si": declaration["admissible_si"],
                          "existing_value_si": declaration.get("value_si"),
                          "application": "OPEN_FORECAST_INVERSE_ADOPTION"}
    return quantities, bindings


def _constraints(node, model_name, quantities):
    result = {}
    for item in _rows(node, 0, 24):
        spec = fields(item, {"id", "terms", "upper"})
        name = _local_id(spec["id"])
        need(name not in result, "REGIONAL_CONSTRAINT", "use distinct target inequality identifiers", spec["id"])
        coefficients, dimension = {}, None
        for term in _rows(spec["terms"], 1, len(quantities)):
            term_spec = fields(term, {"port", "coefficient"})
            path = _expression_path(term_spec["port"])
            key = path[1] if path and len(path) == 2 and path[0] == model_name else None
            need(key in quantities and key not in coefficients, "REGIONAL_CONSTRAINT_PORT",
                 "select each inferred target port at most once in a target inequality", term_spec["port"])
            term_unit = quantities[key]["unit"]
            need(dimension is None or dimension == term_unit, "REGIONAL_CONSTRAINT_UNIT",
                 "all terms in one target inequality require commensurate quantities", term)
            dimension = term_unit
            coefficient = _coordinate(term_spec["coefficient"], _DIMENSIONLESS)
            need(coefficient != 0, "REGIONAL_CONSTRAINT", "omit terms with zero coefficients", term_spec["coefficient"])
            coefficients[key] = _wire(coefficient, term_spec["coefficient"])
        upper = _coordinate(spec["upper"], dimension)
        result[name] = {"id": name, "unit": dimension, "coefficients": coefficients,
                        "upper_si": _wire(upper, spec["upper"])}
    return list(result.values())


def _target(node, model, features, rows, configurations, issue):
    spec = fields(node, {"id", "descriptor", "features"}, {"group_original"})
    name = _local_id(spec["id"])
    descriptor = _configuration(spec["descriptor"], rows, issue, configurations, target=True)
    native = model["model"]["space_time"]
    clock = native["time"]
    need(clock["kind"] == "interval" and clock["endpoints"] in {"closed", "left_closed"},
         "REGIONAL_OPENING_SUPPORT", "select a clocked model with an included opening", node)
    opening_s = clock["seconds"][0]
    absolute = (clock["clock"], clock["epoch"]) == ("utc", "unix")
    need(not absolute or read(opening_s) == issue, "REGIONAL_OPENING_CLOCK",
         "an absolute model opening must equal the declared forecast issue time", node)
    target_support = {"format": "scicert-regional-target-support/1", "entity": name,
                      "model_space_time": native, "native_opening_s": opening_s, "opening_at_utc_s": issue}
    request = {"id": name, "support": digest(target_support), "descriptor_original": descriptor["original"],
               "features_si": _feature_values(spec["features"], features), "opening_at_utc_s": issue}
    return request, {"support": target_support, "descriptor": descriptor, **_group(spec),
                     "clock_correspondence": "EXACT_UTC_OPENING" if absolute else "OPEN_NATIVE_TO_ISSUE_CLOCK"}


def _donors(node, target, features, rows, configs, fit_cutoff):
    requests, bindings, fit_datasets = {}, {}, {}
    for item in _rows(node, 1, 12):
        spec = fields(item, {"id", "descriptor", "fit", "space", "features"}, {"group_original"})
        name = _local_id(spec["id"])
        need(name != target and name not in requests, "REGIONAL_DONOR", "select distinct non-target donor identities", spec["id"])
        descriptor = _configuration(spec["descriptor"], rows, fit_cutoff, configs)
        fit_row, fit = _selected_source(spec["fit"], rows, _FIT_ROLES, {"observation", "configuration"}, fit_cutoff)
        need(fit.original not in fit_datasets, "REGIONAL_FIT_ALIAS",
             "each donor must select a distinct fit original", spec["fit"])
        fit_datasets[fit.original] = fit_row["identity"]
        donor_frame, donor_clock = fit_row["dataset"]["frame"], fit_row["dataset"]["time"]
        need(donor_clock["kind"] in {"point", "interval"}
             and (donor_clock["clock"], donor_clock["epoch"]) == ("utc", "unix")
             and 0 <= read(donor_clock["seconds"][0]) <= read(donor_clock["seconds"][1]) <= fit_cutoff,
             "REGIONAL_FIT_SUPPORT", "bind the fit support to an exact pre-cutoff UTC point or interval", spec["fit"])
        if fit.event is not None:
            interval = ExactInterval.read(donor_clock)
            need(interval.includes(fit.event.earliest) and interval.includes(fit.event.latest), "REGIONAL_FIT_SUPPORT",
                 "the recorded fit events must belong to the selected support", spec["fit"])
        physical = support(donor_frame, space(spec["space"], donor_frame), donor_clock)
        measurement = fit_row["dataset"].get("measurement")
        need(measurement is None or measurement["support"] == physical, "REGIONAL_FIT_SUPPORT",
             "honor the source dataset's typed measurement support", spec["space"])
        donor_support = {"format": "scicert-regional-donor-support/1", "entity": name, "support": physical}
        requests[name] = {"id": name, "support": digest(donor_support), "descriptor_original": descriptor["original"],
                          "features_si": _feature_values(spec["features"], features), "fit_original": fit.original}
        bindings[name] = {"support": donor_support, "descriptor": descriptor, "fit": _source_binding(fit_row, fit),
                          **_group(spec)}
    return list(requests.values()), bindings, fit_datasets


def lower(props, rows):
    """Build the exact numerical request from typed model, fit and support declarations."""
    need(label(props["method"]) == METHOD and "regional" in props
         and not ({"prior", "diagnostics", "domain"} & props.keys()), "REGIONAL_METHOD",
         "use the regional declaration and the priors attached to its selected model ports", props["method"])
    criterion = fields(props["criterion"], {"rule"})
    need(label(criterion["rule"]) == _RULE, "REGIONAL_CRITERION",
         "retain the joint feasible family under the declared regional relationship", criterion["rule"])
    node = props["regional"]
    spec = fields(node, {"model", "topology", "warrant", "fit_cutoff_utc_s", "issue_utc_s",
                         "target", "donors", "features", "target_constraints"})
    model_name, model = _select(spec["model"], rows, "model")
    fit_cutoff, issue = (budget(spec[key]) for key in ("fit_cutoff_utc_s", "issue_utc_s"))
    need(fit_cutoff <= issue, "REGIONAL_CLOCK", "the fit must freeze by the forecast issue time", spec["fit_cutoff_utc_s"])
    configurations = {}
    topology = _configuration(spec["topology"], rows, fit_cutoff, configurations)
    warrant = _configuration(spec["warrant"], rows, fit_cutoff, configurations)
    features = _features(spec["features"])
    quantities, quantity_bindings = _quantities(props["parameters"], model_name, model["model"])
    target, target_binding = _target(spec["target"], model, features, rows, configurations, issue)
    donors, donor_bindings, fits = _donors(spec["donors"], target["id"], features, rows, configurations, fit_cutoff)
    data = [_select(item, rows, "dataset")[1]["identity"] for item in _rows(props["data"], 1, 12)]
    need(len(data) == len(fits) and set(data) == set(fits.values()), "REGIONAL_DATA_ROSTER",
         "the inference data roster must consist exactly of the fit datasets selected for its donors", props["data"])
    need(fits.keys().isdisjoint(configurations), "REGIONAL_FIT_ALIAS",
         "fit data and configuration originals must have separate custody", props["data"])
    work = budget(props["budget"], positive=True)
    bindings = {"model": model["identity"], "quantities": quantity_bindings, "target": target_binding,
                "donors": donor_bindings, "topology": topology, "warrant": warrant}
    request = {"format": REQUEST, "topology_original": topology["original"], "regional_warrant": warrant["original"],
               "target": target, "donors": donors, "features": list(features.values()),
               "quantities": list(quantities.values()), "target_constraints": _constraints(spec["target_constraints"], model_name, quantities),
               "fit_cutoff_utc_s": fit_cutoff, "issue_utc_s": issue}
    subject = digest({"format": METHOD, "criterion": _RULE, "budget": work, "bindings": bindings, "request": request})
    request = {**request, "subject": subject}
    record = {"format": METHOD, "status": "OPEN_REGIONAL_ADOPTION_REPLAY", "identity_scope": "source_only",
              "request": request, "request_sha256": digest(request), "model": model["identity"],
              "bindings": bindings, "fit_datasets": fits, "configuration_datasets": configurations,
              "budget": work, "execution_authorized": False}
    return {**record, "identity": digest(record)}
