"""Lower bounded finite alternatives for static material-layer geometry."""

from fractions import Fraction

from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_schedule import ExactInterval
from .scientific_spatial import native_grid_edges
from .scientific_support import _coordinate, budget, elements, fields, label, need, space, time
from .types import unit_info

METHOD = "layered_shapes/1"
_FIT_ROLES = {"training", "calibration"}


def _select(node, rows, category):
    path = _expression_path(node)
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(row.get("category") == category, "SHAPE_REFERENCE", f"select a declared {category}", node)
    return row


def _topology(geometry):
    membership = {}
    for region, row in geometry["regions"].items():
        membership[region] = {}
        for material, item in row["composition"].items():
            lo, hi = map(parse_rational, item["admissible_fraction"])
            if hi > 0:
                membership[region][material] = "certain" if lo > 0 else "possible"
    contents = {"shape_class": geometry["topology"], "regions": geometry["region_order"],
                "contacts": geometry["contacts"], "material_membership": membership}
    return {**contents, "identity": digest(contents)}


def _operator(node):
    row = fields(node, {"kind"}, {"interface", "material"})
    kind = label(row["kind"])
    expected = {"total_volume": set(), "constituent_volume": {"material"}, "interface_elevation": {"interface"}}
    need(kind in expected and row.keys() - {"kind"} == expected[kind], "SHAPE_OPERATOR",
         "select total volume, a named constituent volume, or a named interior interface elevation", node)
    operator = {name: label(value) for name, value in row.items()}
    need(operator.get("interface") not in {"native-lower", "native-upper"}, "SHAPE_OPERATOR",
         "use a named interior interface for an interface observation", node)
    return operator


def _unit(operator):
    return "m" if operator["kind"] == "interface_elevation" else "m^3"


def _on_support(operator, measured, scope, node):
    clock, footprint = measured["time"], measured["space"]
    window = scope["time"]
    need(measured["frame"] == scope["frame"] and clock["kind"] == "point"
         and (clock["clock"], clock["epoch"]) == (window["clock"], window["epoch"])
         and ExactInterval.read(window).covers(ExactInterval.read(clock)), "SHAPE_SUPPORT",
         "use the common surveyed frame and a dated point inside the static shape support", node)
    if operator["kind"] != "interface_elevation":
        need(footprint == scope["space"], "SHAPE_SUPPORT", "inventory must cover the common exterior", node)
        return
    need(footprint["kind"] == "point" and "point" in footprint, "SHAPE_SUPPORT",
         "an interface elevation sensor needs a surveyed point", node)
    records = zip(scope["frame"]["axes"], scope["space"]["index"], footprint["point"], strict=True)
    for axis, index, coordinate in records:
        if axis["basis"] != 2:
            low, high = native_grid_edges(index)
            need(low <= parse_rational(coordinate) <= high, "SHAPE_SUPPORT",
                 "the interface sensor is outside the common horizontal footprint", node)


def _predict(operator, geometry):
    kind = operator["kind"]
    if kind == "total_volume":
        return geometry["volume_m3"]
    if kind == "interface_elevation":
        return next((face["coordinate_m"] for face in geometry["interfaces"] if face["id"] == operator["interface"]), None)
    material = operator["material"]
    contributions = [region["composition"][material]["volume_m3"] for region in geometry["regions"].values()
                     if material in region["composition"]]
    return [format_rational(sum((parse_rational(term[end]) for term in contributions), Fraction(0))) for end in (0, 1)]


def lower(props, rows):
    """Compile shape bounds and operators without any access to fit measurements."""
    need(not ({"prior", "diagnostics"} & props.keys()), "SHAPE_METHOD",
         "this finite method uses geometry constraints and interval exclusion without a prior", props["method"])
    criteria = fields(props["criterion"], {"rule"})
    need(label(criteria["rule"]) == "retain_interval_compatible", "SHAPE_METHOD",
         "retain every family without a disjoint admitted observation", criteria["rule"])
    params = fields(props["parameters"], {"alternatives", "measurements", "discriminators"})
    models = [_select(item, rows, "model") for item in elements(params["alternatives"])]
    need(2 <= len(models) <= 16 and len({item["identity"] for item in models}) == len(models), "SHAPE_ROSTER",
         "declare two through sixteen distinct layered alternatives", params["alternatives"])
    geometries = [item["model"].get("geometry") for item in models]
    need(all(item is not None for item in geometries), "SHAPE_ROSTER",
         "each alternative must declare model.domain.layers", params["alternatives"])
    scope = geometries[0]["scope"]
    need(all(item["scope"] == scope for item in geometries), "SHAPE_EXTERIOR",
         "preserve the fixed exterior lattice, surveyed frame, clock and static epoch", params["alternatives"])
    need(len({item["identity"] for item in geometries}) == len(geometries), "SHAPE_ROSTER",
         "each alternative needs a distinct geometry family", params["alternatives"])

    roster = {_select(item, rows, "dataset")["identity"] for item in elements(props["data"])}
    inferred = {}
    for item in elements(params["measurements"]):
        row = fields(item, {"dataset", "operator"})
        dataset = _select(row["dataset"], rows, "dataset")
        key = dataset["identity"]
        source = dataset.get("source_contract", {})
        measured = dataset["dataset"]["measurement"]
        operator = _operator(row["operator"])
        need(key in roster and key not in inferred and dataset["data_role"] in _FIT_ROLES
             and source.get("kind") == "observation" and source.get("event") and measured is not None
             and measured["unit"]["dimension"] == list(unit_info(_unit(operator))[0]), "SHAPE_DATA",
             "bind every fit original exactly once with a typed training or calibration observation", item)
        _on_support(operator, measured["support"], scope, item)
        clock = measured["support"]["time"]
        at = parse_rational(clock["seconds"][0])
        need(clock["clock"] == "utc" and clock["epoch"] == "unix" and source["event"][0] <= at <= source["event"][1]
             and measured.get("sampling", {"kind": "point"}) == {"kind": "point"}, "SHAPE_DATA",
             "a fit original must correspond to its exact registered UTC point sampling", item)
        error_budget = [{name: value for name, value in term.items() if name != "at"}
                        for term in dataset["dataset"]["uncertainty"]]
        inferred[key] = {"operator": operator, "support": measured["support"], "unit": measured["unit"],
                         "original": source["original"], "uncertainty": error_budget}
    need(bool(inferred) and inferred.keys() == roster and len({row["original"] for row in inferred.values()}) == len(roster), "SHAPE_ROSTER",
         "use the exact nonempty inference dataset roster", params["measurements"])

    probes = {}
    for item in elements(params["discriminators"]):
        row = fields(item, {"id", "operator", "space", "time", "error_radius"})
        name, operator = label(row["id"]), _operator(row["operator"])
        support = {"frame": scope["frame"], "space": space(row["space"], scope["frame"]), "time": time(row["time"])}
        _on_support(operator, support, scope, item)
        radius = _coordinate(row["error_radius"], list(unit_info(_unit(operator))[0]))
        need(name not in probes and radius >= 0, "SHAPE_PROBE",
             "discriminator names are unique and their error radii are nonnegative", item)
        probes[name] = {"operator": operator, "support": support, "error_radius_si": format_rational(radius)}
    cap = budget(props["budget"], positive=True, maximum=1024)
    need(bool(probes) and len(models) * (len(roster) + len(probes)) <= cap, "SHAPE_BUDGET",
         "bound the census of fit and proposed observations for every alternative", props["budget"])

    alternatives = {}
    for model, geometry in zip(models, geometries, strict=True):
        alternatives[model["identity"]] = {
            "name": model["name"], "geometry": geometry["identity"], "topology": _topology(geometry),
            "predictions_si": {key: _predict(value["operator"], geometry) for key, value in inferred.items()},
            "discriminators_si": {key: _predict(value["operator"], geometry) for key, value in probes.items()},
        }
    return {"format": METHOD, "scope": scope, "budget": cap, "measurements": inferred, "discriminators": probes,
            "alternatives": alternatives, "motion": "STATIC_ON_DECLARED_SUPPORT", "mixture": "VOLUME_FRACTIONS",
            "connectivity": "ORDERED_LAYER_CONTACTS_ONLY", "projection": "CONSERVATIVE_MARGINAL_INTERVALS"}


def bind_split(plan, split, node):
    need(split is not None, "SHAPE_SPLIT", "a shape inference needs a registered fit split", node)
    bindings = {}
    for dataset in plan["measurements"]:
        block_name = split["dataset_blocks"].get(dataset)
        block = split["blocks"].get(block_name, {})
        population = split["populations"].get(block.get("population"), {})
        need(block.get("eligibility") == "include" and population.get("role") in {"historical", "development"},
             "SHAPE_SPLIT", "every shape fit original must be eligible in a fixed historical or development fit block", node)
        bindings[dataset] = {"block": block_name, "population": block["population"],
                             "component": split["membership"][block_name]}
    return {"identity": split["identity"], "fit_datasets": bindings}
