"""Run ordinary SciCert forward programs over finite domains and audit end-use goals."""
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from math import prod

from scicert.core.codec import raw_digest
from ..ast import LanguageError
from ..checker import check
from ..physical_source import _literal, _record, _text
from ..runtime import Limits, Quantity, _execute_checked, encode_value
from ..types import unit_info
from .allocation import allocate
from .balance import bounded, require, wire
from .experiment import fields, ref
from .geometry import solid
from .instrument import read_sensor, parse_calibration
from .readings import SAMPLE, bind_tables, observation_fields
from .requirements import assess, read_study

PROFILE = "finite-inverse/v1"
TIME = unit_info("s")[0]
LENGTH = unit_info("m")[0]
VOLUME = unit_info("m^3")[0]
LIMITS = Limits(max_steps=10000, max_depth=48, max_elements=4096,
                max_bits=4096, max_calls=1024, max_trace_events=10000)


def exact(value):
    if isinstance(value, dict):
        return {key: exact(item) for key, item in value.items()}
    if isinstance(value, list):
        return [exact(item) for item in value]
    return wire(value) if type(value) is Q else value


def number(node, dimension):
    literal = _literal(node)
    require(literal.dimension == dimension, "Wrong physical dimension for this field", node)
    return bounded(literal.reference_value)


def _geometry(block, asset, bindings, originals):
    keys = "source format unit bind"
    has_topology = any(m.get("name") == "topology" for m in block["members"])
    props = fields(block, keys + " topology" if has_topology else keys)
    topology = _text(props["topology"]) if has_topology else "convex"
    filename, kind = _text(props["source"]), _text(props["format"])
    dim, scale = unit_info(_text(props["unit"]))
    suffixes = {"obj": (".obj",), "stl": (".stl",), "step": (".step", ".stp"), "iges": (".igs", ".iges")}
    require(dim == LENGTH and kind in suffixes and filename.endswith(suffixes[kind]),
            "Specify a length unit and a matching OBJ, STL, STEP or IGES file", block)
    raw = asset(filename, block)
    try:
        body = solid(raw, kind, Q(scale), topology=topology)
    except ValueError as exc:
        raise LanguageError("STUDY_GEOMETRY", str(exc), block.span) from exc
    table = _record(props["bind"])
    volumes = {"volume"} if topology == "convex" else {"volume", "outer_volume", "cavity_volume"}
    require(table and table.keys() <= volumes | {"x", "y", "z"},
            "Bind axis extents or volumes supported by this topology", props["bind"])
    for quantity, target in table.items():
        require(target.kind == "name" and target["name"] not in bindings,
                "Bind each geometric input exactly once", target)
        bindings[target["name"]] = (Quantity(body[quantity], VOLUME) if quantity in volumes
                                    else Quantity(body["extent"]["xyz".index(quantity)], LENGTH))
    originals[block["name"]] = dict(source=filename, source_sha256=raw_digest(raw),
                                    line=block.span.line, geometry_si=exact(body))


def _grid(node):
    axes = {}
    for name, axis in _record(node).items():
        require(axis.kind == "array" and 1 <= len(axis["items"]) <= 256,
                "Use a finite, nonempty list of possible values", axis)
        values = []
        for point in axis["items"]:
            literal = _literal(point)
            value = bounded(literal.reference_value)
            values.append(Quantity(value, literal.dimension) if any(literal.dimension) else value)
        require(len(set(values)) == len(values), "Duplicate candidate on this axis", axis)
        axes[name] = values
    require(len(axes) <= 16 and prod(map(len, axes.values())) <= 256,
            "At most 16 unknowns and 256 joint hypotheses", node)
    return axes


def _measurement(block, dimension, sensors, used, row=None):
    props = observation_fields(block)
    role, sample = _text(props["role"]), _text(props["sample"])
    require(role in ("fit", "confirmation") and SAMPLE.fullmatch(sample),
            "Name a distinct fit or confirmation sample", block)
    if "table" in props:
        require(row is not None and row.provenance["key"] == sample
                and row.provenance["dataset"] == props["table"].get("name"),
                "Missing or mismatched measurement table row", props["table"])
        raw_dimension, raw, epoch = row.raw_dimension, row.raw_si, row.epoch_s
    else:
        require(row is None, "Specify either a table or inline measurements", block)
        raw_dimension = _literal(props["raw"]).dimension
        raw = number(props["raw"], raw_dimension)
        epoch = number(props["at"], TIME)
    calibration = props["sensor"]
    if calibration.kind == "name":
        instrument = calibration["name"]
        require(instrument in sensors, "Unknown sensor", calibration)
        used.add(instrument)
        calibration = sensors[instrument]
    try:
        params = parse_calibration(_record(calibration), dimension, number, raw_dimension)
        reading = read_sensor(params, raw, epoch)
    except LanguageError:
        raise
    except ValueError as exc:
        where = f'{block["name"]} at line {block.span.line}'
        if row is not None:
            where += f' ({row.provenance["source"]}:{row.provenance["row"]})'
        raise LanguageError("STUDY_CALIBRATION", f"{where}: {exc}", calibration.span) from exc
    if row is not None:
        reading["table_row"] = row.provenance
    if dimension != raw_dimension:
        reading["raw_dimension"] = list(raw_dimension)
    return dict(line=block.span.line, raw_si=raw, epoch_s=epoch, parameters_si=params,
                calibration_line=calibration.span.line, role=role, sample=sample, target=props["target"]["name"],
                dimension=list(dimension), **reading)


def measurements(groups, targets, dimensions):
    sensors = {n["name"]: fields(n, "calibration")["calibration"] for n in groups["model"]}
    def raw_key(row):
        return (row.get("raw_dimension", row["dimension"]), row["epoch_s"], row["raw_si"])

    observed, used = {}, set()
    for block in groups["observation"]:
        name = block["name"]
        row = groups.get("table_rows", {}).get(name)
        reading = _measurement(block, dimensions[targets[name]], sensors, used, row)
        require(all(r["sample"] != reading["sample"] for r in observed.values()),
                "Reused sample. Keep fitting and confirmation separate", block)
        for prior in observed.values():
            if prior["role"] != reading["role"]:
                require(raw_key(prior) != raw_key(reading),
                        "Same measurement in fitting and confirmation despite different sample IDs", block)
            elif row is not None or "table_row" in prior:
                require(raw_key(prior) != raw_key(reading),
                        "Repeated measurement under different sample IDs", block)
        observed[name] = reading
    require(used == sensors.keys(), "Every declared sensor must be used")
    return observed


def _weights(node, lines):
    parts = {}
    for key, value in _record(node).items():
        lines[key] = value.span.line
        if value.kind == "record_value":
            parts[key] = _weights(value, lines)
        else:
            parts[key] = number(value, (0,) * len(TIME))
    return parts


def _claim(block, observed, candidates, *, enclosed=False):
    keys = {m["name"] for m in block["members"]}
    modes = keys & {"maximum", "minimum", "tolerance"}
    require(len(modes) == 1, "Specify a maximum, minimum or agreement tolerance", block)
    mode = next(iter(modes))
    props = fields(block, "observation allocation " + mode)
    source = props["observation"]
    require(source.kind == "name" and source["name"] in observed,
            "Select a declared observation", source)
    obs = observed[source["name"]]
    require(obs["role"] == "confirmation", "A fit observation cannot validate a requirement", source)
    goal = number(props[mode], tuple(obs["dimension"]))
    require(mode != "tolerance" or goal >= 0, "Use a nonnegative tolerance", props[mode])
    lines = {"goal": props[mode].span.line}
    parts = _weights(props["allocation"], lines)
    actual = dict(obs["components"], discrepancy=Q(0))
    if enclosed:
        actual["enclosure"] = Q(0)
    try:
        # Verify completeness even when an upstream failure prevents scoring.
        allocate(Q(0), parts, actual)
    except ValueError as exc:
        raise LanguageError("STUDY_ALLOCATION", str(exc), props["allocation"].span) from exc
    result = dict(line=block.span.line, observation=source["name"], target=obs["target"],
                  condition=mode, limit_si=goal, dimension=obs["dimension"], unit=props[mode].get("unit"))
    if not candidates:
        return dict(result, decision="BLOCKED", reason="No hypothesis survived fitting", requirements=[])
    if enclosed:
        spans = [row[source["name"]] for row in candidates]
        actual["enclosure"] = max(span.radius for span in spans)
        predictions = [span.mid for span in spans]
        result.update(prediction_envelope_si=[min(r.lo for r in spans), max(r.hi for r in spans)])
    else:
        predictions = [row[obs["target"]] for row in candidates]
    low, high = min(predictions), max(predictions)
    measured, radius = obs["value"], obs["radius"]
    actual["discrepancy"] = max(abs(high - measured), abs(low - measured))
    if mode == "tolerance":
        budget = goal
        if enclosed:
            refuted = all(abs(r.mid - measured) - r.radius - radius > goal for r in spans)
        else:
            refuted = all(abs(p - measured) - radius > goal for p in predictions)
    elif mode == "maximum":
        budget = goal - high
        refuted = measured - radius > goal
    else:
        budget = low - goal
        refuted = measured + radius < goal
    rows = allocate(budget, parts, actual) if budget >= 0 else []
    for row in rows:
        row["line"] = lines[row["name"]]
    decision = ("REFUTED" if refuted else "SUPPORTED" if budget >= 0 and rows[0]["satisfied"]
                else "INCONCLUSIVE")
    return dict(result, decision=decision, admissible_range_si=[low, high],
                available_error_si=budget, requirements=rows)


def evaluate(module, asset):
    scientific = [n for n in module.declarations if n.kind == "scientific"]
    ordinary = tuple(n for n in module.declarations if n.kind != "scientific")
    groups = {k: [] for k in ("dataset", "model", "observation", "claim", "study")}
    names = {n.get("name") for n in ordinary}
    for block in scientific:
        require(block["category"] in groups and block["name"] not in names,
                "Unexpected block or duplicate declaration in finite study", block)
        groups[block["category"]].append(block)
        names.add(block["name"])
    require(len(groups["study"]) == 1 and 1 <= len(groups["claim"]) <= 16
            and 1 <= len(groups["observation"]) <= 16 and len(groups["dataset"]) <= 4,
            "Use one study, 1–16 claims and observations, and up to four geometry or sensor datasets")
    request = groups["study"][0]
    want_minimum = any(m["name"] == "minimize" for m in request["members"])
    keys = "assurance unknowns claims use" + (" minimize" if want_minimum else "")
    study, plan = read_study(request, keys, groups["claim"], names)
    objective = None
    if want_minimum:
        target = study["minimize"]
        require(target.kind == "field", "Minimize a quantity in result", target)
        objective = target["name"]
        ref(target, "result", objective)
    use = _text(study["use"])
    require(_text(study["assurance"]) == PROFILE and use.strip(), "State the profile and intended use")
    require(all(n.kind not in {"import", "foreign"} for n in ordinary),
            "Keep the forward calculation in this source")
    checked = check(replace(module, declarations=ordinary))
    axes, fixed, originals = _grid(study["unknowns"]), {}, {}
    groups = bind_tables(groups, asset)
    for block in groups["dataset"]:
        _geometry(block, asset, fixed, originals)
    inputs = {n["name"] for n in ordinary if n.kind == "input"}
    require(not (fixed.keys() & axes.keys()) and inputs == fixed.keys() | axes.keys(),
            "Bind each forward input to one geometric quantity or one unknown", study["unknowns"])
    targets = {}
    for block in groups["observation"]:
        target = observation_fields(block)["target"]
        require(target.kind == "field", "Select a field of the result record", target)
        ref(target, "result", target["name"])
        targets[block["name"]] = target["name"]
    rows, dimensions = [], {}
    for values in product(*axes.values()):
        point = dict(zip(axes, values))
        try:
            run = _execute_checked(checked, {**fixed, **point}, "result", LIMITS)
        except LanguageError as exc:
            raise LanguageError(exc.code, f"Hypothesis {len(rows)}: {exc.message}", exc.span) from exc
        result = encode_value(run.value)
        require(result["kind"] == "record", "Return a record called result")
        predictions = {}
        requested = set(targets.values()) | ({objective} if objective else set())
        extra = result["fields"].keys() - requested - {"admissible"}
        require(not extra, "Unused result fields: " + ", ".join(sorted(extra)),
                next((n for n in ordinary if n.get("name") == "result"), request))
        allowed = result["fields"].get("admissible", {"kind": "bool", "value": True})
        require(allowed["kind"] == "bool", "result.admissible must be a Boolean")
        for name in sorted(requested):
            output = result["fields"].get(name)
            require(output and output["kind"] == "quantity" and "kinds" not in output,
                    f"Expected an ordinary physical quantity in result.{name}")
            dims = tuple(output["dimension"])
            require(dimensions.setdefault(name, dims) == dims, "Inconsistent output units")
            predictions[name] = bounded(Q(output["value"]))
        rows.append(dict(inputs={k: encode_value(v) for k, v in point.items()}, prediction_si=predictions,
                         steps=run.steps, admissible=allowed["value"]))
    observed = measurements(groups, targets, dimensions)
    fit = {name: obs for name, obs in observed.items() if obs["role"] == "fit"}
    kept = []
    for row in rows:
        gaps = {}
        for name, obs in fit.items():
            gaps[name] = abs(row["prediction_si"][obs["target"]] - obs["value"]) - obs["radius"]
        row["fit_excess_si"] = gaps
        row["feasible"] = row["admissible"] and all(x <= 0 for x in gaps.values())
        if row["feasible"]:
            kept.append(row["prediction_si"])
    optimization = None
    if objective and kept:
        best = min(row[objective] for row in kept)
        optimization = dict(target=objective, minimum_si=best, dimension=list(dimensions[objective]),
                            minimizers=[i for i, r in enumerate(rows) if r["feasible"]
                                        and r["prediction_si"][objective] == best])
    claims = {c["name"]: _claim(c, observed, kept) for c in groups["claim"]}
    require({r["observation"] for r in claims.values()} == observed.keys() - fit.keys(),
            "Use every confirmation in at least one requirement")
    status, hierarchy = assess(claims, plan)
    return exact(dict(status=status, profile=PROFILE, use=use, geometry=originals, observations=observed,
                      hypotheses=rows, feasible=len(kept), claims=claims, optimization=optimization,
                      **hierarchy,
                      scope="Exact finite enumeration under the written equations, inputs and calibration bounds. "
                            "No continuous-domain inference, CAD accuracy or independent qualification."))
