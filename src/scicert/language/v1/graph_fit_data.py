"""Acquire one separately authorized retrospective response per fit instrument.

A single observation defaults to reported units. Only explicitly native
scenario data undergo the instrument response before temporal aggregation.
"""
from collections.abc import Mapping
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError

from .compiler import MAX_WIRE_BYTES, canonical, digest
from .exact_wire import format_rational as wire
from .graph_arithmetic import Box
from .graph_inputs import _amount, _fail, _original, _values
from .investigation_access import InvestigationInputs
from .measurement_clock import FORMAT as CLOCK, MAX_TIME
from .measurement_operator import _bounded, native_support


def _response(value, scale):
    return value if scale is None else value * abs(value) / scale


def _instrument(sensor, charge):
    """A monotone signed quadratic maps the raw calibration endpoints to a response range."""
    charge(sensor, 5)
    if "calibration_si" not in sensor or "discrepancy" not in sensor:
        _fail(sensor, "CALIBRATION", "Declare the instrument domain and measurement error model.")
    lo, hi = (_amount(sensor, x) for x in sensor["calibration_si"])
    if lo > hi:
        _fail(sensor, "CALIBRATION", "Order the raw calibration limits.")
    clock = sensor["measurement"]
    response = clock["response"]
    if response == "quadratic":
        scale = Q(clock["scale"])
        if scale <= 0:
            _fail(sensor, "CALIBRATION", "Supply a positive response scale in measurement units.")
        reported = Box(_response(lo, scale), _response(hi, scale))
    elif response == "identity":
        reported = Box(lo, hi)
    else:
        _fail(sensor, "CALIBRATION", "Select an instrument response supported by the projection.")
    return reported


def _native(source, sensor, match, charge, space):
    """Project authored raw intervals without conferring an issue-time read."""
    data = source["fields"]
    clock = match["measurement"]
    charge(source, 1 + len(clock["widths_s"]))
    try:
        spans = native_support(clock)
    except VerificationError as error:
        _fail(source, error.code, "Use a complete, ordered native sampling schedule.")
    # The path reader broadcasts a common value. A reading at one time
    # cannot fill in a second observation at another time.
    if len(data.get("samples", ())) != len(spans):
        _fail(source, "SUPPORT", "Supply one native observation for every registered support.")
    values = _values(source, data, len(spans), charge)
    if any(sensor["measurement"].get(k) != clock.get(k) for k in ("response", "scale", "order")):
        _fail(sensor, "CALIBRATION", "Use the registered instrument response on both sides.")
    domain = Box(*(_amount(sensor, x) for x in sensor["calibration_si"]))
    scale = Q(clock["scale"]) if clock["response"] == "quadratic" else None
    duration = clock["stop_utc_s"] - clock["start_utc_s"]
    total = (Q(0), Q(0))
    entries = []
    for (start, stop), value in zip(spans, values, strict=True):
        charge(source, 10)
        if not value.subset(domain):
            _fail(source, "CALIBRATION", "Every native interval must lie within the raw calibration domain.")
        weight = Q(1) if clock["sampling"] == "instant" else Q(stop - start, duration)
        try:
            # Use the same signed monotone response, rational bounds and
            # duration weights as the model's native projection.
            response = tuple(_bounded(_response(x, scale)) for x in (value.lo, value.hi))
            part = tuple(weight * x for x in response)
            total = tuple(_bounded(a + b) for a, b in zip(total, part, strict=True))
        except VerificationError as error:
            _fail(source, error.code, "The native response exceeds the exact measurement budget.")
        entry = {"support_utc_s": [start, stop], "weight": wire(weight), "raw_si": value.wire(),
                 "response_si": list(map(wire, response)), "contribution_si": list(map(wire, part))}
        space -= len(canonical(entry)) + 1
        if space < 0:
            _fail(source, "RECORD_LIMIT", "Reduce the number or precision of the native measurements.")
        entries.append(entry)
    return Box(*total), {"representation": "native", "native_samples": entries,
                         "native_aggregate_si": list(map(wire, total))}, space


def _reader(graph, request, selected, issue, inventory, access, charge):
    if (type(inventory) is not InvestigationInputs or inventory._graph != graph["identity"]
            or inventory._source_graph != graph or inventory._cutoff != issue
            or not isinstance(access, Mapping) or not callable(access.get("clock"))):
        _fail(request, "CUSTODY", "Supply host access for this exact graph and forecast issue.")
    for slot, (_, source, _, _) in selected.items():
        charge(source, 1 + len(inventory._availability[slot].slots))
        state = inventory.availability(source["name"])
        latest = state["latest_required_at"]
        if (state["exclusions"] or state["permitted"] != ["develop"] or latest is None
                or latest > source["measurement"]["fit_utc_s"] or state["archive_proxy"]):
            _fail(source, "AVAILABILITY", "Resolve fit availability, lineage and custody before opening.")
    try:
        return inventory.fit_reader(selected, access=access)
    except VerificationError as exc:
        _fail(request, "CUSTODY", f"Fit preflight refused the selection ({exc.code}).")
    except (OSError, KeyError, TypeError, ValueError, AttributeError):
        _fail(request, "CUSTODY", "Supply independent signatures, a matching journal and a host clock.")


def acquire(graph, rows, request, charge, *, inventory=None, access=None, journal=None):
    """Return the measured aggregate boxes and a receipt bound to this inference."""
    fields = request["fields"]
    declared = {node["name"]: node for node in graph["nodes"]}
    if (request.get("operation") != "infer" or declared.get(request["name"]) != request
            or "inversion" not in request or "run" not in fields or rows != declared):
        _fail(request, "CUSTODY", "Select an executable inference and its unchanged source declarations.")
    run = rows[fields["run"]]
    mode = run["fields"]["mode"]
    scenario = mode == "scenario"
    if mode not in {"scenario", "custody"} or scenario and (inventory is not None or access is not None):
        _fail(request, "CUSTODY", "Keep authored fit values separate from signed development originals.")
    names = fields["observations"]
    if (not 1 <= len(names) <= 16 or set(names) != set(run["fields"].get("projections", ()))
            or set(names).intersection(fields.get("held", ()))):
        _fail(request, "ROLE", "Fit the selected instruments only. Hold out all other observations.")
    active = set(run["simulation"]["members"])
    clocks = [rows[n].get("measurement", {}) for n in active if rows[n]["operation"] == "timeline"]
    if len(clocks) != 1 or clocks[0].get("format") != CLOCK:
        _fail(request, "CLOCK", "Use a single issue timeline for all fit instruments.")
    issue = clocks[0]["issue_utc_s"]
    horizon_end = issue + Q(run["fields"]["horizon"])
    occupied = {rows[n]["fields"]["asset"] for n in active if rows[n]["operation"] == "source"}
    selected, deadlines = {}, set()
    for name in names:
        match = rows[name]
        charge(match)
        sensor = rows[match["fields"]["sensor"]]
        source = rows[sensor["fields"]["readings"]]
        values = source["fields"]
        slot = values["asset"]
        if (values["role"] != "fit" or values.get("use") != "develop" or "fit_at" not in values
                or source["reads"] != [{"field": "asset", "slot": slot, "role": "fit", "use": "develop"}]
                or match["fields"]["prediction"] not in active or source["name"] in active):
            _fail(source, "ROLE", "Only separate retrospective development measurements may constrain a fit.")
        if slot in selected or slot in occupied:
            _fail(source, "ALIAS", "Use a distinct development original per instrument.")
        if scenario != ("samples" in values):
            _fail(source, "INPUT", "Use the same scenario or custody mode for the forecast and fit.")
        if "representation" in values and (not scenario or values["representation"] != "native"):
            _fail(source, "INPUT", "Reserve native samples for a declared development scenario.")
        clock = source.get("measurement", {})
        if (clock.get("format") != CLOCK or clock.get("phase") != "development"
                or clock.get("sampling") not in {"instant", "mean"} or clock.get("issue_utc_s") != issue
                or clock.get("origin_utc_s") != clocks[0]["origin_utc_s"]
                or "fit_utc_s" not in clock or clock["fit_utc_s"] != clock["origin_utc_s"] + values["fit_at"]
                or not issue <= clock["start_utc_s"] <= clock["stop_utc_s"] <= horizon_end
                or not issue < clock["stop_utc_s"] <= clock["available_utc_s"] <= clock["fit_utc_s"] < MAX_TIME
                or any(match.get("measurement", {}).get(k) != v for k, v in clock.items())):
            _fail(source, "CLOCK", "Match a complete post-issue reading to its declared development cutoff.")
        deadlines.add(clock["fit_utc_s"])
        selected[slot] = (match, source, sensor, _instrument(sensor, charge))
    if len(deadlines) != 1:
        _fail(request, "CLOCK", "Use a common fit cutoff for the joint measurement selection.")
    cutoff, = deadlines

    reader = None if scenario else _reader(graph, request, selected, issue, inventory, access, charge)
    if reader is not None and journal is not None:
        journal.append(reader)
    observed, records = {}, {}
    space = MAX_WIRE_BYTES
    for slot in sorted(selected):
        match, source, sensor, reported = selected[slot]
        name = match["name"]
        data = source["fields"]
        pins = {}
        if reader is not None:
            charge(source)
            try:
                raw = reader(slot)
            except VerificationError as exc:
                _fail(source, "CUSTODY", f"Fit reader refused {slot} ({exc.code}).")
            except (OSError, KeyError, TypeError, ValueError):
                _fail(source, "CUSTODY", f"Unavailable measurement or incomplete host access for {slot}.")
            charge(source, 1 + (len(raw) // 1024 if type(raw) is bytes else 0))
            data = _original(source, raw, slot, "asset")
            pins = {"original_sha256": raw_digest(raw), "unit": data["unit"]}
        if source["fields"].get("representation") == "native":
            measured, pins, space = _native(source, sensor, match, charge, space)
        else:
            measured, = _values(source, data, 1, charge)
        observed[name] = measured
        charge(source, 4)
        effects = sensor["discrepancy"]
        radius = Q(effects["noise"]) + abs(Q(effects["bias"]))
        # This marginal overlap does not decide feasibility of a joint fit.
        # Never clip a measurement to the raw range or add its error twice.
        possible = reported + Box(-radius, radius)
        clock = match["measurement"]
        records[name] = {
            "slot": slot, "source": source["identity"], "sensor": sensor["identity"],
            "match": match["identity"], "prediction": clock["prediction"],
            "support_utc_s": [clock["start_utc_s"], clock["stop_utc_s"]],
            "available_utc_s": clock["available_utc_s"], "sampling": clock["sampling"],
            "response": clock["response"], "scale": clock["scale"],
            "dimension": list(source["dimension"]), "observed_si": measured.wire(),
            "calibration_input_si": list(sensor["calibration_si"]), "response_domain_si": reported.wire(),
            "effects_si": dict(effects), "overlaps_response_with_error": measured.intersect(possible) is not None,
            **pins,
        }
    record = {
        "format": "scicert-graph-fit-data/1", "mode": mode, "request": request["identity"],
        "run": run["identity"], "graph": graph["identity"], "source_sha256": graph["source_sha256"],
        "issue_utc_s": issue, "fit_utc_s": cutoff, "observations": records,
        "inventory": None if scenario else inventory.identity, "development_only": True,
        "read_authorized": False, "prediction_authorized": False, "scoring_authorized": False,
    }
    record.update(selection_identity=digest(record), reads=[] if reader is None else reader.receipts)
    return observed, {**record, "identity": digest(record)}
