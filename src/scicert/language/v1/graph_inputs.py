"""Prediction-only inputs for a compiled simulation. No path or asset discovery."""
from collections.abc import Mapping
from fractions import Fraction as Q
import re

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError

from .ast import LanguageError, Span
from .compiler import decode_json, digest
from .exact_wire import format_rational, parse_rational
from .graph_arithmetic import Box, MAX_BITS
from .investigation_access import InvestigationInputs
from .measurement_clock import FORMAT as CLOCK, MAX_TIME
from .simulation_contract import MAX_PATHS
from .types import unit_info

INPUT = "scicert-graph-input/1"
METADATA = "scicert-graph-metadata/1"
MAX_ORIGINAL_BYTES = 1_048_576
KINDS = {"timeline": "schedule", "region": "geometry", "source": "asset"}


def _fail(row, code, message):
    error = LanguageError("GRAPH_" + code, message, Span(**row["span"]))
    error.source_sha256 = row["source_sha256"]
    raise error from None


def _amount(row, text):
    try:
        value = parse_rational(text)
    except LanguageError:
        _fail(row, "INPUT", "Use exact rational strings n/d for every input endpoint.")
    if (max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_BITS
            or format_rational(value) != text):
        _fail(row, "INPUT", "Use a reduced exact fraction within the input bit budget.")
    if row["type"]["name"] == "Integer" and value.denominator != 1:
        _fail(row, "INPUT", "An integer source requires integer endpoints.")
    return value


def _values(row, data, count, charge):
    lows = data.get("samples")
    highs = data.get("highs", lows)
    if not (type(lows) is list and type(highs) is list
            and len(lows) == len(highs) and len(lows) in (1, count)):
        _fail(row, "INPUT", "Give one value or one per joint path with matching upper endpoints.")
    values = []
    bounds = row.get("range_si")
    for a, b in zip(lows, highs, strict=True):
        charge(row)
        lo, hi = _amount(row, a), _amount(row, b)
        if lo > hi or bounds and not Q(bounds[0]) <= lo <= hi <= Q(bounds[1]):
            _fail(row, "RANGE", "The complete input interval must lie within the declared range.")
        values.append(Box(lo, hi))
    return values * count if len(values) == 1 else values


def _original(row, raw, slot, kind):
    if type(raw) is not bytes or len(raw) > MAX_ORIGINAL_BYTES:
        _fail(row, "INPUT", "Supply a bounded JSON original of at most one MiB.")
    try:
        data = decode_json(raw)
    except LanguageError:
        _fail(row, "INPUT", "Supply an unambiguous UTF-8 JSON input record.")
    if type(data) is not dict or data.get("slot") != slot:
        _fail(row, "INPUT", "The original must identify its assigned slot.")
    if kind != "asset":
        if (data.keys() != {"format", "slot", "kind", "identity"} or data["format"] != METADATA
                or data["kind"] != kind or type(data["identity"]) is not str
                or not re.fullmatch(r"sha256:[0-9a-f]{64}", data["identity"])):
            _fail(row, "METADATA", "Bind only the registered schedule or geometry identity.")
        return data
    required = {"format", "slot", "unit", "samples"}
    if not required <= data.keys() <= required | {"highs"} or data["format"] != INPUT:
        _fail(row, "INPUT", "Use the exact graph input schema for the requested original.")
    try:
        if type(data["unit"]) is not str:
            _fail(row, "UNIT", "Supply the original SI unit.")
        dimension, scale = unit_info(data["unit"])
    except LanguageError:
        _fail(row, "UNIT", "Supply a valid SI unit for this source.")
    if (scale != 1 or list(dimension) != row["dimension"]
            or row["type"]["name"] != "Quantity" and data["unit"] != "1"
            or len(row["type"]["arguments"]) > 1):
        _fail(row, "UNIT", "Use coherent SI units matching the full source type or 1 for a scalar.")
    return data


def _support(row, clock, end):
    fields, timing = row["fields"], row.get("measurement")
    if fields["role"] not in {"fixed", "fit", "issue", "initial"} or fields.get("use", "predict") != "predict":
        _fail(row, "ROLE", "A held or development original cannot supply a prediction.")
    if not timing:
        if fields["role"] in {"issue", "initial"}:
            _fail(row, "CLOCK", "Declare the timed opening or issue-time input.")
        return
    issue = clock["issue_utc_s"]
    if (timing["issue_utc_s"] != issue or timing["origin_utc_s"] != clock["origin_utc_s"]
            or timing["phase"] != "prediction" or timing["available_utc_s"] > issue
            or timing["event_utc_s"] > issue):
        _fail(row, "CLOCK", "The source must be available by the registered issue clock.")
    if fields["role"] == "initial" and (timing["sampling"] != "instant" or timing["start_utc_s"] != issue):
        _fail(row, "CLOCK", "Use an opening observation at the issue instant.")
    if timing["sampling"] == "forecast" and not timing["start_utc_s"] <= issue < end <= timing["stop_utc_s"]:
        _fail(row, "FORECAST", "The issued forecast must cover the complete simulated horizon.")


def _reader(request, graph, selected, clock, inventory, access):
    """Preflight every selected origin and its ancestors before the first journal contact."""
    if (type(inventory) is not InvestigationInputs or inventory._graph != graph["identity"]
            or inventory._source_graph != graph or inventory._cutoff != clock["issue_utc_s"]
            or not isinstance(access, Mapping) or not callable(access.get("clock"))):
        _fail(request, "CUSTODY", "Supply the host inventory and access for this exact source and issue.")
    now = access["clock"]()
    if type(now) is not int or not 0 <= now < MAX_TIME:
        _fail(request, "CLOCK", "Supply an evaluator clock in UTC seconds.")
    for row in selected:
        state = inventory.availability(row["name"])
        latest = state["latest_required_at"]
        if (state["exclusions"] or "predict" not in state["permitted"] or latest is None
                or latest > min(now, inventory._cutoff)):
            _fail(row, "AVAILABILITY", "Resolve the pre-issue availability or custody exclusions first.")
    try:
        return inventory.prediction_reader(access=access)
    except (VerificationError, TypeError, KeyError):
        _fail(request, "CUSTODY", "Supply complete prediction access and a matching host journal.")


def acquire(graph, rows, request, charge, *, inventory=None, access=None, journal=None):
    """Bind one closed realization per path using only the selected prediction ancestry."""
    fields = request["fields"]
    mode, count = fields["mode"], fields["paths"]
    scenario = mode == "scenario"
    if mode not in {"scenario", "custody"} or type(count) is not int or not 1 <= count <= MAX_PATHS:
        _fail(request, "INPUT", "Select a simulation mode and a bounded number of paths.")
    if scenario and (inventory is not None or access is not None):
        _fail(request, "CUSTODY", "An authored scenario cannot request a reader.")
    original = {node["name"]: node for node in graph["nodes"]}
    if (request.get("operation") != "simulate" or original.get(request["name"]) != request
            or any(k not in original or rows.get(k) != original[k] for k in request["simulation"]["members"])):
        _fail(request, "CUSTODY", "Keep the simulation and member declarations bound to the checked graph.")
    selected = [rows[name] for name in request["simulation"]["members"]
                if rows[name]["operation"] in KINDS]
    timelines = [r for r in selected if r["operation"] == "timeline"]
    if len(timelines) != 1 or timelines[0].get("measurement", {}).get("format") != CLOCK:
        _fail(request, "CLOCK", "Bind the simulation to one explicit UTC issue timeline.")
    clock = timelines[0]["measurement"]
    end = clock["issue_utc_s"] + Q(fields["horizon"])
    if end >= MAX_TIME:
        _fail(request, "CLOCK", "The simulated horizon exceeds the UTC clock.")

    contracts, aliases = {}, {}
    for row in selected:
        charge(row)
        kind = KINDS[row["operation"]]
        selection, = row["reads"]
        slot = selection["slot"]
        if selection["use"] != "predict" or kind != selection["field"]:
            _fail(row, "ROLE", "Select a prediction original or its clock and geometry.")
        if kind == "asset":
            _support(row, clock, end)
            if scenario != ("samples" in row["fields"]):
                _fail(row, "INPUT", "Keep authored scenarios separate from custodial originals.")
        contract = {**selection, "type": row["type"], "support": row["support"],
                    "measurement": row.get("measurement"), "range_si": row.get("range_si")}
        if contracts.setdefault(slot, contract) != contract:
            _fail(row, "ALIAS", "Declare one role, support, unit and range per original.")
        aliases.setdefault(slot, []).append(row)

    reader = None if scenario else _reader(request, graph, selected, clock, inventory, access)
    if reader is not None and journal is not None:
        journal.append(reader)
    paths, records = [{} for _ in range(count)], {}
    for slot in sorted(aliases):
        bindings = aliases[slot]
        row, contract = bindings[0], contracts[slot]
        kind = contract["field"]
        data = row["fields"]
        pins = {"declarations": {item["name"]: item["identity"] for item in bindings}}
        if reader is not None:
            charge(row)
            try:
                raw = reader(slot)
            except VerificationError as error:
                _fail(row, "CUSTODY", f"Prediction reader refused {slot} ({error.code}).")
            except (OSError, KeyError, TypeError):
                _fail(row, "CUSTODY", f"The prediction original or access for {slot} is unavailable.")
            charge(row, 1 + len(raw) // 1024)
            data = _original(row, raw, slot, kind)
            pins["original_sha256"] = raw_digest(raw)
            if kind == "asset":
                pins["unit"] = data["unit"]
            else:
                pins["metadata_identity"] = data["identity"]
        if kind == "asset":
            values = _values(row, data, count, charge)
            if scenario:
                for other in bindings[1:]:
                    if _values(other, other["fields"], count, charge) != values:
                        _fail(other, "ALIAS", "Repeated scenario slots must supply the same path bounds.")
            for item in bindings:
                charge(item, count)
                for path, value in zip(paths, values, strict=True):
                    path[item["name"]] = value
            pins["path_bounds_sha256"] = digest([v.wire() for v in values])
        records[slot] = {**contract, **pins}
    receipts = [] if reader is None else reader.receipts
    record = {"format": "scicert-graph-inputs/1", "mode": mode, "paths": count, "clock": clock,
              "request": request["identity"], "graph": graph["identity"], "source_sha256": graph["source_sha256"],
              "originals": records, "inventory": None if scenario else inventory.identity,
              "assumptions": ["Within each path the source values are held constant across the simulated horizon."],
              "read_authorized": False, "physical_validity": False}
    # Reopening creates a new custody receipt. Replay still binds the same
    # declared and selected originals while retaining each fresh journal head.
    record.update(selection_identity=digest(record), reads=receipts)
    return paths, {**record, "identity": digest(record)}
