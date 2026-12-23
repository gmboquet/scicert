"""Project an exposed trace and an independent, masked-row-free scenario.

The projection keeps occurrences in physical order. A label can repeat.
Only the separately encoded scenario supplies downstream feature rows.
"""
from __future__ import annotations

from decimal import Decimal
from fractions import Fraction
import re

from scicert.numerics.ieee import decode_ieee, round_ieee
from . import compiler
from .tensor_archive import read_members
from .tensor_input import (MAX_PLAN, MAX_SOURCES, MAX_VALUES, _at, _binary64, _checks, _decimal,
                           _document, _identifier, _need, _operand, _pin, _wire)

FORMAT = "scicert-tensor-projection/1"
MAX_CELLS = 524_288
MAX_SELECTION = 16_384
MAX_ROSTER = 1024


def _keys(item, names):
    return type(item) is dict and set(item) == set(names.split())


def _text(value):
    return type(value) is str and 0 < len(value) <= 512 and value.strip() == value


def _digest(value):
    return type(value) is str and re.fullmatch("[a-f0-9]{64}", value)


def _rational(value):
    _need(type(value) in (int, Decimal), "expected an exact archive coordinate")
    return Fraction(value)


def _bounds(values, n):
    _need(type(values) is list and len(values) == 2 and all(type(x) is int for x in values)
          and 0 <= values[0] < values[1] <= n, "invalid half-open interval")
    return tuple(values)


def select_projection(raw, pin):
    _need(type(raw) is bytes and len(raw) <= MAX_PLAN and _pin(raw) == pin,
          "select the exact projection plan")
    plan = compiler.decode_json(raw)
    _need(_keys(plan, "format sources copies inventories matrices matches checks join input record fields flags")
          and plan["format"] == FORMAT and _identifier(plan["input"]) and _identifier(plan["record"]),
          "invalid projection declaration")
    sources = plan["sources"]
    _need(type(sources) is dict and 3 <= len(sources) <= MAX_SOURCES, "invalid projection roster")
    for key, spec in sources.items():
        _need(_identifier(key) and _keys(spec, "role sha256")
              and spec["role"] in ("exposed-archive", "exposed-forecast", "exposed-metadata")
              and type(spec["sha256"]) is str and re.fullmatch("sha256:[a-f0-9]{64}", spec["sha256"]),
              "only pinned exposed documents may enter a development projection")
    roles = [spec["role"] for spec in sources.values()]
    _need(roles.count("exposed-archive") == 1 and "exposed-forecast" in roles
          and "exposed-metadata" in roles and len({s["sha256"] for s in sources.values()}) == len(sources),
          "use one archive and independently selected forecast and metadata slots")
    return plan


def _role(plan, path, expected):
    _need(type(path) is list and path and _identifier(path[0]) and path[0] in plan["sources"]
          and plan["sources"][path[0]]["role"] == "exposed-" + expected, "wrong source role")


def _selection(plan, raw, pin):
    _need(type(raw) is bytes and len(raw) <= MAX_SELECTION and _pin(raw) == pin,
          "select the exact scientific choices")
    sel = compiler.decode_json(raw)
    keys = plan["flags"]
    _need(type(keys) is list and len(keys) <= 32 and all(_identifier(k) for k in keys)
          and len(set(keys)) == len(keys) and plan["input"] not in keys, "invalid scientific flag names")
    _need(_keys(sel, "index flags basis") and type(sel["index"]) is int and _text(sel["basis"])
          and type(sel["flags"]) is dict and set(sel["flags"]) == set(keys)
          and all(type(v) is bool for v in sel["flags"].values()),
          "select an integer masked position, explicit Boolean conditions and their basis")
    return sel


def _members(plan, docs, archive):
    wanted = {}

    def admit(name, pin):
        _need(_text(name) and name not in wanted and type(pin) is str
              and re.fullmatch("sha256:[a-f0-9]{64}", pin), "invalid or repeated member binding")
        wanted[name] = pin

    copies, inventories, matrices = plan["copies"], plan["inventories"], plan["matrices"]
    _need(type(copies) is dict and copies and type(inventories) is list and len(inventories) <= 32,
          "bind the archived metadata and declare its member inventories")
    for name, slot in copies.items():
        _role(plan, [slot], "metadata")
        admit(name, plan["sources"][slot]["sha256"])
    for path in inventories:
        _role(plan, path, "metadata")
        inventory = _at(docs, path)
        _need(path[0] in copies.values() and type(inventory) is dict and 1 <= len(inventory) <= 1024,
              "member inventory must come from archived metadata")
        for name, pin in inventory.items():
            admit(name, pin)

    _need(type(matrices) is dict and 2 <= len(matrices) <= 64, "invalid matrix roster")
    cells = 0
    for key, spec in matrices.items():
        _need(_identifier(key) and (_keys(spec, "member shape digest axis")
              or _keys(spec, "member shape digest probability")), "declare an axis or probability matrix")
        shape = spec["shape"]
        _need(type(shape) is list and len(shape) == 2 and all(type(k) is int and 1 <= k <= MAX_VALUES
              for k in shape), "invalid matrix dimensions")
        cells += shape[0]*shape[1]
        _need(cells <= MAX_CELLS, "matrix cell budget exhausted")
        path = spec["digest"]
        _role(plan, path, "metadata")
        ident = _at(docs, path)
        _need(path[0] in copies.values() and _digest(ident), "matrix needs an archived digest")
        admit(spec["member"], "sha256:" + ident)
    members = read_members(archive, wanted)
    return wanted, members, cells


def _matrix(spec, raw):
    n, width = spec["shape"]
    _need(len(raw) == 4*n*width, "little-endian binary32 matrix shape does not match its bytes")
    if "axis" in spec:
        rule = spec["axis"]
        _need(n == 1 and _keys(rule, "first step tolerance"), "invalid axis convention")
        first, step, tol = (Fraction(_decimal(rule[k])) for k in ("first", "step", "tolerance"))
        _need(0 < tol < step/2, "coordinate allowance must be positive and smaller than half a cell")
    else:
        rule = spec["probability"]
        _need(_keys(rule, "support tolerance"), "invalid mass or support rule")
        left, stop = _bounds(rule["support"], width)
        tol = Fraction(_decimal(rule["tolerance"]))
        _need(0 <= tol < 1, "invalid mass allowance")

    rows = []
    for i in range(n):
        row = []
        for j in range(width):
            start = 4*(i*width + j)
            datum = decode_ieee(int.from_bytes(raw[start:start+4], "little"), format="binary32")
            _need(datum.finite, "nonfinite archive matrix value")
            x = datum.value
            if "axis" in spec:
                _need(abs(x - (first + j*step)) < tol, "axis value outside the declared grid")
            else:
                _need(0 <= x <= 1 and (left <= j < stop or x == 0), "probability outside its support")
            row.append(x)
        if "probability" in spec:
            _need(abs(sum(row) - 1) <= tol, "full archive row fails its mass constraint")
        rows.append(row)
    return rows


def _matrices(plan, members):
    data = {key: _matrix(spec, members[spec["member"]]) for key, spec in plan["matrices"].items()}
    matches = plan["matches"]
    _need(type(matches) is list and len(matches) <= 64, "invalid matrix comparisons")
    for pair in matches:
        _need(type(pair) is list and len(pair) == 2 and pair[0] != pair[1]
              and all(_identifier(k) and k in data for k in pair)
              and data[pair[0]] == data[pair[1]], "the selected matrices differ")
    return data


def _roster(plan, docs, sel):
    j = plan["join"]
    _need(_keys(j, "rows id coordinate group labels groups expected_labels mask retain axis reference "
                   "columns original retained"), "invalid occurrence join")
    _role(plan, j["rows"], "metadata")
    _role(plan, j["labels"], "metadata")
    _need(j["rows"][0] == j["labels"][0] and j["rows"][0] in plan["copies"].values(),
          "roster and labels must come from the same archived issue")
    rows, labels = _at(docs, j["rows"]), _at(docs, j["labels"])
    groups, mask = j["groups"], j["mask"]
    _need(type(rows) is list and 4 <= len(rows) <= MAX_ROSTER
          and type(groups) is list and len(groups) == len(rows) and all(_text(g) for g in groups)
          and type(labels) is list and len(labels) == len(rows) and labels == j["expected_labels"]
          and all(type(t) is int for t in labels + j["expected_labels"]),
          "missing or different labels or occurrence count")
    _need(_keys(mask, "group column value") and all(_text(v) for v in mask.values())
          and _text(j["retain"]) and mask["group"] != j["retain"]
          and all(_text(j[k]) for k in ("id", "coordinate", "group")), "invalid mask or occurrence keys")
    blocked, retain = mask["group"], j["retain"]
    _need(groups[0] not in (blocked, retain) and groups[-1] not in (blocked, retain)
          and all(g in (blocked, retain) for g in groups[1:-1]) and retain in groups
          and 0 < sel["index"] < len(rows)-1 and groups[sel["index"]] == blocked,
          "select an interior masked target among anchored observations")
    out, ids = [], set()
    for i, (row, g, label) in enumerate(zip(rows, groups, labels)):
        _need(type(row) is dict and row.get(j["group"]) == g and _text(row.get(mask["column"]))
              and (row[mask["column"]] == mask["value"]) == (g == blocked),
              "masked token or occurrence role changed")
        key = row.get(j["id"])
        position = _rational(row.get(j["coordinate"]))
        _need(_text(key) and key not in ids and (not out or out[-1]["coordinate"] < position),
              "missing or repeated occurrence ID or inverted position")
        out.append(dict(index=i, id=key, coordinate=position, group=g, label=label))
        ids.add(key)
    return out


def _slice_value(token):
    value = _binary64(token)
    _need(0 <= value <= 1 and (value != 0 or token == 0)
          and round_ieee(value, format="binary32", direction="down").value == value,
          "a JSON slice must round-trip as a finite binary32 probability")
    return value


def _scenario(plan, docs, view, roster, width, tolerance):
    _need(_keys(view, "ids coordinates values digest"), "incomplete scenario")
    _role(plan, view["ids"], "forecast")
    prefix = view["ids"][:-1]
    _need(len(prefix) >= 2, "each scenario needs a named member")
    for path in view.values():
        _role(plan, path, "forecast")
        _need(path[:len(prefix)] == prefix and len(path) > len(prefix),
              "scenario fields must come from the same member")
    ids, coords, values, claim = (_at(docs, view[k]) for k in ("ids", "coordinates", "values", "digest"))
    _need(ids == [row["id"] for row in roster] and type(coords) is list and len(coords) == len(roster)
          and all(_rational(x) == row["coordinate"] for x, row in zip(coords, roster)),
          "scenario must match every occurrence and coordinate in order")
    _need(type(values) is list and len(values) == len(roster)-2 and _digest(claim),
          "invalid scenario shape or full-context identity")
    retained = []
    for row, data in zip(roster[1:-1], values):
        _need(type(data) is list and len(data) == width, "missing or truncated scenario row")
        numbers = [_slice_value(v) for v in data]
        _need(sum(numbers) <= 1 + tolerance, "retained probability exceeds full mass")
        retained.append({**row, "values": numbers})
    return retained, claim


def _join(plan, docs, data, roster):
    join, specs = plan["join"], plan["matrices"]
    axis, ref = join["axis"], join["reference"]
    _need(_identifier(axis) and axis in specs and "axis" in specs[axis]
          and _identifier(ref) and ref in specs and "probability" in specs[ref],
          "select an ordered axis and original probability matrix")
    n, width = specs[ref]["shape"]
    _need(len(roster) == n and len(data[axis][0]) == width, "roster or coordinate dimensions differ")
    start, end = _bounds(join["columns"], width)
    _need(n * (end-start) <= MAX_VALUES, "retained window exceeds the projection limit")
    tol = Fraction(_decimal(specs[ref]["probability"]["tolerance"]))
    original, digest = _scenario(plan, docs, join["original"], roster, end-start, tol)
    _need(digest == _at(docs, specs[ref]["digest"])
          and all(row["values"] == data[ref][row["index"]][start:end] for row in original),
          "original slice does not reproduce the selected trace")
    filtered = [row for row in roster if row["group"] != join["mask"]["group"]]
    selected, claimed = _scenario(plan, docs, join["retained"], filtered, end-start, tol)
    _need(join["original"]["ids"][:-1] != join["retained"]["ids"][:-1] and claimed != digest,
          "the retained scenario needs its own full-context identity")
    # Do not infer a missing full tensor digest from a slice or require the
    # values to differ. An unchanged numerical result is possible.
    return data[axis][0][start:end], selected, claimed


def _collection(spec, roster, retained, remaining):
    _need(_keys(spec, "collection record fields") and spec["collection"] in ("roster", "retained")
          and _identifier(spec["record"]) and type(spec["fields"]) is dict
          and 1 <= len(spec["fields"]) <= 32 and all(_identifier(k) for k in spec["fields"]),
          "invalid nested record declaration")
    selected = spec["collection"] == "retained"
    columns = spec["fields"].values()
    _need("id" in columns and list(columns).count("values") == int(selected)
          and (selected or "coordinate" in columns), "retain occurrence IDs, coordinates and active values")
    rows = []
    for row in retained if selected else roster:
        fields = {}
        for name, op in spec["fields"].items():
            if op == "values" and selected:
                remaining[0] -= len(row["values"])
                _need(remaining[0] >= 0, "projected record exceeds its element budget")
                fields[name] = [_wire(x) for x in row["values"]]
                continue
            remaining[0] -= 1
            _need(remaining[0] >= 0, "projected record exceeds its element budget")
            if _keys(op, "group"):
                _need(_text(op["group"]), "expected a named group")
                fields[name] = row["group"] == op["group"]
            else:
                _need(op in ("index", "id", "coordinate", "label", "group"), "unknown occurrence field")
                fields[name] = _wire(row[op])
        rows.append(dict(kind="record", type=spec["record"], fields=fields))
    return rows


def _nominal(plan, docs, sel, roster, retained, axis):
    mapping = plan["fields"]
    _need(type(mapping) is dict and 4 <= len(mapping) <= 128 and all(_identifier(k) for k in mapping),
          "invalid output record fields")
    fields, used = {}, []
    remaining = [MAX_VALUES]
    for name, expr in mapping.items():
        _need(type(expr) is dict, "expected a projection expression")
        if "collection" in expr:
            fields[name] = _collection(expr, roster, retained, remaining)
            used.append(expr["collection"])
        elif _keys(expr, "axis"):
            _need(expr["axis"] == plan["join"]["axis"], "project the aligned coordinate")
            remaining[0] -= len(axis)
            _need(remaining[0] >= 0, "projected coordinate exceeds its element budget")
            fields[name] = [_wire(x) for x in axis]
            used.append("axis")
        elif _keys(expr, "selection"):
            _need(expr["selection"] == "index", "select the requested masked position")
            fields[name] = sel["index"]
            used.append("index")
        elif _keys(expr, "midpoint"):
            _role(plan, expr["midpoint"], "metadata")
            window = _at(docs, expr["midpoint"])
            _need(type(window) is list and len(window) == 2, "expected two bounds")
            lo, hi = map(_rational, window)
            _need(lo <= hi, "inverted endpoint bounds")
            fields[name] = _wire((lo + hi)/2)
        elif expr == {"at": plan["join"]["retained"]["digest"]}:
            used.append("context")
            fields[name] = _wire(_at(docs, expr["at"]))
        else:
            # Never expose another scenario's coordinates or individual
            # feature scalars by routing around the occurrence selection.
            if "at" in expr or "binary64" in expr or "length" in expr:
                _role(plan, next(iter(expr.values())), "metadata")
            fields[name] = _wire(_operand(expr, docs, {}))
    _need(sorted(used) == ["axis", "context", "index", "retained", "roster"],
          "project the coordinate, target, roster, retained context ID and active occurrences once")
    return {plan["input"]: dict(kind="record", type=plan["record"], fields=fields), **sel["flags"]}


def bind_projection(plan_bytes, plan_sha256, documents, selection_bytes, selection_sha256):
    """Pure transformation. No document may name an additional host path."""
    plan = select_projection(plan_bytes, plan_sha256)
    sel = _selection(plan, selection_bytes, selection_sha256)
    sources = plan["sources"]
    _need(type(documents) is dict and set(documents) == set(sources)
          and all(type(raw) is bytes for raw in documents.values())
          and sum(map(len, documents.values())) <= compiler.MAX_WIRE_BYTES,
          "supply the declared files within one aggregate byte budget")
    _need(all(_pin(documents[k]) == spec["sha256"] for k, spec in sources.items()),
          "archive or source identity differs from its declaration")
    slot = next(k for k in sources if sources[k]["role"] == "exposed-archive")
    docs = {k: _document(raw) for k, raw in documents.items() if k != slot}
    _checks(plan["checks"], docs, {})
    roster = _roster(plan, docs, sel)
    pins, members, cells = _members(plan, docs, documents[slot])
    data = _matrices(plan, members)
    axis, retained, claimed = _join(plan, docs, data, roster)
    inputs = _nominal(plan, docs, sel, roster, retained, axis)
    wire = compiler.canonical(inputs)
    # Parent indices refer to the complete roster, even after masking.
    lineage = [dict(index=row["index"], occurrence=row["id"], label=row["label"],
                    coordinate=_wire(row["coordinate"]),
                    slice_sha256=compiler.digest([_wire(x) for x in row["values"]]))
               for row in retained]
    receipt = dict(format="scicert-tensor-projection-receipt/1", plan_sha256=plan_sha256,
                   selection_sha256=selection_sha256, inputs_sha256=_pin(wire),
                   sources=sources, members=pins, checks=len(plan["checks"]), matrix_cells=cells,
                   columns=plan["join"]["columns"], active=lineage,
                   masked=[r["index"] for r in roster if r["group"] == plan["join"]["mask"]["group"]],
                   selected_id=roster[sel["index"]]["id"], retained_context_claim="sha256:" + claimed,
                   retained_full_tensor_reconstructed=False, input_authentication=False,
                   geometry_verified=False, scientific_qualification=False, rsi_eligibility=False)
    receipt["identity"] = compiler.digest(receipt)
    return wire, receipt


def project_source(source, *, dependencies, plan_bytes, plan_sha256, documents,
                   selection_bytes, selection_sha256, directory, inputs_sha256=None,
                   expected_manifest=None, max_stages=None, max_steps=None):
    """Bind to a nominal source, optionally execute against an independently selected wire.

    The first route only elaborates the declared inputs. Only an explicit
    input digest requests execution. A returned source refusal is still a
    scientific refusal even when the interpreter succeeded.
    """
    from .checker import check
    from .ordered_scan import _Archive
    from .runtime import Limits, _Runner

    wire, transform = bind_projection(plan_bytes, plan_sha256, documents,
                                      selection_bytes, selection_sha256)
    _need(inputs_sha256 is None or inputs_sha256 == _pin(wire), "selected wire does not match projection")
    dependencies = tuple(dependencies)
    compiled = compiler.compile_source(source, dependencies)
    machine, compiled, registry = compiler._validated_program(source, compiled, dependencies, None)
    checked = check(machine)
    _need(not checked.foreign_bindings and "result" in checked.binding_types
          and "study_binding" not in compiled["execution_plan"],
          "select a self-contained pure calculation with a result binding")
    inputs = {k: compiler.decode_value(v) for k, v in compiler.decode_json(wire).items()}
    staged = max_stages is not None or max_steps is not None
    if staged:
        from .projected_stages import advance, initial
        inputs = initial(checked, inputs, max_stages, max_steps)
    # This version admits records declared at the entry point only.
    _Runner(checked, inputs, Limits(**compiler.CEILINGS))
    compiler._unchanged_implementation()
    store = _Archive(directory, expected_manifest)
    store.bind("compiled.json", compiler.canonical(compiled))
    store.bind("tensor-plan.json", plan_bytes)
    store.bind("selection.json", selection_bytes)
    store.bind("transformation.json", compiler.canonical(transform))
    store.bind("inputs.json", wire)
    manifest = dict(format="scicert-projected-calculation/1", compiled=compiled["identity"],
                    source=compiled["source_sha256"], transformation=transform["identity"],
                    inputs_sha256=_pin(wire), execution=None, outcome="PROJECTED", diagnostic=None,
                    authority=dict(execution_completed=False, input_authentication=False,
                                   scientific_qualification=False, rsi_eligibility=False))
    if staged:
        manifest["stage_limits"] = dict(max_stages=max_stages, max_steps=max_steps)
        if inputs_sha256 is not None:
            chain = advance(machine, compiled, registry, checked, inputs, store, manifest)
            manifest.update(execution=chain["identity"], outcome=chain["outcome"],
                            diagnostic=chain["diagnostic"], publications=chain["publications"],
                            steps=chain["steps"])
            manifest["authority"]["execution_completed"] = chain["complete"]
    elif inputs_sha256 is not None:
        receipt = compiler._execution_receipt(machine, compiled, inputs, "result", compiler.CEILINGS,
                                               registry, checked=checked)
        store.bind("execution.json", compiler.canonical(receipt))
        manifest.update(execution=receipt["identity"], outcome=receipt["outcome"],
                        diagnostic=receipt["diagnostic"], authority=receipt["authority"])
    manifest["identity"] = compiler.digest(manifest)
    store.close(manifest)
    return manifest
