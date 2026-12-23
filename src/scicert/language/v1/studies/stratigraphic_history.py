"""Issue age, order and gap alternatives from one scientific source."""
from ..physical_source import _record, _text
from .balance import require
from .equations import SCALAR
from .experiment import fields
from .history_order import Band, ZERO, solve
from .inverse import exact, number
from .portable import valid_path

PROFILE = "ordered-history/v1"


def _names(node, limit):
    require(node.kind == "array" and 1 <= len(node["items"]) <= limit,
            "Use a bounded, nonempty list", node)
    names = [_text(v) for v in node["items"]]
    require(len(set(names)) == len(names) and all(n and len(n) <= 96 and n == n.strip()
            and "|" not in n and not n.startswith("$") for n in names), "Duplicate, reserved or empty name", node)
    return names


def _number(node):
    q = number(node, SCALAR)
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 96,
            "Use exact short ages or rates in the declared scale", node)
    return q


def _band(row, *, censored=False):
    def side(node):
        return None if censored and node.kind == "string" and _text(node) == "open" else _number(node)
    low, high = (side(row[key]) for key in ("lower", "upper"))
    require(low is None or high is None or low <= high, "Reversed interval", row["lower"])
    return low, high


def _records(node, limit, minimum=0):
    rows = _record(node)
    require(minimum <= len(rows) <= limit, "Invalid observation or history count", node)
    return rows


def _observations(node, events, clocks):
    fit, evidence, ancestry = [], {}, set()
    for key, item in _records(node, 20).items():
        data = fields(item, "event clock lower upper ancestry")
        event, clock = _text(data["event"]), _text(data["clock"])
        require(event in events and clock in clocks, "Unknown dated event or clock", item)
        low, high = _band(data, censored=True)
        parents = _names(data["ancestry"], 16)
        ancestry.update(parents)
        kind = "missing" if low is high is None else "censored" if None in (low, high) else "dated"
        evidence[key] = dict(event=event, clock=clock, kind=kind, lower=low, upper=high,
                             ancestry=parents, line=item.span.line)
        fit.append(Band("date."+key, event, clock, low, high, kind, item.span.line))
    return fit, evidence, ancestry


def _recovery(node, events, ancestry):
    result = {}
    for name, item in _records(node, 16).items():
        data = fields(item, "event observed preservation selection ancestry")
        event, observed = _text(data["event"]), _text(data["observed"])
        p, s = (_number(data[k]) for k in ("preservation", "selection"))
        require(event in events and observed in {"detected", "missed", "unobserved"}
                and 0 <= p <= 1 and 0 <= s <= 1,
                "Use conditional recovery and selection fractions and an explicit sampling state", item)
        parents = _names(data["ancestry"], 16)
        ancestry.update(parents)
        result[name] = dict(event=event, observed=observed, preservation=p, selection=s,
                            ancestry=parents, line=item.span.line)
    return result


def _support(node, recovery):
    occupancy = _record(node)
    require(occupancy.keys() == recovery.keys(), "Declare occupancy for every sampling opportunity", node)
    result = {}
    for name, row in recovery.items():
        present = _number(occupancy[name])
        require(present in (0, 1), "Occupancy is binary", occupancy[name])
        # Selection is conditional on preservation. No independence across finds.
        prob = present * row["preservation"] * row["selection"]
        observed = row["observed"]
        mass = (None if observed == "unobserved" else prob if observed == "detected" else 1-prob)
        result[name] = dict(occupied=present, detection=prob, observation_mass=mass,
                            line=occupancy[name].span.line)
    return result


def _relations(node, events):
    constraints = []
    for name, item in _records(node, 16).items():
        row = fields(item, "older younger lower upper process")
        a, b, mechanism = (_text(row[k]) for k in ("older", "younger", "process"))
        low, high = _band(row, censored=True)
        require(a in events and b in events and a != b and low is not None and low >= 0 and
                mechanism in {"precedence", "deposition", "hiatus", "unrecovered", "reworking", "tie"},
                "Declare a nonnegative minimum age difference and process", item)
        require(mechanism != "tie" or low == high == 0, "A tie requires exact equality", item)
        constraints.append(Band("relation."+name, a, b, low, high, mechanism, item.span.line))
    return constraints


def issue(module):
    require(len(module.declarations) == 1, "Use a single history study")
    block = module.declarations[0]
    props = fields(block, "assurance use scale events window clocks dates sampling histories "
                          "comparisons reserve confirmation")
    use, scale = _text(props["use"]), _text(props["scale"])
    require(_text(props["assurance"]) == PROFILE and use.strip() and
            scale in {"yr_BP1950", "Ma_before_present"}, "Declare the increasing-into-past age scale", block)
    events = _names(props["events"], 12)
    bounds = fields(props["window"], "lower upper")
    low, high = _band(bounds)
    require(low >= 0, "The calendar support must be nonnegative", props["window"])
    rows = [Band("prior."+name, name, ZERO, low, high, "prior", props["window"].span.line)
            for name in events]
    clocks = {}
    for name, item in _records(props["clocks"], 4, 1).items():
        data = fields(item, "lower upper ancestry")
        a, b = _band(data)
        require(name not in events, "Clock conflicts with an event", item)
        clocks[name] = _names(data["ancestry"], 16)
        rows.append(Band("clock."+name, name, ZERO, a, b, "shared_offset", item.span.line))
    dated, evidence, ancestry = _observations(props["dates"], events, clocks)
    rows.extend(dated)
    for parents in clocks.values():
        ancestry.update(parents)
    recovery = _recovery(props["sampling"], events, ancestry)
    queries = {}
    for key, pair in _records(props["comparisons"], 12, 1).items():
        names = _names(pair, 2)
        require(len(names) == 2 and set(names) <= set(events), "Compare two declared events", pair)
        queries[key] = names
    reserved = {}
    for name, item in _records(props["reserve"], 12, 1).items():
        data = fields(item, "event ancestry tolerance")
        event, parents, tolerance = _text(data["event"]), _names(data["ancestry"], 16), _number(data["tolerance"])
        require(event in events and name not in evidence and name not in recovery and tolerance >= 0
                and ancestry.isdisjoint(parents),
                "Reserve a fresh anchor with disjoint calibration, specimen and sampling ancestry", item)
        ancestry.update(parents)
        reserved[name] = dict(event=event, ancestry=parents, tolerance=tolerance, line=item.span.line)
    filename = _text(props["confirmation"])
    require(valid_path(filename) and filename.endswith(".csv") and "/" not in filename,
            "Use a separate confirmation CSV", props["confirmation"])
    nodes = [ZERO, *events, *clocks]
    histories, possible = {}, []
    for name, item in _records(props["histories"], 8, 1).items():
        data = fields(item, "relations occupancy")
        active = rows + _relations(data["relations"], events)
        support = _support(data["occupancy"], recovery)
        result = solve(nodes, active, queries)
        rejected = [k for k, v in support.items() if v["observation_mass"] == 0]
        if rejected and result["status"] == "POSSIBLE":
            result["status"] = "ZERO_RECOVERY_SUPPORT"
        if result["status"] == "POSSIBLE":
            possible.append(name)
        histories[name] = dict(result, constraints=[r.record() for r in active], recovery=support,
                               incompatible_recoveries=rejected, line=item.span.line)
    orders = {k: sorted({order for name in possible
                         for order in histories[name]["comparisons"][k]["possible"]}) for k in queries}
    status = ("NO_COMPATIBLE_HISTORY" if not possible else
              "ORDER_UNRESOLVED" if any(len(v) != 1 for v in orders.values()) else "ORDER_CONDITIONAL")
    return exact(dict(profile=PROFILE, use=use, scale=scale, issuance="prediction_only", status=status,
                      nodes=nodes, clocks=clocks, dating=evidence, sampling=recovery,
                      histories=histories, possible=possible, order_support=orders, reserved=reserved,
                      confirmation_source=filename,
                      scope="Closed age differences and marginal recovery support only. "
                            "No posterior, authenticated independence or field adoption."))


def describe(result):
    if "confirmation" in result:
        return [f'  {k}  {v["status"]}' for k, v in result["confirmation"].items()]
    lines = [result["use"], "  " + result["scale"] + "  positive toward the past"]
    for name, row in result["histories"].items():
        lines.append(f'  {name}  line {row["line"]}  {row["status"]}')
        if "conflict" in row:
            lines.append("    Conflict in " + ", ".join(r["name"] for r in row["conflict"]["rows"]))
        for k, interval in row.get("missing_intervals", {}).items():
            lines.append(f"    {k}  {interval}")
    return lines + [f'  {k}  {", ".join(state) or "no supported order"}'
                    for k, state in result["order_support"].items()]
