"""Forecast-time outer images for a shared positive compartment ledger.

Each transfer uses a fixed rate or one selected family coordinate per slab.
Reusing a coordinate preserves the shared physical parameter. Flux uses the
slab-opening donor inventory. Incoming external material is nonnegative;
only the total within a slab is needed for the endpoint update. An
adopted uniform supply additionally fixes that stock's within-slab profile.
All stocks are in the same conserved unit and all rates are inverse seconds.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from . import affine_feasibility, affine_projection
from .rational import format_q

FORMAT = "scicert-conservative-compartment-outer-image/1"
COMPLETE = "CONDITIONAL_COMPARTMENT_OUTER_IMAGE"


@dataclass(frozen=True)
class Transfer:
    name: str
    source: str
    target: str | None
    # An integer names a coordinate in the shared family. A Fraction is fixed.
    rate: int | Q | tuple[int | Q, ...]


@dataclass(frozen=True)
class AmountCoordinates:
    """Sum of distinct externally supplied amount coordinates in the base LP."""

    columns: tuple[int, ...]


@dataclass(frozen=True)
class Slab:
    start: int
    end: int
    external_amounts: dict
    # Stocks whose complete external supply is already qualified as uniform.
    uniform_supply: frozenset[str] = frozenset()


@dataclass(frozen=True)
class Readout:
    name: str
    # Terms are slab ordinal, transfer name and signed rational weight.
    terms: tuple
    offset: Q = Q(0)


def _label(value):
    return (type(value) is str and 0 < len(value) <= 160 and value.isprintable() and value == value.strip())


def _value(value, budget):
    require(type(value) is Q, "COMPARTMENT_EXACT_VALUE")
    return budget.fraction(value)


def _slab_band(value, budget):
    require(type(value) in (tuple, list) and len(value) == 2, "COMPARTMENT_AMOUNT_BAND")
    lo, hi = (_value(q, budget) for q in value)
    require(0 <= lo <= hi, "COMPARTMENT_AMOUNT_BAND")
    return lo, hi


def _sum_terms(*groups):
    terms = {}
    for group in groups:
        for index, coefficient in group:
            terms[index] = terms.get(index, Q(0)) + coefficient
    return {index: q for index, q in terms.items() if q}


def _scaled(terms, scalar):
    return ((index, scalar * coefficient) for index, coefficient in terms.items())


def _point(index, weight=Q(1)):
    return {index: weight}


def _form(dimension, terms, budget):
    budget.tick(dimension)
    return tuple(terms.get(j, Q(0)) for j in range(dimension))


def _wire(terms):
    return [[index, format_q(q)] for index, q in sorted(terms.items()) if q]


class _Ledger:
    def __init__(self, inequalities, size, subject, budget):
        affine_feasibility._system(inequalities, size, budget)
        self.budget = budget
        self.columns = [{"kind": "latent", "index": j} for j in range(size)]
        self.rows = [({j: q for j, q in enumerate(terms) if q}, upper,
                      {"kind": "input_family", "subject": subject, "row": i})
                     for i, (terms, upper) in enumerate(inequalities)]

    def row(self, terms, upper, kind, **origin):
        self.budget.tick(1 + len(terms))
        self.rows.append((terms, _value(upper, self.budget), {"kind": kind, **origin}))

    def equal(self, terms, value, kind, **origin):
        self.row(terms, value, kind, side="upper", **origin)
        self.row(dict(_scaled(terms, Q(-1))), -value, kind, side="lower", **origin)

    def coordinate(self, kind, **subject):
        self.budget.tick()
        self.columns.append({"kind": kind, **subject})
        return len(self.columns) - 1

    def bounded(self, index, band, kind, **subject):
        lo, hi = band
        self.row(_point(index), hi, kind, side="upper", **subject)
        self.row(_point(index, Q(-1)), -lo, kind, side="lower", **subject)

    def problem(self):
        dim = len(self.columns)
        require((len(self.rows) + 1) * (2 * dim + 1) <= self.budget.limits.nodes,
                "RESOURCE_LIMIT", "Compartment affine dictionary size")
        return [(_form(dim, terms, self.budget), upper) for terms, upper, _ in self.rows]

    def projection(self, terms, offset=Q(0)):
        dim = len(self.columns)
        dual = affine_projection.project(self.problem(), dim, offset, _form(dim, terms, self.budget),
                                         budget=self.budget)
        evidence = {name: {"value": format_q(value),
                           "point": _wire(dict(enumerate(point))), "dual": _wire(dict(enumerate(weights)))}
                    for name, (value, point, weights) in dual.items()}
        return (dual["lower"][0], dual["upper"][0]), {
            "columns": dim, "rows": len(self.rows), "objective": _wire(terms), "offset": format_q(offset),
            "endpoints": evidence}

    def product(self, w, rate, stock, band_rate, band_stock, **subject):
        a, b = band_rate
        c, d = band_stock
        # w >= a*x + c*r - a*c, then the same inequality with both upper corners.
        # The other two corners give upper bounds. Use the same rate column in every slab.
        for r, x, sign, name in ((a, c, -1, "lower_lower"), (b, d, -1, "upper_upper"),
                                (a, d, 1, "lower_upper"), (b, c, 1, "upper_lower")):
            s = Q(sign)
            self.row({w: s, stock: -s*r, rate: -s*x}, -s*r*x,
                     "product_envelope", corner=name, **subject)

    def statement(self):
        return {"columns": self.columns, "inequalities": [
            {"terms": _wire(terms), "upper": format_q(upper), "origin": origin}
            for terms, upper, origin in self.rows]}


def _require_spec(size, initial, transfers, slabs, readouts, caps):
    require(type(size) is int and 0 <= size <= 256 and type(initial) is dict and 1 <= len(initial) <= 24
            and all(map(_label, initial)), "COMPARTMENT_STATES")
    def column(index):
        return type(index) is int and 0 <= index < size
    def scalar_rate(x):
        return column(x) or (type(x) is Q and x >= 0)
    require(type(slabs) in (list, tuple) and 1 <= len(slabs) <= 32, "COMPARTMENT_SLABS")
    require(all(column(x) or type(x) in (list, tuple) for x in initial.values()), "COMPARTMENT_OPENING_COORDINATE")
    require(type(transfers) in (list, tuple) and 1 <= len(transfers) <= 48 and all(
        type(t) is Transfer and _label(t.name) and t.source in initial and
        (t.target is None or t.target in initial) and t.target != t.source and
        (scalar_rate(t.rate) or (type(t.rate) is tuple and len(t.rate) == len(slabs)
                                and all(map(scalar_rate, t.rate)))) for t in transfers),
        "COMPARTMENT_TRANSFERS")
    names = {transfer.name for transfer in transfers}
    require(len(names) == len(transfers), "COMPARTMENT_TRANSFERS")
    require(all(
        type(s) is Slab and type(s.start) is type(s.end) is int and 0 <= s.start < s.end < 2**63
        and type(s.external_amounts) is dict and s.external_amounts.keys() == initial.keys()
        and type(s.uniform_supply) is frozenset and s.uniform_supply <= initial.keys() for s in slabs)
        and all(a.end == b.start for a, b in zip(slabs, slabs[1:])), "COMPARTMENT_SLABS")
    for slab in slabs:
        indices = []
        for supply in slab.external_amounts.values():
            if type(supply) is AmountCoordinates:
                require(type(supply.columns) is tuple and bool(supply.columns)
                        and all(map(column, supply.columns)), "COMPARTMENT_AMOUNT_COORDINATES")
                indices.extend(supply.columns)
        require(len(indices) == len(set(indices)), "COMPARTMENT_AMOUNT_COORDINATES")
    require(type(readouts) in (tuple, list) and len(readouts) <= 64 and all(
        type(r) is Readout and _label(r.name) and type(r.offset) is Q and type(r.terms) is tuple
        and 1 <= len(r.terms) <= 64 and all(
            type(t) is tuple and len(t) == 3 and type(t[0]) is int and 0 <= t[0] < len(slabs) and
            type(t[1]) is str and t[1] in names and type(t[2]) is Q for t in r.terms) for r in readouts),
        "COMPARTMENT_READOUTS")
    require(len({r.name for r in readouts}) == len(readouts), "COMPARTMENT_READOUTS")
    require(type(caps) is dict and caps.keys() <= initial.keys(), "COMPARTMENT_CAPS")


def _opening(initial, ledger):
    stocks, bands, certificates = {}, {}, []
    # Give a stock its own column even when its opening is a latent rate coordinate.
    for name, opening in initial.items():
        index = ledger.coordinate("opening_stock", state=name)
        if type(opening) is int:
            ledger.equal({index: Q(1), opening: Q(-1)}, Q(0), "initial_family_coordinate", state=name)
        else:
            ledger.bounded(index, _slab_band(opening, ledger.budget), "initial_external_enclosure", state=name)
        stocks[name] = index
    for name, index in stocks.items():
        bands[name], certificate = ledger.projection(_point(index))
        certificates.append({"state": name, **certificate})
    return stocks, bands, certificates


def _rate_bounds(transfers, ledger):
    rates, certificates = {}, []
    for index in sorted({t.rate for t in transfers if type(t.rate) is int}):
        rates[index], evidence = ledger.projection(_point(index))
        certificates.append({"index": index, **evidence})
    return rates, certificates


def _amount_bounds(slabs, ledger):
    selected = {index for slab in slabs for value in slab.external_amounts.values()
                if type(value) is AmountCoordinates for index in value.columns}
    bounds, certificates = {}, []
    for index in sorted(selected):
        bounds[index], proof = ledger.projection(_point(index))
        certificates.append({"index": index, **proof})
    return bounds, certificates


def _supply(ledger, supplied, value, tags):
    if type(value) is AmountCoordinates:
        terms = {index: Q(-1) for index in value.columns}
        terms[supplied] = Q(1)
        ledger.equal(terms, Q(0), "external_amount_family", **tags)
    else:
        ledger.bounded(supplied, _slab_band(value, ledger.budget), "external_amount", **tags)


def _capacity_by_state(ledger, transfers, states, dt):
    conditions = []
    for state in states:
        outgoing = [edge.rate for edge in transfers if edge.source == state]
        variable = _sum_terms(((rate, Q(dt)) for rate in outgoing if type(rate) is int))
        fixed = dt * sum((rate for rate in outgoing if type(rate) is Q), Q(0))
        bounds, proof = ledger.projection(variable, fixed)
        conditions.append({"state": state, **proof})
        if bounds[1] > 1:
            return False, conditions
    return True, conditions


def _advance(ledger, transfers, slab, stocks, bands, rates, caps, ordinal, capacity_cache):
    dt = slab.end - slab.start
    key = (dt, tuple((type(edge.rate), edge.rate) for edge in transfers))
    if key not in capacity_cache:
        capacity_cache[key] = _capacity_by_state(ledger, transfers, stocks, dt)
    allowed, capacity = capacity_cache[key]
    step = {"support": [slab.start, slab.end], "outgoing_fraction": capacity,
            "status": "OPEN_COMPARTMENT_OUTGOING_FRACTION"}
    if slab.uniform_supply:
        step["uniform_supply_stocks"] = sorted(slab.uniform_supply)
    if not allowed:
        return step, None
    fluxes = {}
    for edge in transfers:
        previous = stocks[edge.source]
        flow = fluxes[edge.name] = ledger.coordinate("transfer_rate", name=edge.name, slab=ordinal)
        tag = {"transfer": edge.name, "slab": ordinal}
        if type(edge.rate) is int:
            ledger.product(flow, edge.rate, previous, rates[edge.rate], bands[edge.source], **tag)
        else:
            ledger.equal({flow: Q(1), previous: -edge.rate}, Q(0), "fixed_rate_product", **tag)
        ledger.row(_point(flow, Q(-1)), Q(0), "nonnegative_transfer", **tag)
    next_stocks, amount_columns, interior, closing = {}, {}, [], []
    for name, previous in stocks.items():
        tags = {"state": name, "slab": ordinal}
        incoming = {fluxes[t.name]: Q(dt) for t in transfers if t.target == name}
        outgoing = {fluxes[t.name]: Q(dt) for t in transfers if t.source == name}
        # The capacity check proves that outgoing volume cannot exceed opening stock.
        retained = _sum_terms(_point(previous).items(), _scaled(outgoing, Q(-1)))
        ledger.row(dict(_scaled(retained, Q(-1))), Q(0), "nonnegative_retained_stock", **tags)
        supplied = ledger.coordinate("external_amount", **tags)
        amount_columns[name] = supplied
        _supply(ledger, supplied, slab.external_amounts[name], tags)
        if name in caps and name not in slab.uniform_supply:
            low, low_cert = ledger.projection(retained)
            possible_high = _sum_terms(_point(previous).items(), incoming.items(), _point(supplied).items())
            high, high_cert = ledger.projection(possible_high)
            interior.append({"state": name, "earliest_lower": low_cert, "latest_upper": high_cert})
            if low[0] < caps[name][0] or high[1] > caps[name][1]:
                return {**step, "status": "OPEN_COMPARTMENT_INTERIOR_DOMAIN", "interior": interior}, None
        following = next_stocks[name] = ledger.coordinate("closing_stock", **tags)
        update = _sum_terms(_point(following).items(), _scaled(retained, Q(-1)),
                            _scaled(incoming, Q(-1)), _point(supplied, Q(-1)).items())
        ledger.equal(update, Q(0), "conservative_update", **tags)
    next_bands = {}
    for name, coordinate in next_stocks.items():
        next_bands[name], certificate = ledger.projection(_point(coordinate))
        closing.append({"state": name, **certificate})
        if name in caps and name in slab.uniform_supply:
            opening_band, opening_certificate = ledger.projection(_point(stocks[name]))
            ending_band = next_bands[name]
            # For each fixed assignment both held transfers and the external
            # supply rate are constant. The stock is affine between its knots.
            hull = min(opening_band[0], ending_band[0]), max(opening_band[1], ending_band[1])
            interior.append({"state": name, "timing": "uniform_in_slab/1",
                             "opening": opening_certificate, "closing": certificate,
                             "bounds": list(map(format_q, hull)), "cap": list(map(format_q, caps[name]))})
            if not caps[name][0] <= hull[0] <= hull[1] <= caps[name][1]:
                return {**step, "status": "OPEN_COMPARTMENT_INTERIOR_DOMAIN", "interior": interior}, None
    # One transfer coordinate is reused with opposite incidence at each internal edge.
    sinks = {fluxes[t.name]: Q(dt) for t in transfers if t.target is None}
    residual = _sum_terms(((j, Q(1)) for j in next_stocks.values()), ((j, Q(-1)) for j in stocks.values()),
                          ((j, Q(-1)) for j in amount_columns.values()), sinks.items())
    residual_range, balance = ledger.projection(residual)
    require(residual_range == (0, 0), "COMPARTMENT_CONSERVATION")
    step.update(status="COMPARTMENT_SLAB_OUTER_IMAGE", interior=interior, closing=closing, mass_residual=balance,
                flux_coordinates=fluxes)
    return step, (next_stocks, next_bands)


def rollout(inequalities, size, initial, transfers, slabs, *, input_subject, caps=None, readouts=(), budget=None):
    """Return checked LP support certificates for the enclosing discrete trajectory.

    The input family must bound the selected rate and opening coordinates and
    must be available at issue time. This kernel takes exact already admitted
    operands. It consumes no observation reader. A compatible LP assignment
    is only a relaxed assignment. True trajectories require the held-flux
    law, nonnegative input and the initial and regional applicability evidence.
    A listed uniform supply stock requires an independent whole-slab warrant.
    """
    budget = Budget() if budget is None else budget
    caps = {} if caps is None else caps
    _require_spec(size, initial, transfers, slabs, readouts, caps)
    require(type(input_subject) is str and len(input_subject) == 71 and input_subject.startswith("sha256:")
            and all(c in "0123456789abcdef" for c in input_subject[7:]), "COMPARTMENT_INPUT_SUBJECT")
    ledger = _Ledger(inequalities, size, input_subject, budget)
    caps = {name: _slab_band(band, budget) for name, band in caps.items()}
    report = {"format": FORMAT, "input_subject": input_subject, "support": [slabs[0].start, slabs[-1].end],
              "covered_until": slabs[0].start, "status": "OPEN_COMPARTMENT_INPUT", "slabs": [], "readouts": {},
              "fit_or_physical_validation_established": False, "relaxed_witness_is_physical": False}
    try:
        solution = affine_feasibility.solve(ledger.problem(), size, budget=budget)
        if "multipliers" in solution:
            report.update(status="EMPTY_DECLARED_INPUT_FAMILY", contradiction=_wire(dict(enumerate(solution["multipliers"]))))
        else:
            stocks, bands, report["opening"] = _opening(initial, ledger)
            roster = [tuple(replace(t, rate=t.rate[i]) if type(t.rate) is tuple else t for t in transfers)
                      for i in range(len(slabs))]
            rates, report["rate_bounds"] = _rate_bounds((edge for group in roster for edge in group), ledger)
            amount_bands, amount_proofs = _amount_bounds(slabs, ledger)
            require(rates.keys().isdisjoint(amount_bands), "COMPARTMENT_AMOUNT_RATE_COORDINATE")
            if amount_proofs:
                report["amount_bounds"] = amount_proofs
            admitted = (all(lo >= 0 and (name not in caps or caps[name][0] <= lo <= hi <= caps[name][1])
                            for name, (lo, hi) in bands.items()) and all(lo >= 0 for lo, _ in rates.values())
                        and all(lo >= 0 for lo, _ in amount_bands.values()))
            if admitted:
                report["status"] = COMPLETE
                capacity_cache = {}
                for index, (slab, group) in enumerate(zip(slabs, roster, strict=True)):
                    step, updated = _advance(ledger, group, slab, stocks, bands, rates, caps, index, capacity_cache)
                    report["slabs"].append(step)
                    if updated is None:
                        report["status"] = step["status"]
                        break
                    stocks, bands = updated
                    report["covered_until"] = slab.end
                if report["status"] == COMPLETE:
                    for readout in readouts:
                        terms = _sum_terms(((report["slabs"][i]["flux_coordinates"][edge], weight)
                                            for i, edge, weight in readout.terms))
                        _, report["readouts"][readout.name] = ledger.projection(terms, readout.offset)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        report.update(status="OPEN_COMPARTMENT_BUDGET", reason=error.code, readouts={})
    report["proof_system"] = ledger.statement()
    return {**report, "identity": digest(report)}
