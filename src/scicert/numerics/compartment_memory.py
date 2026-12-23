"""Finite-memory elimination for nonnegative, extensive compartment inventories.

Write one column-vector transport step in retained/hidden blocks A,B,C,D.
A hidden entry q at knot i first returns to the retained state at i+1 with
coefficient B, and returns at i+j+1 with coefficient B D^j. Each entry is
C y_(i-1) plus direct hidden inflow; the initial hidden inventory enters at
i=0. Truncation discards the surviving D^L q after L opportunities to return.

All four blocks are nonnegative. The discrete l1 contraction bounds subsequent
retained error by the cumulative discarded amount, counted once per cohort.
The omitted paths form a positive linear map of initial inventory and inflow.
One independent full step sequence at their joint upper endpoint therefore
gives the sharp omitted target response for the entire input box. A continuous
generator adds a separately validated time discretization and forcing bound.
"""
from collections import deque
from fractions import Fraction
import re

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from .compartment_discretization import euler_kernel, local_defect
from .rational import rational
from .swept_receiver import _wire

MODEL = "scicert-compartment-memory-model/1"
FORCING = "scicert-compartment-inflow/1"
REQUEST = "scicert-compartment-memory-request/1"
ARGUMENTS = ("model_digest", "forcing_digest", "retained", "memory_steps", "target", "unit", "window", "maximum_absolute_error")
TIME = (0, 0, 1, 0, 0, 0, 0)
ZERO_DIM = (0,) * 7
DIMENSIONS = {"mass": (0, 1, 0, 0, 0, 0, 0), "amount-of-substance": (0, 0, 0, 0, 0, 1, 0),
              "volume": (3, 0, 0, 0, 0, 0, 0), "energy": (2, 1, -2, 0, 0, 0, 0), "expected-count": ZERO_DIM}


def _fields(doc, keys):
    require(type(doc) is dict and set(doc) == set(keys), "COMPARTMENT_MEMORY_FIELDS")


def _pin(value):
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value), "COMPARTMENT_MEMORY_DIGEST")


def _names(values):
    require(type(values) is list and values and all(type(s) is str and s and s.strip() == s for s in values)
            and len(set(values)) == len(values), "COMPARTMENT_MEMORY_NAMES")


def _pair(values):
    require(type(values) is list and len(values) == 2, "COMPARTMENT_MEMORY_RANGE")
    a, b = map(rational, values)
    require(a <= b, "COMPARTMENT_MEMORY_RANGE")
    return a, b


def check_arguments(v):
    _fields(v, ARGUMENTS)
    _pin(v["model_digest"])
    _pin(v["forcing_digest"])
    _names(v["retained"])
    require(type(v["target"]) is str and v["target"] in v["retained"], "COMPARTMENT_MEMORY_TARGET")
    require(type(v["memory_steps"]) is int and v["memory_steps"] >= 0, "COMPARTMENT_MEMORY_LENGTH")
    unit_type(v["unit"])
    left, right = _pair(v["window"])
    require(left < right and rational(v["maximum_absolute_error"]) >= 0, "COMPARTMENT_MEMORY_TARGET")


class Algebra:
    def __init__(self, budget):
        self.bounded = budget.fraction

    def dot(self, a, b):
        total = Fraction(0)
        for x, y in zip(a, b, strict=True):
            total = self.bounded(total + self.bounded(x*y))
        return total

    def apply(self, matrix, values):
        return [self.dot(row, values) for row in matrix]

    def multiply(self, a, b):
        columns = list(zip(*b, strict=True))
        return [[self.dot(row, column) for column in columns] for row in a]

    def add(self, a, b):
        return [self.bounded(x+y) for x, y in zip(a, b, strict=True)]

    def total(self, vector):
        result = Fraction(0)
        for value in vector:
            result = self.bounded(result + value)
        return result

    def sums(self, matrix):
        return [self.total(column) for column in zip(*matrix, strict=True)]


class MemoryLaw:
    """Precompute the impulse responses. Runtime uses a queue of past entries, not a hidden-state solution."""
    def __init__(self, transition, retained, hidden, length, alg):
        def block(rows, cols):
            return [[transition[i][j] for j in cols] for i in rows]

        self.length, self.alg = length, alg
        self.a, b = block(retained, retained), block(retained, hidden)
        self.c, d = block(hidden, retained), block(hidden, hidden)
        sums = alg.sums(transition)
        self.retained_loss = [1-sums[j] for j in retained]
        hidden_loss = [1-sums[j] for j in hidden]
        h = len(hidden)
        power = [[Fraction(i == j) for j in range(h)] for i in range(h)]
        self.response, self.survival, self.sink, self.kernels = [], [], [], []
        for age in range(length+1):
            survival = alg.sums(power)
            self.survival.append(survival)
            # Nonnegative D: if no hidden mass can survive this long, all
            # subsequent memory coefficients vanish identically.
            if age == length or not any(survival):
                self.length = age
                break
            response = alg.multiply(b, power)
            self.response.append(response)
            feedback = alg.multiply(response, self.c)
            self.kernels.append({"age": age, "feedback": _matrix_wire(feedback),
                                 "hidden_input_response": _matrix_wire(response)})
            self.sink.append(alg.multiply([hidden_loss], power)[0])
            power = alg.multiply(d, power)


class ReducedPath:
    def __init__(self, law, retained, hidden, initial):
        self.law, self.retained, self.hidden = law, retained, hidden
        self.y = [initial[i] for i in retained]
        z = [initial[i] for i in hidden]
        self.cohorts = deque([z]) if law.length else deque()
        self.total = law.alg.total(initial)
        self.discarded = Fraction(0) if law.length else law.alg.total(z)
        self.physical_sink = Fraction(0)

    def step(self, inflow):
        law, alg = self.law, self.law.alg
        # Only material dropped at a strictly earlier knot can affect today's retained state.
        error_bound = self.discarded
        entered = alg.add(alg.apply(law.c, self.y), [inflow[i] for i in self.hidden])
        next_y = alg.add(alg.apply(law.a, self.y), [inflow[i] for i in self.retained])
        sink = alg.dot(law.retained_loss, self.y)
        for age, q in enumerate(self.cohorts):
            next_y = alg.add(next_y, alg.apply(law.response[age], q))
            sink = alg.bounded(sink + alg.dot(law.sink[age], q))
        self.y = next_y
        self.cohorts.appendleft(entered)
        if len(self.cohorts) > law.length:
            expired = self.cohorts.pop()
            self.discarded = alg.bounded(self.discarded + alg.dot(law.survival[law.length], expired))
        self.physical_sink = alg.bounded(self.physical_sink + sink)
        self.total = alg.bounded(self.total + alg.total(inflow))
        active = alg.total(self.y) + alg.total(alg.dot(law.survival[a], q) for a, q in enumerate(self.cohorts))
        require(active + self.discarded + self.physical_sink == self.total, "COMPARTMENT_MEMORY_ACCOUNTING")
        return error_bound


def _matrix_wire(m):
    return [[_wire(v) for v in row] for row in m]


def _model(doc, q, budget):
    _fields(doc, ("format", "dynamics", "compartments", "matrix", "coefficient_unit", "balance", "quantity",
                  "unit", "step_seconds", "initial_time", "initial", "maximum_total", "frame", "time_datum", "input_support"))
    require(doc["input_support"] in ("cartesian-box", "outer-bounds"), "COMPARTMENT_MEMORY_INPUT_SUPPORT")
    names = doc["compartments"]
    _names(names)
    retained = q["retained"]
    require(set(retained) < set(names), "COMPARTMENT_MEMORY_PARTITION")
    _pin(doc["frame"])
    _pin(doc["time_datum"])
    require(doc["format"] == MODEL and type(doc["quantity"]) is str and unit_type(q["unit"]) == unit_type(doc["unit"])
            == DIMENSIONS.get(doc["quantity"]), "COMPARTMENT_MEMORY_QUANTITY")
    n = len(names)
    require(type(doc["initial"]) is list and len(doc["initial"]) == n, "COMPARTMENT_MEMORY_INITIAL")
    initial = [_pair(pair) for pair in doc["initial"]]
    require(all(a >= 0 for a, b in initial), "COMPARTMENT_MEMORY_INITIAL")
    h, cap = rational(doc["step_seconds"]), rational(doc["maximum_total"])
    require(h > 0 and cap >= Algebra(budget).total(b for a,b in initial) and doc["initial_time"] == q["window"][0], "COMPARTMENT_MEMORY_DOMAIN")
    matrix = doc["matrix"]
    require(type(matrix) is list and len(matrix) == n and all(type(row) is list and len(row) == n for row in matrix),
            "COMPARTMENT_MEMORY_MATRIX")
    budget.tick(n*n)
    coefficients = tuple(tuple(rational(x) for x in row) for row in matrix)
    require(doc["dynamics"] in ("continuous-generator", "discrete-transfer") and
            doc["balance"] in ("closed-exchange", "loss-allowed"), "COMPARTMENT_MEMORY_DYNAMICS")
    continuous = doc["dynamics"] == "continuous-generator"
    require(unit_type(doc["coefficient_unit"]) == (tuple(-x for x in TIME) if continuous else ZERO_DIM),
            "COMPARTMENT_MEMORY_COEFFICIENT_UNIT")
    if continuous:
        transition, norm = euler_kernel(coefficients, h, budget=budget)
    else:
        transition, norm = coefficients, None
        require(all(x >= 0 for row in transition for x in row), "COMPARTMENT_TRANSFER_SIGN")
    col_sums = Algebra(budget).sums(transition)
    require(all(x <= 1 for x in col_sums), "COMPARTMENT_MASS_CREATION")
    closed = all(x == 1 for x in col_sums)
    require(doc["balance"] != "closed-exchange" or closed, "COMPARTMENT_MEMORY_CONSERVATION")
    return coefficients, transition, norm, initial, h, cap, closed


def _schedule(doc, model, q, h, initial, budget):
    _fields(doc, ("format", "model_digest", "compartments", "rate_unit", "time_unit", "window", "stages"))
    require(doc["format"] == FORCING and doc["model_digest"] == q["model_digest"] and
            doc["compartments"] == model["compartments"] and doc["window"] == q["window"] and doc["time_unit"] == "s"
            and unit_type(doc["rate_unit"]) == tuple(x-y for x,y in zip(q["unit"], TIME, strict=True)), "COMPARTMENT_MEMORY_FORCING")
    require(type(doc["stages"]) is list and doc["stages"], "COMPARTMENT_MEMORY_FORCING")
    steps, stages = 0, []
    for row in doc["stages"]:
        _fields(row, ("steps", "lower", "upper"))
        count = row["steps"]
        require(type(count) is int and count > 0 and all(type(row[k]) is list and len(row[k]) == len(initial)
                for k in ("lower", "upper")), "COMPARTMENT_MEMORY_FORCING")
        lo, hi = [[rational(x) for x in row[k]] for k in ("lower","upper")]
        require(all(0 <= a <= b for a,b in zip(lo,hi,strict=True)), "COMPARTMENT_MEMORY_FORCING")
        stages.append((count, lo, hi))
        steps += count
    left, right = _pair(q["window"])
    require(left + steps*h == right, "COMPARTMENT_MEMORY_HORIZON")
    require(steps <= budget.limits.objects, "RESOURCE_LIMIT")
    return steps, stages


def evaluate(request, *, adopted_digest, attachments, limits=None):
    """Recompute the reduced dynamics, positivity, balances and full-horizon error from pinned originals."""
    budget = Budget(limits)
    _pin(adopted_digest)
    require(type(request) is bytes and len(request) <= budget.limits.bytes, "COMPARTMENT_MEMORY_REQUEST")
    require(raw_digest(request) == adopted_digest, "COMPARTMENT_MEMORY_REQUEST")
    q = decode(request, budget.limits)
    _fields(q, ("format", *ARGUMENTS))
    require(q["format"] == REQUEST, "COMPARTMENT_MEMORY_REQUEST")
    check_arguments({k:q[k] for k in ARGUMENTS})
    require(type(attachments) is dict, "COMPARTMENT_MEMORY_ORIGINAL")

    def original(key):
        raw = attachments.get(q[key])
        require(type(raw) is bytes and len(raw) <= budget.limits.bytes and raw_digest(raw) == q[key], "COMPARTMENT_MEMORY_ORIGINAL")
        return decode(raw, budget.limits)

    return _evaluate_inputs(q, original("model_digest"), original("forcing_digest"), adopted_digest, budget)


def _evaluate_inputs(q, model, forcing, adopted_digest, budget):
    """Evaluate decoded, content-bound originals using the caller's cumulative budget."""
    coeff, transition, norm, initial, h, cap, closed = _model(model, q, budget)
    count, stages = _schedule(forcing, model, q, h, initial, budget)
    names = model["compartments"]
    r = [names.index(name) for name in q["retained"]]
    hidden = [i for i in range(len(names)) if i not in r]
    target = q["retained"].index(q["target"])
    law = MemoryLaw(transition, r, hidden, min(q["memory_steps"], count+1), Algebra(budget))
    lower, upper = [ReducedPath(law, r, hidden, side) for side in zip(*initial, strict=True)]
    reference = [upper_bound for _, upper_bound in initial]
    target_index = names.index(q["target"])
    t = rational(model["initial_time"])
    error = maximum_error = maximum_witness = Fraction(0)
    mass_bound = upper.total
    minimum_loss_rate = min(-v for v in law.alg.sums(coeff)) if norm is not None else None
    knots = []
    def knot(gap, discarded):
        lo, hi = lower.y[target], upper.y[target]
        retained_mass = [law.alg.total(path.y) for path in (lower, upper)]
        active_hidden = [path.total - mass - path.discarded - path.physical_sink
                         for path, mass in zip((lower, upper), retained_mass, strict=True)]
        return {"time":_wire(t), "retained_total_range":list(map(_wire, retained_mass)),
                "active_hidden_total_range":list(map(_wire, active_hidden)), "reduced_range":[_wire(lo), _wire(hi)],
                "full_enclosure":[_wire(max(0, lo-error)), _wire(min(mass_bound, hi+gap+error))],
                "same_input_error_upper":_wire(gap+error), "witnessed_error_lower":_wire(max(0, gap-error)) if model["input_support"] == "cartesian-box" else None,
                "full_total_upper":_wire(mass_bound), "time_discretization_error_upper":_wire(error), "omitted_memory_error_upper":_wire(gap),
                "discarded_mass_error_ceiling":_wire(discarded), "upper_input_full_grid_target":_wire(reference[target_index]),
                "discarded_mass_range":[_wire(lower.discarded),_wire(upper.discarded)],
                "tracked_physical_sink_range":[_wire(lower.physical_sink),_wire(upper.physical_sink)]}
    knots.append(knot(Fraction(0), Fraction(0)))
    attainable = model["input_support"] == "cartesian-box"
    previous_upper = Fraction(0)
    has_inflow = False
    for repeat, low, high in stages:
        lower_amount, upper_amount = [[budget.fraction(h*x) for x in vec] for vec in (low, high)]
        has_inflow |= any(high)
        maximum_inflow_rate = law.alg.total(high)
        # For arbitrary measurable rates, the partial integral can differ from
        # linear interpolation of the complete step by h/4 times each rate range.
        variation = budget.fraction(h*sum(b-a for a,b in zip(low,high,strict=True))/4) if norm is not None else Fraction(0)
        # Within a forcing stage only the starting inventory bound changes. The
        # homogeneous curvature is linear in that bound; verify its coefficient
        # once per stage rather than building G squared on every timestep.
        if norm is not None:
            forcing_defect = local_defect(coeff, norm, 0, low, high, h, budget=budget)
            mass_coefficient = budget.fraction(h*h*norm/2)
        for _ in range(repeat):
            previous_lo, previous_hi = lower.y[target], upper.y[target]
            previous_reference_mass = law.alg.total(reference)
            if norm is not None:
                error = budget.fraction(error + forcing_defect + budget.fraction(mass_coefficient*mass_bound))
            lower.step(lower_amount)
            discarded = upper.step(upper_amount)
            reference = law.alg.add(law.alg.apply(transition, reference), upper_amount)
            gap = budget.fraction(reference[target_index] - upper.y[target])
            reference_mass = law.alg.total(reference)
            require(0 <= gap <= discarded and reference_mass <= upper.total, "COMPARTMENT_MEMORY_ACCOUNTING")
            if norm is None:
                mass_bound = reference_mass
                require(mass_bound <= cap, "COMPARTMENT_MEMORY_DOMAIN")
            else:
                # The full upper comparison uses constant upper forcing on this
                # cell, so its Euler chord needs no temporal forcing correction.
                through = min(budget.fraction(mass_bound + h*maximum_inflow_rate),
                              budget.fraction(max(previous_reference_mass, reference_mass) + error))
                if minimum_loss_rate > 0:
                    through = min(through, max(mass_bound, budget.fraction(maximum_inflow_rate / minimum_loss_rate)))
                require(through <= cap, "COMPARTMENT_MEMORY_DOMAIN")
                mass_bound = min(through, budget.fraction(reference_mass + error))
            t = budget.fraction(t+h)
            knot_bound = budget.fraction(gap+error)
            segment_bound = budget.fraction(max(previous_upper, gap)+error+variation) if norm is not None else knot_bound
            maximum_error = max(maximum_error, segment_bound)
            maximum_witness = max(maximum_witness, gap-error)
            entry = knot(gap, discarded)
            entry["preceding_step_error_upper"] = _wire(segment_bound)
            if norm is not None:
                # All intermediate true outputs are enclosed by this band about the
                # chord of the corresponding reduced retained endpoints.
                entry["forcing_interpolation_error_upper"] = _wire(variation)
                entry["preceding_step_full_enclosure"] = [
                    _wire(max(0, min(previous_lo, lower.y[target])-segment_bound)),
                    _wire(min(through, max(previous_hi, upper.y[target])+segment_bound))]
            knots.append(entry)
            previous_upper = gap
    tolerance = rational(q["maximum_absolute_error"])
    status = "BOUND_VERIFIED" if maximum_error <= tolerance else (
        "WITNESSED_TOLERANCE_VIOLATION" if attainable and maximum_witness > tolerance else "BOUND_TOO_WIDE")
    report = {"status":status, "request_digest":adopted_digest, **{k:q[k] for k in ARGUMENTS},
              "dynamics":model["dynamics"], "time_unit":"s", "quantity":model["quantity"], "frame":model["frame"], "time_datum":model["time_datum"], "step_seconds":model["step_seconds"],
              "hidden":[names[i] for i in hidden], "retained_direct":_matrix_wire(law.a), "memory_kernel":law.kernels,
              "initial_hidden_range":[model["initial"][i] for i in hidden],
              "initial_retained_range":[model["initial"][i] for i in r], "effective_memory_steps":law.length,
              "knots":knots, "endpoint":knots[-1], "maximum_error_upper":_wire(maximum_error),
              "input_support":model["input_support"], "witness_input": "all-upper initial inventories and constant upper stage rates" if attainable else None,
              "maximum_witnessed_error_lower":_wire(maximum_witness) if attainable else None, "true_total_upper":_wire(mass_bound), "initial_plus_inflows_upper":_wire(upper.total),
              "maximum_valid_total":_wire(cap), "nonnegative_full_and_reduced":True,
              "mass_accounting":"retained + active hidden + discarded + tracked physical sink = initial + cumulative inflow",
              "internally_conservative":closed, "unforced_total_conserved":closed and not has_inflow,
              "continuous_time_checked":norm is not None, "time_support":"continuous-with-linear-reconstruction" if norm is not None else "grid-knots",
              "error_scope":"retained target under the same initial inventory and inflow across the adopted horizon",
              "conservation_scope":"total extensive inventory of the full model",
              "physical_joint_attainability_established":False,
              "empirical_qualification_established":False,
              "native_proof_established":False}
    canonical(report, budget.limits)
    return report


def source_arguments(value):
    _fields(value, ("format", *ARGUMENTS))
    require(value["format"] == "scicert-language-compartment-memory-reduction/1", "COMPARTMENT_MEMORY_FIELDS")
    result = {k:value[k] for k in ARGUMENTS}
    # The source bridge transports numeric literals as canonical rationals.
    n = rational(result["memory_steps"])
    require(n.denominator == 1, "COMPARTMENT_MEMORY_LENGTH")
    result["memory_steps"] = n.numerator
    check_arguments(result)
    return result


def evaluate_source(value, store, request):
    v = source_arguments(value)
    doc = decode(request)
    require(type(doc) is dict and all(k in doc and canonical(doc[k]) == canonical(v[k]) for k in ARGUMENTS),
            "SCIENTIFIC_MEMORY_REDUCTION_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
