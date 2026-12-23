"""Finite-horizon verification of scheduled, semi-explicit index-one DAE regimes.

Within each regime x' = f(x) + K z and A z = B x + c, with constant
nonsingular A. Exact elimination gives the unique algebraic state and a
polynomial ODE. The multirate verifier encloses that ODE. Scheduled transitions
apply a dimensioned affine map to the differential state and enforce the next
regime's constraint anew; algebraic variables may jump. A reconstructed
post-reset knot need not be exact: its discrepancy from the transported
initial enclosure is charged to the next regime.
"""
from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from . import nonlinear_coupling as ode
from .csr import CSR
from .rational import format_q, rational
from .spd import exact_solve


MODEL = "scicert-scheduled-index-one-dae/1"
REQUEST = "scicert-scheduled-dae-request/1"
TRAJECTORY = "scicert-scheduled-dae-trajectory/1"


def _fields(v, keys):
    require(type(v) is dict and set(v) == set(keys), "HYBRID_COUPLING_FIELDS")


def _list(v, n, code):
    require(type(v) is list and len(v) == n, code)
    return v


def _difference(u, v):
    return tuple(a-b for a,b in zip(u,v,strict=True))


def _number(cell, expected_unit):
    _fields(cell, ("value", "unit"))
    require(unit_type(cell["unit"]) == tuple(expected_unit), "HYBRID_COUPLING_UNIT")
    return ode._q(cell["value"])


def _row(row, output, inputs):
    _list(row, len(inputs), "HYBRID_MATRIX_SHAPE")
    return [_number(entry, _difference(output, unit)) for entry, unit in zip(row, inputs, strict=True)]


def _image(rows, offsets, box):
    output = []
    for row, bias in zip(rows, offsets, strict=True):
        lo = hi = bias
        for a, (left, right) in zip(row, box, strict=True):
            v, w = sorted((a*left, a*right))
            lo += v
            hi += w
        output.append((lo, hi))
    return output


def _pack(intervals):
    return [[format_q(a), format_q(b)] for a,b in intervals]


def _eliminate(constraints, xunits, zunits):
    """Solve A against every column of [B, c], with exact pivoting and residual checks."""
    m = len(zunits)
    _list(constraints, m, "HYBRID_MATRIX_SHAPE")
    rows, columns, entries, rhs = [0], [], [], []
    labels = set()
    for c in constraints:
        _fields(c, ("id", "unit", "algebraic", "differential", "offset"))
        ode._name(c["id"])
        require(c["id"] not in labels, "HYBRID_CONSTRAINT_ID")
        labels.add(c["id"])
        u = unit_type(c["unit"])
        coeff = _row(c["algebraic"], u, zunits)
        for j, a in enumerate(coeff):
            if a:
                columns.append(j)
                entries.append(format_q(a))
        rows.append(len(entries))
        rhs.append(_row(c["differential"], u, xunits) + [_number(c["offset"],u)])
    a = CSR(m, rows, columns, entries)
    solutions = []
    for column in zip(*rhs, strict=True):
        solved = exact_solve(a, column, maximum_dimension=3)
        require(a.apply(solved) == list(column), "HYBRID_ELIMINATION_RESIDUAL")
        solutions.append(solved)
    return [list(row) for row in zip(*solutions[:-1], strict=True)], solutions[-1]


def _reduce(base, regime, zunits):
    _fields(regime, ("id", "interval", "constraints", "rhs"))
    ode._name(regime["id"])
    times = ode._bounds(regime["interval"])
    require(times[0] < times[1], "HYBRID_REGIME_INTERVAL")
    states = base["states"]
    xunits = [unit_type(s["unit"]) for s in states]
    n = len(states)
    linear, offset = _eliminate(regime["constraints"], xunits, zunits)
    _list(regime["rhs"], n, "HYBRID_EQUATION_SHAPE")
    ode_rhs, feedback = [], []
    for s, u, row in zip(states, xunits, regime["rhs"], strict=True):
        _fields(row, ("derivative_of", "terms", "algebraic_feedback"))
        ode_rhs.append({"derivative_of": row["derivative_of"], "terms": row["terms"]})
        feedback.append(_row(row["algebraic_feedback"], _difference(u,ode.TIME), zunits))
    model = {**base, "rhs": ode_rhs}
    _, scales, _, equations = ode._model(model)
    for i, coeffs in enumerate(equations):
        k = feedback[i]
        extra = [sum(a*b for a,b in zip(k,col,strict=True)) for col in zip(*linear,strict=True)]
        constant = sum(a*b for a,b in zip(k,offset,strict=True))
        changes = [((0,)*n, constant)]
        for j, a in enumerate(extra):
            changes.append((tuple(int(t==j) for t in range(n)), a))
        for p, value in changes:
            coeffs[p] = coeffs.get(p, Fraction()) + value
        terms = []
        for p, value in sorted(coeffs.items()):
            if value:
                units = [xunits[i][a]-ode.TIME[a]-sum(power*u[a] for power,u in zip(p,xunits,strict=True))
                         for a in range(7)]
                terms.append({"powers": list(p), "unit": units, "coefficient": format_q(value)})
        ode_rhs[i]["terms"] = terms
    # Reapply bounded polynomial, coefficient, and unit checks to the reduced model.
    # Large exact coefficients that exceed this profile fail explicitly.
    ode._model(model)
    return times, canonical(model), linear, offset, scales


def _reset(reset, left, right, when, states):
    _fields(reset, ("kind","time","from","to","matrix","offset"))
    require(reset["kind"] == "scheduled-affine-reset" and ode._q(reset["time"]) == when
            and reset["from"] == left and reset["to"] == right, "UNSUPPORTED_HYBRID_EVENT")
    units = [unit_type(s["unit"]) for s in states]
    matrix = [_row(row,u,units) for row,u in zip(_list(reset["matrix"],len(states),"HYBRID_RESET_SHAPE"),units,strict=True)]
    offset = [_number(cell,u) for cell,u in zip(_list(reset["offset"],len(states),"HYBRID_RESET_SHAPE"),units,strict=True)]
    return matrix, offset


def _feed_intervals(box):
    # The underlying original-input profile admits 48-bit rational coordinates.
    # Preserve exact values when possible, otherwise use a rigorous outward
    # dyadic enclosure sized to the magnitude (never truncate toward the interior).
    def bound(v, up):
        if max(abs(v.numerator).bit_length(), v.denominator.bit_length()) <= 48:
            return format_q(v)
        integer = abs(v.numerator)//v.denominator
        require(integer.bit_length() <= 46, "UNSUPPORTED_HYBRID_RESET_RANGE")
        scale = 1 << (46-integer.bit_length())
        numerator = -((-v.numerator*scale)//v.denominator) if up else (v.numerator*scale)//v.denominator
        return format_q(Fraction(numerator,scale))
    return [[bound(lo,False),bound(hi,True)] for lo,hi in box]


def verify_hybrid_coupling(source: bytes, trajectory: bytes, *, request: bytes, expected_request_digest: str):
    """Check a caller-pinned hybrid IVP and full candidate; return conditional finite-dimensional enclosures."""
    ode._digest(expected_request_digest)
    m, ask, witness = (decode(raw, ode.LIMITS) for raw in (source,request,trajectory))
    _fields(m, ("format","spatial_scope","time_datum","time_unit","states","algebraic","regimes","transitions"))
    _fields(ask, ("format","model_digest","horizon","initial_differential","initial_algebraic","grids","endpoint"))
    _fields(witness, ("format","model_digest","request_digest","regimes"))
    digest = raw_digest(source)
    require(m["format"]==MODEL and ask["format"]==REQUEST and witness["format"]==TRAJECTORY, "HYBRID_FORMAT")
    require(raw_digest(request)==expected_request_digest and ask["model_digest"]==digest and witness["model_digest"]==digest
            and witness["request_digest"]==expected_request_digest, "HYBRID_SOURCE_BINDING")
    states, algebraic, regimes = m["states"], m["algebraic"], m["regimes"]
    require(type(states) is list and 2<=len(states)<=6 and type(algebraic) is list and 1<=len(algebraic)<=3
            and type(regimes) is list and 1<=len(regimes)<=12, "HYBRID_DIMENSION")
    for s in states:
        _fields(s, ("name","unit","error_scale","domain"))
        ode._name(s["name"])
    for s in algebraic:
        _fields(s, ("name","unit"))
        ode._name(s["name"])
    xs, zs = [s["name"] for s in states], [s["name"] for s in algebraic]
    require(len(set(xs+zs))==len(xs)+len(zs), "HYBRID_STATE_NAMES")
    zunits = [unit_type(s["unit"]) for s in algebraic]
    base = {k:m[k] for k in ("spatial_scope","time_datum","time_unit","states")}
    base["format"] = ode.MODEL
    prepared = [_reduce(base, r, zunits) for r in regimes]
    ids = [r["id"] for r in regimes]
    require(len(set(ids)) == len(ids), "HYBRID_REGIME_ID")
    horizon = ode._bounds(ask["horizon"])
    require(horizon == (prepared[0][0][0], prepared[-1][0][1]) and
            all(a[0][1]==b[0][0] for a,b in zip(prepared[:-1],prepared[1:],strict=True)), "HYBRID_REGIME_INTERVAL")
    reset_sources = _list(m["transitions"],len(regimes)-1,"HYBRID_EVENT_COUNT")
    resets = [_reset(r, ids[i], ids[i+1], prepared[i][0][1], states) for i,r in enumerate(reset_sources)]
    grids = _list(ask["grids"],len(regimes),"HYBRID_REGIME_COUNT")
    segments = _list(witness["regimes"],len(regimes),"HYBRID_REGIME_COUNT")
    _fields(ask["initial_differential"], tuple(xs))
    _fields(ask["initial_algebraic"], tuple(zs))
    initial = [ode._bounds(ask["initial_differential"][k]) for k in xs]
    admissible = [ode._bounds(ask["initial_algebraic"][k]) for k in zs]
    z_initial = _image(prepared[0][2], prepared[0][3], initial)
    require(all(a<=lo and hi<=b for (a,b),(lo,hi) in zip(admissible,z_initial,strict=True)),
            "HYBRID_INCONSISTENT_INITIAL_ALGEBRAIC")
    target = ask["endpoint"]
    _fields(target, ("name","unit","maximum_absolute_error"))
    name = target["name"]
    require(name in xs+zs, "HYBRID_TARGET")
    index = (xs+zs).index(name)
    require(unit_type(target["unit"]) == unit_type((states+algebraic)[index]["unit"]), "HYBRID_TARGET_UNIT")
    tolerance = ode._q(target["maximum_absolute_error"])
    require(tolerance >= 0, "HYBRID_TOLERANCE")
    result = {"format":"scicert-scheduled-dae-enclosure/1", "model_digest":digest,
              "request_digest":expected_request_digest, "trajectory_digest":raw_digest(trajectory), "spatial_scope":base["spatial_scope"],
              "time_datum":base["time_datum"], "time_unit":base["time_unit"], "horizon":ask["horizon"],
              "initial_algebraic_consistency":"every-initial-differential-state-has-a-unique-admissible-algebraic-state",
              "algebraic_order":zs, "differential_order":xs, "regimes":[], "transitions":[], "endpoint":None,
              "enclosure_established":False, "tolerance_met":None, "state_triggered_events_checked":False,
              "native_verification_established":False, "empirical_qualification_established":False}
    for i, (regime, prep, grid, segment) in enumerate(zip(regimes,prepared,grids,segments,strict=True)):
        _, reduced, linear, offset, scales = prep
        _fields(grid, ("regime","component_grids"))
        _fields(segment, ("regime","components"))
        require(grid["regime"] == ids[i] == segment["regime"], "HYBRID_REGIME_BINDING")
        iv = _feed_intervals(initial)
        lower_request = canonical({"format":ode.REQUEST, "model_digest":raw_digest(reduced), "horizon":regime["interval"],
                                   "initial_intervals":dict(zip(xs,iv,strict=True)), "component_grids":grid["component_grids"],
                                   "endpoint":{"name":xs[0],"maximum_absolute_error":"0/1"}})
        lower_candidate = canonical({"format":ode.TRAJECTORY, "model_digest":raw_digest(reduced),
                                     "request_digest":raw_digest(lower_request), "interpolation":"continuous-linear-per-component",
                                     "components":segment["components"]}, ode.LIMITS)
        proof = ode.verify_nonlinear_coupling(reduced,lower_candidate,request=lower_request,expected_request_digest=raw_digest(lower_request))
        record = {"id":ids[i], "algebraic_map":{"rows":[list(map(format_q,row)) for row in linear],
                  "offset":list(map(format_q,offset))}, "nonsingularity_checked":True,
                  "propagated_initial_differential":iv, "reduced_ode":proof, "algebraic_stage_tubes":[]}
        result["regimes"].append(record)
        for stage in proof["stages"]:
            if stage["domain_interior_checked"]:
                box = [[rational(a),rational(b)] for a,b in stage["reconstruction_tube"]]
                record["algebraic_stage_tubes"].append({"interval":stage["interval"],"bounds":_pack(_image(linear,offset,box))})
        if not proof["continuous_enclosure_established"]:
            return {**result, "status":proof["status"],"first_unverified_regime":ids[i]}
        center = [ode._q(row["values"][-1]) for row in segment["components"]]
        last_stage = proof["stages"][-1]
        error = rational(last_stage.get("weighted_endpoint_error_upper", last_stage["weighted_error_upper"]))
        pre = [(v-error*s,v+error*s) for v,s in zip(center,scales,strict=True)]
        algebraic_box = _image(linear,offset,pre)
        if i<len(resets):
            rows,bias = resets[i]
            initial = _image(rows,bias,pre)
            result["transitions"].append({"time":regime["interval"][1], "from":ids[i], "to":ids[i+1],
                 "left_differential":_pack(pre), "right_differential":_pack(initial),
                 "left_algebraic":_pack(algebraic_box),
                 "right_algebraic":_pack(_image(prepared[i+1][2],prepared[i+1][3],initial))})
    lo,hi = (pre+algebraic_box)[index]
    radius = (hi-lo)/2
    result.update(status="ENCLOSURE_WITHIN_TOLERANCE" if radius<=tolerance else "ENCLOSURE_TOO_WIDE",
                  enclosure_established=True, tolerance_met=radius<=tolerance,
                  endpoint={**target,"time":ask["horizon"][1],"lower":format_q(lo),"upper":format_q(hi),
                            "center":format_q((lo+hi)/2),"absolute_error_upper":format_q(radius)})
    return result


def _radii(box):
    return [(rational(hi)-rational(lo))/2 for lo,hi in box]


def verify_recurrent_hybrid_coupling(source: bytes, trajectory: bytes, *, request: bytes,
                                     expected_request_digest: str):
    """Verify periodic scheduled affine resets with exact reset-error accounting.

    This is a control over the existing scheduled index-one profile, not a
    state-triggered event verifier. It requires at least two resets, equal
    regime durations, and the same affine reset at every scheduled boundary.
    Each reported post-reset radius must equal the exact absolute-matrix image
    of the pre-reset radius vector; affine offsets contribute no uncertainty.
    """
    result = verify_hybrid_coupling(source, trajectory, request=request,
                                    expected_request_digest=expected_request_digest)
    model = decode(source, ode.LIMITS)
    regimes, transitions = model["regimes"], model["transitions"]
    require(len(regimes) >= 3, "HYBRID_RECURRENT_EVENT_COUNT")
    intervals = [ode._bounds(regime["interval"]) for regime in regimes]
    durations = [end-start for start,end in intervals]
    require(all(duration == durations[0] for duration in durations),
            "HYBRID_RECURRENT_SCHEDULE")
    reset_keys = ("kind", "matrix", "offset")
    signature = canonical({key:transitions[0][key] for key in reset_keys})
    require(all(canonical({key:transition[key] for key in reset_keys}) == signature
                for transition in transitions), "HYBRID_RECURRENT_RESET")

    accounting = []
    ids = [regime["id"] for regime in regimes]
    for i, record in enumerate(result["transitions"]):
        rows, _ = _reset(transitions[i], ids[i], ids[i+1], intervals[i][1], model["states"])
        left = _radii(record["left_differential"])
        right = _radii(record["right_differential"])
        predicted = [sum(abs(a)*error for a,error in zip(row,left,strict=True))
                     for row in rows]
        residual = [actual-expected for actual,expected in zip(right,predicted,strict=True)]
        require(all(value == 0 for value in residual), "HYBRID_RESET_ERROR_ACCOUNTING")
        accounting.append({"time":record["time"], "from":record["from"], "to":record["to"],
                           "left_absolute_error":list(map(format_q,left)),
                           "expected_right_absolute_error":list(map(format_q,predicted)),
                           "right_absolute_error":list(map(format_q,right)),
                           "error_balance_residual":list(map(format_q,residual))})
    if result["enclosure_established"]:
        require(len(accounting) == len(transitions), "HYBRID_RECURRENT_EVENT_COVERAGE")
    result["recurrent_reset_control"] = {
        "kind":"periodic-scheduled-affine-reset",
        "scheduled_reset_count":len(transitions),
        "accounted_reset_count":len(accounting),
        "reset_period":format_q(durations[0]),
        "exact_error_balance":all(all(rational(value) == 0 for value in row["error_balance_residual"])
                                  for row in accounting),
        "per_reset":accounting,
        "state_triggered_recurrence_established":False,
    }
    return result
