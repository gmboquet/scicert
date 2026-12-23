"""A posteriori continuum bounds for a two-field, one-dimensional parabolic system.

For constant positive diagonal diffusivities and a locally Lipschitz polynomial
reaction F, subtract the reconstruction from the mild Dirichlet solution.
At an interior maximum of a signed, scaled error component its diffusion
contributes nonpositively. The Jacobian logarithmic norm on a convex state
box thus bounds growth in the weighted spatial supremum norm. Piecewise
spatial C1 and temporal C0 traces remove interface distributions. The same
comparison follows in the weak sense for the bounded piecewise defect. Smooth
initial and boundary traces with common corner values give a unique local
mild solution. A strictly interior error tube ensures bounded continuation.

Polynomials use powers [x,t] of SI coordinates relative to the stated physical
datums. Each coefficient has its own dimension. Field meshes are independent;
the verifier forms their common refinement analytically, not by sampling.
"""
from bisect import bisect_right
from fractions import Fraction
from math import comb

from ..core.budget import Budget, Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from . import nonlinear_coupling as ode
from .dynamics_certificates import _exp_upper, _polynomial_components
from .fem_refinement_family import _compose_polynomial
from .rational import format_q

MODEL = "scicert-spatial-reaction-diffusion-model/1"
DATA = "scicert-spatial-dirichlet-data/1"
REQUEST = "scicert-spatial-enclosure-request/1"
TRAJECTORY = "scicert-spatial-polynomial-reconstruction/1"
RESULT = "scicert-spatial-reaction-diffusion-enclosure/1"
LIMITS = Limits(bytes=600_000, nodes=60_000, string_chars=512, depth=20, steps=2_000_000, arithmetic_bits=8192)
LENGTH = (1, 0, 0, 0, 0, 0, 0)
DIFFUSIVITY = (2, 0, -1, 0, 0, 0, 0)
ZERO = Fraction(0)


def _fields(value, keys):
    require(type(value) is dict and set(value) == set(keys), "SPATIAL_FIELDS")


def _grid(values, interval):
    require(type(values) is list and 2 <= len(values) <= 17, "SPATIAL_GRID")
    grid = [ode._q(v) for v in values]
    require(grid == sorted(set(grid)) and (grid[0], grid[-1]) == interval, "SPATIAL_GRID")
    return grid


def _poly(raw, unit, *, independent_axis=None):
    require(type(raw) is list and len(raw) <= 15, "SPATIAL_POLYNOMIAL")
    poly = {}
    for row in raw:
        _fields(row, ("powers", "coefficient", "unit"))
        p = row["powers"]
        require(type(p) is list and len(p) == 2 and all(type(k) is int and k >= 0 for k in p) and
                sum(p) <= 4, "SPATIAL_POLYNOMIAL_DEGREE")
        require(independent_axis is None or p[1-independent_axis] == 0, "SPATIAL_TRACE_VARIABLE")
        require(unit_type(row["unit"]) == tuple(a - p[0]*x - p[1]*t for a, x, t in zip(unit, LENGTH, ode.TIME)),
                "SPATIAL_COEFFICIENT_UNIT")
        v = ode._q(row["coefficient"])
        require(v and tuple(p) not in poly, "SPATIAL_POLYNOMIAL_TERM")
        poly[tuple(p)] = v
    return poly


def _model(doc):
    _fields(doc, ("format","space_interval","space_unit","space_datum","time_unit","time_datum","fields","reactions"))
    require(doc["format"] == MODEL and doc["space_unit"] == "m" and doc["time_unit"] == "s", "SPATIAL_MODEL")
    for key in ("space_datum","time_datum"):
        ode._digest(doc[key])
    interval = ode._bounds(doc["space_interval"])
    require(interval[0] < interval[1] and type(doc["fields"]) is list and len(doc["fields"]) == 2, "SPATIAL_MODEL")
    names, units, scales, boxes, diffusivities = [], [], [], [], []
    for field in doc["fields"]:
        _fields(field, ("name","unit","error_scale","domain","diffusivity"))
        ode._name(field["name"])
        names.append(field["name"])
        units.append(unit_type(field["unit"]))
        scales.append(ode._q(field["error_scale"]))
        boxes.append(ode._bounds(field["domain"]))
        diff = field["diffusivity"]
        _fields(diff, ("value","unit"))
        diffusivities.append(ode._q(diff["value"]))
        require(unit_type(diff["unit"]) == DIFFUSIVITY and diffusivities[-1] > 0, "SPATIAL_DIFFUSIVITY")
        require(boxes[-1][0] < boxes[-1][1] and scales[-1] > 0, "SPATIAL_DOMAIN")
    require(len(set(names)) == 2 and type(doc["reactions"]) is list and len(doc["reactions"]) == 2, "SPATIAL_REACTIONS")
    formulas = []
    for i, row in enumerate(doc["reactions"]):
        _fields(row, ("field","terms"))
        require(row["field"] == names[i] and type(row["terms"]) is list and len(row["terms"]) <= 10, "SPATIAL_REACTIONS")
        terms = []
        for term in row["terms"]:
            _fields(term, ("coefficient","powers","unit"))
            p = term["powers"]
            require(type(p) is list and len(p) == 2 and all(type(k) is int and k >= 0 for k in p) and sum(p) <= 3,
                    "SPATIAL_REACTION_DEGREE")
            expected = tuple(units[i][k]-ode.TIME[k]-p[0]*units[0][k]-p[1]*units[1][k] for k in range(7))
            require(unit_type(term["unit"]) == expected, "SPATIAL_REACTION_UNIT")
            ode._q(term["coefficient"])
            terms.append({"exponents":p, "coefficient":term["coefficient"]})
        formulas.append(terms)
    reactions, _ = _polynomial_components(formulas, 2)
    return interval, names, units, scales, boxes, diffusivities, reactions


def _trace(poly, axis, at):
    """Exact restriction to a coordinate line, retaining a bivariate representation."""
    out = {}
    for p, v in poly.items():
        k = (0, p[1]) if axis == 0 else (p[0], 0)
        out[k] = out.get(k,ZERO) + v*at**p[axis]
    return {k:v for k,v in out.items() if v}


def _derivative(poly, axis):
    return {(p[0] - (axis == 0), p[1] - (axis == 1)): v*p[axis]
            for p, v in poly.items() if p[axis]}


def _combine(*parts):
    out = {}
    for scale, poly in parts:
        for p, v in poly.items():
            out[p] = out.get(p,ZERO) + scale*v
    return {k:v for k,v in out.items() if v}


def _bound(poly, xb, tb, budget):
    """Tensor Bernstein convex hull, using separability of the two basis transforms."""
    if not poly:
        return ZERO,ZERO
    # For physical x=a+h*s, monomial x^k has Bernstein coefficient
    # sum_l C(k,l) a^(k-l) h^l C(i,l)/C(degree,l) at control index i.
    def controls(a, b, degree):
        return [[sum((comb(k,l)*a**(k-l)*(b-a)**l*Fraction(comb(i,l),comb(degree,l))
                      for l in range(min(k,i)+1)), ZERO) for k in range(degree+1)] for i in range(degree+1)]
    nx, nt = max(k for k,l in poly), max(l for k,l in poly)
    budget.tick((nx+1)*(nt+1)*(nx+nt+2))
    sx = controls(*xb,nx)
    st = controls(*tb,nt)
    net = []
    for row in sx:
        partial = [ZERO]*(nt+1)
        for (k,l),v in poly.items():
            partial[l] += v*row[k]
        for col in st:
            net.append(budget.fraction(sum((a*b for a,b in zip(partial,col)),ZERO)))
    return min(net),max(net)


def _magnitude(poly, xb, tb, budget):
    return max(map(abs, _bound(poly,xb,tb,budget)))


def _index(grid, at):
    return min(bisect_right(grid,at)-1,len(grid)-2)


def _original_data(doc, digest, horizon, interval, names, units):
    _fields(doc, ("format","model_digest","horizon","fields"))
    require(doc["format"] == DATA and doc["model_digest"] == digest and ode._bounds(doc["horizon"]) == horizon and
            type(doc["fields"]) is list and len(doc["fields"]) == 2, "SPATIAL_DATA_BINDING")
    initial, boundaries = [], []
    for row, name, unit in zip(doc["fields"],names,units,strict=True):
        _fields(row, ("name","unit","initial","left","right"))
        require(row["name"] == name and unit_type(row["unit"]) == unit, "SPATIAL_DATA_BINDING")
        start = _poly(row["initial"],unit,independent_axis=0)
        sides = [_poly(row[s],unit,independent_axis=1) for s in ("left","right")]
        require(all(_trace(start,0,x) == _trace(side,1,horizon[0]) for x,side in zip(interval,sides)),
                "SPATIAL_INCOMPATIBLE_CORNERS")
        initial.append(start)
        boundaries.append(sides)
    return initial,boundaries


def _reconstruction(ask, candidate, interval, horizon, names, units):
    inputs, declared = candidate["fields"], ask["grids"]
    require(type(inputs) is list and len(inputs) == 2 and type(declared) is list and len(declared) == 2, "SPATIAL_GRID")
    grids, surfaces = [], []
    for row, spec, name, unit in zip(inputs,declared,names,units,strict=True):
        _fields(spec, ("name","x","t"))
        _fields(row, ("name","unit","x","t","patches"))
        require(row["name"] == spec["name"] == name and unit_type(row["unit"]) == unit and
                row["x"] == spec["x"] and row["t"] == spec["t"], "SPATIAL_GRID_BINDING")
        xs, ts = _grid(spec["x"],interval),_grid(spec["t"],horizon)
        patches = row["patches"]
        require(type(patches) is list and len(patches) == len(ts)-1 and
                all(type(slab) is list and len(slab) == len(xs)-1 for slab in patches), "SPATIAL_PATCH_INVENTORY")
        surface = [[_poly(cell,unit) for cell in slab] for slab in patches]
        for j, slab in enumerate(surface):
            for i, p in enumerate(slab):
                if i:
                    left = slab[i-1]
                    require(_trace(left,0,xs[i]) == _trace(p,0,xs[i]) and
                            _trace(_derivative(left,0),0,xs[i]) == _trace(_derivative(p,0),0,xs[i]),
                            "SPATIAL_INTERFACE_TRACE")
                if j:
                    require(_trace(surface[j-1][i],1,ts[j]) == _trace(p,1,ts[j]), "SPATIAL_TIME_TRACE")
        grids.append((xs,ts))
        surfaces.append(surface)
    return grids,surfaces


def _selected(target, interval, horizon, names, units):
    _fields(target, ("field","operation","space","time","unit","maximum_absolute_error"))
    require(type(target["field"]) is str and target["field"] in names, "SPATIAL_TARGET")
    i = names.index(target["field"])
    require(unit_type(target["unit"]) == units[i], "SPATIAL_TARGET_UNIT")
    time, tol = ode._q(target["time"]), ode._q(target["maximum_absolute_error"])
    require(horizon[0] <= time <= horizon[1] and tol >= 0, "SPATIAL_TARGET")
    op = target["operation"]
    require(op in ("point","spatial_mean"), "SPATIAL_TARGET")
    space = ode._vector(target["space"], 1 if op == "point" else 2)
    require(interval[0] <= space[0] <= space[-1] <= interval[1] and
            (op == "point" or space[0] < space[1]), "SPATIAL_TARGET")
    return i, space, time, tol


def _functional(surface, grid, space, time):
    xs,ts = grid
    at_t = surface[_index(ts,time)]
    if len(space) == 1:
        poly = _trace(at_t[_index(xs,space[0])],1,time)
        return _trace(poly,0,space[0]).get((0,0),ZERO)
    total = ZERO
    for i, poly in enumerate(at_t):
        a,b = max(space[0],xs[i]),min(space[-1],xs[i+1])
        if a < b:
            total += sum(v*(b**(k+1)-a**(k+1))/(k+1) for (k,_),v in _trace(poly,1,time).items())
    return total/(space[1]-space[0])


def verify_spatial_coupling(model: bytes, trajectory: bytes, *, data: bytes, request: bytes,
                            expected_request_digest: str) -> dict:
    """Recompute a continuum sup-norm enclosure for the independently requested physical quantity."""
    ode._digest(expected_request_digest)
    require(type(request) is bytes and raw_digest(request) == expected_request_digest, "SPATIAL_REQUEST_BINDING")
    m, bc, ask, w = (decode(raw,LIMITS) for raw in (model,data,request,trajectory))
    digest, data_id = raw_digest(model),raw_digest(data)
    interval,names,units,scales,boxes,diffusivities,reactions = _model(m)
    _fields(ask, ("format","model_digest","data_digest","horizon","grids","target"))
    require(ask["format"] == REQUEST and ask["model_digest"] == digest and ask["data_digest"] == data_id,
            "SPATIAL_ADOPTED_ORIGINALS")
    _fields(w, ("format","model_digest","data_digest","request_digest","fields"))
    require(w["format"] == TRAJECTORY and w["model_digest"] == digest and w["data_digest"] == data_id and
            w["request_digest"] == expected_request_digest, "SPATIAL_RECONSTRUCTION_BINDING")
    horizon = ode._bounds(ask["horizon"])
    require(horizon[0] < horizon[1], "SPATIAL_HORIZON")
    initial,boundaries = _original_data(bc,digest,horizon,interval,names,units)
    grids,surfaces = _reconstruction(ask,w,interval,horizon,names,units)
    target,space,time,tol = _selected(ask["target"],interval,horizon,names,units)
    xs = sorted(set(grids[0][0]) | set(grids[1][0]))
    ts = sorted(set(grids[0][1]) | set(grids[1][1]) | {time})
    require((len(xs)-1)*(len(ts)-1) <= 256, "SPATIAL_MESH_LIMIT")
    budget = Budget(LIMITS)
    initial_error = [ZERO,ZERO]
    for i,(xgrid,_) in enumerate(grids):
        for j,p in enumerate(surfaces[i][0]):
            difference = _combine((1,_trace(p,1,horizon[0])),(-1,initial[i]))
            initial_error[i] = max(initial_error[i],_magnitude(difference,xgrid[j:j+2],(0,0),budget))
    error = max(e/s for e,s in zip(initial_error,scales))
    target_error = error if time == horizon[0] else None
    mu = ode._logarithmic_norm(reactions,boxes,scales)
    growth = max(ZERO,mu)
    report = {"format":RESULT,"model_digest":digest,"data_digest":data_id,"request_digest":expected_request_digest,
              "trajectory_digest":raw_digest(trajectory),"status":"OPEN","quantity":None,"tolerance_met":None,
              "continuum_enclosure_established":False,"spatial_scope":"one-dimensional-finite-interval",
              "time_datum":m["time_datum"],"space_datum":m["space_datum"],"space_unit":"m","time_unit":"s",
              "space_interval":m["space_interval"],"horizon":ask["horizon"],"field_order":names,
              "weighted_reaction_logarithmic_norm_upper_per_second":format_q(mu),"initial_defect_by_field":list(map(format_q,initial_error)),
              "stages":[],"native_proof_established":False,"empirical_qualification_established":False,
              "solver_execution_established":False}
    for t0,t1 in zip(ts,ts[1:]):
        trange = (t0,t1)
        slabs = [f[_index(grid[1],t0)] for f,grid in zip(surfaces,grids)]
        boundary,defects = [ZERO,ZERO],[ZERO,ZERO]
        state_ranges = [[],[]]
        for i,slab in enumerate(slabs):
            for x,p,g in zip(interval,(slab[0],slab[-1]),boundaries[i]):
                difference = _combine((1,_trace(p,0,x)),(-1,g))
                boundary[i] = max(boundary[i],_magnitude(difference,(0,0),trange,budget))
        for x0,x1 in zip(xs,xs[1:]):
            xrange = (x0,x1)
            fields = [slab[_index(grid[0],x0)] for slab,grid in zip(slabs,grids)]
            for i,p in enumerate(fields):
                reaction = _compose_polynomial(reactions[i],fields,budget)
                residual = _combine((1,_derivative(p,1)),(-diffusivities[i],_derivative(_derivative(p,0),0)),(-1,reaction))
                defects[i] = max(defects[i],_magnitude(residual,xrange,trange,budget))
                state_ranges[i].append(_bound(p,xrange,trange,budget))
        # The barrier starts above both the incoming error and all boundary
        # defects in this slab. A nondecreasing bound then dominates every
        # boundary point. Diagonal positive diffusion cannot increase it.
        incoming = max(error, *(b/s for b,s in zip(boundary,scales)))
        defect = max(d/s for d,s in zip(defects,scales))
        exponent = growth*(t1-t0)
        if exponent >= 18 and (incoming or defect):
            return {**report,"status":"INCONCLUSIVE_STABILITY_BOUND","first_unverified_interval":list(map(format_q,trange))}
        if exponent and (incoming or defect):
            factor = _exp_upper(exponent,16)
            error = ode._outward(incoming*factor+defect*(factor-1)/growth)
        else:
            error = ode._outward(incoming+(t1-t0)*defect)
        tubes = [(min(lo for lo,_ in ranges)-s*error,max(hi for _,hi in ranges)+s*error)
                 for ranges,s in zip(state_ranges,scales)]
        inside = all(lo < a and b < hi for (lo,hi),(a,b) in zip(boxes,tubes))
        report["stages"].append({"interval":list(map(format_q,trange)),"space_cells":len(xs)-1,
             "boundary_defect_by_field":list(map(format_q,boundary)),"pde_defect_by_field":list(map(format_q,defects)),
             "weighted_sup_error_upper":format_q(error),"field_tubes":[list(map(format_q,t)) for t in tubes],
             "strictly_inside_adopted_box":inside})
        if not inside:
            return {**report,"status":"INCONCLUSIVE_DOMAIN","first_unverified_interval":list(map(format_q,trange))}
        if t1 == time:
            target_error = error
    center = budget.fraction(_functional(surfaces[target],grids[target],space,time))
    radius = target_error*scales[target]
    met = radius <= tol
    return {**report,"status":"ENCLOSURE_WITHIN_TOLERANCE" if met else "ENCLOSURE_TOO_WIDE",
            "continuum_enclosure_established":True,"tolerance_met":met,
            "quantity":{**ask["target"],"candidate":format_q(center),"absolute_error_upper":format_q(radius),
                        "lower":format_q(center-radius),"upper":format_q(center+radius)}}
