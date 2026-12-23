"""A posteriori continuum enclosure for two coupled transient fields on a finite 3D cuboid.

The prescribed divergence-free polynomial carrier transports each component.
Its diffusive flux uses three positive constant diagonal coefficients. Reactions
are adopted unit-checked polynomials of the two field values. All six faces
prescribe field values. The time-continuous reconstructions match their values
and normal derivatives on internal spatial faces, so their flux divergence
has no surface delta. Initial and boundary data agree along every shared edge.

At a signed component maximum of the scaled error, transport contributes zero
and diffusion is nonpositive. The one-sided reaction Lipschitz bound on the
adopted box and the continuum residual bound give a scalar comparison barrier.
An inward margin for that barrier permits continuation of the mild solution.
The integrated face fluxes below are those of the submitted reconstruction.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from scicert.core.budget import Budget
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from . import nonlinear_coupling as ode
from . import rectangular_coupling as rect
from . import spatial_coupling as line
from .dynamics_certificates import _exp_upper
from .fem_refinement_family import _polynomial_multiply
from .rational import format_q

MODEL = "scicert-cuboid-advection-reaction-diffusion/1"
DATA = "scicert-cuboid-dirichlet-data/1"
REQUEST = "scicert-cuboid-enclosure-request/1"
TRAJECTORY = "scicert-cuboid-polynomial-fields/1"
RESULT = "scicert-cuboid-transport-continuum-decision/1"
SPACE = ("x", "y", "z")
AXES = (*SPACE, "t")
FACES = tuple(f"{a}_{end}" for a in SPACE for end in ("min", "max"))
VELOCITY = rect.VELOCITY
DEGREE = 6
ZERO = Fraction(0)


def _poly(raw, unit, *, absent=None):
    require(type(raw) is list and len(raw) <= comb(DEGREE+4,4), "CUBOID_POLYNOMIAL")
    result = {}
    for term in raw:
        line._fields(term, ("powers", "coefficient", "unit"))
        p = term["powers"]
        require(type(p) is list and len(p) == 4 and all(type(n) is int and n >= 0 for n in p)
                and sum(p) <= DEGREE, "CUBOID_POLYNOMIAL_DEGREE")
        require(absent is None or p[absent] == 0, "CUBOID_TRACE_VARIABLE")
        dimension = tuple(a-sum(p[:3])*l-p[3]*t for a,l,t in zip(unit,line.LENGTH,ode.TIME,strict=True))
        require(unit_type(term["unit"]) == dimension, "CUBOID_COEFFICIENT_UNIT")
        coef = ode._q(term["coefficient"])
        require(coef != 0 and tuple(p) not in result, "CUBOID_POLYNOMIAL_TERM")
        result[tuple(p)] = coef
    return result


@dataclass
class Model:
    domain: tuple
    names: list
    units: list
    scales: list
    boxes: list
    diffusion: list
    reactions: list
    carrier: tuple


def _model(doc):
    line._fields(doc, ("format","geometry","x_interval","y_interval","z_interval","space_unit","space_datum",
                       "time_unit","time_datum","fields","reactions","velocity"))
    require(doc["format"] == MODEL and doc["geometry"] == "cartesian-cuboid" and type(doc["fields"]) is list
            and len(doc["fields"]) == 2, "CUBOID_MODEL")
    domain = tuple(ode._bounds(doc[a+"_interval"]) for a in SPACE)
    require(all(lo < hi for lo,hi in domain), "CUBOID_DOMAIN")
    diffusion, xfields = [], []
    for field in doc["fields"]:
        line._fields(field, ("name","unit","error_scale","domain","diffusivity"))
        values = field["diffusivity"]
        line._fields(values, SPACE)
        row = []
        for axis in SPACE:
            line._fields(values[axis], ("value","unit"))
            number = ode._q(values[axis]["value"])
            require(unit_type(values[axis]["unit"]) == line.DIFFUSIVITY and number > 0, "CUBOID_DIFFUSIVITY")
            row.append(number)
        diffusion.append(row)
        xfields.append({**field, "diffusivity": values["x"]})
    shared = {k:doc[k] for k in ("space_unit","space_datum","time_unit","time_datum","reactions")}
    _,names,units,scales,boxes,_,reactions = line._model({**shared, "format":line.MODEL,
                                                          "space_interval":doc["x_interval"], "fields":xfields})
    v = doc["velocity"]
    line._fields(v, ("unit", *SPACE))
    require(unit_type(v["unit"]) == VELOCITY, "CUBOID_VELOCITY_UNIT")
    carrier = tuple(_poly(v[a], VELOCITY) for a in SPACE)
    divergence = line._combine(*((1,rect._derivative(p,i)) for i,p in enumerate(carrier)))
    require(not divergence, "CUBOID_VELOCITY_DIVERGENCE")
    return Model(domain,names,units,scales,boxes,diffusion,reactions,carrier)


def _data(doc, model, model_id, horizon):
    line._fields(doc, ("format","model_digest","horizon","fields"))
    require(doc["format"] == DATA and doc["model_digest"] == model_id and ode._bounds(doc["horizon"]) == horizon
            and type(doc["fields"]) is list and len(doc["fields"]) == 2, "CUBOID_DATA_BINDING")
    result = []
    for row,name,unit in zip(doc["fields"],model.names,model.units,strict=True):
        line._fields(row, ("name","unit","initial",*FACES))
        require(row["name"] == name and unit_type(row["unit"]) == unit, "CUBOID_DATA_BINDING")
        initial = _poly(row["initial"],unit,absent=3)
        faces = [_poly(row[key],unit,absent=i//2) for i,key in enumerate(FACES)]
        for i,face in enumerate(faces):
            axis,end = divmod(i,2)
            require(rect._trace(initial,axis,model.domain[axis][end]) == rect._trace(face,3,horizon[0]),
                    "CUBOID_INITIAL_FACE")
        for i,j in combinations(range(6),2):
            a,e = divmod(i,2)
            b,f = divmod(j,2)
            if a != b:
                require(rect._trace(faces[i],b,model.domain[b][f]) == rect._trace(faces[j],a,model.domain[a][e]),
                        "CUBOID_BOUNDARY_EDGE")
        result.append((initial,faces))
    return result


def _tensor(raw, shape, prefix=()):
    if not shape:
        yield tuple(reversed(prefix)), raw
        return
    require(type(raw) is list and len(raw) == shape[0], "CUBOID_PATCH_INVENTORY")
    for i,part in enumerate(raw):
        yield from _tensor(part,shape[1:],(*prefix,i))


@dataclass
class Mesh:
    grids: tuple
    fields: dict

    def at(self, point):
        return self.fields[tuple(line._index(grid,at) for grid,at in zip(self.grids,point,strict=True))]


def _mesh(row, spec, limits, name, unit, budget):
    line._fields(row, ("name","unit",*AXES,"patches"))
    line._fields(spec, ("name",*AXES))
    require(row["name"] == spec["name"] == name and unit_type(row["unit"]) == unit
            and all(row[a] == spec[a] for a in AXES), "CUBOID_MESH_BINDING")
    grids = tuple(line._grid(spec[a],bounds) for a,bounds in zip(AXES,limits,strict=True))
    fields = {}
    for key,raw in _tensor(row["patches"], tuple(len(g)-1 for g in reversed(grids))):
        p = _poly(raw,unit)
        budget.tick(1+len(p))
        for axis,index in enumerate(key):
            if index:
                neighbor = fields[(*key[:axis],index-1,*key[axis+1:])]
                x = grids[axis][index]
                require(rect._trace(p,axis,x) == rect._trace(neighbor,axis,x), "CUBOID_INTERFACE_VALUE")
                if axis != 3:
                    require(rect._trace(rect._derivative(p,axis),axis,x) == rect._trace(rect._derivative(neighbor,axis),axis,x),
                            "CUBOID_INTERFACE_NORMAL_DERIVATIVE")
        fields[key] = p
    return Mesh(grids,fields)


def _target(raw, model, horizon):
    line._fields(raw, ("field","operation","space","time","unit","maximum_absolute_error"))
    op = raw["operation"]
    require(raw["field"] in model.names and op in ("point","volume_mean","volume_time_mean"), "CUBOID_TARGET")
    selected = model.names.index(raw["field"])
    require(unit_type(raw["unit"]) == model.units[selected], "CUBOID_TARGET_UNIT")
    space = ode._vector(raw["space"],3 if op == "point" else 6)
    t = ode._bounds(raw["time"]) if op == "volume_time_mean" else (ode._q(raw["time"]),)*2
    tol = ode._q(raw["maximum_absolute_error"])
    require(horizon[0] <= t[0] <= t[1] <= horizon[1] and (op != "volume_time_mean" or t[0] < t[1]) and tol >= 0,
            "CUBOID_TARGET")
    if op == "point":
        require(all(lo <= x <= hi for x,(lo,hi) in zip(space,model.domain,strict=True)), "CUBOID_TARGET")
    else:
        require(all(lo <= a < b <= hi for a,b,(lo,hi) in zip(space[::2],space[1::2],model.domain,strict=True)),
                "CUBOID_TARGET")
    return selected,space,t,tol


def _value(mesh, space, time, budget):
    if len(space) == 3:
        xyz_t = (*space,time[0])
        return budget.fraction(sum((coef*prod(x**n for x,n in zip(xyz_t,p,strict=True))
                                    for p,coef in mesh.at(xyz_t).items()), ZERO))
    region = tuple(zip(space[::2],space[1::2],strict=True))
    averaging_time = time[0] != time[1]
    selected_time_index = line._index(mesh.grids[3],time[0])
    total = ZERO
    for key,p in mesh.fields.items():
        if not averaging_time and key[3] != selected_time_index:
            continue
        bounds = tuple((max(grid[i],lo),min(grid[i+1],hi)) for grid,i,(lo,hi)
                       in zip(mesh.grids,key,(*region,time),strict=True))
        if any(lo >= hi for lo,hi in (bounds if averaging_time else bounds[:3])):
            continue
        total = budget.fraction(total+rect._integral(p,bounds,budget,fixed={} if averaging_time else {3:time[0]}))
    volume = prod(hi-lo for lo,hi in region)
    return budget.fraction(total/(volume*(time[1]-time[0] if averaging_time else 1)))


def _magnitude(poly, cell, budget):
    return max(map(abs,rect._bernstein(poly,cell,budget)))


def _defect(law, fields, selected, model, budget):
    reaction = {}
    for powers,coef in law.items():
        term = {(0,0,0,0):coef}
        for degree,field in zip(powers,fields,strict=True):
            for _ in range(degree):
                term = _polynomial_multiply(term,field,budget)
        reaction = line._combine((1,reaction),(1,term))
    field = fields[selected]
    flux = [line._combine((1,_polynomial_multiply(speed,field,budget)),(-k,rect._derivative(field,a)))
            for a,(speed,k) in enumerate(zip(model.carrier,model.diffusion[selected],strict=True))]
    residual = line._combine((1,rect._derivative(field,3)),(-1,reaction),
                             *((1,rect._derivative(f,a)) for a,f in enumerate(flux)))
    return reaction,flux,residual


def _inventory(balance, field, reaction, flux, residual, cell, domain, budget):
    for key,t in zip(("initial","final"),cell[3],strict=True):
        balance[key] += rect._integral(field,cell,budget,fixed={3:t})
    for i,key in enumerate(FACES):
        axis,end = divmod(i,2)
        x = domain[axis][end]
        if cell[axis][end] == x:
            balance[key] += (1 if end else -1)*rect._integral(flux[axis],cell,budget,fixed={axis:x})
    balance["production"] += rect._integral(reaction,cell,budget)
    balance["residual"] += rect._integral(residual,cell,budget)


def _balance(b, unit):
    change = b["final"]-b["initial"]
    outward = sum(b[f] for f in FACES)
    require(change+outward-b["production"] == b["residual"], "CUBOID_RECONSTRUCTION_FLUX_BALANCE")
    return {"initial_integral":format_q(b["initial"]), "final_integral":format_q(b["final"]),
            "inventory_change":format_q(change), "outward_flux_by_face":{f:format_q(b[f]) for f in FACES},
            "net_outward_flux":format_q(outward), "integrated_production":format_q(b["production"]),
            "integrated_equation_defect":format_q(b["residual"]),
            "balance_dimension":list(unit_type([u+3*l for u,l in zip(unit,line.LENGTH,strict=True)]))}


def _initial_error(mesh, initial, horizon, budget):
    value = ZERO
    for key,p in mesh.fields.items():
        if key[3] == 0:
            defect = line._combine((1,rect._trace(p,3,horizon[0])),(-1,initial))
            cell = tuple(g[i:i+2] for g,i in zip(mesh.grids[:3],key[:3],strict=True)) + ((horizon[0],horizon[0]),)
            value = max(value,_magnitude(defect,cell,budget))
    return value


def _stage(axes, trange, model, meshes, data, budget):
    boundary = [[ZERO]*6 for _ in meshes]
    defects = [ZERO]*len(meshes)
    ranges = [None]*len(meshes)
    balances = [dict.fromkeys(("initial","final","production","residual",*FACES),ZERO) for _ in meshes]
    spans = [tuple(zip(axis,axis[1:])) for axis in axes]
    for spatial in product(*spans):
        budget.tick()
        cell = (*spatial,trange)
        lower = tuple(b[0] for b in cell)
        polys = [mesh.at(lower) for mesh in meshes]
        for n,p in enumerate(polys):
            for i in range(6):
                a,side = divmod(i,2)
                at = model.domain[a][side]
                if cell[a][side] == at:
                    diff = line._combine((1,rect._trace(p,a,at)),(-1,data[n][1][i]))
                    boundary[n][i] = max(boundary[n][i],_magnitude(diff,cell,budget))
            reaction,flux,residual = _defect(model.reactions[n],polys,n,model,budget)
            defects[n] = max(defects[n],_magnitude(residual,cell,budget))
            lo,hi = rect._bernstein(p,cell,budget)
            ranges[n] = (lo,hi) if ranges[n] is None else (min(ranges[n][0],lo),max(ranges[n][1],hi))
            _inventory(balances[n],p,reaction,flux,residual,cell,model.domain,budget)
    return boundary,defects,ranges,balances


def verify_cuboid_coupling(model: bytes, trajectory: bytes, *, data: bytes, request: bytes, expected_request_digest: str):
    """Bound a point, regional volume mean or volume-time mean over the adopted four-dimensional domain."""
    require(all(type(raw) is bytes for raw in (model,trajectory,data,request))
            and raw_digest(request) == expected_request_digest, "CUBOID_REQUEST_BINDING")
    m,w,b,q = (decode(raw,line.LIMITS) for raw in (model,trajectory,data,request))
    model_id,data_id = raw_digest(model),raw_digest(data)
    line._fields(q, ("format","model_digest","data_digest","horizon","grids","target"))
    line._fields(w, ("format","model_digest","data_digest","request_digest","fields"))
    require(q["format"] == REQUEST and q["model_digest"] == model_id and q["data_digest"] == data_id
            and w["format"] == TRAJECTORY and w["model_digest"] == model_id and w["data_digest"] == data_id
            and w["request_digest"] == expected_request_digest, "CUBOID_ORIGINALS")
    physics = _model(m)
    horizon = ode._bounds(q["horizon"])
    require(horizon[0] < horizon[1], "CUBOID_HORIZON")
    traces = _data(b,physics,model_id,horizon)
    require(type(w["fields"]) is list and type(q["grids"]) is list and len(w["fields"]) == len(q["grids"]) == 2,
            "CUBOID_MESH_BINDING")
    budget = Budget(line.LIMITS)
    meshes = [_mesh(field,grid,(*physics.domain,horizon),name,unit,budget) for field,grid,name,unit in
              zip(w["fields"],q["grids"],physics.names,physics.units,strict=True)]
    selected,space,time,tol = _target(q["target"],physics,horizon)
    axes = [sorted(set(meshes[0].grids[i]) | set(meshes[1].grids[i]) | (set(time) if i == 3 else set())) for i in range(4)]
    initial = [_initial_error(mesh,init,horizon,budget) for mesh,(init,_) in zip(meshes,traces,strict=True)]
    scales = physics.scales
    error = max(e/s for e,s in zip(initial,scales,strict=True))
    target_error = error if time[0] == horizon[0] else None
    time_integral = ZERO
    mu = ode._logarithmic_norm(physics.reactions,physics.boxes,scales)
    growth = max(mu,ZERO)
    report = {"format":RESULT, "model_digest":model_id, "data_digest":data_id, "request_digest":expected_request_digest,
              "trajectory_digest":raw_digest(trajectory), "field_order":physics.names, "quantity":None, "tolerance_met":None,
              "spatial_scope":"three-dimensional-cartesian-cuboid", "transport_form":"divergence-of-total-flux",
              "divergence_free_velocity_verified":True, "boundary_condition":"prescribed-dirichlet-on-all-six-faces",
              "inventory_balance_scope":"candidate reconstruction", "space_datum":m["space_datum"], "time_datum":m["time_datum"],
              "space_unit":"m", "time_unit":"s", "horizon":q["horizon"], **{k+"_interval":m[k+"_interval"] for k in SPACE},
              "field_units":{name:list(u) for name,u in zip(physics.names,physics.units,strict=True)},
              "pde_defect_units":{name:list(unit_type([axis-t for axis,t in zip(u,ode.TIME,strict=True)]))
                                  for name,u in zip(physics.names,physics.units,strict=True)},
              "initial_defect_by_field":list(map(format_q,initial)), "weighted_reaction_logarithmic_norm_upper_per_second":format_q(mu),
              "continuum_enclosure_established":False, "native_proof_established":False, "solver_execution_established":False,
              "empirical_qualification_established":False, "stages":[]}
    for t0,t1 in zip(axes[3],axes[3][1:]):
        boundary,defects,ranges,balances = _stage(axes[:3],(t0,t1),physics,meshes,traces,budget)
        incoming = max(error,*(max(face)/s for face,s in zip(boundary,scales,strict=True)))
        forcing = max(d/s for d,s in zip(defects,scales,strict=True))
        exponent = growth*(t1-t0)
        interval = list(map(format_q,(t0,t1)))
        if exponent >= 18 and (incoming or forcing):
            return {**report, "status":"INCONCLUSIVE_STABILITY_BOUND", "first_unverified_interval":interval}
        if exponent and (incoming or forcing):
            factor = _exp_upper(exponent,16)
            error = ode._outward(incoming*factor+forcing*(factor-1)/growth)
        else:
            error = ode._outward(incoming+(t1-t0)*forcing)
        tubes = [(lo-s*error,hi+s*error) for (lo,hi),s in zip(ranges,scales,strict=True)]
        inside = all(lo < a and b < hi for (lo,hi),(a,b) in zip(physics.boxes,tubes,strict=True))
        report["stages"].append({"interval":interval, "spatial_cells":prod(len(axis)-1 for axis in axes[:3]),
                                 "pde_defect_by_field":list(map(format_q,defects)),
                                 "dirichlet_defect_by_field_face":[dict(zip(FACES,map(format_q,f))) for f in boundary],
                                 "weighted_sup_error_upper":format_q(error), "field_tubes":[list(map(format_q,t)) for t in tubes],
                                 "strictly_inside_adopted_box":inside, "reconstruction_balances":{
                                     name:_balance(b,u) for name,b,u in zip(physics.names,balances,physics.units,strict=True)}})
        if not inside:
            return {**report, "status":"INCONCLUSIVE_DOMAIN", "first_unverified_interval":interval}
        if time[0] != time[1]:
            time_integral = budget.fraction(time_integral+max(ZERO,min(time[1],t1)-max(time[0],t0))*error)
        elif t1 == time[0]:
            target_error = error
    if time[0] != time[1]:
        duration = time[1]-time[0]
        target_error = time_integral/duration
        volume = prod(b-a for a,b in zip(space[::2],space[1::2],strict=True))
        report.update(window_duration=format_q(duration), volume_time_measure_m3_s=format_q(volume*duration),
                      integrated_field_error_upper=format_q(time_integral*scales[selected]))
    center = _value(meshes[selected],space,time,budget)
    radius = budget.fraction(target_error*scales[selected])
    return {**report, "status":"ENCLOSURE_WITHIN_TOLERANCE" if radius <= tol else "ENCLOSURE_TOO_WIDE",
            "continuum_enclosure_established":True, "tolerance_met":radius <= tol, "quantity":{
                **q["target"], "candidate":format_q(center), "absolute_error_upper":format_q(radius),
                "lower":format_q(center-radius), "upper":format_q(center+radius)}}
