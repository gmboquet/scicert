"""Exact a posteriori sup-norm enclosures for a semilinear parabolic system on a rectangle.

For each field the diffusion is diagonal, spatially constant and strictly
positive in both axes. At a signed componentwise maximum it cannot increase
the weighted error. The one-sided reaction Lipschitz bound and the propagated
Dirichlet/defect barrier therefore apply as in spatial_coupling. Matching
normal derivative traces exclude surface measures from the diagonal diffusion
operator. A tube strictly inside the adopted state box gives the continuation
argument for the mild solution. No inference is made about measured fields.

For the transport profile a globally polynomial divergence-free carrier moves
each field. Its conservative divergence equals the directional derivative on
the error, which vanishes at an interior signed extremum. Across an internal
face the carrier and field have continuous traces. Together with the matched
normal derivative this gives continuity of total normal flux. Full Dirichlet
data bound the error on inflow and outflow faces of the parabolic system.
"""
from fractions import Fraction
from itertools import product

from scicert.core.budget import Budget
from scicert.core.codec import decode,raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from . import nonlinear_coupling as ode
from . import spatial_coupling as line
from .dynamics_certificates import _exp_upper
from .fem_refinement_family import _polynomial_multiply
from .polynomial_bounds import bernstein_bounds as _bernstein
from .rational import format_q

MODEL = 'scicert-rectangular-reaction-diffusion/1'
TRANSPORT_MODEL = 'scicert-rectangular-advection-reaction-diffusion/2'
VELOCITY = (1,0,-1,0,0,0,0)
DATA = 'scicert-rectangular-dirichlet-data/1'
TRAJECTORY = 'scicert-rectangular-polynomial-fields/1'
REQUEST = 'scicert-rectangular-enclosure-request/1'
RESULT = 'scicert-rectangular-continuum-decision/1'
FACES = ('x_min','x_max','y_min','y_max')
ORIGIN = (0,0,0)
ZERO = Fraction(0)


def _model(doc):
    transport = type(doc) is dict and doc.get('format') == TRANSPORT_MODEL
    schema = {'format','x_interval','y_interval','geometry','space_unit','space_datum','time_unit','time_datum','fields','reactions'}
    line._fields(doc, schema | ({'velocity'} if transport else set()))
    require(doc['format'] in (MODEL, TRANSPORT_MODEL) and doc['geometry'] == 'cartesian-rectangle' and
            type(doc['fields']) is list and len(doc['fields']) == 2, 'RECTANGULAR_MODEL')
    yrange = ode._bounds(doc['y_interval'])
    require(yrange[0] < yrange[1], 'RECTANGULAR_DOMAIN')
    # Use the same unit-checked two-state polynomial and state box as the 1D
    # verifier; x diffusivity has exactly the existing field semantics.
    fields, ky = [], []
    for f in doc['fields']:
        line._fields(f, ('name','unit','error_scale','domain','diffusivity'))
        diffusion = f['diffusivity']
        line._fields(diffusion, ('x','y'))
        line._fields(diffusion['y'], ('unit','value'))
        value = ode._q(diffusion['y']['value'])
        require(value > 0 and unit_type(diffusion['y']['unit']) == line.DIFFUSIVITY, 'RECTANGULAR_DIFFUSIVITY')
        fields.append({**f,'diffusivity':diffusion['x']})
        ky.append(value)
    shared = {k:doc[k] for k in ('space_unit','space_datum','time_unit','time_datum','reactions')}
    x,names,units,scales,boxes,kx,reactions = line._model({**shared,'format':line.MODEL,'space_interval':doc['x_interval'],'fields':fields})
    velocity = None
    if transport:
        line._fields(doc['velocity'], ('unit','x','y'))
        require(unit_type(doc['velocity']['unit']) == VELOCITY, 'RECTANGULAR_VELOCITY_UNIT')
        velocity = [_poly(doc['velocity'][k],VELOCITY) for k in ('x','y')]
        divergence = line._combine((1,_derivative(velocity[0],0)),(1,_derivative(velocity[1],1)))
        require(not divergence, 'RECTANGULAR_VELOCITY_DIVERGENCE')
    return (x,yrange),names,units,scales,boxes,list(zip(kx,ky)),reactions,velocity


def _poly(raw, unit, *, absent=None):
    require(type(raw) is list and len(raw) <= 35, 'RECTANGULAR_POLYNOMIAL')
    result = {}
    for term in raw:
        line._fields(term, ('powers','coefficient','unit'))
        p = term['powers']
        require(type(p) is list and len(p) == 3 and all(type(k) is int and k >= 0 for k in p) and sum(p) <= 4,
                'RECTANGULAR_POLYNOMIAL_DEGREE')
        require(absent is None or p[absent] == 0, 'RECTANGULAR_TRACE_VARIABLE')
        expected = tuple(a-(p[0]+p[1])*l-p[2]*t for a,l,t in zip(unit,line.LENGTH,ode.TIME,strict=True))
        require(unit_type(term['unit']) == expected, 'RECTANGULAR_COEFFICIENT_UNIT')
        v = ode._q(term['coefficient'])
        require(v and tuple(p) not in result, 'RECTANGULAR_POLYNOMIAL_TERM')
        result[tuple(p)] = v
    return result


def _trace(poly, axis, at):
    result = {}
    for p,v in poly.items():
        key = (*p[:axis],0,*p[axis+1:])
        result[key] = result.get(key,ZERO) + v*at**p[axis]
    return {k:v for k,v in result.items() if v}


def _derivative(poly, axis):
    return {(*p[:axis],p[axis]-1,*p[axis+1:]): v*p[axis] for p,v in poly.items() if p[axis]}


def _reaction_terms(reaction, coordinates, budget):
    lift = {}
    for powers,coefficient in reaction.items():
        term = {ORIGIN:coefficient}
        for degree,coord in zip(powers,coordinates,strict=True):
            for _ in range(degree):
                term = _polynomial_multiply(term,coord,budget)
        lift = line._combine((1,lift),(1,term))
    return lift


def _integral(poly, cell, budget, *, fixed=None):
    """Exact integral over a physical box or a face, evaluating each fixed axis at its coordinate."""
    fixed = fixed or {}
    result = ZERO
    for powers,coefficient in poly.items():
        term = coefficient
        for axis,(degree,(lo,hi)) in enumerate(zip(powers,cell,strict=True)):
            factor = fixed[axis]**degree if axis in fixed else (hi**(degree+1)-lo**(degree+1))/(degree+1)
            term = budget.fraction(term*factor)
        result = budget.fraction(result+term)
    return result


def _accumulate_balance(balance, field, flux, reaction, residual, cell, domain, budget):
    for label,t in zip(('initial','final'),cell[2],strict=True):
        balance[label] += _integral(field,cell,budget,fixed={2:t})
    for face in range(4):
        axis,end = divmod(face,2)
        coordinate = domain[axis][end]
        if cell[axis][end] == coordinate:
            sign = 1 if end else -1
            balance[FACES[face]] += sign*_integral(flux[axis],cell,budget,fixed={axis:coordinate})
    balance['production'] += _integral(reaction,cell,budget)
    balance['residual'] += _integral(residual,cell,budget)


def _balance_report(balance, unit):
    change = balance['final']-balance['initial']
    outward = sum(balance[key] for key in FACES)
    defect = change+outward-balance['production']
    require(defect == balance['residual'], 'RECTANGULAR_RECONSTRUCTION_FLUX_BALANCE')
    return {'initial_integral':format_q(balance['initial']), 'final_integral':format_q(balance['final']),
            'inventory_change':format_q(change), 'outward_flux_by_face':{k:format_q(balance[k]) for k in FACES},
            'net_outward_flux':format_q(outward), 'integrated_production':format_q(balance['production']),
            'integrated_equation_defect':format_q(defect), 'balance_dimension':[u+2*l for u,l in zip(unit,line.LENGTH)]}


def _data(doc, model_id, horizon, domain, names, units):
    line._fields(doc, ('format','model_digest','horizon','fields'))
    require(doc['format'] == DATA and doc['model_digest'] == model_id and ode._bounds(doc['horizon']) == horizon and
            type(doc['fields']) is list and len(doc['fields']) == 2, 'RECTANGULAR_DATA_BINDING')
    result = []
    for d,name,unit in zip(doc['fields'],names,units,strict=True):
        line._fields(d, ('name','unit','initial',*FACES))
        require(d['name'] == name and unit_type(d['unit']) == unit, 'RECTANGULAR_DATA_BINDING')
        initial = _poly(d['initial'],unit,absent=2)
        faces = [_poly(d[label],unit,absent=i//2) for i,label in enumerate(FACES)]
        for i,face in enumerate(faces):
            axis,side = divmod(i,2)
            require(_trace(initial,axis,domain[axis][side]) == _trace(face,2,horizon[0]), 'RECTANGULAR_INITIAL_BOUNDARY')
        for i,j in product(range(2),repeat=2):
            require(_trace(faces[i],1,domain[1][j]) == _trace(faces[2+j],0,domain[0][i]), 'RECTANGULAR_BOUNDARY_CORNER')
        result.append((initial,faces))
    return result


def _mesh(candidate, requested, domain,horizon,names,units):
    require(type(candidate) is list and len(candidate) == 2 and type(requested) is list and len(requested) == 2,'RECTANGULAR_MESH')
    meshes = []
    for row,spec,name,unit in zip(candidate,requested,names,units,strict=True):
        line._fields(row, ('name','unit','x','y','t','patches'))
        line._fields(spec, ('name','x','y','t'))
        require(row['name'] == spec['name'] == name and unit_type(row['unit']) == unit and
                all(row[k] == spec[k] for k in ('x','y','t')), 'RECTANGULAR_MESH_BINDING')
        grids = [line._grid(spec[k],r) for k,r in zip(('x','y','t'),(*domain,horizon),strict=True)]
        nx,ny,nt = (len(g)-1 for g in grids)
        patches = row['patches']
        require(type(patches) is list and len(patches) == nt and all(type(slab) is list and len(slab) == ny and
                all(type(strip) is list and len(strip) == nx for strip in slab) for slab in patches),'RECTANGULAR_PATCH_INVENTORY')
        field = {}
        for k,j,i in product(range(nt),range(ny),range(nx)):
            here = (i,j,k)
            p = _poly(patches[k][j][i],unit)
            for axis,index in enumerate(here):
                if not index:
                    continue
                other = field[(*here[:axis],index-1,*here[axis+1:])]
                cut = grids[axis][index]
                require(_trace(p,axis,cut) == _trace(other,axis,cut), 'RECTANGULAR_INTERFACE_VALUE')
                if axis != 2:
                    require(_trace(_derivative(p,axis),axis,cut) == _trace(_derivative(other,axis),axis,cut),
                            'RECTANGULAR_INTERFACE_NORMAL_DERIVATIVE')
            field[here] = p
        meshes.append((grids,field))
    return meshes


def _functional(mesh, space, time):
    (xs,ys,ts),field = mesh
    if len(space) == 2:
        x,y = space
        p = field[line._index(xs,x),line._index(ys,y),line._index(ts,time)]
        return sum((v*x**i*y**j*time**l for (i,j,l),v in p.items()), ZERO)
    x0,x1,y0,y1 = space
    total = ZERO
    # Integrate each contributing reconstruction in physical coordinates.
    window = isinstance(time,tuple)
    slabs = range(len(ts)-1) if window else [line._index(ts,time)]
    for i,j,k in product(range(len(xs)-1),range(len(ys)-1),slabs):
        a,b,c,d = max(x0,xs[i]),min(x1,xs[i+1]),max(y0,ys[j]),min(y1,ys[j+1])
        if a >= b or c >= d:
            continue
        if window:
            z,w = max(time[0],ts[k]),min(time[1],ts[k+1])
            if z >= w:
                continue
        for (m,n,l),v in field[i,j,k].items():
            t_factor = (w**(l+1)-z**(l+1))/(l+1) if window else time**l
            total += v*t_factor*(b**(m+1)-a**(m+1))/(m+1)*(d**(n+1)-c**(n+1))/(n+1)
    return total/((x1-x0)*(y1-y0)*(time[1]-time[0] if window else 1))


def verify_rectangular_coupling(model: bytes, trajectory: bytes, *, data: bytes, request: bytes, expected_request_digest: str):
    """Enclose an independently requested point or area-mean functional at a selected physical time."""
    require(all(type(raw) is bytes for raw in (model,trajectory,data,request)) and
            raw_digest(request) == expected_request_digest,'RECTANGULAR_REQUEST_BINDING')
    m,w,bc,q = (decode(raw,line.LIMITS) for raw in (model,trajectory,data,request))
    model_id,data_id = raw_digest(model),raw_digest(data)
    domain,names,units,scales,boxes,diffusion,reactions,velocity = _model(m)
    line._fields(q, ('format','model_digest','data_digest','horizon','grids','target'))
    line._fields(w, ('format','model_digest','data_digest','request_digest','fields'))
    require(q['format'] == REQUEST and q['model_digest'] == model_id and q['data_digest'] == data_id and
            w['format'] == TRAJECTORY and w['model_digest'] == model_id and w['data_digest'] == data_id and
            w['request_digest'] == expected_request_digest, 'RECTANGULAR_ORIGINALS')
    horizon = ode._bounds(q['horizon'])
    require(horizon[0] < horizon[1], 'RECTANGULAR_HORIZON')
    traces = _data(bc,model_id,horizon,domain,names,units)
    meshes = _mesh(w['fields'],q['grids'],domain,horizon,names,units)
    a = q['target']
    line._fields(a, ('field','operation','space','time','unit','maximum_absolute_error'))
    require(a['field'] in names and a['operation'] in ('point','area_mean','area_time_mean'),'RECTANGULAR_TARGET')
    selected = names.index(a['field'])
    require(unit_type(a['unit']) == units[selected], 'RECTANGULAR_TARGET_UNIT')
    window = a['operation'] == 'area_time_mean'
    time = ode._bounds(a['time']) if window else ode._q(a['time'])
    endpoints = time if window else (time,)
    tol = ode._q(a['maximum_absolute_error'])
    require(horizon[0] <= endpoints[0] <= endpoints[-1] <= horizon[1] and tol >= 0 and
            (not window or endpoints[0] < endpoints[1]),'RECTANGULAR_TARGET')
    space = ode._vector(a['space'],2 if a['operation'] == 'point' else 4)
    xr,yr = domain
    if len(space) == 2:
        require(xr[0] <= space[0] <= xr[1] and yr[0] <= space[1] <= yr[1], 'RECTANGULAR_TARGET')
    else:
        require(xr[0] <= space[0] < space[1] <= xr[1] and yr[0] <= space[2] < space[3] <= yr[1], 'RECTANGULAR_TARGET')
    axes = [sorted(set(meshes[0][0][i]) | set(meshes[1][0][i]) | (set(endpoints) if i==2 else set())) for i in range(3)]
    xs,ys,ts = axes
    require((len(xs)-1)*(len(ys)-1)*(len(ts)-1) <= 512,'RECTANGULAR_COMMON_MESH_LIMIT')
    budget = Budget(line.LIMITS)
    def magnitude(poly, cell):
        return max(map(abs,_bernstein(poly,cell,budget)))
    initial = [ZERO,ZERO]
    for n,(grids,field) in enumerate(meshes):
        for i,j in product(range(len(grids[0])-1),range(len(grids[1])-1)):
            diff = line._combine((1,_trace(field[i,j,0],2,horizon[0])),(-1,traces[n][0]))
            initial[n] = max(initial[n],magnitude(diff,(grids[0][i:i+2],grids[1][j:j+2],(0,0))))
    error = max(e/s for e,s in zip(initial,scales))
    target_error = error if time == horizon[0] else None
    integrated_error = ZERO
    mu = ode._logarithmic_norm(reactions,boxes,scales)
    growth = max(mu,ZERO)
    report = {'format':RESULT,'model_digest':model_id,'data_digest':data_id,'request_digest':expected_request_digest,
              'trajectory_digest':raw_digest(trajectory),'status':'OPEN','quantity':None,'tolerance_met':None,
              'continuum_enclosure_established':False,'spatial_scope':'two-dimensional-cartesian-rectangle',
              'space_datum':m['space_datum'],'time_datum':m['time_datum'],'horizon':q['horizon'],
              'x_interval':m['x_interval'],'y_interval':m['y_interval'],'field_order':names,
              'weighted_reaction_logarithmic_norm_upper_per_second':format_q(mu),'initial_defect_by_field':list(map(format_q,initial)),
              'stages':[],'native_proof_established':False,'solver_execution_established':False,'empirical_qualification_established':False}
    if velocity is not None:
        report.update(format='scicert-rectangular-transport-continuum-decision/2',
                      divergence_free_velocity_verified=True, transport_form='divergence-of-total-flux',
                      inventory_balance_scope='candidate field with signed outward boundary flux, production and residual')
    for t0,t1 in zip(ts,ts[1:]):
        boundary,defects,ranges = [[ZERO]*4 for _ in names],[ZERO,ZERO],[[],[]]
        balances = [dict.fromkeys(('initial','final','production','residual',*FACES),ZERO) for _ in names] if velocity is not None else None
        for i,j in product(range(len(xs)-1),range(len(ys)-1)):
            cell = (xs[i:i+2],ys[j:j+2],(t0,t1))
            polynomials = [field[tuple(line._index(g,lo) for g,lo in zip(grids,(xs[i],ys[j],t0)))] for grids,field in meshes]
            for n,p in enumerate(polynomials):
                for side in range(4):
                    axis,end = divmod(side,2)
                    at = domain[axis][end]
                    if cell[axis][end] == at:
                        diff = line._combine((1,_trace(p,axis,at)),(-1,traces[n][1][side]))
                        boundary[n][side] = max(boundary[n][side],magnitude(diff,cell))
                reaction = _reaction_terms(reactions[n],polynomials,budget)
                flux = [line._combine((-d,_derivative(p,axis))) for axis,d in enumerate(diffusion[n])]
                if velocity is not None:
                    flux = [line._combine((1,f),(1,_polynomial_multiply(speed,p,budget))) for f,speed in zip(flux,velocity)]
                residual = line._combine((1,_derivative(p,2)), (1,_derivative(flux[0],0)),
                                         (1,_derivative(flux[1],1)), (-1,reaction))
                if balances is not None:
                    _accumulate_balance(balances[n],p,flux,reaction,residual,cell,domain,budget)
                defects[n] = max(defects[n],magnitude(residual,cell))
                ranges[n].append(_bernstein(p,cell,budget))
        incoming = max(error,*(max(b)/s for b,s in zip(boundary,scales)))
        forcing = max(d/s for d,s in zip(defects,scales))
        exponent = growth*(t1-t0)
        if exponent >= 18 and (incoming or forcing):
            return {**report,'status':'INCONCLUSIVE_STABILITY_BOUND','first_unverified_interval':list(map(format_q,(t0,t1)))}
        if exponent and (incoming or forcing):
            factor = _exp_upper(exponent,16)
            error = ode._outward(incoming*factor+forcing*(factor-1)/growth)
        else:
            error = ode._outward(incoming+(t1-t0)*forcing)
        tubes = [(min(lo for lo,_ in r)-s*error,max(hi for _,hi in r)+s*error) for r,s in zip(ranges,scales)]
        inside = all(lo < a and b < hi for (lo,hi),(a,b) in zip(boxes,tubes))
        report['stages'].append({'interval':list(map(format_q,(t0,t1))),'spatial_cells':(len(xs)-1)*(len(ys)-1),
                                 'dirichlet_defect_by_field_face':[dict(zip(FACES,map(format_q,b))) for b in boundary],
                                 'pde_defect_by_field':list(map(format_q,defects)), 'weighted_sup_error_upper':format_q(error),
                                 'field_tubes':[list(map(format_q,t)) for t in tubes], 'strictly_inside_adopted_box':inside})
        if balances is not None:
            report['stages'][-1]['reconstruction_balances'] = {
                name:_balance_report(b,u) for name,b,u in zip(names,balances,units,strict=True)}
        if not inside:
            return {**report,'status':'INCONCLUSIVE_DOMAIN','first_unverified_interval':list(map(format_q,(t0,t1)))}
        if window:
            # The stage radius bounds the whole slab. No independence or
            # cancellation of discretization error across slabs is assumed.
            duration = max(ZERO, min(t1,time[1])-max(t0,time[0]))
            integrated_error = budget.fraction(integrated_error + duration*error)
        elif t1 == time:
            target_error = error
    if window:
        duration = time[1]-time[0]
        target_error = integrated_error/duration
        report.update(window_duration=format_q(duration),
                      area_time_volume_m2_s=format_q(duration*(space[1]-space[0])*(space[3]-space[2])),
                      integrated_field_error_upper=format_q(integrated_error*scales[selected]))
    center = budget.fraction(_functional(meshes[selected],space,time))
    radius = budget.fraction(scales[selected]*target_error)
    return {**report,'status':'ENCLOSURE_WITHIN_TOLERANCE' if radius <= tol else 'ENCLOSURE_TOO_WIDE',
            'continuum_enclosure_established':True,'tolerance_met':radius <= tol,
            'quantity':{**q['target'],'candidate':format_q(center),'absolute_error_upper':format_q(radius),
                        'lower':format_q(center-radius),'upper':format_q(center+radius)}}
