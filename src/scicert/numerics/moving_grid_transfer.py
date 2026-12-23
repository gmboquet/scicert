"""Conservative spacetime remap between moving Cartesian finite-volume partitions.

Coordinates are Eulerian metres on two orthogonal axes and seconds on the
registered clock. Topology is fixed; every face position is affine between
supplied snapshots. After partitioning at every crossing, each intersection
length is affine, so its area is quadratic and its time integral is exact.
This is a change of support for a common time window, not time evolution.
"""
from bisect import bisect_right
from fractions import Fraction
from itertools import product
from collections.abc import Mapping

from scicert.core.budget import Budget
from scicert.core.codec import decode,raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.evidence import vector_observations as schema
from .rational import format_q
from .conservative_remap import assess_overlap

REQUEST = 'scicert-moving-grid-transfer-request/1'
GRID = 'scicert-moving-cartesian-grid/1'
FIELD = 'scicert-moving-grid-field/1'
CANDIDATE = 'scicert-moving-grid-transfer-output/1'
RESULT = 'scicert-moving-grid-transfer-result/1'
TIME_MEANING = 'eulerian-common-time-window'
INTENSIVE = 'space-time-mean-intensity'
EXTENSIVE = 'time-mean-extensive-amount'
ZERO = Fraction(0)
ONE = Fraction(1)


def _partition(raw):
    schema._fields(raw,('format','frame','axes','time_datum','space_unit','time_unit','motion','times','x_edges','y_edges','cells'),
                   'MOVING_GRID_PARTITION')
    require(raw['format']==GRID and raw['motion']=='piecewise-affine-cartesian-edges' and raw['space_unit']=='m' and raw['time_unit']=='s',
            'MOVING_GRID_GEOMETRY')
    schema._digest(raw['frame']); schema._digest(raw['time_datum'])
    axes=raw['axes']
    require(type(axes) is list and len(axes)==2,'MOVING_GRID_AXES')
    for label in axes: schema._label(label)
    require(axes[0]!=axes[1],'MOVING_GRID_AXES')
    require(type(raw['times']) is list and 2<=len(raw['times'])<=32,'MOVING_GRID_KNOTS')
    times=list(map(schema._number,raw['times']))
    require(all(a<b for a,b in zip(times,times[1:])),'MOVING_GRID_KNOTS')
    edges=[]
    for key in ('x_edges','y_edges'):
        snapshots=raw[key]
        require(type(snapshots) is list and len(snapshots)==len(times) and type(snapshots[0]) is list and
                2<=len(snapshots[0])<=17,'MOVING_GRID_EDGES')
        axis=[]
        for row in snapshots:
            require(type(row) is list and len(row)==len(snapshots[0]),'MOVING_GRID_TOPOLOGY')
            points=list(map(schema._number,row))
            require(all(a<b for a,b in zip(points,points[1:])),'MOVING_GRID_FOLDED_CELL')
            axis.append(points)
        edges.append(axis)
    nx,ny=(len(rows[0])-1 for rows in edges)
    cells=raw['cells']
    require(nx*ny<=64 and type(cells) is list and len(cells)==ny and all(type(row) is list and len(row)==nx for row in cells),
            'MOVING_GRID_CELL_INVENTORY')
    ids=[name for row in cells for name in row]
    for name in ids: schema._label(name)
    require(len(set(ids))==len(ids),'MOVING_GRID_DUPLICATE_CELL')
    return times,edges,cells,ids


def _edges_at(times,axes,t):
    i=min(bisect_right(times,t)-1,len(times)-2)
    u=(t-times[i])/(times[i+1]-times[i])
    return [[a+(b-a)*u for a,b in zip(axis[i],axis[i+1],strict=True)] for axis in axes]


def _mix(a,b,u):
    return [x+(y-x)*u for x,y in zip(a,b,strict=True)]


def _segments(a,b):
    """Merge two ordered interval partitions; each positive interval belongs to exactly one cell on each side."""
    i=j=0
    while i<len(a)-1 and j<len(b)-1:
        width=min(a[i+1],b[j+1])-max(a[i],b[j])
        if width>0:
            yield i,j
        x,y=a[i+1],b[j+1]
        if x<=y: i+=1
        if y<=x: j+=1


def _crossing_parameters(a0,a1,b0,b1):
    # Both partitions are internally ordered at all times. Only crossings
    # between an edge from each partition can change the active overlap.
    result=set()
    for i in range(1,len(a0)-1):
        for j in range(1,len(b0)-1):
            left,right=a0[i]-b0[j],a1[i]-b1[j]
            if left*right<0:
                result.add(left/(left-right))
    return result


def _width(a,b,i,j):
    return max(ZERO,min(a[i+1],b[j+1])-max(a[i],b[j]))


def _area_integral(x0,x1,y0,y1,dt):
    # Simpson's identity for the product of two affine widths, degree at most two.
    return dt*(2*x0*y0+x0*y1+x1*y0+2*x1*y1)/6


def _exchange(source,destination,budget):
    st,se,sc,sids=source
    dt,de,dc,dids=destination
    knots=sorted(set(st)|set(dt))
    volumes={name:ZERO for name in sids}; receiving={name:ZERO for name in dids}
    overlaps={}; subdivisions=0
    for t0,t1 in zip(knots,knots[1:]):
        a0,a1=_edges_at(st,se,t0),_edges_at(st,se,t1)
        b0,b1=_edges_at(dt,de,t0),_edges_at(dt,de,t1)
        cuts={ZERO,ONE}
        for axis in (0,1):
            for a,b in ((a0,b0),(a1,b1)):
                require((a[axis][0],a[axis][-1])==(b[axis][0],b[axis][-1]),'MOVING_GRID_DOMAIN_MISMATCH')
            cuts.update(_crossing_parameters(a0[axis],a1[axis],b0[axis],b1[axis]))
        # Integrate each original cell measure independently of overlap bookkeeping.
        for before,after,labels,measures in ((a0,a1,sc,volumes),(b0,b1,dc,receiving)):
            for j,row in enumerate(labels):
                for i,name in enumerate(row):
                    x0,x1=(p[0][i+1]-p[0][i] for p in (before,after))
                    y0,y1=(p[1][j+1]-p[1][j] for p in (before,after))
                    measures[name]=budget.fraction(measures[name]+_area_integral(x0,x1,y0,y1,t1-t0))
        ordered=sorted(cuts)
        for u,v in zip(ordered,ordered[1:]):
            subdivisions+=1
            axis_segments=[]
            for axis in (0,1):
                a,b=(_mix(a0[axis],a1[axis],p) for p in (u,v))
                c,d=(_mix(b0[axis],b1[axis],p) for p in (u,v))
                middle_a=_mix(a,b,Fraction(1,2)); middle_b=_mix(c,d,Fraction(1,2))
                axis_segments.append([(i,j,_width(a,c,i,j),_width(b,d,i,j)) for i,j in _segments(middle_a,middle_b)])
            for (sx,dx,x0,x1),(sy,dy,y0,y1) in product(*axis_segments):
                pair=(sc[sy][sx],dc[dy][dx])
                amount=_area_integral(x0,x1,y0,y1,(v-u)*(t1-t0))
                overlaps[pair]=budget.fraction(overlaps.get(pair,ZERO)+amount)
    for names,measures,axis in ((sids,volumes,0),(dids,receiving,1)):
        for name in names:
            require(sum(v for pair,v in overlaps.items() if pair[axis]==name)==measures[name],'MOVING_GRID_COVERAGE')
    return volumes,receiving,overlaps,subdivisions


def _named_values(rows,ids,*,source):
    require(type(rows) is list and len(rows)==len(ids),'MOVING_GRID_FIELD_INVENTORY')
    result={}
    for row,name in zip(rows,ids,strict=True):
        schema._fields(row,('cell','value','density_deviation') if source else ('cell','value'),'MOVING_GRID_FIELD_ROW')
        require(row['cell']==name,'MOVING_GRID_FIELD_ORDER')
        val=schema._number(row['value'])
        if source:
            delta=schema._number(row['density_deviation'])
            require(delta>=0,'MOVING_GRID_DENSITY_ENVELOPE')
            result[name]=(val,delta)
        else:
            result[name]=val
    return result


def evaluate_moving_grid_transfer(request: bytes, *, adopted_digest: str, attachments: Mapping[str,bytes]):
    """Verify exact remap weights and single-cell discrepancies against original partitions and readings."""
    require(type(request) is bytes and adopted_digest==raw_digest(request),'MOVING_GRID_REQUEST_PIN')
    q=decode(request,schema.LIMITS)
    schema._fields(q,('format','source_grid','destination_grid','field','candidate','quantity','target','unit','maximum_absolute_error',
                      'representation','time_meaning','window'),'MOVING_GRID_REQUEST')
    require(q['format']==REQUEST and q['representation'] in (INTENSIVE,EXTENSIVE) and q['time_meaning']==TIME_MEANING,
            'MOVING_GRID_REPRESENTATION')
    schema._label(q['quantity']); schema._label(q['target'])
    dimensions=unit_type(q['unit']); tolerance=schema._number(q['maximum_absolute_error'])
    require(tolerance>=0 and isinstance(attachments,Mapping),'MOVING_GRID_REQUEST')
    require(schema._span(q['window'])>0,'MOVING_GRID_TIME_WINDOW')
    start,end=map(schema._number,q['window']); duration=end-start
    originals={}
    def document(role):
        key=q[role]; schema._digest(key)
        data=attachments.get(key)
        require(type(data) is bytes and 0<len(data)<=schema.LIMITS.bytes and raw_digest(data)==key,'MOVING_GRID_ORIGINAL')
        originals[role]=key
        return decode(data,schema.LIMITS)
    original,other=document('source_grid'),document('destination_grid')
    src,dst=_partition(original),_partition(other)
    require(all(original[k]==other[k] for k in ('axes','frame','time_datum')),'MOVING_GRID_COORDINATES')
    require(all(mesh[0][0]==start and mesh[0][-1]==end for mesh in (src,dst)),'MOVING_GRID_TIME_WINDOW')
    f,c=document('field'),document('candidate')
    common=('quantity','representation','time_meaning','window','unit')
    schema._fields(f,('format','source_grid','reconstruction','density_unit','rows',*common),'MOVING_GRID_FIELD')
    schema._fields(c,('format','destination_grid','source_field','rows',*common),'MOVING_GRID_CANDIDATE')
    require(f['format']==FIELD and c['format']==CANDIDATE and f['source_grid']==q['source_grid'] and
            c['destination_grid']==q['destination_grid'] and c['source_field']==q['field'] and
            all(schema._same(v[k],q[k]) for v in (f,c) for k in common),'MOVING_GRID_FIELD_BINDING')
    density_dimension=list(dimensions)
    if q['representation']==EXTENSIVE: density_dimension[0]-=2
    require(f['reconstruction'] in ('piecewise-constant-on-moving-cells','cell-mean-with-pointwise-density-deviation')
            and list(unit_type(f['density_unit']))==density_dimension,'MOVING_GRID_DENSITY_REPRESENTATION')
    inputs=_named_values(f['rows'],src[3],source=True); submitted=_named_values(c['rows'],dst[3],source=False)
    require(q['target'] in submitted,'MOVING_GRID_UNKNOWN_TARGET')
    if f['reconstruction']=='piecewise-constant-on-moving-cells':
        require(all(delta==0 for _,delta in inputs.values()),'MOVING_GRID_DENSITY_ENVELOPE')
    budget = Budget(schema.LIMITS)
    vs,vd,overlap,pieces=_exchange(src,dst,budget)
    assessment = assess_overlap(vs,vd,overlap,dict.fromkeys(vs,duration),dict.fromkeys(vd,duration),
                                inputs,submitted,intensive=q['representation']==INTENSIVE,duration=duration,
                                target=q['target'],tolerance=tolerance,budget=budget)
    return {'format':RESULT,**assessment,'request_digest':adopted_digest,'originals':originals,'frame':original['frame'],
            'axes':original['axes'],'time_datum':original['time_datum'],'time_meaning':TIME_MEANING,'window':q['window'],
            'quantity':q['quantity'],'representation':q['representation'],'unit':q['unit'],'density_unit':density_dimension,
            'target':q['target'],'maximum_absolute_error':q['maximum_absolute_error'],'reconstruction':f['reconstruction'],
            'motion_subintervals':pieces,'source_swept_area_time':{s:format_q(v) for s,v in vs.items()},
            'destination_swept_area_time':{d:format_q(v) for d,v in vd.items()},'overlap_weights':[
                {'source':s,'destination':d,'area_time':format_q(v),'source_fraction':format_q(v/vs[s]),
                 'destination_fraction':format_q(v/vd[d])} for (s,d),v in sorted(overlap.items())],
            'inventory_unit':[u+(2 if q['representation']==INTENSIVE and i==0 else 0) for i,u in enumerate(dimensions)],
            'source_means_and_variation_empirically_established':False,'component_solver_execution_verified':False,
            'empirical_qualification_established':False,'native_kernel_checked':False}
