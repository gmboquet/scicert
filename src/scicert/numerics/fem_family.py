"""Fixed-geometry PDE load families composed from actual FEM energy claims."""
from ..core.budget import Budget
from ..core.codec import canonical,digest
from ..core.errors import require
from .rational import rational,format_q
from .fem_source import _fields,_array,_nat,CLAIM_FORMAT

FORMAT='scicert-fem-family-claim/0.1'
METRIC='diffusion-weighted-gradient-L2/v1'


def validate_claim(c,budget=None):
    budget=budget or Budget();bits=min(budget.limits.input_integer_bits,4096)
    def q(x):
        budget.tick();return budget.fraction(rational(x,bits))
    _fields(c,['format','model','candidate_coefficients','energy_radius'])
    require(c['format']==FORMAT,'FEM_FAMILY_FORMAT')
    m=_fields(c['model'],['dimension','coordinate_system','points','cells','diffusion',
                         'parameter_count','load_coefficients','parameter_box'])
    require(_nat(m['dimension'],3) in (2,3),'FEM_FAMILY_DIMENSION')
    require(m['coordinate_system']=='normalized-cartesian/v1','FEM_FAMILY_FRAME')
    n=_nat(m['parameter_count'],15)
    for row in _array(m['points']):
        for x in _array(row):q(x)
    for row in _array(m['cells']):
        for x in _array(row):budget.tick();_nat(x,100000)
    q(m['diffusion'])
    for row in _array(m['load_coefficients'],n+1)+_array(c['candidate_coefficients'],n+1):
        for x in _array(row):q(x)
    for b in _array(m['parameter_box'],n):
        _fields(b,['lower','upper']);q(b['lower']);q(b['upper'])
    q(c['energy_radius'])
    return c


def coefficient(c,index,radius):
    m=c['model']
    return {'format':CLAIM_FORMAT,'model':{k:m[k] for k in
        ['dimension','coordinate_system','points','cells','diffusion']} | {'loads':m['load_coefficients'][index]},
        'candidate':{'nodal_values':c['candidate_coefficients'][index]},'energy_radius':radius}


def check_coefficients(c,claims,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    m=c['model'];n=m['parameter_count']
    require(type(claims) is list and len(claims)==n+1,'FEM_FAMILY_COEFFICIENT_COUNT')
    envelope=[q('1/1')]
    for b in m['parameter_box']:
        lo,hi=q(b['lower']),q(b['upper'])
        require(lo<=hi,'FEM_FAMILY_EMPTY_BOX');envelope.append(max(abs(lo),abs(hi)))
    total=q('0/1');radii=[]
    for i,actual in enumerate(claims):
        _fields(actual,['format','model','candidate','energy_radius'])
        wanted=coefficient(c,i,actual['energy_radius'])
        require(canonical(actual,budget.limits)==canonical(wanted,budget.limits),'FEM_FAMILY_COEFFICIENT_TARGET')
        radius=q(actual['energy_radius']);require(radius>=0,'FEM_FAMILY_COEFFICIENT_RADIUS')
        radii.append(radius);total=budget.fraction(total+budget.fraction(envelope[i]*radius))
    requested=q(c['energy_radius'])
    require(requested>=0 and total<=requested,'FEM_FAMILY_ENERGY_BUDGET')
    return {'coefficient_radii':list(map(format_q,radii)), 'coefficient_envelopes':list(map(format_q,envelope)),
            'derived_energy_radius':format_q(total),'requested_energy_radius':format_q(requested)}


def model_identity(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    return digest({'format':'scicert-fem-family-model/0.1','model':c['model']},budget.limits)


def display(c,budget=None):
    validate_claim(c,budget)
    return {'dimension':c['model']['dimension'],'parameter_count':c['model']['parameter_count'],
            'energy_radius':c['energy_radius'],'metric':METRIC}


TENSOR_FORMAT='scicert-fem-tensor-family-claim/0.1'
TENSOR_METRIC='cellwise-SPD-energy/v1'


def validate_tensor_claim(c,budget=None):
    """Validate a fixed SPD operator with affine cellwise source data.

    The boundary trace belongs to the model, while all candidate rows and the
    requested uniform radius remain outside its scientific identity.
    """
    budget=budget or Budget();bits=min(budget.limits.input_integer_bits,4096)
    def q(x):
        budget.tick();return budget.fraction(rational(x,bits))
    _fields(c,['format','model','candidate_coefficients','energy_radius'])
    require(c['format']==TENSOR_FORMAT,'FEM_TENSOR_FAMILY_FORMAT')
    m=_fields(c['model'],['mesh','dirichlet_values','parameter_count','load_coefficients','parameter_box'])
    require(type(m['mesh']) is dict and m['mesh'].get('format')=='scicert-fem-certificate/0.2',
            'FEM_TENSOR_FAMILY_MESH')
    from .fem_certificates import verify_geometry_and_assembly
    geometry=verify_geometry_and_assembly(m['mesh'],budget=budget)
    n=_nat(m['parameter_count'],15);cells=len(m['mesh']['elements']);nodes=len(m['mesh']['vertices'])
    loads=_array(m['load_coefficients'],n+1);candidates=_array(c['candidate_coefficients'],n+1)
    for row in loads:
        for x in _array(row,cells):q(x)
    for row in candidates:
        for x in _array(row,nodes):q(x)
    seen=set()
    for record in _array(m['dirichlet_values']):
        _fields(record,['vertex','value']);vertex=_nat(record['vertex'],nodes-1)
        require(vertex not in seen,'FEM_TENSOR_FAMILY_DIRICHLET');seen.add(vertex);q(record['value'])
    for b in _array(m['parameter_box'],n):
        _fields(b,['lower','upper']);q(b['lower']);q(b['upper'])
    q(c['energy_radius'])
    require(geometry.material_coercivity>0,'FEM_TENSOR_FAMILY_COERCIVITY')
    return c


def tensor_coefficient(c,index,radius):
    """The exact non-witness identity required of one coefficient certificate."""
    m=c['model']
    return {'format':'scicert-equilibrated-flux-certificate/0.2','mesh':m['mesh'],
            'load':m['load_coefficients'][index],
            'candidate_nodal_values':c['candidate_coefficients'][index],
            'dirichlet_values':m['dirichlet_values'],'energy_error_bound':radius}


def check_tensor_coefficients(c,certificates,budget=None):
    """Compose actual checked SPD/RT0 certificates over a real parameter box.

    No finite set of parameter solves is accepted: every load-coefficient
    certificate is replayed, and the box envelope budgets every real affine
    combination. Fluxes are witnesses; mesh, trace, load, candidate and radius
    identities are compared exactly.
    """
    budget=budget or Budget();validate_tensor_claim(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    from .equilibrated_flux_certificates import verify_equilibrated_flux
    m=c['model'];n=m['parameter_count']
    require(type(certificates) is list and len(certificates)==n+1,'FEM_TENSOR_FAMILY_COEFFICIENT_COUNT')
    envelope=[q('1/1')]
    for b in m['parameter_box']:
        lo,hi=q(b['lower']),q(b['upper'])
        require(lo<=hi,'FEM_TENSOR_FAMILY_EMPTY_BOX');envelope.append(max(abs(lo),abs(hi)))
    total=q('0/1');radii=[]
    for i,actual in enumerate(certificates):
        result=verify_equilibrated_flux(actual,budget=budget)
        require(actual.get('qoi') is None,'FEM_TENSOR_FAMILY_QOI')
        wanted=tensor_coefficient(c,i,actual['energy_error_bound'])
        for key,value in wanted.items():
            require(canonical(actual[key],budget.limits)==canonical(value,budget.limits),
                    'FEM_TENSOR_FAMILY_COEFFICIENT_TARGET')
        radius=q(actual['energy_error_bound'])
        require(radius==result.energy_error and radius>=0,'FEM_TENSOR_FAMILY_COEFFICIENT_RADIUS')
        radii.append(radius);total=budget.fraction(total+budget.fraction(envelope[i]*radius))
    requested=q(c['energy_radius'])
    require(requested>=0 and total<=requested,'FEM_TENSOR_FAMILY_ENERGY_BUDGET')
    from .fem_certificates import verify_geometry_and_assembly
    alpha=verify_geometry_and_assembly(m['mesh'],budget=budget).material_coercivity
    return {'coefficient_radii':list(map(format_q,radii)),
            'coefficient_envelopes':list(map(format_q,envelope)),
            'derived_energy_radius':format_q(total),'requested_energy_radius':format_q(requested),
            'material_coercivity_lower':format_q(alpha),'metric':TENSOR_METRIC}


def tensor_model_identity(c,budget=None):
    budget=budget or Budget();validate_tensor_claim(c,budget)
    return digest({'format':'scicert-fem-tensor-family-model/0.1','model':c['model']},budget.limits)


def display_tensor(c,budget=None):
    validate_tensor_claim(c,budget)
    return {'dimension':c['model']['mesh']['dimension'],
            'parameter_count':c['model']['parameter_count'],
            'energy_radius':c['energy_radius'],'metric':TENSOR_METRIC}
