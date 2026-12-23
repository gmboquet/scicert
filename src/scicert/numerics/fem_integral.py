"""Original-source weighted integral outputs of certified PDE load families."""
from math import factorial
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical,digest
from ..core.errors import require
from .rational import rational,format_q
from .fem_source import _fields,_array
from .fem_family import validate_claim as validate_family
from .rt0_moments import _bounded_determinant

FORMAT='scicert-fem-integral-claim/0.1'
FUNCTIONAL='cellwise-density-integral/v1'


def validate_claim(c,budget=None):
    budget=budget or Budget();bits=min(budget.limits.input_integer_bits,4096)
    _fields(c,['format','family','density','output_radius'])
    require(c['format']==FORMAT,'FEM_INTEGRAL_FORMAT')
    validate_family(c['family'],budget)
    for x in _array(c['density'],len(c['family']['model']['cells'])):
        budget.fraction(rational(x,bits))
    budget.fraction(rational(c['output_radius'],bits))
    return c


def moments(c,budget=None):
    """Exact source moments; their actual integral meaning is checked in Lean."""
    budget=budget or Budget();validate_claim(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    m=c['family']['model'];d=m['dimension'];count=m['parameter_count']+1
    points=[[q(x) for x in row] for row in m['points']]
    require(points and all(len(row)==d for row in points),'FEM_INTEGRAL_GEOMETRY')
    rows=[[q(x) for x in row] for row in c['family']['candidate_coefficients']]
    require(all(len(row)==len(points) for row in rows),'FEM_INTEGRAL_CANDIDATE')
    norm=Fraction(0);coefficients=[Fraction(0)]*count
    for cell,density in zip(m['cells'],c['density']):
        require(len(cell)==d+1 and all(0<=i<len(points) for i in cell),'FEM_INTEGRAL_GEOMETRY')
        vertices=[points[i] for i in cell];rho=q(density)
        edges=[[budget.fraction(vertices[k+1][j]-vertices[0][j]) for k in range(d)] for j in range(d)]
        jac=abs(_bounded_determinant(edges,budget));require(jac>0,'FEM_INTEGRAL_GEOMETRY')
        volume=budget.fraction(jac/factorial(d))
        norm=budget.fraction(norm+budget.fraction(volume*budget.fraction(rho*rho)))
        for k,row in enumerate(rows):
            local=[row[i] for i in cell]
            # The owned polynomial basis is 1,x_0,...,x_(D-1).
            moment=budget.fraction(local[0]/factorial(d))
            for value in local[1:]:
                moment=budget.fraction(moment+budget.fraction(budget.fraction(value-local[0])/factorial(d+1)))
            coefficients[k]=budget.fraction(coefficients[k]+budget.fraction(budget.fraction(rho*jac)*moment))
    return norm,coefficients


def validate_witness(witness,budget=None):
    budget=budget or Budget();bits=min(budget.limits.input_integer_bits,4096)
    _fields(witness,['lower','upper','slope'])
    for x in witness.values():budget.fraction(rational(x,bits))
    return witness


def check(c,family,witness,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    require(canonical(c['family'],budget.limits)==canonical(family,budget.limits),'FEM_INTEGRAL_FAMILY_TARGET')
    validate_witness(witness,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    lo,hi,beta=(q(witness[k]) for k in ['lower','upper','slope'])
    radius=q(c['output_radius']);m=c['family']['model']
    require(lo<=hi,'FEM_INTEGRAL_SLAB')
    norm,coefficients=moments(c,budget)
    for cell in m['cells']:
        require(all(lo<=q(m['points'][i][0])<=hi for i in cell),'FEM_INTEGRAL_SLAB')
    require(beta>=0 and radius>=0,'FEM_INTEGRAL_NONNEGATIVE')
    width=budget.fraction(budget.fraction(hi-lo)+2)
    lhs=budget.fraction(norm*budget.fraction(width*width))
    rhs=budget.fraction(q(m['diffusion'])*budget.fraction(beta*beta))
    require(lhs<=rhs,'FEM_INTEGRAL_SLOPE_BUDGET')
    error=budget.fraction(beta*q(c['family']['energy_radius']))
    require(error<=radius,'FEM_INTEGRAL_OUTPUT_BUDGET')
    return {'density_norm_squared':format_q(norm),'predictor_coefficients':list(map(format_q,coefficients)),
            'derived_output_radius':format_q(error)}


def model_identity(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    return digest({'format':'scicert-fem-integral-model/0.1','model':c['family']['model'],
                   'density':c['density']},budget.limits)


def display(c,budget=None):
    budget=budget or Budget();norm,coefficients=moments(c,budget)
    return {'dimension':c['family']['model']['dimension'],
            'parameter_count':c['family']['model']['parameter_count'],
            'output_radius':c['output_radius'],'functional':FUNCTIONAL,
            'density_norm_squared':format_q(norm),'predictor_coefficients':list(map(format_q,coefficients))}


TENSOR_FORMAT='scicert-fem-tensor-integral-claim/0.1'
TENSOR_FUNCTIONAL='cellwise-density-integral-SPD-source-bound/v1'


def validate_tensor_claim(c,budget=None):
    budget=budget or Budget();bits=min(budget.limits.input_integer_bits,4096)
    _fields(c,['format','family','density','output_radius'])
    require(c['format']==TENSOR_FORMAT,'FEM_TENSOR_INTEGRAL_FORMAT')
    from .fem_family import validate_tensor_claim as validate_family
    validate_family(c['family'],budget)
    for x in _array(c['density'],len(c['family']['model']['mesh']['elements'])):
        budget.fraction(rational(x,bits))
    budget.fraction(rational(c['output_radius'],bits))
    return c


def tensor_moments(c,budget=None):
    """Exact density norms and P1 pairing coefficients on the SPD mesh."""
    budget=budget or Budget();validate_tensor_claim(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    family=c['family'];mesh=family['model']['mesh'];d=mesh['dimension']
    count=family['model']['parameter_count']+1
    points=[[q(x) for x in row] for row in mesh['vertices']]
    require(points and all(len(row)==d for row in points),'FEM_TENSOR_INTEGRAL_GEOMETRY')
    rows=[[q(x) for x in row] for row in family['candidate_coefficients']]
    require(all(len(row)==len(points) for row in rows),'FEM_TENSOR_INTEGRAL_CANDIDATE')
    norm=Fraction(0);coefficients=[Fraction(0)]*count
    for cell,density in zip(mesh['elements'],c['density'],strict=True):
        require(len(cell)==d+1 and all(0<=i<len(points) for i in cell),'FEM_TENSOR_INTEGRAL_GEOMETRY')
        vertices=[points[i] for i in cell];rho=q(density)
        edges=[[budget.fraction(vertices[k+1][j]-vertices[0][j]) for k in range(d)] for j in range(d)]
        jac=abs(_bounded_determinant(edges,budget));require(jac>0,'FEM_TENSOR_INTEGRAL_GEOMETRY')
        volume=budget.fraction(jac/factorial(d))
        norm=budget.fraction(norm+budget.fraction(volume*budget.fraction(rho*rho)))
        for k,row in enumerate(rows):
            local=[row[i] for i in cell]
            moment=budget.fraction(local[0]/factorial(d))
            for value in local[1:]:
                moment=budget.fraction(moment+budget.fraction(budget.fraction(value-local[0])/factorial(d+1)))
            coefficients[k]=budget.fraction(coefficients[k]+budget.fraction(budget.fraction(rho*jac)*moment))
    return norm,coefficients


def check_tensor(c,family,witness,budget=None):
    """Certify a uniform source-defined integral output from SPD energy error.

    If ``s`` bounds the density/Poincare constant and ``R`` bounds the
    A-energy error, then ``|J(u-v)| <= s*R/sqrt(alpha)``.  The implementation
    checks the equivalent exact rational inequality ``s^2 R^2 <= alpha*r^2``;
    no floating square root, dual solve or exact solution is used.
    """
    budget=budget or Budget();validate_tensor_claim(c,budget)
    require(canonical(c['family'],budget.limits)==canonical(family,budget.limits),
            'FEM_TENSOR_INTEGRAL_FAMILY_TARGET')
    validate_witness(witness,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    lo,hi,slope=(q(witness[k]) for k in ['lower','upper','slope'])
    radius=q(c['output_radius']);energy=q(family['energy_radius'])
    mesh=family['model']['mesh']
    require(lo<=hi,'FEM_TENSOR_INTEGRAL_SLAB')
    norm,coefficients=tensor_moments(c,budget)
    for cell in mesh['elements']:
        require(all(lo<=q(mesh['vertices'][i][0])<=hi for i in cell),'FEM_TENSOR_INTEGRAL_SLAB')
    require(slope>=0 and energy>=0 and radius>=0,'FEM_TENSOR_INTEGRAL_NONNEGATIVE')
    from .fem_certificates import verify_geometry_and_assembly
    alpha=verify_geometry_and_assembly(mesh,budget=budget).material_coercivity
    require(alpha>0,'FEM_TENSOR_INTEGRAL_COERCIVITY')
    width=budget.fraction(budget.fraction(hi-lo)+2)
    lhs=budget.fraction(norm*budget.fraction(width*width))
    require(lhs<=budget.fraction(slope*slope),'FEM_TENSOR_INTEGRAL_SLOPE_BUDGET')
    error_squared=budget.fraction(budget.fraction(slope*slope)*budget.fraction(energy*energy)/alpha)
    require(error_squared<=budget.fraction(radius*radius),'FEM_TENSOR_INTEGRAL_OUTPUT_BUDGET')
    lower=upper=Fraction(0)
    for k,coefficient in enumerate(coefficients):
        if k==0:
            lower=budget.fraction(lower+coefficient);upper=budget.fraction(upper+coefficient)
            continue
        interval=family['model']['parameter_box'][k-1]
        a=budget.fraction(q(interval['lower'])*coefficient)
        b=budget.fraction(q(interval['upper'])*coefficient)
        lower=budget.fraction(lower+min(a,b));upper=budget.fraction(upper+max(a,b))
    return {'density_norm_squared':format_q(norm),
            'predictor_coefficients':list(map(format_q,coefficients)),
            'material_coercivity_lower':format_q(alpha),
            'derived_output_radius_squared':format_q(error_squared),
            'requested_output_radius_squared':format_q(budget.fraction(radius*radius)),
            'predictor_lower':format_q(lower),'predictor_upper':format_q(upper),
            'output_lower':format_q(budget.fraction(lower-radius)),
            'output_upper':format_q(budget.fraction(upper+radius)),
            'functional':TENSOR_FUNCTIONAL,'dual_pde_solved':False,'exact_solution_submitted':False}


def tensor_model_identity(c,budget=None):
    budget=budget or Budget();validate_tensor_claim(c,budget)
    return digest({'format':'scicert-fem-tensor-integral-model/0.1',
                   'model':c['family']['model'],'density':c['density']},budget.limits)


def display_tensor(c,budget=None):
    budget=budget or Budget();norm,coefficients=tensor_moments(c,budget)
    return {'dimension':c['family']['model']['mesh']['dimension'],
            'parameter_count':c['family']['model']['parameter_count'],
            'output_radius':c['output_radius'],'functional':TENSOR_FUNCTIONAL,
            'density_norm_squared':format_q(norm),
            'predictor_coefficients':list(map(format_q,coefficients))}


def check_tensor_composed(c,family,witness,certificates,budget=None):
    """Replay every coefficient premise before checking the uniform output.

    This is the safe local consumer entry point.  Common source/proof-graph
    routing is deliberately not implied by a successful host computation.
    """
    budget=budget or Budget()
    from .fem_family import check_tensor_coefficients
    energy=check_tensor_coefficients(family,certificates,budget)
    output=check_tensor(c,family,witness,budget)
    return {'status':'EXACT_HOST_WITNESSES_CHECKED','family':energy,'output':output,
            'kernel_checked':False,'common_proof_graph_routed':False,
            'physical_qualification_established':False,'production_admitted':False}
