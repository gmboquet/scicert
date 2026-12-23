"""Rational scientific dimensions interpreted over source-defined FEM models.

These declarations specify mathematical reference units. Physical charts,
calibration and measurement correspondence require additional evidence.
"""
from copy import deepcopy
from .budget import Budget
from .codec import canonical, decode, digest, raw_digest
from .errors import require
from ..numerics.fem_source import _fields
from ..numerics.rational import rational, format_q
from .dimensions import exponents

CONTEXT_FORMAT = 'scicert-fem-reference-context/0.1'
INTEGRAL_FORMAT = 'scicert-fem-typed-integral-claim/0.1'
MEAN_FORMAT = 'scicert-fem-typed-mean-claim/0.1'
OBSERVED_MEAN_FORMAT = 'scicert-resolved-fem-observed-mean/1'
OBSERVED_UNIT_MEAN_FORMAT = 'scicert-resolved-fem-observed-unit-mean/1'


def validate_context(context, budget=None):
    budget = budget or Budget()
    _fields(context, ['format', 'coordinate_system', 'frame', 'signature'])
    require(context['format'] == CONTEXT_FORMAT and
            context['coordinate_system'] == 'normalized-cartesian/v1', 'SCIENTIFIC_REFERENCE_CONTEXT')
    from .proof_program import identity
    identity(context['frame'])
    signature = _fields(context['signature'], ['spatial_dimension', 'length', 'state', 'diffusion', 'density'])
    require(type(signature['spatial_dimension']) is int and signature['spatial_dimension'] in (2, 3),
            'SCIENTIFIC_SPATIAL_DIMENSION')
    for key in ('length', 'state', 'diffusion', 'density'):
        exponents(signature[key], budget)
    return context


def dimensions(context, budget=None):
    budget = budget or Budget()
    validate_context(context, budget)
    s = context['signature']
    length, state, diffusion, density = (exponents(s[key], budget) for key in
                                        ('length', 'state', 'diffusion', 'density'))
    volume = tuple(budget.fraction(s['spatial_dimension'] * x) for x in length)
    def compute(*terms):
        return tuple(budget.fraction(sum(scale * term[i] for scale, term in terms)) for i in range(7))
    from fractions import Fraction
    gradient = compute((1, state), (-1, length))
    energy_squared = compute((1, diffusion), (2, gradient), (1, volume))
    return {key: list(map(format_q, value)) for key, value in {
        'volume': volume, 'gradient': gradient,
        'source': compute((1, diffusion), (1, state), (-2, length)),
        'energy_squared': energy_squared, 'energy': compute((Fraction(1, 2), energy_squared)),
        'output': compute((1, density), (1, state), (1, volume)),
        'density_l2': compute((1, density), (Fraction(1, 2), volume)),
        'slope': compute((1, density), (Fraction(1, 2), volume), (1, length), (Fraction(-1, 2), diffusion))
    }.items()}


def validate_type(value, kind, budget):
    _fields(value, ['kind', 'dimension'])
    require(value['kind'] == kind, 'SCIENTIFIC_QUANTITY_KIND')
    exponents(value['dimension'], budget)


def validate_integral(c, budget=None):
    budget = budget or Budget()
    _fields(c, ['format', 'base', 'context', 'energy_type', 'output_type'])
    require(c['format'] == INTEGRAL_FORMAT, 'SCIENTIFIC_INTEGRAL_FORMAT')
    from ..numerics.fem_integral import validate_claim
    validate_claim(c['base'], budget)
    validate_context(c['context'], budget)
    validate_type(c['energy_type'], 'magnitude', budget)
    validate_type(c['output_type'], 'difference', budget)
    return c


def integral_claim(c):
    return {'format': INTEGRAL_FORMAT, 'base': deepcopy(c['procedure']['base']['output']),
            **{key: deepcopy(c[key]) for key in ('context', 'energy_type', 'output_type')}}


def validate_mean(c, budget=None):
    budget = budget or Budget()
    _fields(c, ['format', 'procedure', 'context', 'energy_type', 'output_type'])
    require(c['format'] == MEAN_FORMAT, 'SCIENTIFIC_MEAN_FORMAT')
    from ..evidence.fem_mean import validate_box
    validate_box(c['procedure'], budget)
    validate_integral(integral_claim(c), budget)
    return c


def compatible(c, budget=None):
    budget = budget or Budget()
    validate_integral(c, budget)
    require(c['context']['signature']['spatial_dimension'] == c['base']['family']['model']['dimension'],
            'SCIENTIFIC_MODEL_DIMENSION')
    derived = dimensions(c['context'], budget)
    require(exponents(c['energy_type']['dimension'], budget) == exponents(derived['energy'], budget) and
            exponents(c['output_type']['dimension'], budget) == exponents(derived['output'], budget),
            'SCIENTIFIC_DERIVED_DIMENSION')
    return True


def check_integral(c, family, output, budget=None):
    budget = budget or Budget()
    compatible(c, budget)
    require(canonical(c['base'], budget.limits) == canonical(output, budget.limits) and
            canonical(c['base']['family'], budget.limits) == canonical(family, budget.limits),
            'SCIENTIFIC_NUMERICAL_PREMISES')


def check_mean(c, output, procedure, budget=None):
    budget = budget or Budget()
    validate_mean(c, budget)
    compatible(integral_claim(c), budget)
    require(canonical(integral_claim(c), budget.limits) == canonical(output, budget.limits) and
            canonical(c['procedure'], budget.limits) == canonical(procedure, budget.limits),
            'SCIENTIFIC_TYPED_PREMISES')


def target_identity(c, budget=None, *, mean=False):
    budget = budget or Budget()
    if mean:
        validate_mean(c, budget)
        from ..evidence.fem_mean import target_identity as base_identity
        base = base_identity(c['procedure'], budget)
    else:
        validate_integral(c, budget)
        from ..numerics.fem_integral import model_identity
        base = model_identity(c['base'], budget)
    return digest({'kind': 'reference-typed-pde-mean/v1' if mean else 'reference-typed-pde-integral/v1',
                   'target': base, 'context': c['context']}, budget.limits)


def resolved_fem_context_pins(receipt):
    """Collect the original and proof identities from the accepted context replay."""
    pins = set()
    for declaration in receipt["declarations"].values():
        correspondence = declaration["correspondence"]
        pins.update((correspondence["source"], correspondence["request"]))
        proof = declaration["kernel_evidence"]
        pins.update(proof[key] for key in ("proof_source_sha256", "proof_object_sha256") if key in proof)
    return pins


def resolved_fem_scope_pins(prepared):
    """Collect the mathematical and original report dependencies of a resolved request."""
    scope = prepared["scope"]
    pins = {prepared["scope_identity"], prepared["bridge_inputs"]["reference_problem_identity"]}
    pins.update(scope[key] for key in (
        "model_target", "root", "reference_integral_target", "reference_root_target", "reference_frame",
    ))
    coverage = scope["coverage"]
    if coverage is not None:
        pins.update(coverage[key] for key in ("law", "procedure"))
        pins.update(coverage[key] for key in ("numerical_root", "procedure_root") if coverage[key] is not None)
    if "unit_reading" in scope:
        pins.add(scope["unit_reading"]["target"])
    if "realized_report" in prepared:
        pins.add(prepared["realized_report"]["source"])
    return pins


def _resolved_fem_bridge_inputs(context, view, numerical, budget):
    """Export the same declaration closure and exact numerical problem for proof."""
    from .scientific_types import _semantic_references, revalidate_declaration

    declarations = context.context.declarations
    closure = {}
    pending = [view['denotation']['id']]
    while pending:
        identifier = pending.pop()
        if identifier in closure:
            continue
        budget.tick()
        require(identifier in declarations, 'SCIENTIFIC_FEM_BRIDGE_DECLARATION', identifier)
        declaration = revalidate_declaration(declarations[identifier])
        resolved = context.consumer_view(identifier, declaration.kind)
        correspondence = resolved['correspondence']
        require(correspondence['source'] == declaration.source_digest,
                'SCIENTIFIC_FEM_BRIDGE_DECLARATION', identifier)
        dependencies = [
            {'role': role, 'declaration': reference}
            for role, reference, _ in _semantic_references(declaration)
        ]
        closure[identifier] = {
            'source': declaration.source_digest,
            'request': correspondence['request'],
            'denotation': resolved['denotation'],
            'dependencies': dependencies,
        }
        pending.extend(item['declaration'] for item in dependencies)

    base = numerical['base']
    problem = {
        'model': deepcopy(base['family']['model']),
        'boundary': 'homogeneous-dirichlet/v1',
        'reference_context': deepcopy(numerical['context']),
        'quantity': {
            'functional': 'cellwise-density-integral/v1',
            'density': deepcopy(base['density']),
            'output_type': deepcopy(numerical['output_type']),
        },
    }
    return {
        'format': 'scicert-resolved-fem-bridge-inputs/1',
        'selected_declarations': closure,
        'original_reference_problem': problem,
        'reference_problem_identity': digest(problem, budget.limits),
        'obligations': [
            'Realize the selected graph domain, material and load on the exact reference problem.',
            'Match the declared boundary regions and values to the reference test and trial spaces.',
            'Prove the selected quantity uses the same domain measure and density under the actual reference map.',
        ],
    }


def prepare_resolved_fem_request(
    source, request, attachments, context, qoi, *,
    expected_request, expected_ingress, expected_target,
    report=None, expected_report=None, budget=None,
):
    """Bind an original typed FEM root and a closed QoI for a correspondence proof.

    Matching units check a necessary condition. The frame, weak problem,
    weighted integrand and any coverage law remain separate proof premises.
    An optional record binds to the exact direct mean root and its premises.
    """
    prepared, _ = _prepare_resolved_fem_request(
        source, request, attachments, context, qoi, expected_request=expected_request,
        expected_ingress=expected_ingress, expected_target=expected_target,
        report=report, expected_report=expected_report, budget=budget,
    )
    return prepared


def _prepare_resolved_fem_request(
    source, request, attachments, context, qoi, *,
    expected_request, expected_ingress, expected_target,
    report=None, expected_report=None, budget=None,
):
    from .proof_program import elaborate, identity
    from .scientific_types import ResolvedContextIngress
    from . import unit_fem_mean
    from ..evidence.fem_mean import law_identity

    budget = budget or Budget()
    require(type(source) is bytes and type(request) is bytes, 'BYTE_INPUT_REQUIRED')
    require(raw_digest(request) == identity(expected_request), 'SCIENTIFIC_FEM_REQUEST')
    require(type(context) is ResolvedContextIngress, 'SCIENTIFIC_RESOLVED_CONTEXT')
    view = context.consumer_view(
        qoi, 'qoi', expected_ingress=identity(expected_ingress), expected_target=identity(expected_target))

    program = elaborate(source, request, attachments, budget)
    goal = program.goal()
    formula = goal['claim']
    profile = formula.get('profile')
    root = goal['expected']['digest']
    require(formula['tag'] == 'atom' and profile in (
        'fem-typed-integral/v1', 'fem-typed-mean/v1', 'fem-unit-mean/v1',
    ), 'SCIENTIFIC_FEM_ROOT')
    claim = formula['claim']
    unit = profile == 'fem-unit-mean/v1'
    reference = claim['base'] if unit else claim
    mean = profile != 'fem-typed-integral/v1'
    numerical = integral_claim(reference) if mean else reference
    compatible(numerical, budget)
    denotation = view['denotation']
    require(denotation['functional'] == 'state-integral/v1', 'SCIENTIFIC_FEM_QOI_FUNCTIONAL')
    require('dimension' in denotation and
            exponents(denotation['dimension'], budget) == exponents(numerical['output_type']['dimension'], budget),
            'SCIENTIFIC_FEM_QOI_DIMENSION')

    coverage = None
    if mean:
        procedure = reference['procedure']
        node = next(node for node in program.selection()['nodes'] if node['reference'] == root)
        rule = node['rule']
        direct = rule['method'] == profile
        coverage = {
            'law': law_identity(procedure, budget),
            'procedure': digest(procedure, budget.limits),
            'numerical_root': rule['output']['digest'] if direct else None,
            'procedure_root': rule['procedure']['digest'] if direct else None,
            'risk': procedure['base']['statistics']['risk'],
        }
    correspondence = view['correspondence']
    integral_target = target_identity(numerical, budget)
    scope = {
        'ingress': view['ingress'],
        'context': view['context'],
        'model_target': view['model_target_binding']['identity'],
        'qoi_source': correspondence['source'],
        'qoi_request': correspondence['request'],
        'source': raw_digest(program.packet),
        'request': raw_digest(program.request),
        'root': root,
        'profile': profile,
        'reference_integral_target': integral_target,
        'reference_root_target': target_identity(reference, budget, mean=True) if mean else integral_target,
        'reference_frame': numerical['context']['frame'],
        'output_type': deepcopy(numerical['output_type']),
        'coverage': coverage,
        'authority': correspondence['authority'],
        'assumptions': sorted(set(view['context_assumptions']).union(program.effects)),
        'validation_assumptions': list(program.validation_assumptions),
    }
    if program.validation_checks != b'[]':
        scope['validation_checks'] = decode(program.validation_checks, budget.limits)
    if unit:
        scope['unit_reading'] = {
            'target': unit_fem_mean.target_identity(claim, budget),
            'display': unit_fem_mean.display(claim, budget),
        }
    scope_identity = digest(scope, budget.limits)
    prepared = {
        'format': 'scicert-resolved-fem-correspondence-request/1',
        'scope': scope,
        'scope_identity': scope_identity,
        'context_obligations': view['context_obligations'],
        'bridge_inputs': _resolved_fem_bridge_inputs(context, view, numerical, budget),
        'status': 'OPEN',
        'model_and_output_correspondence_established': False,
        'physical_qualification_established': False,
    }
    if report is not None or expected_report is not None:
        require(type(report) is bytes and raw_digest(report) == identity(expected_report),
                'SCIENTIFIC_FEM_REPORT_PIN')
        require(coverage is not None and coverage['numerical_root'] is not None,
                'SCIENTIFIC_FEM_REPORT_COVERAGE')
        prepared['realized_report'] = _realized_fem_report(
            report, scope_identity, reference['procedure'], budget, unit_reading=scope.get('unit_reading'))
    return prepared, numerical


def require_resolved_fem_scope(evidence, scope, code):
    """Bind the replay's selected reference and reading targets to the prepared scope."""
    reading = scope.get('unit_reading')
    reference = scope['reference_root_target']
    target = reference if reading is None else reading['target']
    require(evidence.get('target_identity') == target
            and evidence.get('validation_assumptions') == scope['validation_assumptions']
            and evidence.get('validation_checks', []) == scope.get('validation_checks', []), code)
    if reading is not None:
        require(evidence.get('reference_target_identity') == reference
                and evidence.get('unit_fem_mean') == reading['display']
                and evidence.get('physical_unit_calibration_established') is False
                and evidence.get('physical_qualification_established') is False, code)


def _realized_fem_report(raw, scope_identity, procedure, budget, *, unit_reading=None):
    """Check the finite record against the exact selected predictor and budget."""
    from ..evidence.mean_report import MAX_OBSERVATIONS
    from ..numerics.fem_integral import moments

    report = decode(raw, budget.limits)
    _fields(report, ['format', 'scope', 'inputs', 'values', 'execution_error', 'center', 'radius'])
    expected_format = OBSERVED_MEAN_FORMAT if unit_reading is None else OBSERVED_UNIT_MEAN_FORMAT
    require(report['format'] == expected_format and report['scope'] == scope_identity,
            'SCIENTIFIC_FEM_REPORT_SCOPE')
    inputs, values = report['inputs'], report['values']
    statistics = procedure['base']['statistics']
    count = statistics['count']
    require(type(inputs) is list and type(values) is list and
            len(inputs) == len(values) == count <= MAX_OBSERVATIONS, 'SCIENTIFIC_FEM_REPORT_COUNT')

    def number(value):
        return budget.fraction(rational(value, budget.limits.input_integer_bits))

    error, center, radius = (number(report[key]) for key in ('execution_error', 'center', 'radius'))
    coverage_radius = number(statistics['total_radius'])
    scales = ()
    if unit_reading is not None:
        reading = unit_reading['display']
        scale = reading['output_scale']
        lower, upper = number(scale['lower']), number(scale['upper'])
        require(0 < lower <= upper, 'SCIENTIFIC_FEM_REPORT_UNIT_SCALE')
        scales = (lower, upper)
        coverage_radius = number(reading['total_radius'])
    require(error >= 0 and coverage_radius >= 0 and radius >= budget.fraction(coverage_radius + error),
            'SCIENTIFIC_FEM_REPORT_RADIUS')
    require(0 < number(statistics['risk']) <= 1, 'SCIENTIFIC_FEM_REPORT_RISK')
    output = procedure['base']['output']
    box = [(number(row['lower']), number(row['upper'])) for row in output['family']['model']['parameter_box']]
    _, coefficients = moments(output, budget)
    total = number('0/1')
    for row, recorded in zip(inputs, values, strict=True):
        require(type(row) is list and len(row) == len(box), 'SCIENTIFIC_FEM_REPORT_INPUT')
        prediction = coefficients[0]
        for value, (lower, upper), coefficient in zip(row, box, coefficients[1:], strict=True):
            parameter = number(value)
            require(lower <= parameter <= upper, 'SCIENTIFIC_FEM_REPORT_INPUT')
            prediction = budget.fraction(prediction + budget.fraction(parameter * coefficient))
        reading = number(recorded)
        if scales:
            # For a positive scale the extreme predictions occur at its endpoints.
            require(all(abs(budget.fraction(reading - budget.fraction(prediction / factor))) <= error
                        for factor in scales), 'SCIENTIFIC_FEM_REPORT_VALUE')
        else:
            require(abs(budget.fraction(reading - prediction)) <= error, 'SCIENTIFIC_FEM_REPORT_VALUE')
        total = budget.fraction(total + reading)
    require(center == budget.fraction(total / count), 'SCIENTIFIC_FEM_REPORT_CENTER')
    lower, upper = budget.fraction(center - radius), budget.fraction(center + radius)
    result = {
        'source': raw_digest(raw), 'scope': scope_identity,
        'status': 'EXACT_FINITE_RECORD_CHECKED',
        'interval': {'lower': format_q(lower), 'upper': format_q(upper)},
        'acquisition_law_conformance_established': False,
        'realized_target_membership_established': False,
    }
    if scales:
        reference = [budget.fraction(bound * factor) for bound in (lower, upper) for factor in scales]
        result['reference_interval'] = {'lower': format_q(min(reference)), 'upper': format_q(max(reference))}
        result['reference_interval_scope'] = ('EXACT_SCALE_CONVERSION' if scales[0] == scales[1]
                                               else 'OUTER_ENCLOSURE_OVER_OUTPUT_SCALE')
    return result


def display(c, budget=None, *, mean=False):
    budget = budget or Budget()
    if mean:
        validate_mean(c, budget)
        numerical = integral_claim(c)
    else:
        validate_integral(c, budget)
        numerical = c
    result = {key: deepcopy(c[key]) for key in ('context', 'energy_type', 'output_type')}
    result.update(derived_dimensions=dimensions(c['context'], budget),
                  energy_radius=numerical['base']['family']['energy_radius'],
                  output_radius=numerical['base']['output_radius'])
    if mean:
        from ..evidence.fem_mean import display as mean_display
        result['procedure'] = mean_display(c['procedure'], budget, canonical_law=True)
    return result
