"""Compare area-time footprint averages against held-out observations.

The geometry is Cartesian with Lebesgue area in m² and elapsed seconds. A grid
contains rectangular spacetime prisms and one scalar per prism. A cell mean
integrates a whole prism exactly. Clipping one requires the independently
selected model to declare a piecewise-constant reconstructed field.
"""
from collections.abc import Mapping
from fractions import Fraction
from itertools import combinations
from math import prod

from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.measures import unit
from scicert.numerics.rational import format_q
from . import vector_observations as vector
from .quantitative_validation import covariance_ldlt

REQUEST = 'scicert-grid-average-validation-request/1'
JOINT_REQUEST = 'scicert-grid-average-validation-request/2'
MODEL = 'scicert-grid-field-representation/1'
GRID = 'scicert-spacetime-grid-output/1'
OBSERVATION = 'scicert-held-out-area-time-observation/1'
MOMENTS = 'scicert-grid-observation-joint-error/1'
ROSTER = 'scicert-grid-held-out-footprints/1'
JOINT_MOMENTS = 'scicert-grid-observation-joint-error/2'
COORDINATES = 'cartesian-rectangular-area-elapsed-time'
REPRESENTATIONS = ('cell-average', 'piecewise-constant-in-space-and-time')
ASSUMPTIONS = ('held-out-fixed-area-time-average', 'fixed-grid-geometry-and-weights',
               'zero-mean-area-time-residual', 'supplied-joint-covariance-is-true')
JOINT_ASSUMPTIONS = ('held-out-fixed-area-time-average-vector', *ASSUMPTIONS[1:])
CONTEXT = ('case', 'target', 'quantity')
FRAME = ('axes', 'frame', 'time_datum')


def _box(support):
    vector._support(support)
    require(len(support['axes']) == 2, 'GRID_TWO_CARTESIAN_AXES_REQUIRED')
    return tuple(tuple(map(vector._number, pair)) for pair in [*support['bounds'],support['interval']])


def _volume(box):
    return prod(hi-lo for lo,hi in box)


def _overlap(a, b):
    return prod(max(Fraction(0), min(y,v)-max(x,u)) for (x,y),(u,v) in zip(a,b,strict=True))


def _read_grid(q, original, document):
    model = document(q['model'])
    vector._fields(model, ('format','quantity','geometry','representation','implementation'), 'GRID_MODEL')
    require(model['format'] == MODEL and model['quantity'] == q['quantity'] and model['geometry'] == COORDINATES
            and model['representation'] in REPRESENTATIONS, 'GRID_MODEL')
    original(model['implementation'])
    g = document(q['grid'])
    vector._fields(g, ('format','case','model','run_id','configuration','fit_inputs','chart','cells'), 'GRID_OUTPUT')
    require(g['format'] == GRID and g['case'] == q['case'] and g['model'] == q['model'], 'GRID_OUTPUT')
    vector._label(g['run_id'])
    original(g['configuration'])
    fit = vector._fit_inputs(g['fit_inputs'])
    for key in fit:
        original(key)
    return model, g, fit


def _read_cells(cells, support, scale, offset, budget):
    require(type(cells) is list and 1 <= len(cells) <= 32, 'GRID_CELL_INVENTORY')
    ids, boxes, values = [], [], []
    for cell in cells:
        vector._fields(cell, ('id','support','value'), 'GRID_CELL')
        vector._label(cell['id'])
        ids.append(cell['id'])
        box = _box(cell['support'])
        require(all(cell['support'][k] == support[k] for k in FRAME), 'GRID_COORDINATE_MISMATCH')
        boxes.append(box)
        values.append(budget.fraction(vector._number(cell['value'])*scale + offset))
    require(len(set(ids)) == len(ids), 'GRID_DUPLICATE_CELL')
    require(all(_overlap(a,b) == 0 for a,b in combinations(boxes,2)), 'GRID_OVERLAPPING_CELLS')
    return ids, boxes, values


def _transfer(ids, boxes, values, target, representation, budget):
    weights, coverage = [], []
    volume = _volume(target)
    for label, box in zip(ids, boxes, strict=True):
        overlap = _overlap(box, target)
        full = _volume(box)
        require(not overlap or full == overlap or representation == REPRESENTATIONS[1], 'GRID_UNRESOLVED_SUBCELL_FIELD')
        weight = budget.fraction(overlap/volume)
        weights.append(weight)
        coverage.append({'cell':label, 'cell_area_time':format_q(full), 'overlap_area_time':format_q(overlap),
                         'weight':format_q(weight), 'partially_used':0 < overlap < full})
    # Pairwise interior disjointness makes equality of these positive volumes a coverage proof up to measure zero.
    require(sum(weights) == 1, 'GRID_INCOMPLETE_TARGET_COVERAGE')
    mean = budget.fraction(sum(w*x for w,x in zip(weights,values,strict=True)))
    return mean, weights, volume, coverage


def _held_out(observation, expected, run_id, target_type, original, budget):
    vector._fields(observation, ('format','case','target','quantity','support','chart','value','partition','acquisition','upstream'),
                   'GRID_OBSERVATION')
    vector._label(observation['acquisition'])
    require(observation['format'] == OBSERVATION and observation['partition'] == 'validation' and
            all(vector._same(observation[k], expected[k]) for k in (*CONTEXT, 'support')) and
            observation['acquisition'] != run_id, 'GRID_HELD_OUT_TARGET')
    observed_type, obs_scale, obs_offset = unit(observation['chart'], budget)
    require(observed_type == target_type, 'GRID_QUANTITY_CHART')
    upstream = vector._fit_inputs(observation['upstream'])
    for key in upstream:
        original(key)
    observed = budget.fraction(vector._number(observation['value'])*obs_scale + obs_offset)
    return observed, obs_scale, upstream


def _covariance_image(transform, matrix, budget):
    left = [[budget.fraction(sum(a*b for a, b in zip(row, column, strict=True)))
             for column in zip(*matrix, strict=True)] for row in transform]
    return [[budget.fraction(sum(a*b for a, b in zip(row, column, strict=True)))
             for column in transform] for row in left]


def _joint_comparison(q, model, g, fit, grid_chart, target_chart, risk, original, document, roots, budget, adopted_digest):
    roster = document(q['observations'])
    vector._fields(roster, ('format', *CONTEXT, 'footprints'), 'GRID_FOOTPRINT_ROSTER')
    require(roster['format'] == ROSTER and all(roster[key] == q[key] for key in CONTEXT), 'GRID_FOOTPRINT_ROSTER')
    entries = roster['footprints']
    require(type(entries) is list and 2 <= len(entries) <= 8, 'GRID_FOOTPRINT_ROSTER')
    for entry in entries:
        vector._fields(entry, ('target', 'support', 'observation'), 'GRID_FOOTPRINT')
        vector._label(entry['target'])
        vector._digest(entry['observation'])
    names = [entry['target'] for entry in entries]
    sources = [entry['observation'] for entry in entries]
    require(len(set(names)) == len(set(sources)) == len(entries), 'GRID_FOOTPRINT_ROSTER')
    targets = [_box(entry['support']) for entry in entries]
    support = entries[0]['support']
    require(all(all(entry['support'][key] == support[key] for key in FRAME) for entry in entries),
            'GRID_COORDINATE_MISMATCH')
    scale, offset = grid_chart
    target_type, target_scale, target_offset = target_chart
    ids, boxes, values = _read_cells(g['cells'], support, scale, offset, budget)
    predicted, observed, obs_scales, weights, footprints = [], [], [], [], []
    holdout = {q['observations']}
    for entry, target in zip(entries, targets, strict=True):
        pin = entry['observation']
        observation = document(pin)
        expect = {**q, 'target': entry['target'], 'support': entry['support']}
        reading, obs_scale, upstream = _held_out(observation, expect, g['run_id'], target_type, original, budget)
        holdout.update((pin, *upstream))
        mean, row, volume, coverage = _transfer(ids, boxes, values, target, model['representation'], budget)
        predicted.append(mean)
        observed.append(reading)
        obs_scales.append(obs_scale)
        weights.append(row)
        footprints.append({**entry, 'acquisition': observation['acquisition'], 'acquisition_inputs': upstream,
                           'predicted_mean': format_q((mean-target_offset)/target_scale),
                           'observed_mean': format_q((reading-target_offset)/target_scale),
                           'target_area_time_m2_s': format_q(volume), 'coverage': coverage})
    law = document(q['joint_law'])
    vector._fields(law, ('format', 'case', 'grid', 'observations', 'target', 'coordinates',
                         'order', 'covariance', 'assumptions', 'estimation_inputs'), 'GRID_JOINT_ERROR')
    require(law['format'] == JOINT_MOMENTS and all(law[k] == q[k] for k in ('case', 'grid', 'observations', 'target'))
            and law['coordinates'] == 'raw-observed-and-cell-unit-products'
            and law['order'] == ([['observed', name] for name in names] + [['cell', name] for name in ids])
            and law['assumptions'] == list(JOINT_ASSUMPTIONS), 'GRID_JOINT_ERROR')
    estimation = vector._fit_inputs(law['estimation_inputs'])
    for pin in estimation:
        original(pin)
    prior = {q['model'], model['implementation'], q['grid'], g['configuration'], q['joint_law'], *fit, *estimation}
    require(prior.isdisjoint(holdout), 'GRID_DECLARED_VALIDATION_LEAKAGE')
    count = len(entries)
    size = count + len(ids)
    raw_matrix = law['covariance']
    require(type(raw_matrix) is list and len(raw_matrix) == size and
            all(type(row) is list and len(row) == size for row in raw_matrix), 'GRID_JOINT_ERROR_SHAPE')
    matrix = [[vector._number(entry) for entry in row] for row in raw_matrix]
    _, pivots = covariance_ldlt(raw_matrix)
    # First transfer the full law to the observed and predicted means in
    # reference units. The vector comparison then takes their joint difference.
    identity = [[int(i == j) for j in range(count)] for i in range(count)]
    transform = [[s * value for value in row] + [0] * len(ids) for s, row in zip(obs_scales, identity, strict=True)]
    transform.extend([0] * count + [scale * value for value in row] for row in weights)
    covariance = _covariance_image(transform, matrix, budget)
    diagnostic = vector._comparison(observed, predicted, [1] * count, [1] * count,
                                    [(row, 0) for row in identity], covariance, risk)
    return {
        'format': 'scicert-grid-average-validation-result/2', **diagnostic,
        **{key: q[key] for key in (*CONTEXT, 'chart')},
        'footprints': footprints, 'reference_joint_covariance': [[format_q(v) for v in row] for row in covariance],
        'source_covariance_rank': sum(p > 0 for p in pivots),
        'representation': model['representation'], 'complete_coverage_up_to_measure_zero': True,
        'run': g['run_id'], 'protocol_digest': adopted_digest, 'originals': sorted(roots),
        'source_lineage': {'grid': q['grid'], 'model': q['model'], 'implementation': model['implementation'],
                           'configuration': g['configuration'], 'fit_inputs': fit, 'observations': q['observations'],
                           'joint_law': q['joint_law'], 'moment_estimation_inputs': estimation},
        'conditional_law_assumptions': list(JOINT_ASSUMPTIONS), 'method': vector.METHOD, 'declared_risk': q['risk'],
        'partition_custody_independently_verified': False, 'prospective_adoption_independently_verified': False,
        'external_model_execution_verified': False, 'empirical_qualification_established': False,
        'native_verification_established': False,
    }


def evaluate_grid_observation(request: bytes, *, adopted_digest: str, attachments: Mapping[str,bytes]):
    """Recompute coverage, original chart readings and the joint error comparison."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, 'GRID_REQUEST_PIN')
    q = decode(request, vector.LIMITS)
    joint = type(q) is dict and q.get('format') == JOINT_REQUEST
    footprint_fields = ('observations',) if joint else ('support', 'observation')
    vector._fields(q, ('format', *CONTEXT, 'chart', 'geometry', 'model', 'grid', *footprint_fields,
                       'joint_law', 'method', 'risk'), 'GRID_REQUEST')
    require(q['format'] in (REQUEST, JOINT_REQUEST) and q['geometry'] == COORDINATES and q['method'] == vector.METHOD, 'GRID_METHOD')
    require(isinstance(attachments, Mapping), 'GRID_ORIGINALS')
    for label in CONTEXT:
        vector._label(q[label])
    risk = vector._number(q['risk'])
    require(0 < risk < 1, 'GRID_RISK')
    budget = Budget(vector.LIMITS)
    chart = unit(q['chart'], budget)
    roots = {}

    def original(key):
        vector._digest(key)
        if key not in roots:
            data = attachments.get(key)
            require(type(data) is bytes and 0 < len(data) <= 16_000_000 and raw_digest(data) == key, 'GRID_ORIGINAL')
            roots[key] = data
        return roots[key]

    def document(key):
        return decode(original(key), vector.LIMITS)

    model, g, fit = _read_grid(q, original, document)
    field_type, scale, offset = unit(g['chart'], budget)
    target_type, target_scale, target_offset = chart
    require(field_type == target_type, 'GRID_QUANTITY_CHART')
    if joint:
        return _joint_comparison(q, model, g, fit, (scale, offset), chart, risk, original, document, roots, budget, adopted_digest)

    target = _box(q['support'])
    ids, boxes, values = _read_cells(g['cells'], q['support'], scale, offset, budget)
    predicted, weights, volume, coverage = _transfer(ids, boxes, values, target, model['representation'], budget)
    observation = document(q['observation'])
    observed, obs_scale, upstream = _held_out(observation, q, g['run_id'], target_type, original, budget)
    law = document(q['joint_law'])
    vector._fields(law, ('format','case','grid','target','coordinates','order','covariance','assumptions','estimation_inputs'),
                   'GRID_JOINT_ERROR')
    require(law['format'] == MOMENTS and law['case'] == q['case'] and law['grid'] == q['grid'] and law['target'] == q['target']
            and law['coordinates'] == 'raw-observed-and-cell-unit-products' and law['assumptions'] == list(ASSUMPTIONS)
            and law['order'] == [['observed',q['target']], *[['cell',name] for name in ids]], 'GRID_JOINT_ERROR')
    estimation = vector._fit_inputs(law['estimation_inputs'])
    for key in estimation:
        original(key)
    prior = {q['model'],model['implementation'],q['grid'],g['configuration'],q['joint_law'],*fit,*estimation}
    require(prior.isdisjoint({q['observation'],*upstream}), 'GRID_DECLARED_VALIDATION_LEAKAGE')
    n = len(ids) + 1
    raw_matrix = law['covariance']
    require(type(raw_matrix) is list and len(raw_matrix) == n and all(type(r) is list and len(r) == n for r in raw_matrix),
            'GRID_JOINT_ERROR_SHAPE')
    matrix = [[vector._number(v) for v in r] for r in raw_matrix]
    _, pivots = covariance_ldlt(raw_matrix)
    # The linear image of the raw joint law in the coordinates (SI observed, SI transferred). Keep both cross blocks.
    obs_variance = budget.fraction(obs_scale**2 * matrix[0][0])
    cross = budget.fraction(obs_scale * scale * sum(w*s for w,s in zip(weights,matrix[0][1:],strict=True)))
    pred_variance = budget.fraction(scale**2 * sum(w*v*matrix[i+1][j+1]
                       for i,w in enumerate(weights) for j,v in enumerate(weights)))
    two = [[obs_variance,cross],[cross,pred_variance]]
    diagnostic = vector._comparison([observed],[predicted],[Fraction(1)],[Fraction(1)], [([Fraction(1)],Fraction(0))],two,risk)
    return {'format':'scicert-grid-average-validation-result/1', **diagnostic, 'quantity':q['quantity'],'target':q['target'],
            'support':q['support'],'chart':q['chart'],'predicted_mean':format_q((predicted-target_offset)/target_scale),
            'observed_mean':format_q((observed-target_offset)/target_scale),'reference_joint_covariance':[[format_q(v) for v in r] for r in two],
            'source_covariance_rank':sum(p > 0 for p in pivots),'target_area_time_m2_s':format_q(volume),'coverage':coverage,
            'representation':model['representation'],'partial_cell_reconstruction_used':any(c['partially_used'] for c in coverage),
            'case':q['case'],'run':g['run_id'],'acquisition':observation['acquisition'],'protocol_digest':adopted_digest,
            'originals':sorted(roots),'source_lineage':{'grid':q['grid'],'model':q['model'],'implementation':model['implementation'],
                'configuration':g['configuration'],'fit_inputs':fit,'observation':q['observation'],'acquisition_inputs':upstream,
                'joint_law':q['joint_law'],'moment_estimation_inputs':estimation},'conditional_law_assumptions':list(ASSUMPTIONS),
            'method':vector.METHOD,'declared_risk':q['risk'],'complete_coverage_up_to_measure_zero':True,
            'partition_custody_independently_verified':False,'prospective_adoption_independently_verified':False,
            'external_model_execution_verified':False,'empirical_qualification_established':False,'native_verification_established':False}


def grid_feedback_packet(request: bytes):
    """Material bound into the signed feedback for a previously committed request."""
    q = decode(request, vector.LIMITS)
    require(type(q) is dict and q.get('format') in (REQUEST, JOINT_REQUEST), 'GRID_REQUEST')
    joint = q['format'] == JOINT_REQUEST
    fields = ('grid', 'observations' if joint else 'observation', 'joint_law', 'model')
    for field in fields:
        vector._digest(q.get(field))
    return canonical({'format': 'scicert-grid-average-feedback/2' if joint else 'scicert-grid-average-feedback/1',
                      'request':raw_digest(request),
                      **{field:q[field] for field in fields}})


def verify_protected_grid_observation(request: bytes, *, adopted_digest, attachments, ledger, exposure, generation,
                                      checkpoint, trust, now, max_age):
    """Verify a one-use managed holdout family covering the observation and its raw inputs."""
    from scicert.campaign.validation_protocol import _confirmation_records

    result = evaluate_grid_observation(request, adopted_digest=adopted_digest, attachments=attachments)
    lineage = result['source_lineage']
    require(lineage['implementation'] == checkpoint, 'GRID_CHECKPOINT')
    if 'observations' in lineage:
        source = lineage['observations']
        support = result['footprints'][0]['support']
        acquisitions = {source}
        for footprint in result['footprints']:
            acquisitions.update((footprint['observation'], *footprint['acquisition_inputs']))
    else:
        source = lineage['observation']
        support = result['support']
        acquisitions = {source, *lineage['acquisition_inputs']}
    inputs = set(result['originals'])
    packet = raw_digest(grid_feedback_packet(request))
    dependencies = inputs | {adopted_digest,packet,checkpoint,generation}
    dependencies.update(support[k] for k in ('frame','time_datum'))
    if result['chart']['type']['kind'] == 'point':
        dependencies.add(result['chart']['type']['origin'])
    custody = _confirmation_records(ledger=ledger, trust=trust, now=now, max_age=max_age, sources={source},
                                    exposures={source:exposure}, dependencies=dependencies, suite=adopted_digest,
                                    packet_id=packet, checkpoint=checkpoint, generation=generation,
                                    separate_inputs=inputs-acquisitions, acquisition_families={source:acquisitions},
                                    incomplete_family_code='GRID_ACQUISITION_FAMILY_INCOMPLETE')
    return {**result, **custody,'partition_custody_independently_verified':True,
            'prospective_adoption_independently_verified':True,'adoption_scope':'before locally recorded managed access'}
