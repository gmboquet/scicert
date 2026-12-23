"""Typed, source-bound mathematical proof programs (development format 0.5).

This host elaborator checks content identities and selected graph structure.
The independent Lean decoder reconstructs the selected program from its original
bytes. Leaves contain actual owned source certificates, never receipt flags.
"""
from dataclasses import dataclass
import re

from .budget import Budget
from .codec import canonical, ingress, raw_digest
from .errors import require
from .graph import ObjectGraph
from ..numerics.csr import CSR
from ..numerics.rational import rational
from ..numerics.solver_source import verify_certificate as solver_certificate
from ..evidence.bounded_iid import verify_certificate as mean_certificate, ASSUMPTIONS

FORMAT = 'scicert-proof-program/0.5'
REQUEST_FORMAT = 'scicert-proof-request/0.5'
MAX_PROGRAM_BYTES = 16384
MAX_REQUEST_BYTES = 8192
FORMULA_DEPTH = 32
GRAPH_DEPTH = 256


def fields(value, names, code='PROOF_FIELDS'):
    require(type(value) is dict and set(value) == set(names), code)
    return value


def identity(value):
    require(type(value) is str and re.fullmatch(r'sha256:[0-9a-f]{64}', value) is not None,
            'DIGEST_TYPE')
    return value


def reference(value, kind):
    fields(value, ['digest', 'kind', 'schema_version'], 'PROOF_REFERENCE')
    identity(value['digest'])
    require(value['kind'] == kind and value['schema_version'] == '0.5', 'PROOF_REFERENCE')
    return value['digest']


def descriptor(value):
    fields(value, ['sha256', 'bytes', 'media_type'], 'PROOF_ATTACHMENT')
    identity(value['sha256'])
    require(type(value['bytes']) is int and 0 <= value['bytes'] <= 16384 and
            value['media_type'] == 'application/json', 'PROOF_ATTACHMENT')
    return value


def formula(value, budget, depth=FORMULA_DEPTH):
    """Check a formula's syntax and typed parameters, not its truth."""
    budget.tick()
    require(depth > 0 and type(value) is dict, 'PROOF_FORMULA_DEPTH')
    tag = value.get('tag')
    if tag in ('true', 'false'):
        fields(value, ['tag'])
    elif tag in ('and', 'implies'):
        fields(value, ['tag', 'left', 'right'])
        formula(value['left'], budget, depth-1)
        formula(value['right'], budget, depth-1)
    elif tag == 'atom':
        fields(value, ['tag', 'profile', 'claim'])
        c = value['claim']
        bits = min(budget.limits.input_integer_bits, 4096)
        if value['profile'] == 'solver/v1':
            fields(c, ['format', 'operator', 'rhs', 'candidate', 'qoi', 'coordinate_radius'])
            require(c['format'] == 'scicert-linear-solve-claim/0.1', 'PROOF_ATOM')
            a = fields(c['operator'], ['kind', 'n', 'rows', 'columns', 'values'])
            require(a['kind'] == 'csr/v1' and type(a['n']) is int and a['n'] <= 100000,
                    'PROOF_ATOM')
            require(type(a['rows']) is list and all(type(x) is int and 0 <= x <= 2000000 for x in a['rows'])
                    and type(a['columns']) is list and all(type(x) is int and 0 <= x <= 99999 for x in a['columns']),
                    'PROOF_ATOM')
            CSR(a['n'], a['rows'], a['columns'], a['values'], budget)
            for q in a['values']:
                budget.fraction(rational(q, bits))
            for name in ('rhs', 'candidate'):
                require(type(c[name]) is list and len(c[name]) == a['n'], 'PROOF_ATOM')
                for q in c[name]:
                    budget.fraction(rational(q, bits))
            if c['qoi'] is not None:
                qoi = fields(c['qoi'], ['offset', 'weights'])
                budget.fraction(rational(qoi['offset'], bits))
                require(type(qoi['weights']) is list and len(qoi['weights']) == a['n'], 'PROOF_ATOM')
                for q in qoi['weights']:
                    budget.fraction(rational(q, bits))
            budget.fraction(rational(c['coordinate_radius'], bits))
        elif value['profile'] == 'unit-scale/v1':
            from .unit_scale import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'fem-unit-mean/v1':
            from .unit_fem_mean import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'fem-typed-integral/v1':
            from .scientific_context import validate_integral
            validate_integral(c,budget)
        elif value['profile'] == 'fem-typed-mean/v1':
            from .scientific_context import validate_mean
            validate_mean(c,budget)
        elif value['profile'] == 'fem-mean/v1':
            from ..evidence.fem_mean import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'fem-box-mean/v1':
            from ..evidence.fem_mean import validate_box
            validate_box(c,budget)
        elif value['profile'] == 'fem-integral/v1':
            from ..numerics.fem_integral import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'fem-family/v1':
            from ..numerics.fem_family import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'fem-tensor-family/v1':
            from ..numerics.fem_family import validate_tensor_claim
            validate_tensor_claim(c,budget)
        elif value['profile'] == 'fem-tensor-integral/v1':
            from ..numerics.fem_integral import validate_tensor_claim
            validate_tensor_claim(c,budget)
        elif value['profile'] == 'equilibrated-flux-p1-tensor/v1':
            from ..numerics.equilibrated_flux_certificates import TENSOR_FORMAT, verify_equilibrated_flux
            require(type(c) is dict and c.get('format') == TENSOR_FORMAT, 'EQUILIBRATED_FLUX_FORMAT')
            verify_equilibrated_flux(c,budget=budget)
        elif value['profile'] == 'fem-energy/v1':
            from ..numerics.fem_source import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'bounded-iid/v1':
            fields(c, ['format', 'count', 'support', 'numerical_error', 'sampling_radius',
                       'total_radius', 'risk', 'target'])
            require(c['format'] == 'scicert-bounded-iid-claim/0.1' and
                    c['target'] == 'common-expectation/v1' and type(c['count']) is int and
                    0 < c['count'] <= 2147483647, 'PROOF_ATOM')
            support = fields(c['support'], ['lower', 'upper'])
            for q in [support['lower'], support['upper'], *(c[k] for k in
                      ['numerical_error', 'sampling_radius', 'total_radius', 'risk'])]:
                budget.fraction(rational(q, min(bits, 256)))
        elif value['profile'] == 'affine-family/v1':
            from ..numerics.affine_family import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'affine-mean/v1':
            from ..numerics.affine_family import validate_mean_claim
            validate_mean_claim(c,budget)
        elif value['profile'] == 'importance-event/v1':
            from ..evidence.importance_event import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'failure-budget/v1':
            from ..evidence.failure_budget import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'input-bridge/v1':
            from ..evidence.input_bridge import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'mean-report/v1':
            from ..evidence.mean_report import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'uniform-box-mean/v1':
            from ..evidence.uniform_box import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'conformal/v1':
            from ..evidence.conformal import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'conformal-family/v1':
            from ..evidence.conformal import validate_family
            validate_family(c,budget)
        elif value['profile'] == 'conformal-cutoff/v1':
            from ..evidence.conformal import validate_cutoff
            validate_cutoff(c,budget)
        elif value['profile'] == 'conformal-report/v1':
            from ..evidence.conformal import validate_report
            validate_report(c,budget)
        elif value['profile'] == 'sequential/v1':
            from ..evidence.sequential import validate_claim
            validate_claim(c,budget)
        elif value['profile'] == 'sequential-predictable/v1':
            from ..evidence.sequential import validate_predictable
            validate_predictable(c,budget)
        elif value['profile'] == 'sequential-family/v1':
            from ..evidence.sequential import validate_family
            validate_family(c,budget)
        elif value['profile'] == 'measure-eval/v1':
            from .measures import validate_calculation
            validate_calculation(c,budget)
        elif value['profile'] == 'unit-mean/v1':
            from .measures import validate_unit_mean
            validate_unit_mean(c,budget)
        else:
            require(False, 'UNSUPPORTED_PROOF_ATOM')
    else:
        require(False, 'PROOF_FORMULA')
    return value


RULE_FIELDS = {
    'unit-scale/v1': ('witness',),
    'fem-unit-mean/v1': ('output','procedure','energy_witness','output_witness'),
    'fem-typed-integral/v1': ('family','output'), 'fem-typed-mean/v1': ('output','procedure'),
    'fem-energy-source/v1': ('source', 'request'),
    'solver-source/v1': ('source', 'request'), 'bounded-iid-source/v1': ('source', 'request'),
    'assume/v1': ('assumption',), 'truth/v1': (),
    'and-intro/v1': ('first', 'second'), 'and-left/v1': ('source',),
    'and-right/v1': ('source',), 'false-elim/v1': ('source',),
    'implies-apply/v1': ('implication', 'argument'),
    'implies-intro/v1': ('assumption', 'source'),
    'cut/v1': ('assumption', 'source', 'replacement'), 'validate/v1': ('source', 'check'),
    'fem-mean/v1': ('output','statistics'), 'fem-box-mean/v1': ('source',),
    'fem-integral/v1': ('family','witness'),
    'fem-tensor-integral/v1': ('family','witness'),
    'fem-family/v1': ('coefficients',), 'fem-tensor-family/v1': ('coefficients',),
    'affine-family/v1': ('coefficients',), 'affine-mean/v1': ('family', 'statistics'),
    'measure-eval/v1': (), 'unit-mean/v1': ('source',),
    'uniform-box-mean/v1': ('source',),
    'mean-report/v1': ('source',), 'input-bridge/v1': ('source',), 'failure-budget/v1': ('source',),
    'conformal/v1': (), 'conformal-cutoff/v1': (),
    'conformal-family/v1': ('family','procedure'), 'conformal-report/v1': ('prediction','cutoff'),
    'sequential/v1': ('witness',), 'sequential-predictable/v1': (),
    'sequential-family/v1': ('family','procedure'),
    'importance-event/v1': ('family','degree'),
}
LEAF_METHODS = {'solver-source/v1': 'solver/v1', 'bounded-iid-source/v1': 'bounded-iid/v1',
                'fem-energy-source/v1': 'fem-energy/v1'}


def rule(value):
    require(type(value) is dict and type(value.get('method')) is str and
            value['method'] in RULE_FIELDS, 'UNSUPPORTED_PROOF_RULE')
    method = value['method']
    fields(value, ['method', *RULE_FIELDS[method]], 'PROOF_RULE_FIELDS')
    premises, declarations = [], []
    for key in RULE_FIELDS[method]:
        if key == 'degree':
            require(type(value[key]) is int and 0<=value[key]<=32,'IMPORTANCE_DEGREE');continue
        if key in ('witness','energy_witness','output_witness'):
            if method in ('unit-scale/v1','fem-unit-mean/v1'):
                from .unit_scale import validate_witness
            elif method in ('fem-integral/v1','fem-tensor-integral/v1'):
                from ..numerics.fem_integral import validate_witness
            else:
                from ..evidence.sequential import validate_witness
            validate_witness(value[key]); continue
        if method in ('affine-family/v1','fem-family/v1','fem-tensor-family/v1'):
            code = ('FEM_TENSOR_FAMILY_COEFFICIENT_COUNT' if method == 'fem-tensor-family/v1'
                    else 'AFFINE_COEFFICIENT_COUNT')
            require(type(value[key]) is list and 0 < len(value[key]) <= 16, code)
            premises.extend(reference(r,'certificate') for r in value[key])
        elif method in LEAF_METHODS:
            descriptor(value[key])
        elif key == 'assumption':
            declarations.append(reference(value[key], 'assumption'))
        else:
            premises.append(reference(value[key], 'certificate'))
    return premises, declarations


@dataclass(frozen=True)
class Program:
    packet: bytes
    request: bytes
    selected: bytes
    leaves: tuple  # (node id, profile, immutable certificate, source bytes, request bytes)
    blobs: tuple   # (descriptor canonical bytes, original bytes)
    effects: tuple
    validation_assumptions: tuple
    validation_checks: bytes = b'[]'

    def selection(self):
        return ingress(self.selected)

    def goal(self):
        return ingress(self.request)


def inventory(packet, budget=None):
    """Validate bounded global structure without asserting any claim's truth."""
    budget = budget or Budget()
    packet = packet if type(packet) is bytes else canonical(packet, budget.limits)
    require(len(packet) <= MAX_PROGRAM_BYTES, 'PROOF_PROGRAM_BYTE_LIMIT')
    document = fields(ingress(packet, budget.limits), ['format', 'objects', 'roots', 'attachments'])
    require(document['format'] == FORMAT, 'PROOF_PROGRAM_FORMAT')
    entries, roots, manifest = document['objects'], document['roots'], document['attachments']
    require(type(entries) is list and 0 < len(entries) <= 256 and type(roots) is list and
            0 < len(roots) <= 64 and type(manifest) is list and len(manifest) <= 512,
            'PROOF_PROGRAM_LIMIT')
    for entry in entries:
        fields(entry, ['digest', 'object'])
        identity(entry['digest'])
        obj = fields(entry['object'], ['kind', 'schema_version', 'payload'])
        require(obj['kind'] in ('assumption', 'certificate') and obj['schema_version'] == '0.5',
                'PROOF_OBJECT_TYPE')
    root_ids = [reference(r, 'certificate') for r in roots]
    require(len(set(root_ids)) == len(root_ids), 'DUPLICATE_ROOT')
    for item in manifest:
        descriptor(item)
    graph = ObjectGraph(document, budget)
    graph.inventory_reachable(roots)
    return packet, document, graph


def elaborate(packet, request, attachments, budget=None):
    budget = budget or Budget()
    packet, document, graph = inventory(packet, budget)
    roots = document['roots']
    root_ids = [r['digest'] for r in roots]
    require(request is not None, 'PROOF_REQUEST_REQUIRED', 'Supply a separate exact root, claim and assumption request')
    request = request if type(request) is bytes else canonical(request, budget.limits)
    require(len(request) <= MAX_REQUEST_BYTES, 'PROOF_REQUEST_BYTE_LIMIT')
    goal = fields(ingress(request, budget.limits), ['format', 'source', 'index', 'expected', 'claim', 'assumptions'])
    require(goal['format'] == REQUEST_FORMAT and goal['source'] == raw_digest(packet), 'PROOF_REQUEST_SOURCE')
    require(type(goal['index']) is int and 0 <= goal['index'] < len(roots), 'PROOF_REQUEST_ROOT')
    expected = reference(goal['expected'], 'certificate')
    require(root_ids[goal['index']] == expected, 'PROOF_REQUEST_ROOT')
    formula(goal['claim'], budget)
    require(type(goal['assumptions']) is list, 'PROOF_REQUEST_ASSUMPTIONS')
    requested_ids = [reference(r, 'assumption') for r in goal['assumptions']]
    require(len(set(requested_ids)) == len(requested_ids), 'PROOF_REQUEST_ASSUMPTIONS')
    graph.order(goal['expected'])  # exact hashes, kinds, cycle and depth checks
    nodes, declarations, built, leaves, blobs = [], [], {}, [], {}
    validation_checks = []
    declared, active = set(), set()

    def declare(key):
        if key in declared:
            return
        payload = graph.resolve({'digest': key, 'kind': 'assumption', 'schema_version': '0.5'})
        fields(payload, ['category', 'claim'])
        require(payload['category'] == 'mathematical', 'NONMATHEMATICAL_ASSUMPTION')
        formula(payload['claim'], budget)
        declarations.append({'reference': key, 'claim': payload['claim']})
        declared.add(key)

    def get_blob(ref):
        require(attachments is not None and ref['sha256'] in attachments, 'PROOF_ATTACHMENT_MISSING', ref['sha256'])
        raw = attachments[ref['sha256']]
        require(type(raw) is bytes and len(raw) == ref['bytes'] and raw_digest(raw) == ref['sha256'],
                'PROOF_ATTACHMENT_IDENTITY')
        blobs[ref['sha256']] = (canonical(ref, budget.limits), raw)
        return raw

    def same(first, second):
        return canonical(first, budget.limits) == canonical(second, budget.limits)

    def visit(key, depth=GRAPH_DEPTH):
        budget.tick()
        if key in built:
            return built[key]
        require(depth > 0 and key not in active, 'DEPENDENCY_CYCLE')
        active.add(key)
        payload = graph.resolve({'digest': key, 'kind': 'certificate', 'schema_version': '0.5'})
        fields(payload, ['conclusion', 'premises', 'rule'])
        claim, operation = payload['conclusion'], payload['rule']
        formula(claim, budget)
        premise_ids, assumption_ids = rule(operation)
        require(type(payload['premises']) is list and
                [reference(p, 'certificate') for p in payload['premises']] == premise_ids,
                'PROOF_PREMISES')
        for a in assumption_ids:
            declare(a)
        children = [visit(p, depth-1) for p in premise_ids]
        method = operation['method']
        effects, validation = set(), set().union(*(c[2] for c in children))
        if method == 'importance-event/v1':
            from ..evidence.importance_event import check_claim
            require(claim['tag']=='atom' and claim['profile']=='importance-event/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='affine-family/v1',
                    'IMPORTANCE_PREMISE_TYPE')
            check_claim(claim['claim'],children[0][0]['claim'],operation['degree'],budget)
            effects=children[0][1]
        elif method == 'failure-budget/v1':
            from ..evidence.failure_budget import check_claim
            require(claim['tag']=='atom' and claim['profile']=='failure-budget/v1' and children[0][0]['tag']=='atom' and children[0][0]['profile']=='input-bridge/v1','FAILURE_BUDGET_PREMISE_TYPE')
            check_claim(claim['claim'],children[0][0]['claim'],budget)
            effects=children[0][1]
        elif method == 'input-bridge/v1':
            from ..evidence.input_bridge import check_claim
            require(claim['tag']=='atom' and claim['profile']=='input-bridge/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='mean-report/v1', 'INPUT_BRIDGE_PREMISE_TYPE')
            check_claim(claim['claim'],children[0][0]['claim'],budget)
            effects=children[0][1]
        elif method == 'mean-report/v1':
            from ..evidence.mean_report import check_claim
            require(claim['tag']=='atom' and claim['profile']=='mean-report/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='uniform-box-mean/v1',
                    'MEAN_REPORT_PREMISE_TYPE')
            check_claim(claim['claim'],children[0][0]['claim'],budget)
            effects=children[0][1]
        elif method == 'uniform-box-mean/v1':
            from ..evidence.uniform_box import check_claim
            require(claim['tag']=='atom' and claim['profile']=='uniform-box-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='affine-mean/v1',
                    'UNIFORM_BOX_PREMISE_TYPE')
            check_claim(claim['claim'],children[0][0]['claim'],budget)
            effects=children[0][1]
        elif method == 'conformal/v1':
            from ..evidence.conformal import check_claim
            require(claim['tag']=='atom' and claim['profile']=='conformal/v1','CONFORMAL_PREMISE_TYPE')
            check_claim(claim['claim'],budget)
        elif method == 'conformal-cutoff/v1':
            from ..evidence.conformal import check_cutoff
            require(claim['tag']=='atom' and claim['profile']=='conformal-cutoff/v1','CONFORMAL_PREMISE_TYPE')
            check_cutoff(claim['claim'],budget)
        elif method == 'conformal-family/v1':
            from ..evidence.conformal import check_family
            require(claim['tag']=='atom' and claim['profile']=='conformal-family/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='affine-family/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='conformal/v1','CONFORMAL_PREMISE_TYPE')
            check_family(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'conformal-report/v1':
            from ..evidence.conformal import check_report
            require(claim['tag']=='atom' and claim['profile']=='conformal-report/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='conformal-family/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='conformal-cutoff/v1','CONFORMAL_PREMISE_TYPE')
            check_report(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'sequential/v1':
            from ..evidence.sequential import check_witness
            require(claim['tag']=='atom' and claim['profile']=='sequential/v1','SEQUENTIAL_PREMISE_TYPE')
            check_witness(claim['claim'],operation['witness'],budget)
        elif method == 'sequential-predictable/v1':
            from ..evidence.sequential import check_predictable
            require(claim['tag']=='atom' and claim['profile']=='sequential-predictable/v1',
                    'SEQUENTIAL_PREDICTABLE_PREMISE_TYPE')
            check_predictable(claim['claim'],budget)
        elif method == 'sequential-family/v1':
            from ..evidence.sequential import check_family
            require(claim['tag']=='atom' and claim['profile']=='sequential-family/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='affine-family/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='sequential/v1','SEQUENTIAL_PREMISE_TYPE')
            check_family(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'measure-eval/v1':
            from .measures import check_calculation
            require(claim['tag']=='atom' and claim['profile']=='measure-eval/v1','MEASURE_PREMISE_TYPE')
            check_calculation(claim['claim'],budget)
        elif method == 'unit-mean/v1':
            from .measures import check_unit_mean
            require(claim['tag']=='atom' and claim['profile']=='unit-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='affine-mean/v1','MEASURE_PREMISE_TYPE')
            check_unit_mean(claim['claim'],children[0][0]['claim'],budget)
            effects=children[0][1]
        elif method == 'unit-scale/v1':
            from .unit_scale import check
            require(claim['tag']=='atom' and claim['profile']=='unit-scale/v1','UNIT_SCALE_PREMISE_TYPE')
            check(claim['claim'],operation['witness'],budget)
        elif method == 'fem-unit-mean/v1':
            from .unit_fem_mean import check
            require(claim['tag']=='atom' and claim['profile']=='fem-unit-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-typed-integral/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='fem-box-mean/v1',
                    'UNIT_FEM_MEAN_PREMISE_TYPE')
            check(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],
                  operation['energy_witness'],operation['output_witness'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'fem-typed-integral/v1':
            from .scientific_context import check_integral
            require(claim['tag']=='atom' and claim['profile']=='fem-typed-integral/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-family/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='fem-integral/v1',
                    'SCIENTIFIC_PREMISE_TYPE')
            check_integral(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'fem-typed-mean/v1':
            from .scientific_context import check_mean
            require(claim['tag']=='atom' and claim['profile']=='fem-typed-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-typed-integral/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='fem-box-mean/v1',
                    'SCIENTIFIC_PREMISE_TYPE')
            check_mean(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'fem-mean/v1':
            from ..evidence.fem_mean import check
            require(claim['tag']=='atom' and claim['profile']=='fem-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-integral/v1' and
                    children[1][0]['tag']=='atom' and children[1][0]['profile']=='bounded-iid/v1',
                    'FEM_MEAN_PREMISE_TYPE')
            check(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects=children[0][1] | children[1][1]
        elif method == 'fem-box-mean/v1':
            from ..evidence.fem_mean import check_box
            require(claim['tag']=='atom' and claim['profile']=='fem-box-mean/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-mean/v1',
                    'FEM_BOX_MEAN_PREMISE_TYPE')
            check_box(claim['claim'],children[0][0]['claim'],budget);effects=children[0][1]
        elif method == 'fem-integral/v1':
            from ..numerics.fem_integral import check
            require(claim['tag']=='atom' and claim['profile']=='fem-integral/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-family/v1',
                    'FEM_INTEGRAL_PREMISE_TYPE')
            check(claim['claim'],children[0][0]['claim'],operation['witness'],budget)
            effects=children[0][1]
        elif method == 'fem-family/v1':
            from ..numerics.fem_family import check_coefficients
            require(claim['tag']=='atom' and claim['profile']=='fem-family/v1' and
                    all(c[0]['tag']=='atom' and c[0]['profile']=='fem-energy/v1' for c in children),
                    'FEM_FAMILY_PREMISE_TYPE')
            check_coefficients(claim['claim'],[c[0]['claim'] for c in children],budget)
            effects=set().union(*(c[1] for c in children))
        elif method == 'fem-tensor-integral/v1':
            from ..numerics.fem_integral import check_tensor
            require(claim['tag']=='atom' and claim['profile']=='fem-tensor-integral/v1' and
                    children[0][0]['tag']=='atom' and children[0][0]['profile']=='fem-tensor-family/v1',
                    'FEM_TENSOR_INTEGRAL_PREMISE_TYPE')
            check_tensor(claim['claim'],children[0][0]['claim'],operation['witness'],budget)
            effects=children[0][1]
        elif method == 'fem-tensor-family/v1':
            from ..numerics.fem_family import check_tensor_coefficients
            require(claim['tag']=='atom' and claim['profile']=='fem-tensor-family/v1' and
                    all(c[0]['tag']=='atom' and c[0]['profile']=='equilibrated-flux-p1-tensor/v1'
                        for c in children), 'FEM_TENSOR_FAMILY_PREMISE_TYPE')
            check_tensor_coefficients(claim['claim'],[c[0]['claim'] for c in children],budget)
            effects=set().union(*(c[1] for c in children))
        elif method == 'affine-family/v1':
            from ..numerics.affine_family import check_coefficients
            require(claim['tag'] == 'atom' and claim['profile'] == 'affine-family/v1' and
                    all(c[0]['tag'] == 'atom' and c[0]['profile'] == 'solver/v1' for c in children),
                    'AFFINE_PREMISE_TYPE')
            check_coefficients(claim['claim'],[c[0]['claim'] for c in children],budget)
            effects = set().union(*(c[1] for c in children))
        elif method == 'affine-mean/v1':
            from ..numerics.affine_family import check_mean
            require(claim['tag'] == 'atom' and claim['profile'] == 'affine-mean/v1' and
                    children[0][0]['tag'] == 'atom' and children[0][0]['profile'] == 'affine-family/v1' and
                    children[1][0]['tag'] == 'atom' and children[1][0]['profile'] == 'bounded-iid/v1',
                    'AFFINE_PREMISE_TYPE')
            check_mean(claim['claim'],children[0][0]['claim'],children[1][0]['claim'],budget)
            effects = children[0][1] | children[1][1]
        elif method in LEAF_METHODS:
            profile = LEAF_METHODS[method]
            raw, wanted = get_blob(operation['source']), get_blob(operation['request'])
            from ..numerics.fem_source import verify_certificate as fem_certificate
            checker = {'solver/v1':solver_certificate, 'bounded-iid/v1':mean_certificate,
                       'fem-energy/v1':fem_certificate}[profile]
            certificate = checker(raw, requested_claim=wanted, budget=budget)
            require(same(claim, {'tag': 'atom', 'profile': profile, 'claim': certificate.claim()}), 'PROOF_LEAF_CLAIM')
            require(len(leaves) < 16, 'PROOF_LEAF_LIMIT')
            leaves.append((key, profile, certificate, raw, wanted))
        elif method == 'assume/v1':
            wanted = next(d['claim'] for d in declarations if d['reference'] == assumption_ids[0])
            require(same(claim, wanted), 'PROOF_RULE_CLAIM')
            effects = set(assumption_ids)
        elif method == 'truth/v1':
            require(same(claim, {'tag': 'true'}), 'PROOF_RULE_CLAIM')
        elif method == 'and-intro/v1':
            require(same(claim, {'tag': 'and', 'left': children[0][0], 'right': children[1][0]}), 'PROOF_RULE_CLAIM')
            effects = children[0][1] | children[1][1]
        elif method in ('and-left/v1', 'and-right/v1'):
            source = children[0][0]
            require(source['tag'] == 'and', 'PROOF_RULE_CLAIM')
            require(same(claim, source['left' if method == 'and-left/v1' else 'right']), 'PROOF_RULE_CLAIM')
            effects = children[0][1]
        elif method == 'implies-apply/v1':
            require(same(children[0][0], {'tag': 'implies', 'left': children[1][0], 'right': claim}), 'PROOF_RULE_CLAIM')
            effects = children[0][1] | children[1][1]
        elif method == 'implies-intro/v1':
            premise = next(d['claim'] for d in declarations if d['reference'] == assumption_ids[0])
            require(same(claim, {'tag': 'implies', 'left': premise, 'right': children[0][0]}), 'PROOF_RULE_CLAIM')
            effects = children[0][1] - set(assumption_ids)
        elif method == 'cut/v1':
            premise = next(d['claim'] for d in declarations if d['reference'] == assumption_ids[0])
            require(same(claim, children[0][0]) and same(children[1][0], premise), 'PROOF_RULE_CLAIM')
            effects = (children[0][1] - set(assumption_ids)) | children[1][1]
        elif method == 'validate/v1':
            require(same(claim, children[0][0]), 'PROOF_RULE_CLAIM')
            effects = children[0][1]
            check_claim, check_effects, check_validation = children[1]
            validation |= check_effects
            validation_checks.append({
                'node': {'digest': key, 'kind': 'certificate', 'schema_version': '0.5'},
                'source': operation['source'], 'check': operation['check'],
                'check_claim_sha256': raw_digest(canonical(check_claim, budget.limits)),
                'assumptions': sorted(check_effects),
                'validation_assumptions': sorted(check_validation),
                'scope': 'MATHEMATICAL_VALIDATION_BRANCH',
            })
        elif method == 'false-elim/v1':
            require(same(children[0][0], {'tag': 'false'}), 'PROOF_RULE_CLAIM')
            effects = children[0][1]
        nodes.append({'reference': key, 'claim': claim, 'rule': operation})
        active.remove(key)
        built[key] = claim, effects, validation
        return built[key]

    claim, effects, validation = visit(expected)
    require(same(goal['claim'], claim), 'PROOF_REQUEST_CLAIM')
    require(set(requested_ids) == effects, 'PROOF_REQUEST_ASSUMPTIONS')
    selected = {'declarations': declarations, 'nodes': nodes, 'root': expected}
    return Program(packet, request, canonical(selected, budget.limits), tuple(leaves),
                   tuple(blobs[k] for k in sorted(blobs)), tuple(sorted(effects)), tuple(sorted(validation)),
                   canonical(validation_checks, budget.limits))


def root_obligations(receipt):
    """Expose the selected proposition's distinct conditions of use."""
    conditions = {
        'proof_assumptions': receipt['assumptions'],
        'validation_assumptions': receipt['validation_assumptions'],
        'root_semantic_conditions': receipt.get('root_semantic_conditions', []),
        'statistical_semantic_conditions': receipt.get('statistical_semantic_conditions', []),
        'native_proof_pending': not receipt['kernel_checked'],
    }
    application = receipt.get('application_conditions')
    if type(application) is dict and application.get('discharged') is False:
        conditions['application_conditions'] = application
    return conditions


def outcome(program, budget=None):
    budget = budget or Budget()
    goal = program.goal()['claim']
    family_root = goal['tag'] == 'atom' and goal['profile'] in ('affine-family/v1','affine-mean/v1','unit-mean/v1','uniform-box-mean/v1','mean-report/v1','input-bridge/v1','failure-budget/v1','sequential-family/v1','conformal-family/v1','conformal-report/v1')
    root_conditions = []
    def conditions(formula):
        if formula['tag'] == 'atom':
            if formula['profile'] == 'bounded-iid/v1':
                root_conditions.extend(ASSUMPTIONS)
            elif formula['profile'] in ('conformal/v1','conformal-family/v1','conformal-report/v1'):
                from ..evidence.conformal import ASSUMPTIONS as CONFORMAL_ASSUMPTIONS
                root_conditions.extend(CONFORMAL_ASSUMPTIONS if formula['profile']=='conformal/v1' else
                    [x for x in CONFORMAL_ASSUMPTIONS if not x.startswith('uniform-')])
            elif formula['profile'] in ('sequential/v1','sequential-family/v1'):
                from ..evidence.sequential import ASSUMPTIONS as SEQUENTIAL_ASSUMPTIONS
                root_conditions.extend(SEQUENTIAL_ASSUMPTIONS if formula['profile']=='sequential/v1' else
                    [x for x in SEQUENTIAL_ASSUMPTIONS if not x.startswith('uniform-per-observation')])
            elif formula['profile'] == 'sequential-predictable/v1':
                from ..evidence.sequential import PREDICTABLE_ASSUMPTIONS
                root_conditions.extend(PREDICTABLE_ASSUMPTIONS)
            elif formula['profile']=='fem-mean/v1':
                root_conditions.extend(['probability-measure','independent-ae-measurable-pde-outputs',
                    'common-expectation-under-input-law'])
            elif formula['profile'] in ('affine-mean/v1','unit-mean/v1'):
                root_conditions.extend(['probability-measure','inputs-in-declared-continuous-parameter-box',
                    'independent-ae-measurable-model-outputs','common-expectation-under-input-law'])
        elif formula['tag'] in ('and','implies'):
            conditions(formula['left']);conditions(formula['right'])
    conditions(goal)
    fem_family_root=goal['tag']=='atom' and goal['profile']=='fem-family/v1'
    fem_integral_root=goal['tag']=='atom' and goal['profile']=='fem-integral/v1'
    fem_tensor_family_root=goal['tag']=='atom' and goal['profile']=='fem-tensor-family/v1'
    fem_tensor_integral_root=goal['tag']=='atom' and goal['profile']=='fem-tensor-integral/v1'
    fem_mean_root=goal['tag']=='atom' and goal['profile'] in ('fem-mean/v1','fem-box-mean/v1')
    fem_box_mean_root=fem_mean_root and goal['profile']=='fem-box-mean/v1'
    typed_fem_root=goal['tag']=='atom' and goal['profile'] in ('fem-typed-integral/v1','fem-typed-mean/v1')
    typed_mean_root=typed_fem_root and goal['profile']=='fem-typed-mean/v1'
    unit_scale_root=goal['tag']=='atom' and goal['profile']=='unit-scale/v1'
    unit_fem_root=goal['tag']=='atom' and goal['profile']=='fem-unit-mean/v1'
    target = {}
    if unit_scale_root:
        from .unit_scale import target_identity
        target.update(unit_scale=goal['claim'],target_identity=target_identity(goal['claim'],budget),
            unit_scale_bounds_established=False,target_identity_hash_in_host_tcb=True,
            physical_unit_calibration_established=False)
    if unit_fem_root:
        from .unit_fem_mean import display,target_identity
        from .scientific_context import target_identity as reference_identity
        target.update(unit_fem_mean=display(goal['claim'],budget),
            target_identity=target_identity(goal['claim'],budget),
            reference_target_identity=reference_identity(goal['claim']['base'],budget,mean=True),
            target_identity_hash_in_host_tcb=True,scientific_reference_context_established=False,
            unit_scale_bounds_established=False,unit_reading_coverage_established=False,
            reference_mean_theorems_established=False,uniform_pde_energy_established=False,
            uniform_integral_output_established=False,mathematical_sampling_conditions_discharged=False,
            physical_unit_calibration_established=False,physical_coordinate_correspondence_established=False,
            converted_center_enclosure_established=False,floating_execution_established=False,
            realized_target_membership_established=False,
            mean_target_scope='Expectation of the actual weak-PDE integral divided by the actual positive output unit scale; same shared product-uniform input law; exact algebraic predictor center')
    if fem_mean_root:
        from ..evidence.fem_mean import display,target_identity,law_identity
        target.update(fem_mean=display(goal['claim'],budget,canonical_law=fem_box_mean_root),
            conditional_fem_mean_theorem_established=False,canonical_fem_mean_coverage_established=False,
            mathematical_sampling_conditions_discharged=False,acquisition_law_conformance_established=False,
            realized_target_membership_established=False,target_identity_hash_in_host_tcb=True,
            mean_target_scope=('Expectation of the actual weak-PDE weighted integral under the concrete product-uniform input law' if fem_box_mean_root else
                'Expectation of the actual weak-PDE weighted integral under each input law satisfying the explicit theorem hypotheses'))
        if fem_box_mean_root:target.update(target_identity=target_identity(goal['claim'],budget),
            canonical_law_identity=law_identity(goal['claim'],budget))
    if fem_integral_root:
        from ..numerics.fem_integral import display,model_identity
        target.update(fem_integral=display(goal['claim'],budget),uniform_integral_output_established=False,
                      target_identity=model_identity(goal['claim'],budget))
    if fem_family_root:
        from ..numerics.fem_family import display,model_identity
        target.update(fem_family=display(goal['claim'],budget),uniform_pde_energy_established=False,
                      target_identity=model_identity(goal['claim'],budget))
    if fem_tensor_family_root:
        from ..numerics.fem_family import display_tensor,tensor_model_identity
        target.update(fem_tensor_family=display_tensor(goal['claim'],budget),
                      uniform_pde_energy_established=False,uniform_integral_output_established=False,
                      native_original_byte_closure_established=False,common_proof_graph_routed=True,
                      target_identity=tensor_model_identity(goal['claim'],budget))
    if fem_tensor_integral_root:
        from ..numerics.fem_integral import display_tensor,tensor_model_identity
        target.update(fem_tensor_integral=display_tensor(goal['claim'],budget),
                      uniform_pde_energy_established=False,uniform_integral_output_established=False,
                      native_original_byte_closure_established=False,common_proof_graph_routed=True,
                      target_identity=tensor_model_identity(goal['claim'],budget))
    if typed_fem_root:
        from .scientific_context import display,target_identity
        target.update(typed_fem=display(goal['claim'],budget,mean=typed_mean_root),
            target_identity=target_identity(goal['claim'],budget,mean=typed_mean_root),
            target_identity_hash_in_host_tcb=True,scientific_reference_context_established=False,
            typed_numerical_statistical_composition_established=False,
            uniform_pde_energy_established=False,uniform_integral_output_established=False,
            mathematical_sampling_conditions_discharged=False,physical_coordinate_correspondence_established=False,
            floating_execution_established=False,realized_target_membership_established=False,
            reference_context_scope='Actual source-defined Dirichlet fields, energy norm and integral output in declared mathematical reference units and a nominal reference frame')
        if typed_mean_root:
            target.update(conditional_fem_mean_theorem_established=False,canonical_fem_mean_coverage_established=False,
                acquisition_law_conformance_established=False,
                mean_target_scope='Typed expectation of the actual weak-PDE integral under the shared mathematical product-uniform box law')
    importance_root = goal['tag']=='atom' and goal['profile']=='importance-event/v1'
    if importance_root:
        from ..evidence.importance_event import display
        target.update(importance_event_report=display(goal['claim'],budget),
            canonical_importance_coverage_established=not program.effects,
            numerical_event_enclosures_established=not program.effects,
            actual_proposal_sampling_established=False,observed_record_acquisition_established=False,
            floating_execution_established=False,realized_target_membership_established=False,
            output_type={'kind':'difference','dimension':[0,0,0,0,0,0,0]},
            target_identity_hash_in_host_tcb=True,
            report_coverage_scope='Marginal over the declared continuous proposal product law; numerical event brackets include ambiguous draws. Records and an empty realized interval do not assert fixed-target membership.')
    if family_root:
        from ..numerics.affine_family import model_identity, family_bounds, output_type
        from ..numerics.rational import format_q
        bridge_claim = goal['claim']['bridge'] if goal['profile']=='failure-budget/v1' else goal['claim']
        root_report = bridge_claim['report'] if goal['profile'] in ('input-bridge/v1','failure-budget/v1') else goal['claim']
        source = (goal['claim']['prediction'] if goal['profile']=='conformal-report/v1' else
                  root_report['procedure'] if goal['profile'] in ('mean-report/v1','input-bridge/v1','failure-budget/v1') else goal['claim'])
        mean = source['base'] if goal['profile'] in ('unit-mean/v1','uniform-box-mean/v1','mean-report/v1','input-bridge/v1','failure-budget/v1') else source
        family = goal['claim'] if goal['profile'] == 'affine-family/v1' else mean['family']
        target = {'model_family_identity':model_identity(family,budget),
                  'output_dimension':output_type(family)['dimension'],
                  'output_type':output_type(family),
                  'uniform_bounds':{key:format_q(value) for key,value in family_bounds(family,budget).items()}}
        if goal['profile'] in ('affine-mean/v1','unit-mean/v1','sequential-family/v1'):
            target['mean_target_scope']='Expectation of the exact model output under the input law quantified in the theorem; no fixed study-law identity is asserted'
        if goal['profile'] in ('uniform-box-mean/v1','mean-report/v1','input-bridge/v1','failure-budget/v1'):
            from ..evidence.uniform_box import law_identity, target_identity, LAW
            target.update(sampling_law={'kind':LAW,'identity':law_identity(source,budget)},
                target_identity=target_identity(source,budget),
                mean_target_scope='Expectation of the exact model output under the declared continuous uniform-box law',
                mathematical_sampling_conditions_discharged=True,
                acquisition_law_conformance_established=False,
                realized_target_membership_established=False)
        if goal['profile'] in ('mean-report/v1','input-bridge/v1','failure-budget/v1'):
            from ..evidence.mean_report import display
            report_display=display(root_report,budget)
            if goal['profile'] in ('input-bridge/v1','failure-budget/v1'):
                from ..evidence.input_bridge import display as bridge_display, bounds
                report_display=bridge_display(bridge_claim,budget)
                target['input_bridge']=bounds(bridge_claim,budget)
                target['canonical_quantized_coverage_established']=not program.effects
                target['quantized_law_scope']='Floor-grid pushforward of the declared independent ideal noise; mathematical predictor coverage, not a PRNG or recorded-data conformance assertion'
            target.update(observed_mean_report=report_display,
                observed_record_arithmetic_established=not program.effects,
                observed_record_binding_established=False,
                uniform_execution_bound_established=False,
                application_conditions={
                    'type':('SciCert.Statistics.InputBridge.ApplicationConditions' if goal['profile'] in ('input-bridge/v1','failure-budget/v1') else 'SciCert.Statistics.MeanReport.ApplicationConditions'),
                    'input_type':'Finite vectors of the exact model Input subtype',
                    'output_type':output_type(family),
                    'fields':(['ideal_measurable','ideal_joint_law','actual_measurable','input_enclosure','execution_measurable','execution_bound'] if goal['profile'] in ('input-bridge/v1','failure-budget/v1') else ['input_measurable','joint_law','execution_measurable','execution_bound']),
                    'record_binding_type':'SciCert.Statistics.MeanReport.RecordBinding',
                    'discharged':False},
                report_coverage_scope='Marginal procedure guarantee under typed joint-law and execution conditions; no conditional-on-record coverage')
        if goal['profile']=='failure-budget/v1':
            from ..evidence.failure_budget import allocation
            target['risk_budget']=allocation(goal['claim'],budget)
            target['report_coverage_risk']=target['risk_budget']['total_risk']
            target['observed_mean_report']['risk']=target['report_coverage_risk']
            target['canonical_faulty_coverage_established']=not program.effects
            target['actual_failure_rates_established']=False
            target['application_conditions']['type']='SciCert.Statistics.FailureBudget.ApplicationConditions'
            target['application_conditions']['event_parameters']=['inputBad','executionBad']
            target['application_conditions']['fields']=['ideal_measurable','law_domination','actual_measurable','input_risk','execution_risk','input_enclosure','execution_measurable','execution_enclosure']
            target['failure_scope']='Shared-measure union bound with arbitrary event dependence; canonical threshold faults are mathematical, not actual producer evidence'
        if goal['profile'] in ('conformal-family/v1','conformal-report/v1'):
            target['prediction_target_scope']='One future response under an exchangeable exact residual-score law; marginal over calibration and test, not an expectation interval'
        if goal['profile']=='unit-mean/v1':
            from .measures import unit_mean_bounds
            target.update(uniform_bounds={key:format_q(value) for key,value in unit_mean_bounds(goal['claim'],budget).items()},
                          display_unit=goal['claim']['unit'],display_radius=goal['claim']['radius'],
                          radius_type={'kind':'difference','dimension':output_type(family)['dimension']})
    elif goal['tag']=='atom' and goal['profile']=='measure-eval/v1':
        from .measures import check_calculation
        target={'measurement_calculation':check_calculation(goal['claim'],budget)}
    if goal['tag']=='atom' and goal['profile'] in ('conformal-cutoff/v1','conformal-report/v1'):
        from ..evidence.conformal import display_cutoff
        cutoff=goal['claim']['cutoff'] if goal['profile']=='conformal-report/v1' else goal['claim']
        target.update(conformal_cutoff=display_cutoff(cutoff,budget),
            prediction_scope='Marginal over the random calibration and test scores; no conditional-on-recorded-calibration guarantee',
            realized_target_membership_established=False,calibration_acquisition_established=False)
    return {
        **target,
        'status': 'CONDITIONAL_PROOF_GRAPH_CHECKED', 'kernel_checked': False,
        'claim': program.goal()['claim'], 'root': program.goal()['expected'],
        'source_sha256': raw_digest(program.packet), 'request_sha256': raw_digest(program.request),
        'assumptions': list(program.effects), 'validation_assumptions': list(program.validation_assumptions),
        **({'validation_checks': ingress(program.validation_checks, budget.limits)}
           if program.validation_checks != b'[]' else {}),
        'nodes_checked': len(program.selection()['nodes']),
        'dependencies': [{'digest':n['reference'], 'kind':'certificate', 'schema_version':'0.5'}
                         for n in program.selection()['nodes']],
        'leaf_profiles': sorted({x[1] for x in program.leaves}),
        'statistical_semantic_conditions': (sorted(set(root_conditions)) if fem_mean_root or typed_mean_root or unit_fem_root else
            list(ASSUMPTIONS) if any(x[1] == 'bounded-iid/v1' for x in program.leaves) else []),
        **({'leaf_statistical_conditions':list(ASSUMPTIONS) if any(x[1]=='bounded-iid/v1' for x in program.leaves) else []} if fem_mean_root or typed_mean_root or unit_fem_root else {}),
        'root_semantic_conditions': sorted(set(root_conditions)),
        'actual_study_sampling_established': False,
        'uniform_numerical_accuracy_established': (family_root or importance_root) and not program.effects,
        'uniform_numerical_accuracy_scope': ('Actual PDE energy and weighted-integral errors in the declared positive unit readings; physical mapping, calibration and floating execution require additional evidence' if unit_fem_root else
            'Actual typed energy and weighted-integral bounds for the reference-coordinate weak PDE; physical mapping and floating execution require additional evidence' if typed_fem_root else
            'Actual weighted integral of the weak PDE solution; all real box inputs; exact P1 predictor; normalized coordinates; excludes physical mapping and floating execution' if fem_integral_root else
            'Actual fixed-geometry constant-diffusion weak PDE; all real parameters in the declared box; diffusion-weighted L2 gradient error; excludes physical mapping and floating execution' if fem_family_root else
            'Exact affine discrete model and exact mathematical predictor on the declared continuous box; excludes physical, discretization and floating execution errors' if family_root or importance_root else None),
        'physical_qualification_established': False, 'production_admitted': False,
        'source_to_parameter_binding': 'HOST_PYTHON_BRIDGE',
    }
