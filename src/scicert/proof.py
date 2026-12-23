"""Construction helpers for typed mathematical proof programs.

Building a program or request does not verify it. Submit exact original bytes,
the separate request, and the attachment mapping to ``scicert.verify``.
"""
from copy import deepcopy
from .sdk import Builder
from .core.codec import canonical, digest, ingress, raw_digest
from .core.errors import require
from .core.proof_program import FORMAT, REQUEST_FORMAT, RULE_FIELDS, LEAF_METHODS


class ProofBuilder(Builder):
    def put(self, kind, **payload):
        require(kind in ('certificate', 'assumption'), 'PROOF_OBJECT_TYPE')
        obj = {'kind': kind, 'schema_version': '0.5', 'payload': deepcopy(payload)}
        key = digest(obj)
        self.objects[key] = obj
        return {'digest': key, 'kind': kind, 'schema_version': '0.5'}

    def bundle(self, roots):
        result = super().bundle(roots)
        result['format'] = FORMAT
        return result

    def assumption(self, claim, category='mathematical'):
        return self.put('assumption', category=category, claim=claim)

    def certificate(self, claim, method, **arguments):
        require(method in RULE_FIELDS and set(arguments) == set(RULE_FIELDS[method]), 'PROOF_RULE_FIELDS')
        premises = (arguments['coefficients'] if method in ('affine-family/v1','fem-family/v1','fem-tensor-family/v1') else
                    [] if method in LEAF_METHODS else [arguments[k] for k in RULE_FIELDS[method] if k not in ('assumption','witness','degree','energy_witness','output_witness')])
        return self.put('certificate', conclusion=claim, premises=premises, rule={'method': method, **arguments})

    def claim(self, reference):
        return deepcopy(self.objects[reference['digest']]['payload']['conclusion'])

    def solver(self, packet, request=None):
        from .numerics.solver_source import verify_certificate
        certificate = verify_certificate(packet, requested_claim=request)
        source, wanted = certificate.packet, certificate.request
        return self.certificate({'tag': 'atom', 'profile': 'solver/v1', 'claim': certificate.claim()},
            'solver-source/v1', source=self.attachment(source, 'application/json'),
            request=self.attachment(wanted, 'application/json'))

    def fem_energy(self, packet, request=None):
        from .numerics.fem_source import verify_certificate
        certificate = verify_certificate(packet, requested_claim=request)
        return self.certificate({'tag':'atom', 'profile':'fem-energy/v1', 'claim':certificate.claim()},
            'fem-energy-source/v1', source=self.attachment(certificate.packet, 'application/json'),
            request=self.attachment(certificate.request, 'application/json'))

    def bounded_mean(self, packet, request=None):
        from .evidence.bounded_iid import verify_certificate
        source = packet if type(packet) is bytes else canonical(packet)
        certificate = verify_certificate(source, requested_claim=request)
        wanted = canonical(certificate.claim()) if request is None else request if type(request) is bytes else canonical(request)
        return self.certificate({'tag': 'atom', 'profile': 'bounded-iid/v1', 'claim': certificate.claim()},
            'bounded-iid-source/v1', source=self.attachment(source, 'application/json'),
            request=self.attachment(wanted, 'application/json'))

    def assume(self, assumption):
        claim = self.objects[assumption['digest']]['payload']['claim']
        return self.certificate(claim, 'assume/v1', assumption=assumption)

    def conjunction(self, first, second):
        return self.certificate({'tag': 'and', 'left': self.claim(first), 'right': self.claim(second)},
                                'and-intro/v1', first=first, second=second)

    def fem_mean(self, output, statistics):
        from .evidence.fem_mean import FORMAT
        claim={'format':FORMAT,'output':self.claim(output)['claim'],'statistics':self.claim(statistics)['claim']}
        return self.certificate({'tag':'atom','profile':'fem-mean/v1','claim':claim},
                                'fem-mean/v1',output=output,statistics=statistics)

    def fem_typed_integral(self, family, output, context):
        from .core.scientific_context import INTEGRAL_FORMAT,dimensions
        types=dimensions(context)
        claim={'format':INTEGRAL_FORMAT,'base':self.claim(output)['claim'],'context':deepcopy(context),
               'energy_type':{'kind':'magnitude','dimension':types['energy']},
               'output_type':{'kind':'difference','dimension':types['output']}}
        return self.certificate({'tag':'atom','profile':'fem-typed-integral/v1','claim':claim},
                                'fem-typed-integral/v1',family=family,output=output)

    def fem_typed_mean(self, output, procedure):
        from .core.scientific_context import MEAN_FORMAT
        typed=self.claim(output)['claim']
        claim={'format':MEAN_FORMAT,'procedure':self.claim(procedure)['claim'],
               **{key:deepcopy(typed[key]) for key in ('context','energy_type','output_type')}}
        return self.certificate({'tag':'atom','profile':'fem-typed-mean/v1','claim':claim},
                                'fem-typed-mean/v1',output=output,procedure=procedure)

    def unit_scale(self, claim, witness):
        return self.certificate({'tag':'atom','profile':'unit-scale/v1','claim':claim},
                                'unit-scale/v1',witness=witness)

    def fem_unit_mean(self, output, procedure, units, energy_scale, output_scale,
                      energy_radius, output_radius, total_radius, energy_witness, output_witness):
        from .core.unit_fem_mean import FORMAT
        base=self.claim(self.fem_typed_mean(output,procedure))['claim']
        claim={'format':FORMAT,'base':base,'units':deepcopy(units),'energy_scale':deepcopy(energy_scale),
               'output_scale':deepcopy(output_scale),'energy_radius':energy_radius,
               'output_radius':output_radius,'total_radius':total_radius}
        return self.certificate({'tag':'atom','profile':'fem-unit-mean/v1','claim':claim},'fem-unit-mean/v1',
            output=output,procedure=procedure,energy_witness=energy_witness,output_witness=output_witness)

    def fem_box_mean(self, source):
        from .evidence.fem_mean import BOX_FORMAT,LAW
        claim={'format':BOX_FORMAT,'base':self.claim(source)['claim'],'law':{'kind':LAW}}
        return self.certificate({'tag':'atom','profile':'fem-box-mean/v1','claim':claim},
                                'fem-box-mean/v1',source=source)

    def fem_integral(self, claim, family, witness):
        return self.certificate({'tag':'atom','profile':'fem-integral/v1','claim':claim},
                                'fem-integral/v1',family=family,witness=witness)

    def fem_family(self, claim, coefficients):
        return self.certificate({'tag':'atom','profile':'fem-family/v1','claim':claim},
                                'fem-family/v1',coefficients=list(coefficients))

    def fem_tensor_integral(self, claim, family, witness):
        return self.certificate({'tag':'atom','profile':'fem-tensor-integral/v1','claim':claim},
                                'fem-tensor-integral/v1',family=family,witness=witness)

    def fem_tensor_family(self, claim, coefficients):
        return self.certificate({'tag':'atom','profile':'fem-tensor-family/v1','claim':claim},
                                'fem-tensor-family/v1',coefficients=list(coefficients))

    def affine_family(self, claim, coefficients):
        return self.certificate({'tag':'atom','profile':'affine-family/v1','claim':claim},
                                'affine-family/v1',coefficients=list(coefficients))

    def affine_mean(self, family, statistics):
        claim = {'format':'scicert-affine-mean-claim/0.1','family':self.claim(family)['claim'],
                 'statistics':self.claim(statistics)['claim']}
        return self.certificate({'tag':'atom','profile':'affine-mean/v1','claim':claim},
                                'affine-mean/v1',family=family,statistics=statistics)

    def conformal(self, claim):
        return self.certificate({'tag':'atom','profile':'conformal/v1','claim':claim},'conformal/v1')

    def uniform_box_mean(self, source):
        from .evidence.uniform_box import FORMAT, LAW
        claim = {'format': FORMAT, 'base': self.claim(source)['claim'], 'law': {'kind': LAW}}
        return self.certificate({'tag':'atom','profile':'uniform-box-mean/v1','claim':claim},
                                'uniform-box-mean/v1',source=source)

    def mean_report(self, source, inputs, values, execution_error, center, radius):
        claim = {'format':'scicert-mean-report-claim/0.1','procedure':self.claim(source)['claim'],
                 'inputs':inputs,'values':values,'execution_error':execution_error,'center':center,'radius':radius}
        return self.certificate({'tag':'atom','profile':'mean-report/v1','claim':claim},
                                'mean-report/v1',source=source)

    def failure_budget(self,source,law_risk,input_risk,execution_risk,total_risk):
        c={'format':'scicert-failure-budget-claim/0.1','bridge':self.claim(source)['claim'],
           'law_risk':law_risk,'input_risk':input_risk,'execution_risk':execution_risk,'total_risk':total_risk}
        return self.certificate({'tag':'atom','profile':'failure-budget/v1','claim':c},'failure-budget/v1',source=source)

    def input_bridge(self,source,grid,radius):
        c={'format':'scicert-input-bridge-claim/0.1','report':self.claim(source)['claim'],'grid':grid,'radius':radius}
        return self.certificate({'tag':'atom','profile':'input-bridge/v1','claim':c},'input-bridge/v1',source=source)

    def importance_event(self,family,statistics,coordinate,split,proposal_mass,threshold,inputs,*,degree=4):
        from .evidence.importance_event import FORMAT,arithmetic
        from .numerics.rational import format_q
        c={'format':FORMAT,'family':self.claim(family)['claim'],'statistics':statistics,
           'coordinate':coordinate,'split':split,'proposal_mass':proposal_mass,'threshold':threshold,
           'inputs':inputs,'lower':'0/1','upper':'0/1'}
        values=arithmetic(c);c.update(lower=format_q(values['lower']),upper=format_q(values['upper']))
        return self.certificate({'tag':'atom','profile':'importance-event/v1','claim':c},
                                'importance-event/v1',family=family,degree=degree)

    def conformal_cutoff(self, claim):
        return self.certificate({'tag':'atom','profile':'conformal-cutoff/v1','claim':claim},'conformal-cutoff/v1')

    def conformal_family(self, family, procedure):
        claim={'format':'scicert-conformal-family-claim/0.1','family':self.claim(family)['claim'],'procedure':self.claim(procedure)['claim']}
        return self.certificate({'tag':'atom','profile':'conformal-family/v1','claim':claim},'conformal-family/v1',family=family,procedure=procedure)

    def conformal_report(self, prediction, cutoff):
        claim={'format':'scicert-conformal-report-claim/0.1','prediction':self.claim(prediction)['claim'],'cutoff':self.claim(cutoff)['claim']}
        return self.certificate({'tag':'atom','profile':'conformal-report/v1','claim':claim},'conformal-report/v1',prediction=prediction,cutoff=cutoff)

    def sequential(self, claim, witness):
        return self.certificate({'tag':'atom','profile':'sequential/v1','claim':claim},
                                'sequential/v1',witness=witness)

    def sequential_predictable(self, claim):
        return self.certificate({'tag':'atom','profile':'sequential-predictable/v1','claim':claim},
                                'sequential-predictable/v1')

    def sequential_family(self, family, procedure):
        claim={'format':'scicert-sequential-family-claim/0.1','family':self.claim(family)['claim'],
               'procedure':self.claim(procedure)['claim']}
        return self.certificate({'tag':'atom','profile':'sequential-family/v1','claim':claim},
                                'sequential-family/v1',family=family,procedure=procedure)

    def measure(self, claim):
        return self.certificate({'tag':'atom','profile':'measure-eval/v1','claim':claim},'measure-eval/v1')

    def unit_mean(self,source,unit,radius,risk=None):
        base=self.claim(source)['claim']
        claim={'format':'scicert-unit-mean-claim/0.1','base':base,'unit':unit,'radius':radius,
               'risk':base['statistics']['risk'] if risk is None else risk}
        return self.certificate({'tag':'atom','profile':'unit-mean/v1','claim':claim},'unit-mean/v1',source=source)


def proof_request(packet, index=0, assumptions=()):
    """Bind a request to the exact supplied bytes, without establishing truth."""
    source = packet if type(packet) is bytes else canonical(packet)
    document = ingress(source)
    require(document['format'] == FORMAT and type(index) is int and 0 <= index < len(document['roots']), 'PROOF_REQUEST_ROOT')
    root = document['roots'][index]
    objects = {e['digest']: e['object'] for e in document['objects']}
    claim = objects[root['digest']]['payload']['conclusion']
    return {'format': REQUEST_FORMAT, 'source': raw_digest(source), 'index': index,
            'expected': deepcopy(root), 'claim': deepcopy(claim), 'assumptions': deepcopy(list(assumptions))}
