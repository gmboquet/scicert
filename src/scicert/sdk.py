"""Construct immutable typed objects; no producer flag constitutes verification."""
from copy import deepcopy
from .core.codec import digest,raw_digest,canonical
from .core.identity import build_identity,registry_identity
from .core.errors import require


def declaration_request(source, target, *, assumptions=(), limits=None):
    """Encode the independently selected mathematical declaration request."""
    from .core.scientific_types import decode_declaration
    from .core.source_correspondence import decode_request, language_contract, validate_declaration_request

    require(type(assumptions) in (list, tuple), "REQUEST_ASSUMPTIONS")
    declaration = decode_declaration(source, limits=limits)
    raw_request = canonical({
        "format": language_contract()["request_format"],
        "root_kind": "scientific-declaration",
        "source": declaration.source_digest,
        "target": target,
        "authority": "mathematical",
        "assumptions": list(assumptions),
    }, limits)
    request = decode_request(raw_request, source_digest=declaration.source_digest, limits=limits)
    validate_declaration_request(declaration, request)
    return raw_request


def migrate_legacy_receipt(receipt, *, source_version, target_version, limits=None):
    """Carry retained receipt identities into the explicit migration record."""
    from .core.codec import ingress
    from .core.source_correspondence import migrate_legacy

    require(type(source_version) is str, "LEGACY_VERSION")
    return migrate_legacy(
        ingress(receipt, limits), source_version=source_version, target_version=target_version,
    )


def package_scientific_chain_replay(source, claim, *, observations=None):
    """Return a replay packet and the original content-addressed source materials."""
    from .evidence.scientific_chain_replay import package_replay
    return package_replay(source, claim, observations=observations)


def select_scientific_chain_replay(packet, *, scope, expected_scientific_sha256=None):
    """Select the original packet and requested authority for installed verification."""
    from .evidence.scientific_chain_replay import replay_selection
    return replay_selection(packet, scope=scope, expected_scientific_sha256=expected_scientific_sha256)


class Builder:
    def __init__(self):self.objects={};self.attachments={}
    def put(self,kind,**payload):
        obj={'kind':kind,'schema_version':'0.2','payload':deepcopy(payload)};key=digest(obj);self.objects[key]=obj
        return {'digest':key,'kind':kind,'schema_version':'0.2'}
    def attachment(self,raw,media_type='application/octet-stream'):
        require(type(raw) is bytes,'BYTE_INPUT_REQUIRED');key=raw_digest(raw);self.attachments[key]=raw
        return {'sha256':key,'bytes':len(raw),'media_type':media_type}
    def _compartment_certificate(self,rule,predicate,*,environment,source,binding,request,model,forcing,dependencies):
        from .core.statements import statement,object_arg
        refs=sorted((self.attachment(raw) for raw in dependencies),key=lambda ref:ref['sha256'])
        domain=self.put('compartment-domain',source=self.attachment(source),binding=binding,dependencies=refs,
                        request=self.attachment(request),model=self.attachment(model),forcing=self.attachment(forcing))
        claim=self.put('statement',**statement(predicate,object_arg(domain)))
        return self.put('certificate',rule=rule,environment=environment,premises=[],conclusion=claim,witness={'domain':domain})
    def compartment_domain_witness(self,*,environment,source,binding,request,model,forcing,dependencies=()):
        """Request an inhabitant of the full-model class bound to these original bytes."""
        from .core.compartment_domain import RULE,PREDICATE
        return self._compartment_certificate(RULE,PREDICATE,environment=environment,source=source,binding=binding,
                                             request=request,model=model,forcing=forcing,dependencies=dependencies)
    def compartment_reduction_error(self,*,environment,source,binding,request,model,forcing,dependencies=()):
        """Request a full-horizon discrete target error proof for the original finite-memory reduction."""
        from .core.compartment_domain import ERROR_RULE,ERROR_PREDICATE
        return self._compartment_certificate(ERROR_RULE,ERROR_PREDICATE,environment=environment,source=source,binding=binding,
                                             request=request,model=model,forcing=forcing,dependencies=dependencies)
    def environment(self,dependency_lock,*,profile='spd-bernoulli-mean/v1'):
        return self.put('environment',lean_commit='797c613eb9b6d4ec95db23e3e00af9ac6657f24b',mathlib_commit='f897ebcf72cd16f89ab4577d0c826cd14afaafc7',dependency_lock=dependency_lock,registry_digest=registry_identity(),checker_build=build_identity(),axiom_allowlist=['propext','Classical.choice','Quot.sound'],profile=profile)
    def bundle(self,roots):
        used=set();stack=list(roots)
        from .core.graph import references
        while stack:
            r=stack.pop();key=r['digest'];require(key in self.objects,'MISSING_REFERENCE')
            if key in used:continue
            used.add(key);stack.extend(references(self.objects[key]['payload']))
        objects=[{'digest':key,'object':self.objects[key]} for key in sorted(used)]
        attachment_refs={}
        walk=[x['object']['payload'] for x in objects]
        while walk:
            x=walk.pop()
            if type(x) is dict:
                if set(x)=={'sha256','bytes','media_type'}:attachment_refs[x['sha256']]=x
                else:walk.extend(x.values())
            elif type(x) is list:walk.extend(x)
        return {'format':'scicert-bundle/0.2','objects':objects,'roots':deepcopy(roots),'attachments':[attachment_refs[k] for k in sorted(attachment_refs)]}

def rebind_bundle(bundle):
    """Explicit development migration to the installed checker identity.

    This changes identities throughout the graph. It does not certify a bundle,
    upgrade scientific evidence, or make an unsupported schema compatible.
    """
    from .core.graph import references,ObjectGraph
    from .core.codec import ingress
    from .core.schema import validate_bundle
    bundle=validate_bundle(ingress(bundle))
    original=ObjectGraph(bundle);original.inventory_reachable(bundle['roots'])
    for root in bundle['roots']:original.order(root)
    source={e['digest']:e['object'] for e in bundle['objects']};builder=Builder();memo={};active=set()
    def ref(r):
        key=r['digest']
        if key in memo:return memo[key]
        require(key not in active,'DEPENDENCY_CYCLE');active.add(key);obj=source[key];payload=walk(obj['payload'])
        if obj['kind']=='environment':payload.update(checker_build=build_identity(),registry_digest=registry_identity())
        if obj['kind']=='certificate':payload['premises'].sort(key=lambda r:r['digest'])
        out=builder.put(obj['kind'],**payload);memo[key]=out;active.remove(key);return out
    def walk(x):
        if type(x) is dict:
            if set(x)=={'digest','kind','schema_version'}:return ref(x)
            return {k:walk(v) for k,v in x.items()}
        if type(x) is list:return [walk(v) for v in x]
        return x
    roots=[ref(r) for r in bundle['roots']]
    result=builder.bundle(roots)
    # Preserve declared attachment inventory while the caller supplies actual bytes.
    result['attachments']=deepcopy(bundle['attachments']);return result


class ModelGraphBuilder:
    """Build typed model-graph source and its separate exact root request.

    Construction establishes syntax and identities only. Mathematical validity
    is decided by the common native certifier when ``api.verify`` is called.
    """

    def __init__(self):
        self.nodes=[]

    @staticmethod
    def ref(entry):
        return {'digest':entry['digest'],'kind':entry['object']['kind'],
                'schema_version':entry['object']['schema_version']}

    def certificate(self,conclusion,rule):
        from .frontend.model_graph import node_entry
        entry=node_entry(conclusion,rule)
        require(all(old['digest']!=entry['digest'] for old in self.nodes),
                'MODEL_GRAPH_DUPLICATE_OBJECT')
        self.nodes.append(entry)
        return self.ref(entry)

    def model_output(self,goal,witness):
        return self.certificate({'goal':goal,'profile':'model-output/v1','tag':'atom'},
                                {'method':'model-output/v1','witness':witness})

    def model_mean(self,goal,witness,zero,one):
        return self.certificate({'goal':goal,'profile':'model-mean/v1','tag':'atom'},
                                {'method':'model-mean/v1','witness':witness,'zero':zero,'one':one})

    def truth(self):
        return self.certificate({'tag':'true'},{'method':'truth/v1'})

    def conjunction(self,first,second):
        claim={'tag':'and','left':self.claim(first),'right':self.claim(second)}
        return self.certificate(claim,{'method':'and-intro/v1','first':first,'second':second})

    def claim(self,reference):
        matches=[n for n in self.nodes if n['digest']==reference['digest']]
        require(len(matches)==1 and self.ref(matches[0])==reference,'MISSING_REFERENCE')
        return deepcopy(matches[0]['object']['payload']['conclusion'])

    def program(self,roots=None,*,base=None):
        require(self.nodes,'MODEL_GRAPH_CAPACITY')
        roots=[self.ref(self.nodes[-1])] if roots is None else deepcopy(roots)
        document={'base':deepcopy(base),'format':'scicert-model-proof-program/0.1',
                  'nodes':deepcopy(self.nodes),'roots':roots}
        from .frontend.model_graph import inventory
        inventory(canonical(document))
        return document

    @staticmethod
    def request(program,index=0):
        require(type(index) is int and 0<=index<len(program['roots']),'MODEL_GRAPH_REQUEST_ROOT')
        expected=deepcopy(program['roots'][index])
        selected=next((n for n in program['nodes'] if n['digest']==expected['digest']),None)
        require(selected is not None,'MODEL_GRAPH_UNKNOWN_ROOT')
        return {'claim':deepcopy(selected['object']['payload']['conclusion']),
                'expected':expected,'index':index}

    def source_request(self,index=0,*,roots=None,base=None):
        program=self.program(roots=roots,base=base)
        return canonical(program),canonical(self.request(program,index))


def evaluate_reward(receipt, contract=None, generation_authority=None, *, execution=None, admission=None):
    """SDK route to the same public reward-eligibility consumer as the API/CLI."""
    from .policy.training import evaluate_reward_eligibility
    return evaluate_reward_eligibility(
        receipt, contract, generation_authority, execution=execution, admission=admission,
    )


def training_export(receipt, contract=None, generation_authority=None, *, execution=None, admission=None,
                    scientific_exposure=None):
    """SDK route to the same typed, bounded training export as the API/CLI."""
    from .api import export_training
    return export_training(
        receipt, contract, generation_authority, execution=execution, admission=admission,
        scientific_exposure=scientific_exposure,
    )
