"""Bind active legacy and source-program effects to an original scientific transport."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.proof_program import FORMAT as PROOF_PROGRAM, elaborate
from ..core.verifier import Verifier
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .scoped_scientific_transport import verify_scoped_scientific_transport

REQUEST = "scicert-authority-effect-transport-request/1"
ROOT = "scicert-authority-effect-root/1"
DECLARATION = "scicert-authority-effect-declaration/1"
CONCLUSION = "scicert-authority-effect-conclusion/1"
RESULT = "scicert-authority-effect-transport-result/1"
LEGACY = "scicert-bundle/0.2"
_PREFIX = "AUTHORITY_EFFECT_TRANSPORT"


class _EffectAttachments(Mapping):
    """Apply the selected source policy to graph attachments as they are opened."""

    def __init__(self, attachments, read):
        self.attachments = attachments
        self.read = read

    def __getitem__(self, pin):
        if pin not in self.attachments:
            raise KeyError(pin)
        return self.read(pin)

    def __iter__(self):
        return iter(self.attachments)

    def __len__(self):
        return len(self.attachments)


def _source_ref(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _document(ref, format_id, keys, original, limits, code):
    pin, raw = original(ref)
    record = fields(decode(raw, limits), ("format", *keys), code)
    require(record["format"] == format_id, code)
    return pin, record


def _legacy_root(raw, root, request, admission, attachments, budget):
    code = _PREFIX + "_LEGACY_ROOT"
    verifier = Verifier(raw, backend="exact-rational", limits=budget.limits, attachments=attachments,
                        requested_claim=request, admission_source=admission)
    require(root in verifier.bundle["roots"] and root.get("kind") == "certificate", code)
    result = verifier.check_root(root)
    require(result["status"] == "ACCEPTED" and type(result["conclusion"]) is str, code)
    budget.tick(verifier.budget.steps)
    active = {}
    native = set(verifier.admission_packets.get(root["digest"], {}).get("native", ()))
    for identity in result["assumptions"]:
        ref = verifier.object_ref(identity)
        require(ref["kind"] == "assumption", code)
        premise = verifier.payload(ref)
        empirical = None if premise["category"] == "mathematical" else _source_ref(canonical(premise, budget.limits))
        active[identity] = {
            "statement_sha256": premise["statement"]["digest"],
            "effect": "native-world-invariant/v1" if identity in native else "retained-condition/v1",
            "empirical_premise": empirical,
        }
    return result["conclusion"], active


def _program_root(raw, root, request, admission, attachments, budget):
    code = _PREFIX + "_PROGRAM_ROOT"
    require(request is not None and admission is None, code)
    program = elaborate(raw, request, attachments, budget)
    goal = program.goal()
    require(goal["expected"] == root, code)
    declared = {row["reference"]: row["claim"] for row in program.selection()["declarations"]}
    active = {
        identity: {
            "statement_sha256": raw_digest(canonical(declared[identity], budget.limits)),
            "effect": "native-world-invariant/v1",
            "empirical_premise": None,
        }
        for identity in program.effects
    }
    return raw_digest(canonical(goal["claim"], budget.limits)), active


def _root(ref, original, attachments, budget):
    code = _PREFIX + "_ROOT"
    limits = budget.limits
    pin, root = _document(ref, ROOT, ("source_format", "source", "root", "request", "admission", "declarations"),
                          original, limits, code)
    source_format = root["source_format"]
    require(source_format in (LEGACY, PROOF_PROGRAM) and type(root["root"]) is dict, code)
    source, raw = original(root["source"])
    actual = decode(raw, limits)
    require(type(actual) is dict and actual.get("format") == source_format, _PREFIX + "_SOURCE_PROFILE")
    request_pin, request = (None, None) if root["request"] is None else original(root["request"])
    admission_pin, admission = (None, None) if root["admission"] is None else original(root["admission"])
    evaluator = _legacy_root if source_format == LEGACY else _program_root
    conclusion, active = evaluator(raw, root["root"], request, admission, attachments, budget)
    declarations = fields(root["declarations"], active, _PREFIX + "_ACTIVE_DECLARATIONS")
    rows, empirical = {}, set()
    for identity, spec in active.items():
        declaration_pin, declared = _document(
            declarations[identity], DECLARATION, ("source_format", "source", "root", "assumption", *spec),
            original, limits, _PREFIX + "_DECLARATION",
        )
        expected = {"format": DECLARATION, "source_format": source_format, "source": root["source"],
                    "root": root["root"], "assumption": identity, **spec}
        require(canonical(declared, limits) == canonical(expected, limits), _PREFIX + "_DECLARATION")
        if spec["empirical_premise"] is not None:
            empirical.add(original(spec["empirical_premise"])[0])
        rows[identity] = {"declaration_sha256": declaration_pin, **spec}
    return {
        "effect_root_sha256": pin, "source_format": source_format, "source_sha256": source,
        "root": root["root"], "conclusion_sha256": conclusion, "request_sha256": request_pin,
        "admission_sha256": admission_pin, "active_effects": rows,
    }, empirical


def verify_authority_effect_transport(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Recompute both active closures and keep original empirical effects on the carried claim."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and 0 < len(request) <= limits.bytes and isinstance(attachments, Mapping), code)
    pin = raw_digest(request)
    blocked = frozenset(restricted)
    require(pin == adopted_digest and pin not in blocked, code)
    selected = fields(decode(request, limits), ("format", "source", "destination", "transport", "approved_caps"), code)
    require(selected["format"] == REQUEST, code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return identity, read(identity, ref["bytes"])

    transport_pin, transport_raw = original(selected["transport"])
    caps_pin, _ = original(selected["approved_caps"])
    transport = verify_scoped_scientific_transport(
        transport_raw, adopted_digest=transport_pin, approved_digest=caps_pin, attachments=attachments,
        restricted=blocked | {pin}, budget=budget,
    )
    checked_attachments = _EffectAttachments(attachments, read)
    source, source_empirical = _root(selected["source"], original, checked_attachments, budget)
    destination, destination_empirical = _root(selected["destination"], original, checked_attachments, budget)
    authority = transport["authority"]
    _, claim = _document(authority["conclusion"], CONCLUSION, ("source", "destination"),
                          original, limits, _PREFIX + "_CONCLUSION")
    for role, root in (("source", source), ("destination", destination)):
        binding = ("source_format", "source_sha256", "root", "conclusion_sha256", "request_sha256", "admission_sha256")
        original_root = {key: root[key] for key in binding}
        require(canonical(claim[role], limits) == canonical(original_root, limits), _PREFIX + "_CONCLUSION")
    retained = {row["sha256"] for row in authority["empiricalPremises"]}
    require((source_empirical | destination_empirical) <= retained, _PREFIX + "_DROPPED_EMPIRICAL")
    result = {
        "format": RESULT, "status": "LOCAL_AUTHORITY_EFFECT_CLOSURE_CHECKED", "request_sha256": pin,
        "source": source, "destination": destination, "transport": transport,
        "world_invariance_native_checked": False, "native_kernel_checked": False, "production_admitted": False,
    }
    canonical(result, limits)
    return result
