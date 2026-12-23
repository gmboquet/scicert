"""Execute two host-selected pure hypotheses without upgrading reused evidence."""

from collections.abc import Mapping
import re

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..language.v1.api import run_workflow
from ..language.v1.parser import parse
from ..language.v1.runtime import Limits
from ..numerics.rational import rational


PROTOCOL = "scicert-exploratory-model-revision/1"
PUBLIC_INPUT = "scicert-public-exploratory-rational-input/1"
RESULT = "scicert-exploratory-model-revision-result/1"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_ID = re.compile(r"[a-z][a-z0-9_-]{0,63}")
MAX_SOURCE_BYTES = 16_384
MAX_PUBLIC_INPUT_BYTES = 2_048
_LIMITS = Limits(max_steps=4096, max_trace_events=4096, max_calls=0)


def _fields(doc, names, code):
    require(type(doc) is dict and set(doc) == names, code)


def _original(store, pin, limit):
    require(type(pin) is str and _PIN.fullmatch(pin) is not None, "EXPLORATORY_ORIGINAL_PIN")
    raw = store.get(pin)
    require(type(raw) is bytes and 0 < len(raw) <= limit and raw_digest(raw) == pin,
            "EXPLORATORY_ORIGINAL")
    return raw


def _check_proposal(proposal, *, parent, exposure):
    _fields(proposal, {"id", "parent", "source", "assumptions", "target_relation", "evidence_status"},
            "EXPLORATORY_REVISION")
    require(type(proposal["id"]) is str and _ID.fullmatch(proposal["id"]) is not None
            and proposal["id"] != parent and proposal["parent"] == parent, "EXPLORATORY_REVISION")
    assumptions = proposal["assumptions"]
    require(type(assumptions) is list and 0 < len(assumptions) <= 8
            and all(type(text) is str and 0 < len(text) <= 256 for text in assumptions)
            and len(set(assumptions)) == len(assumptions), "EXPLORATORY_ASSUMPTIONS")
    require(proposal["target_relation"] == ("ORIGINAL" if parent is None else "SAME_ADOPTED_TARGET"),
            "EXPLORATORY_TARGET_RELATION")
    require(proposal["evidence_status"] == exposure, "EXPLORATORY_EVIDENCE_REUSE")
    pin = proposal["source"]
    require(type(pin) is str and _PIN.fullmatch(pin) is not None, "EXPLORATORY_ORIGINAL_PIN")


def _selected_source(originals, pin):
    raw = _original(originals, pin, MAX_SOURCE_BYTES)
    # This bounded profile admits expressions and data inputs only.
    declarations = parse(raw).declarations
    require(all(node.kind in {"let", "input"} for node in declarations), "EXPLORATORY_SOURCE_EFFECTS")
    require([node["name"] for node in declarations if node.kind == "input"] == ["x"],
            "EXPLORATORY_SOURCE_INPUT")
    return raw


def read_adopted_exploratory_protocol(protocol_raw: bytes, *, adopted_digest: str) -> dict:
    """Check the host's selection and evidence-use restrictions before reading inputs."""
    require(type(protocol_raw) is bytes and raw_digest(protocol_raw) == adopted_digest,
            "EXPLORATORY_ADOPTION")
    protocol = decode(protocol_raw)
    _fields(protocol, {"format", "stage", "target", "evidence", "revisions"}, "EXPLORATORY_PROTOCOL")
    require(protocol["format"] == PROTOCOL and protocol["stage"] == "EXPLORATORY", "EXPLORATORY_PROTOCOL")
    require(type(protocol["target"]) is str and _ID.fullmatch(protocol["target"]) is not None,
            "EXPLORATORY_TARGET")
    evidence = protocol["evidence"]
    _fields(evidence, {"original", "role"}, "EXPLORATORY_EVIDENCE")
    require(evidence["role"] == "PUBLIC_EXPLORATORY", "EXPLORATORY_EVIDENCE_ROLE")
    pin = evidence["original"]
    require(type(pin) is str and _PIN.fullmatch(pin) is not None, "EXPLORATORY_ORIGINAL_PIN")
    require(type(protocol["revisions"]) is list and len(protocol["revisions"]) == 2, "EXPLORATORY_REVISIONS")
    first, second = protocol["revisions"]
    _check_proposal(first, parent=None, exposure="ORIGINAL_EXPLORATORY")
    _check_proposal(second, parent=first["id"], exposure="REUSED_EXPLORATORY")
    require(first["source"] != second["source"], "EXPLORATORY_REVISION_SOURCE")
    return protocol


def budgeted_exploration(protocol_raw, *, adopted_digest, originals, ledger, request, measure):
    """Charge the public evidence read before resolving either hypothesis."""
    from .resource_ledger import ResourceLedger
    from ..language.v1.compiler import digest, implementation_identity

    require(type(ledger) is ResourceLedger, "RESOURCE_LEDGER")
    ledger.plan.require_tool(request, "scicert.explore", digest(implementation_identity()))
    plan = read_adopted_exploratory_protocol(protocol_raw, adopted_digest=adopted_digest)
    require(request.context == adopted_digest and request.evidence == (plan["evidence"]["original"],),
            "RESOURCE_EXPLORATORY_ORIGINAL")

    def invoke(_ticket):
        return execute_exploratory_model_revisions(protocol_raw, adopted_digest=adopted_digest,
                                                   originals=originals)

    def classify(result):
        outcomes = [row["workflow"]["layers"]["execute"]["status"] for row in result["revisions"]]
        return "SUCCESS" if outcomes == ["SUCCESS", "SUCCESS"] else "FAILED"

    return ledger.dispatch(request, invoke, classify=classify, measure=measure)


def execute_exploratory_model_revisions(protocol_raw: bytes, *, adopted_digest: str,
                                       originals: Mapping[str, bytes]) -> dict:
    """Run one finite, pure exploratory revision under explicit host selection.

    The adoption pin authorizes the original computations and their one public
    input. It supplies no observation, confirmation, scientific, or proof
    authority. Retained workflow evidence records the actual runtime verdict.
    """
    require(isinstance(originals, Mapping), "EXPLORATORY_ADOPTION")
    protocol = read_adopted_exploratory_protocol(protocol_raw, adopted_digest=adopted_digest)
    evidence = protocol["evidence"]
    original_input = decode(_original(originals, evidence["original"], MAX_PUBLIC_INPUT_BYTES))
    _fields(original_input, {"format", "rational"}, "EXPLORATORY_INPUT")
    require(original_input["format"] == PUBLIC_INPUT, "EXPLORATORY_INPUT")
    x = rational(original_input["rational"], 256)
    first, second = protocol["revisions"]
    first_source = _selected_source(originals, first["source"])
    second_source = _selected_source(originals, second["source"])

    revisions = []
    open_assumptions = []
    for proposal, source in ((first, first_source), (second, second_source)):
        open_assumptions = list(dict.fromkeys((*open_assumptions, *proposal["assumptions"])))
        workflow = run_workflow(source, inputs={"x": x}, limits=_LIMITS)
        require(workflow["source"]["sha256"] == proposal["source"]
                and workflow["profile"] == "exact-computation/1", "EXPLORATORY_RUNTIME_SCOPE")
        revisions.append({
            **proposal, "open_assumptions": open_assumptions, "evidence_original": evidence["original"],
            "execution_permission": "HOST_ADOPTED_PURE_EXPLORATION",
            "workflow": workflow,
        })
    return {
        "format": RESULT,
        "protocol_sha256": adopted_digest,
        "stage": protocol["stage"],
        "target": protocol["target"],
        "evidence": evidence,
        "selection_history": [proposal["id"] for proposal in protocol["revisions"]],
        "revisions": revisions,
        "independent_confirmation_established": False,
        "native_proof_established": False,
        "empirical_qualification_established": False,
        "rsi_eligibility_established": False,
    }
