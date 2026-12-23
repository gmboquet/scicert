"""Bind original strict UQ inputs to a closed declaration context and effect roster."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..core.scientific_context import resolved_fem_context_pins
from ..core.scientific_types import ResolvedContextIngress
from ..numerics.rational import format_q
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import fields, original_reader
from .uq_certificates import CHANNEL_NAMES, verify_uq_source
from .workload_measurement import _digest


SELECTION = "scicert-resolved-uq-selection/1"
PROCEDURE = "scicert-resolved-uq-procedure/1"
FEM_PROCEDURE = "scicert-resolved-uq-fem-procedure/1"
ERROR_BUDGET = "scicert-resolved-uq-error-budget/1"
FAILURE_EVENT = "scicert-resolved-uq-failure-event/1"
LAW_WARRANT = "scicert-resolved-uq-law-warrant/1"
RESULT = "scicert-resolved-uq-binding/1"
_CODE = "RESOLVED_UQ_BINDING"
_COORDINATE = ("context", "ingress", "target", "qoi", "quantity_source", "quantity_request", "dimension", "norm")
_CONTEXT_PINS = ("context", "ingress", "target", "quantity_source", "quantity_request")
_ROOT_ROLES = ("source", "request", "procedure", "error_budget", "law_warrant")
_RISK_ROLES = ("statistical_risk", "numerical_failure_risk")


def read_selection(raw, pin, *, trust, now, max_age, budget):
    code = _CODE + "_SELECTION"
    limits = budget.limits
    require(type(raw) is bytes and _digest(pin) and raw_digest(raw) == pin, code)
    selection = fields(decode(raw, limits), (
        "format", "checker_build", "registry_digest", "target_coordinate",
        *_ROOT_ROLES, "uq_artifacts", "failure_events",
    ), code)
    require(selection["format"] == SELECTION and raw == canonical(selection, limits), code)
    require((selection["checker_build"], selection["registry_digest"]) == (build_identity(), registry_identity()),
            _CODE + "_CHECKER")
    coordinate = fields(selection["target_coordinate"], _COORDINATE, _CODE + "_COORDINATE")
    require(all(_digest(coordinate[key]) for key in _CONTEXT_PINS) and coordinate["norm"] == "absolute-scalar/v1"
            and type(coordinate["qoi"]) is str and coordinate["qoi"], _CODE + "_COORDINATE")
    events = fields(selection["failure_events"], _RISK_ROLES, _CODE + "_FAILURE_EVENTS")
    artifacts = selection["uq_artifacts"]
    require(type(artifacts) is list and len(artifacts) == 2, _CODE + "_ROLE_ROSTER")
    pins = [*(selection[role] for role in _ROOT_ROLES), *events.values(), *artifacts]
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins), _CODE + "_ROLE_ROSTER")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    roots = {pin, trust.identity(), selection["checker_build"], selection["registry_digest"],
             *(coordinate[key] for key in _CONTEXT_PINS)}
    require(roots.isdisjoint(pins) and (trust.withdrawn | trust.advisories).isdisjoint(roots | set(pins) | {SELECTION}),
            _CODE + "_RESTRICTED")
    return selection


def _coordinate(context, selected):
    code = _CODE + "_COORDINATE"
    require(type(context) is ResolvedContextIngress, code)
    view = context.consumer_view(
        selected["qoi"], "qoi", expected_context=selected["context"],
        expected_ingress=selected["ingress"], expected_target=selected["target"],
    )
    source, request = (view["correspondence"][field] for field in ("source", "request"))
    require((source, request) == (selected["quantity_source"], selected["quantity_request"])
            and "dimension" in view["denotation"] and view["denotation"]["dimension"] == selected["dimension"], code)
    return view


def _scoped_document(read, pin, format_, scope, additional_fields, budget, code):
    raw = read(pin, budget.limits.bytes)
    data = fields(decode(raw, budget.limits), ("format", "scope", *additional_fields), code)
    require(data["format"] == format_ and data["scope"] == scope and raw == canonical(data, budget.limits), code)
    return data


def verify_resolved_uq_request(records, selection, pin, attachments, *, proof_backend, trust, now, max_age, limits=None):
    """Replay the selected declaration context before consuming original conditional UQ inputs."""
    from ..core.general_verifier import _replay_context_ingress

    budget = Budget(limits)
    choice = read_selection(selection, pin, trust=trust, now=now, max_age=max_age, budget=budget)
    context = _replay_context_ingress(records, proof_backend=proof_backend, budget=budget,
                                      expected_context=choice["target_coordinate"]["context"])
    return _bind_strict_uq(choice, pin, attachments, context, trust=trust, budget=budget)


def _bind_strict_uq(choice, pin, attachments, context, *, trust, budget, numerical=None, proof_backend=None):
    coordinate = choice["target_coordinate"]
    view = _coordinate(context, coordinate)
    require(isinstance(attachments, Mapping), _CODE + "_ORIGINALS")
    blocked = trust.withdrawn | trust.advisories
    context_pins = resolved_fem_context_pins(context.receipt())
    require(blocked.isdisjoint(context_pins), _CODE + "_RESTRICTED")
    reserved = {pin, trust.identity(), choice["checker_build"], choice["registry_digest"],
                *context_pins, *(coordinate[key] for key in _CONTEXT_PINS)}
    opened = set()

    def original(digest):
        require(digest not in reserved, _CODE + "_ORIGINALS")
        opened.add(digest)
        return attachments[digest]

    read = original_reader(original, blocked, prefix=_CODE)
    source, request = (read(choice[role], budget.limits.bytes) for role in ("source", "request"))
    uq_inputs = {digest: read(digest, budget.limits.bytes) for digest in choice["uq_artifacts"]}
    result = verify_uq_source(source, requested_claim=request, attachments=uq_inputs, budget=budget)
    require({item["digest"] for item in result["source_artifacts"]} == uq_inputs.keys(), _CODE + "_UQ_ARTIFACTS")
    procedure_format = PROCEDURE if numerical is None else FEM_PROCEDURE
    fields_for_procedure = ("method",) if numerical is None else ("method", "numerical")
    procedure = _scoped_document(read, choice["procedure"], procedure_format, coordinate, fields_for_procedure,
                                 budget, _CODE + "_PROCEDURE")
    require(type(procedure["method"]) is str and procedure["method"].strip() and procedure["method"].isprintable(),
            _CODE + "_PROCEDURE")
    if numerical is not None:
        require(procedure["numerical"] == numerical, _CODE + "_FEM_PROCEDURE")
    scope = {"source": choice["source"], "request": choice["request"], "procedure": choice["procedure"]}
    warrant = _scoped_document(read, choice["law_warrant"], LAW_WARRANT, scope,
                               ("law", "premises"), budget, _CODE + "_LAW")
    require(warrant["law"] == result["input_law_digest"] and warrant["premises"] == result["input_law"]["model_premises"],
            _CODE + "_LAW")
    error_budget = _scoped_document(read, choice["error_budget"], ERROR_BUDGET, scope,
                                    ("charges",), budget, _CODE + "_ERROR_BUDGET")
    charges = fields(error_budget["charges"], CHANNEL_NAMES, _CODE + "_ERROR_BUDGET")
    positive = set()
    for channel, charge in charges.items():
        fields(charge, ("bound", "basis", "original"), _CODE + "_ERROR_BUDGET")
        expected = result["error_channels"][channel]
        require({name: charge[name] for name in ("bound", "basis")} == expected, _CODE + "_ERROR_BUDGET")
        witness = charge["original"]
        if charge["bound"] is None:
            require(witness is None, _CODE + "_ERROR_BUDGET")
            continue
        require(_digest(witness) and witness not in {*scope.values(), choice["error_budget"], choice["law_warrant"],
                                                    *choice["failure_events"].values(), *uq_inputs}, _CODE + "_ERROR_BASIS")
        read(witness, budget.limits.bytes)
        if charge["bound"] != "0/1":
            require(witness not in positive, _CODE + "_DUPLICATE_ERROR_BASIS")
            positive.add(witness)

    risk_scope = {**scope, "law": warrant["law"]}
    events = {}
    for role, digest in choice["failure_events"].items():
        event = _scoped_document(read, digest, FAILURE_EVENT, risk_scope,
                                 ("event", "role", "bound"), budget, _CODE + "_FAILURE_EVENTS")
        require(event["role"] == role and event["bound"] == result["confidence"][role]
                and type(event["event"]) is str and event["event"], _CODE + "_FAILURE_EVENTS")
        events[role] = event["event"]
    require(len(set(events.values())) == len(events), _CODE + "_DUPLICATE_FAILURE_EVENT")
    require(opened == attachments.keys(), _CODE + "_ORIGINAL_ROSTER")
    proof = None
    if proof_backend is not None:
        from ..core.general_verifier import _json, _replay_strict_uq

        proof = _replay_strict_uq(source, request, uq_inputs, _json(result), proof_backend, budget)
    unresolved = result["unresolved_channels"]
    return {
        "format": RESULT, "status": "OPEN", "selection_sha256": pin,
        "coordinate": coordinate, "procedure_sha256": choice["procedure"], "conditional_law_sha256": warrant["law"],
        "conditional_warrant_sha256": choice["law_warrant"], "conditional_numeric_status": result["status"],
        "source_sha256": choice["source"], "request_sha256": choice["request"],
        "end_to_end_bound": None if unresolved else format_q(result["end_to_end_bound"]),
        "declared_total_risk_upper": format_q(result["total_risk"]),
        "unresolved_channels": unresolved, "effect_originals": {
            "error_budget": choice["error_budget"], "failure_events": choice["failure_events"],
        },
        "conditional_model_premises": warrant["premises"], "uq_source_artifacts": result["source_artifacts"],
        "context_assumptions": view["context_assumptions"], "context_obligations": view["context_obligations"],
        "observable_correspondence_established": False, "empirical_law_adoption_established": False,
        "uq_kernel_checked": proof is not None, "production_admitted": False,
        **({"kernel_evidence": proof} if proof is not None else {}),
    }
