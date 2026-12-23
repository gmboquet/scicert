"""Review installed runtime transitions and execute selected bounded refinements."""

from fractions import Fraction
from pathlib import Path
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.store import ContentStore
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, fields
from .host_originals import HostOriginals
from .statistical_decision_review import _candidate, _host_context, _reserve


SELECTION = "scicert-runtime-transition-selection/1"
RESULT = "scicert-runtime-transition-review/1"
ADAPTIVE_SELECTION = "scicert-adaptive-refinement-selection/1"
ADAPTIVE_NODE = "scicert-adaptive-refinement-node/1"
ADAPTIVE_RESULT = "scicert-adaptive-refinement-execution/1"
_CODE = "RUNTIME_TRANSITION_REVIEW"


def _adaptive(chosen, source, selected, read, limits):
    from ..language.v1 import compiler
    from ..language.v1.api import run_workflow
    from ..language.v1.scientific import bind_source
    from .adaptive_graph import review_adaptive_realization

    request_pin, events_pin = (chosen[name] for name in ("request_sha256", "events_sha256"))
    binding = bind_source(source).binding(chosen["binding"])
    require(binding.profile == "adaptive_graph_review", _CODE + "_ADAPTIVE_PROFILE")
    bound = binding.value
    require((bound["request_digest"], bound["events_digest"]) == (request_pin, events_pin),
            _CODE + "_ADAPTIVE_PROFILE")
    request, events = (read(pin, LIMITS.bytes) for pin in (request_pin, events_pin))
    workflow = run_workflow(source, requests={binding.name: request}, attachments={events_pin: events}, limits=limits)
    require(workflow["source"]["sha256"] == selected["source_sha256"], _CODE + "_SOURCE")
    for name, status in (("execute", "SUCCESS"), ("verify", "VERIFICATION_COMPLETED"), ("replay", "REPLAYED")):
        require(workflow["layers"][name]["status"] == status, _CODE + "_WORKFLOW", name)
    evidence = workflow["evidence"]
    review = evidence["verification"]["results"][binding.name]["adaptive_graph_review"]
    require(review["request_sha256"] == request_pin and review["events_sha256"] == events_pin
            and review["authority"]["refinement_executed"] is False
            and review["authority"]["statistical_independence"] is False, _CODE + "_ADAPTIVE_RESULT")
    checked = {"status": "OPEN", "adaptive_review": review, "workflow_sha256": raw_digest(compiler.canonical(workflow)),
               "compilation_identity": evidence["compilation"]["identity"], "execution": evidence["execution"]}
    if "realization_sha256" in chosen:
        realization = read(chosen["realization_sha256"], LIMITS.bytes)
        checked["realized_graph"] = review_adaptive_realization(review, events, realization, limits=LIMITS)
    return checked


def _physical(source_pin, candidate, chosen, trust, read, limits, now, max_age):
    from .physical_interaction import review_physical_interaction

    interaction_pin = chosen["interaction_selection_sha256"]
    raw = read(interaction_pin, LIMITS.bytes)
    document = decode(raw, LIMITS)
    require(type(document) is dict and document.get("source_sha256") == source_pin, _CODE + "_SOURCE")

    class SelectedOriginals(dict):
        def __missing__(self, pin):
            return read(pin)

    options = {"attachments": SelectedOriginals(), "trust": trust, "now": now, "max_age": max_age,
               "compiled_limits": limits}
    if "custody_selection_sha256" in chosen:
        from .physical_interaction_custody import review_observation_custody

        custody_pin = chosen["custody_selection_sha256"]
        review = review_observation_custody(read(custody_pin, LIMITS.bytes), adopted_sha256=custody_pin,
                                            interaction=raw, interaction_sha256=interaction_pin, candidate=candidate,
                                            **options)
    else:
        review = review_physical_interaction(raw, adopted_sha256=interaction_pin, **options)
    return {"status": review["status"], "physical_review": review}


def review_runtime_transitions(selection_raw, *, adopted_digest, trust_raw, trust_sha256, original,
                               now, max_age, retained=None):
    """Reproduce the candidate's bounded original-backed transitions without live callbacks."""
    from ..language.v1.compiler import _limits

    selected, trust, read, occupied = _host_context(
        selection_raw, SELECTION, ("source_sha256", "profile", "inputs", "limits"),
        adopted_digest=adopted_digest, trust_raw=trust_raw, trust_sha256=trust_sha256,
        original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    limits = _limits(selected["limits"])
    source_pin = selected["source_sha256"]
    if selected["profile"] == "adaptive_graph_review":
        pins = ("request_sha256", "events_sha256")
        inputs = selected["inputs"]
        if type(inputs) is dict and "realization_sha256" in inputs:
            pins += ("realization_sha256",)
        chosen = fields(inputs, (*pins, "binding"), _CODE + "_ADAPTIVE_INPUT")
        require(type(chosen["binding"]) is str and chosen["binding"].isidentifier(), _CODE + "_ADAPTIVE_INPUT")
        _reserve([source_pin, *(chosen[name] for name in pins)], occupied, _CODE)
        checked = _adaptive(chosen, read(source_pin, LIMITS.bytes), selected, read, limits)
    else:
        require(selected["profile"] == "physical_interaction", _CODE + "_PROFILE")
        pins = ("interaction_selection_sha256",)
        inputs = selected["inputs"]
        if type(inputs) is dict and "custody_selection_sha256" in inputs:
            pins += ("custody_selection_sha256",)
        chosen = fields(inputs, pins, _CODE + "_PHYSICAL_INPUT")
        _reserve([source_pin, *(chosen[key] for key in pins)], occupied, _CODE)
        checked = _physical(source_pin, selected["candidate"], chosen, trust, read, limits, now, max_age)
    require(selected["candidate"] == _candidate(), _CODE + "_CANDIDATE")
    result = {"format": RESULT, "selection_sha256": adopted_digest, "trust_sha256": trust_sha256,
              "source_sha256": source_pin, "profile": selected["profile"], "candidate": selected["candidate"],
              "limits": selected["limits"], **checked, "fresh_external_acquisition_established": False,
              "scientific_qualification_established": False, "verified_compilation_established": False}
    if retained is not None:
        require(type(retained) is bytes and canonical(result, LIMITS) == retained, _CODE + "_RETAINED")
    return result


def _execute_child(review, arrivals, selected, read, occupied):
    from ..language.v1 import compiler

    code = "ADAPTIVE_REFINEMENT_NODE"
    node_pin = selected["node_sha256"]
    node = fields(decode(read(node_pin, LIMITS.bytes), LIMITS), (
        "format", "request_sha256", "events_sha256", "decision_prefix_sha256", "node", "depends_on",
        "source_sha256", "compiled_sha256", "limits",
    ), code)
    decision = review["decision"]
    chosen = review["selected_request"]
    require(node["format"] == ADAPTIVE_NODE and node["request_sha256"] == review["request_sha256"]
            and node["events_sha256"] == review["events_sha256"]
            and node["decision_prefix_sha256"] == decision["prefix_sha256"]
            and (node["node"], node["depends_on"]) == (chosen["request"], chosen["depends_on"])
            and type(node["limits"]) is dict, code)
    limits = compiler._limits(node["limits"])
    _reserve([node["source_sha256"], node["compiled_sha256"]], occupied, code)
    child = read(node["source_sha256"], LIMITS.bytes)
    artifact = compiler.decode_compilation(read(node["compiled_sha256"], LIMITS.bytes))
    require(not artifact.get("foreign_bindings") and artifact["source_sha256"] == node["source_sha256"]
            and artifact["inputs"].keys() == {"score"} and "result" in artifact["bindings"], code)
    cutoff, = decision["used_result_sequences"]
    available = arrivals[cutoff - 1]
    require(available["task"] == node["depends_on"] and available["kind"] == "success", code)
    execution = compiler.run_compiled(child, artifact, inputs={"score": Fraction(available["score"])}, limits=limits)
    launch = {"sequence": len(arrivals) + 1, "kind": "launch", "task": node["node"],
              "depends_on": node["depends_on"], "decision_prefix_sha256": decision["prefix_sha256"]}
    finish = {"sequence": len(arrivals) + 2, "kind": "failure", "task": node["node"]}
    status, diagnostic = execution["outcome"], execution["diagnostic"]
    if status == "SUCCESS":
        score = compiler.decode_value(execution["value"])
        if type(score) is Fraction and score.denominator == 1 and -(2**63) <= score.numerator < 2**63:
            finish.update(kind="success", score=score.numerator)
        else:
            status, diagnostic = "FAILED", {"code": "ADAPTIVE_REFINEMENT_NONINTEGRAL_SCORE"}
    return [launch, finish], {"status": status, "diagnostic": diagnostic, "node_sha256": node_pin,
                               "compiled_sha256": node["compiled_sha256"], "source_sha256": node["source_sha256"],
                               "input_sequence": cutoff, "execution": execution}


def run_adaptive_refinement(selection_raw, *, adopted_digest, trust_raw, trust_sha256, original, now, max_age):
    """Instantiate the single admitted refinement with pure compiled source and the cutoff score."""
    from ..language.v1.compiler import _limits
    from .adaptive_graph import REALIZATION, review_adaptive_realization

    code = "ADAPTIVE_REFINEMENT"
    pins = ("source_sha256", "request_sha256", "events_sha256")
    selected, trust, read, occupied = _host_context(
        selection_raw, ADAPTIVE_SELECTION, (*pins, "binding", "limits", "node_sha256", "max_total_events"),
        adopted_digest=adopted_digest, trust_raw=trust_raw, trust_sha256=trust_sha256,
        original=original, now=now, max_age=max_age, prefix=code,
    )
    node = selected["node_sha256"]
    roots = [selected[name] for name in pins]
    if node is not None:
        roots.append(node)
    _reserve(roots, occupied, code)
    require((trust.withdrawn | trust.advisories).isdisjoint(roots), code + "_RESTRICTED")
    limit = selected["max_total_events"]
    require(type(limit) is int and 3 <= limit <= 6 and type(selected["limits"]) is dict
            and type(selected["binding"]) is str and selected["binding"].isidentifier(), code + "_LIMITS")
    arrivals_raw = read(selected["events_sha256"], LIMITS.bytes)
    policy = read(selected["source_sha256"], LIMITS.bytes)
    checked = _adaptive(selected, policy, selected, read, _limits(selected["limits"]))
    review = checked["adaptive_review"]
    arrivals = decode(arrivals_raw, LIMITS)
    require(len(arrivals) <= limit, code + "_LIMITS")

    execution = None
    added = []
    status = review["status"]
    if status == "PREPARED":
        if len(arrivals) + 2 > limit:
            status = "RESOURCE_LIMIT"
        else:
            require(node is not None, code + "_NODE_REQUIRED")
            added, execution = _execute_child(review, arrivals, selected, read, occupied)
            status = execution["status"]

    realization = {"format": REALIZATION, "request_sha256": review["request_sha256"],
                   "initial_events_sha256": review["events_sha256"], "max_total_events": limit,
                   "events": [*arrivals, *added]}
    graph = review_adaptive_realization(review, arrivals_raw, canonical(realization, LIMITS), limits=LIMITS)
    require(selected["candidate"] == _candidate(), code + "_CANDIDATE")
    return {"format": ADAPTIVE_RESULT, "status": status, "selection_sha256": adopted_digest,
            "trust_sha256": trust_sha256, "candidate": selected["candidate"], "policy_review": checked,
            "child": execution, "realization": realization, "realized_graph": graph,
            "refinement_executed": execution is not None, "fresh_external_acquisition_established": False,
            "statistical_independence_established": False, "scientific_qualification_established": False}


def _installed_options(args):
    def selected(path, pin):
        reader = HostOriginals(path.parent, diagnostic_prefix=_CODE)
        return reader.read({"path": path.name, "sha256": pin}, limit=LIMITS.bytes)

    selection, trust = (selected(getattr(args, role), getattr(args, role + "_sha256"))
                        for role in ("selection", "trust"))
    store = ContentStore(Path(args.store))
    return selection, {"adopted_digest": args.selection_sha256, "trust_raw": trust, "trust_sha256": args.trust_sha256,
                       "original": lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
                       "now": int(time()), "max_age": args.max_age}


def review_from_installed_paths(args):
    """Open separately selected host documents before any transition originals."""
    require((args.retained is None) == (args.retained_sha256 is None), _CODE + "_RETAINED")
    retained = None
    if args.retained is not None:
        host = HostOriginals(args.retained.parent, diagnostic_prefix=_CODE)
        retained = host.read({"path": args.retained.name, "sha256": args.retained_sha256}, limit=LIMITS.bytes)
    selection, options = _installed_options(args)
    return review_runtime_transitions(selection, retained=retained, **options)


def run_adaptive_from_installed_paths(args):
    selection, options = _installed_options(args)
    return run_adaptive_refinement(selection, **options)
