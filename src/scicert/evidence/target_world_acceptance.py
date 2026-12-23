"""Reopen the original closed context for a set-valued W38 target and its world."""

from dataclasses import dataclass, replace

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.general_verifier import _replay_context_ingress
from ..core.identity import build_identity, registry_identity
from ..core.lean_bridge import LeanInstallation
from ..core.scientific_context import resolved_fem_context_pins
from ..policy.trust_snapshot import TrustSnapshot
from .closed_context_originals import resolve_closed_originals
from .geolean_handoff_common import LIMITS, fields, original_reader
from .workload_measurement import _digest


CHECK = "W38-A02"
PREFIX = "release/w38-target-world/"
SELECTION_PATH = PREFIX + "selection.json"
SELECTION = "scicert-w38-target-world-selection/1"
RESULT = "scicert-w38-target-world-replay/1"
INTAKE = "GEOLEAN-IN-W38-A02"
_CODE = "W38_TARGET_WORLD"


@dataclass(frozen=True, slots=True)
class TargetWorldApproval:
    selection_sha256: str
    installation: LeanInstallation | None = None
    seconds: int = 180
    formal_return_sha256: str | None = None


def revalidate_target_world(artifacts, *, approval, candidate, trust, now, max_age):
    """Bind the selected output image to its original target and explicit world assumptions."""
    selected_approval = approval if type(approval) is TargetWorldApproval else None
    adopted = selected_approval.selection_sha256 if selected_approval is not None else approval
    native = selected_approval if selected_approval is not None and selected_approval.installation is not None else None
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    raw = artifacts.get(SELECTION_PATH)
    require(_digest(adopted) and type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes
            and raw_digest(raw) == adopted, _CODE + "_SELECTION_PIN")
    selected = fields(decode(raw, LIMITS), (
        "format", "candidate", "context", "records", "target", "target_binding", "qoi", "world", "proof_environment",
    ), _CODE + "_SELECTION")
    require(raw == canonical(selected, LIMITS) and selected["format"] == SELECTION and selected["candidate"] == candidate
            and (candidate["build_digest"], candidate["registry_digest"]) == (build_identity(), registry_identity()),
            _CODE + "_CANDIDATE")
    environment = selected["proof_environment"]
    pins = (adopted, selected["context"], selected["target_binding"], environment, trust.identity(), *candidate.values())
    blocked = trust.withdrawn | trust.advisories
    require(all(map(_digest, pins)) and blocked.isdisjoint(pins), _CODE + "_RESTRICTED")
    budget = Budget(LIMITS)
    if native is not None:
        require(type(native.installation) is LeanInstallation and type(native.seconds) is int and 0 < native.seconds <= 3600
                and native.installation.proof_environment.identity == environment
                and native.installation.compiler_digest not in blocked, _CODE + "_ENVIRONMENT")
        budget = Budget(replace(LIMITS, seconds=native.seconds))
    roots = {SELECTION_PATH}

    def take(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        original = artifacts[path]
        roots.add(path)
        return original

    context, originals, assumptions = resolve_closed_originals(
        selected["records"], read=original_reader(take, blocked, prefix=_CODE),
        blocked=blocked, budget=budget, prefix=_CODE,
    )
    require(context.identity == selected["context"], _CODE + "_CONTEXT")
    require({path for path in artifacts if path.startswith(PREFIX)} == roots, _CODE + "_CLOSURE")
    target_id, qoi_id, world_id = (selected[name] for name in ("target", "qoi", "world"))
    binding = context.bind_model_target(target_id, expected_identity=selected["target_binding"])
    target = context.consumer_view(target_id, "target")
    qoi = context.consumer_view(qoi_id, "qoi")
    world = context.consumer_view(world_id, "world")
    target_value, qoi_value = target["denotation"], qoi["denotation"]
    require(target_value["mode"] == "set-valued" and target_value["values"]["tag"] != "unresolved",
            _CODE + "_SET_TARGET")
    require(qoi_value["target"] == target_id and qoi_value["model"] == binding["model"]
            and qoi_value["values"]["tag"] == "image" and qoi_value["values"]["of"] == target_value["values"],
            _CODE + "_QOI_TARGET")
    require(world["denotation"]["assumptions"] and world["denotation"]["nonempty_witness"]
            and {row["kind"] for row in world["obligations"]} == {"world-consistency-and-nonemptiness"},
            _CODE + "_WORLD")
    receipt = None
    if native is not None:
        with native.installation.session(budget):
            replay = _replay_context_ingress(
                list(originals.values()), proof_backend=native.installation, budget=budget,
                expected_context=selected["context"],
                expected_targets={target_id: selected["target_binding"]},
            )
        receipt = replay.receipt()
        require(blocked.isdisjoint({receipt["identity"], *resolved_fem_context_pins(receipt)}), _CODE + "_RESTRICTED")
    return {
        "format": RESULT, "candidate": dict(candidate), "selection_sha256": adopted,
        "context": context.identity, "target_binding": binding, "target": target, "qoi": qoi, "world": world,
        "request_assumptions": assumptions,
        "native_context": receipt, "kernel_checked": native is not None, "formal_intake": INTAKE,
        "model_existence_established": False, "world_nonemptiness_established": False,
        "empirical_applicability_established": False,
    }, tuple(sorted(roots))
