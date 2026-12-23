"""Certify the first released acquisition and its score against a frozen coupled forecast."""
from dataclasses import dataclass

from scicert.core import wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.evidence import coupled_history, planned_reading_release
from scicert.packages.evidence import original_bytes
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_planned_native as planned, joint_identification_native as joint
from .scientific import bind_source

FORMAT = "scicert-native-coupled-planned-reading-release/1"
MODULE = "SciCert.UQ.CoupledPlannedRelease"
WORLDS = "SciCert.UQ.CoupledPlannedReleaseWorlds"
ERROR = "PLANNED_READING_NATIVE_BINDING"


@dataclass(frozen=True)
class _Release:
    fit_digest: str
    support_pin: str
    support: bytes
    pin: str
    acquisition: bytes
    result: dict


def modules(compared):
    return (MODULE, WORLDS) if compared else (MODULE,)


def methods(compared):
    result = (MODULE + ".events_sound", MODULE + ".loss_enclosed", MODULE + ".reconstructed_release")
    return (*result, WORLDS + ".reconstructed_observed") if compared else result


def flags(audits, compared):
    required = {
        "original_released_reading_roster_kernel_checked": (
            "plannedSupportValid", "releasedAcquisitionValid", "releaseEvents", "releaseHit", "releaseFromOriginals"),
        "original_released_reading_brier_loss_kernel_checked": ("releaseScores", "releaseScoreHull", "releaseFromOriginals"),
        "original_outcome_selected_target_law_kernel_checked": (
            "releaseTargets", "releaseTargetHull", "releaseTargetKind", "releaseFromOriginals"),
    }
    if compared:
        required["released_world_likelihood_comparison_kernel_checked"] = (
            "releaseWorldPair", "releaseWorldKinds", "releaseWorldView", "releaseWorldsFromOriginals")
    require(all(f"{flow.NAMESPACE}.{name}" in audits for names in required.values() for name in names), ERROR)
    return dict.fromkeys(required, True)


def _capture(src, stem, raw):
    code, proofs = wire_document_native.render_document(stem, raw, source_limit=src.lines.remaining)
    src.lines.extend(code)
    src.audits.extend(f"{flow.NAMESPACE}.{name}" for name in proofs)


def _comparison(src, observed_view):
    band = lambda b: polygon._band(b, src.budget)
    first, second = (joint._string(observed_view[role]) for role in ("first", "second"))
    kinds = ",".join(joint._string(observed_view[role + "_result_kind"]) for role in ("first", "second"))
    fields = [polygon._optional(observed_view[role + "_probability"], band) for role in ("first", "second")]
    fields.append(joint._string(observed_view["status"]))
    src.lines.append("def publishedReleasedWorldView : SciCert.UQ.CoupledCensoredComparison.View := ⟨"
                     + ",".join(fields) + "⟩")
    identities = [("releaseWorldPair", f"publishedPlannedPair = ({first},{second})"),
                  ("releaseWorldKinds", f"(publishedDiscrimination.firstKind,publishedDiscrimination.secondKind) = ({kinds})"),
                  ("releaseWorldView", f"{WORLDS}.observedView ({MODULE}.hit publishedReleasedBits) publishedDiscrimination "
                   "= publishedReleasedWorldView")]
    for name, claim in identities:
        src.checked(name, claim)
    src.lines.extend([
        "def releasedWorlds (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → plannedRegistration r docs = some qs →",
        f"    {WORLDS}.Sound s (posteriorWorld r docs) qs publishedPlanWidths insideRows outsideRows",
        f"      publishedPlannedPair publishedDiscrimination ({MODULE}.hit publishedReleasedBits)",
        "theorem releaseWorldsFromOriginals : releasedWorlds requestValue originalValues := by",
        "  intro s qs hs hq",
        "  have worlds := plannedDiscriminationFromOriginals s qs publishedPlannedPair publishedDiscrimination",
        "    hs hq plannedWorldPairFromOriginals plannedComparisonView",
        f"  exact {WORLDS}.reconstructed_observed worlds ({MODULE}.hit publishedReleasedBits)",
        "    (plannedExperimentFromOriginals s qs hs hq).posterior.experiment",
    ])
    src.audit("releaseWorldsFromOriginals")
    return [*identities, ("releaseWorldsFromOriginals", "releasedWorlds r docs")]


def emit(src, request, release, originals):
    """Append the release theorem to the same request, material and reconstructed world roster."""
    fit, result, budget = src.finding, release.result, src.budget
    require(digest(fit, budget.limits) == release.fit_digest and type(result) is dict, ERROR)
    recomputed = planned_reading_release.score(fit, release.support_pin, release.support, release.pin,
                                               release.acquisition, originals, budget=budget)
    require(canonical(recomputed, budget.limits) == canonical(result, budget.limits), ERROR)
    compared = fit["format"] == coupled_history.PLANNED_COMPARISON_RESULT
    require(("observed_world_comparison" in result) == compared, ERROR)
    for stem, raw in (("plannedSupport", release.support), ("releasedAcquisition", release.acquisition)):
        _capture(src, stem, raw)
    q = joint._string
    band = lambda b: polygon._band(b, budget)
    opt = lambda v: polygon._optional(v, band)
    names = [row["channel"] for row in request["planned_readings"]["readings"]]
    bits = joint._list(f"({q(name)},{str(result['channel_events'][name]).lower()})" for name in names)
    observed = str(result["event_observed"]).lower()
    side = "inside" if result["event_observed"] else "outside"
    support_pin = q(release.support_pin)
    losses = {}
    for name, loss in result["brier_loss_by_prior"].items():
        prior = fit["posteriors"][name]
        losses[name] = (prior["normalizer"], prior["status"], loss)

    def loss_view(row):
        return f"⟨{band(row[0])},{q(row[1])},{opt(row[2])}⟩"

    def selected_view(row):
        return f"⟨{band(row['evidence'])},{q(row['status'])},{opt(row['target_probability'])}⟩"

    src.lines.extend([
        f"def publishedReleasedBits : List (String × Bool) := {bits}",
        f"def publishedReleasedLosses : {planned.VIEWS}.Reports := {polygon._quoted_map(losses, loss_view)}",
        f"def publishedReleasedTargets : {planned.VIEWS}.Reports := "
        + polygon._quoted_map(result["conditional_target_by_prior"], selected_view),
        "def releaseBits (r : Value) (docs : Materials) (sup acq : Value) := do",
        "  let qs ← plannedRegistration r docs",
        f"  {MODULE}.events qs (fun pin => docs.lookup pin) {support_pin} sup acq",
    ])
    src.checked("releaseEvents", "releaseBits requestValue originalValues plannedSupportValue releasedAcquisitionValue "
                "= some publishedReleasedBits")
    claims = [
        ("releaseHit", f"{MODULE}.hit publishedReleasedBits = {observed}"),
        ("releaseScores", f"{MODULE}.report ({MODULE}.hit publishedReleasedBits) forecastViews = publishedReleasedLosses"),
        ("releaseScoreHull", f"{planned.VIEWS}.hull publishedReleasedLosses = {opt(result['brier_loss_over_priors'])}"),
        ("releaseTargetHull", f"{planned.VIEWS}.hull publishedReleasedTargets = {opt(result['conditional_target_over_priors'])}"),
        ("releaseTargetKind", f"{planned.VIEWS}.kind publishedReleasedTargets = {q(result['conditional_result_kind'])}"),
    ]
    for name, claim in claims:
        src.checked(name, claim)
    selected = f"planReport requestValue originalValues ({MODULE}.question ({MODULE}.hit publishedReleasedBits))"
    src.lines.extend([
        f"theorem releaseTargets : {selected} = some publishedReleasedTargets := by",
        f"  simpa only [releaseHit,{MODULE}.question,Bool.false_eq_true,if_true,if_false] using {side}Report",
    ])
    src.audit("releaseTargets")
    src.lines.extend([
        "def releaseClaim (r : Value) (docs : Materials) : Prop :=",
        "  ∃ sup acq, Grammar.ByteDocument plannedSupportBytes sup ∧ Grammar.ByteDocument releasedAcquisitionBytes acq ∧",
        "    releaseBits r docs sup acq = some publishedReleasedBits ∧",
        "    ∀ s qs, study r docs = some s → plannedRegistration r docs = some qs →",
        f"      {MODULE}.Sound s (posteriorWorld r docs) qs publishedPlanWidths insideRows outsideRows",
        f"        (fun pin => docs.lookup pin) {support_pin} sup acq publishedReleasedBits forecastViews publishedReleasedTargets",
        "theorem releaseFromOriginals : releaseClaim requestValue originalValues := by",
        "  refine ⟨plannedSupportValue,releasedAcquisitionValue,plannedSupportValid,releasedAcquisitionValid,releaseEvents,?_⟩",
        "  intro s qs hs hq",
        f"  apply {MODULE}.reconstructed_release (plannedExperimentFromOriginals s qs hs hq).posterior",
        "  · simpa [releaseBits,hq] using releaseEvents",
        "  · simpa [planReport,hs] using forecastReport",
        "  · simpa [planReport,hs] using releaseTargets",
    ])
    src.audit("releaseFromOriginals")
    claims.append(("releaseFromOriginals", "releaseClaim r docs"))
    if compared:
        claims.extend(_comparison(src, result["observed_world_comparison"]))
    return claims


def certify(plan, receipt, frozen, native, reading, result, installation, proof_path, *, budget=None):
    """Reconstruct the issued study once, then check the released acquisition in its original proof."""
    from . import coupled_posterior_native as posterior

    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
    require(type(plan) is dict and {"source", "request", "support", "binding"} <= plan.keys() and type(receipt) is dict
            and {"fit", "module_lock_sha256"} <= receipt.keys() and type(reading) is bytes
            and raw_digest(reading) == native, ERROR)
    if "plan" in receipt:
        require(receipt["plan"] == digest(plan, budget.limits), ERROR)

    def original(pin):
        return original_bytes(frozen, pin, error_code=ERROR, nonempty=True)

    source, request, support = (original(plan[key]) for key in ("source", "request", "support"))
    adopted = decode(request, budget.limits)
    require(type(adopted) is dict and type(adopted.get("format")) is str and adopted["format"] in coupled_history.PLANNED_FORMATS, ERROR)
    deps = plan.get("dependencies", [])
    require(type(deps) is list and all(type(pin) is str for pin in deps) and len(deps) == len(set(deps)), ERROR)
    selected = bind_source(source, dependencies=tuple(original(pin) for pin in deps)).binding(plan["binding"])
    require(selected.module_lock_sha256 == receipt["module_lock_sha256"], ERROR)
    release = _Release(receipt["fit"], plan["support"], support, native, reading, result)
    code, audits, fit, lock = posterior.render_study(selected, request, plan["request"], frozen, budget, planned_release=release)
    if "forecast" in receipt:
        summary = planned_reading_release.forecast_summary(fit)
        require(canonical(summary, budget.limits) == canonical(receipt["forecast"], budget.limits), ERROR)
    proof = posterior.certify_rendered(source, binding=plan["binding"], adopted_digest=plan["request"], installation=installation,
                                       proof_path=proof_path, budget=budget, code=code, audits=audits,
                                       finding=fit, lock=lock, planned_release=True)
    return {**proof, "format": FORMAT, "registered_fit": receipt["fit"], "release_sha256": native,
            "support_sha256": plan["support"], "result": result}
