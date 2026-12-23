"""Replay an independently reviewed out-of-tree W40 source-package deployment."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.method_governance import method_charter_identity, method_profile_binding_identity
from ..core.profile_registry import manifest_identity
from ..language.v1 import modules
from ..language.v1.api import replay_workflow
from ..language.v1.ast import LanguageError
from ..language.v1.package_policy import prepare_package_policy
from ..language.v1.source_package import SourcePackage
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, authenticate, fields, original_reader
from .profile_admission_intake import CONTRACT_ROLES
from .workload_measurement import _digest


CHECK = "W40-A01"
PROFILE = "scicert-w40-independent-profile-deployment/1"
SELECTION = "scicert-w40-independent-profile-deployment-selection/1"
PREFIX = "release/w40-independent-profile/"
SELECTION_PATH = PREFIX + "selection.json"
_CODE = "W40_INDEPENDENT_PROFILE"
_ROOTS = ("policy", "source", "workflow", "producer_attestation", "review_attestation")


def deployment_statement(scope, *, producer_attestation=None):
    if producer_attestation is None:
        return {"format": "scicert-w40-profile-deployment-origin/1", **scope}
    return {"format": "scicert-w40-profile-deployment-review/1", **scope,
            "producer_attestation": producer_attestation}


def _admission_reviews(policy_raw, materials, admission, package_pin):
    policy = decode(policy_raw, LIMITS)
    reviews = {}
    declarations = {}
    for role, identify in (("method", method_charter_identity), ("profile", manifest_identity),
                           ("binding", method_profile_binding_identity)):
        for row in policy[role + "s"]:
            document = decode(materials[row["declaration"]], LIMITS)
            if identify(document) == admission[role]:
                require(role not in declarations, _CODE + "_PROFILE")
                declarations[role] = document
                reviews[role] = row["attestation"]
    require(declarations.keys() == {"method", "profile", "binding"}
            and declarations["profile"]["source"] == package_pin, _CODE + "_PROFILE")
    latest_review = max(decode(materials[pin], LIMITS)["issued_at"] for pin in reviews.values())
    return declarations["profile"]["producer"], reviews, latest_review


def _roster(value, code):
    require(type(value) is list and all(map(_digest, value)) and len(value) == len(set(value)), code)
    return value


def _prepare_origin_pair(selection, policy, admission, materials, read, occupied):
    code = _CODE + "_PROOF_INPUTS"
    selection = fields(selection, ("independent", "builtIn", "originals"), code)
    request_pins = {role: selection[role] for role in ("independent", "builtIn")}
    supplemental = set(_roster(selection["originals"], code))
    distinct = {pin for pin in request_pins.values() if _digest(pin)}
    require(len(distinct) == 2 and distinct.isdisjoint(occupied | supplemental)
            and supplemental.isdisjoint(materials), code)

    activation = policy.adapter.activate(admission["binding"])
    originals = {**materials, **{pin: read(pin) for pin in sorted(supplemental)}}
    requests, prepared = {}, {}
    for origin, pin in request_pins.items():
        raw = read(pin, LIMITS.bytes)
        request = decode(raw, LIMITS)
        require(type(request) is dict and request.get("origin") == origin
                and canonical(request, LIMITS) == raw, code)
        result = policy.adapter.prepare_profile_admission(
            activation, raw, adopted_request_sha256=pin, originals=originals,
        )
        require(result["verifier_sha256"] == admission["build_artifact"], code + "_VERIFIER")
        requests[origin], prepared[origin] = request, result

    independent = requests["independent"]
    require({**independent, "origin": "builtIn"} == requests["builtIn"], code + "_PAIR")
    references = [independent["contract"][role] for role in CONTRACT_ROLES]
    references += [independent[role] for role in ("producer", "reviewer", "review", "reviewed_tests", "verifier")]
    require({reference["sha256"] for reference in references}.difference(materials) == supplemental,
            code + "_CLOSURE")
    return prepared


def revalidate_independent_deployment(artifacts, *, adopted_digest, candidate, trust, now, max_age):
    """Reopen admitted package bytes and reproduce the signed deployment with the installed verifier."""
    require(_digest(adopted_digest), "SCOPED_HOST_APPROVAL_REQUIRED")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    selected = artifacts.get(SELECTION_PATH)
    require(type(selected) is bytes and 0 < len(selected) <= LIMITS.bytes
            and raw_digest(selected) == adopted_digest, _CODE + "_SELECTION_PIN")
    document = decode(selected, LIMITS)
    require(type(document) is dict, _CODE + "_SELECTION")
    optional = ("profile_admission",) if "profile_admission" in document else ()
    fields(document, (
        "format", "candidate", "package", "policy_materials", "requests", "attachments", "producer", "reviewer",
        *_ROOTS, *optional,
    ), _CODE + "_SELECTION")
    require(canonical(document, LIMITS) == selected and document["format"] == SELECTION
            and document["candidate"] == candidate and candidate["build_digest"] == build_identity()
            and candidate["registry_digest"] == registry_identity(), _CODE + "_CANDIDATE")
    package = fields(document["package"], ("manifest", "sources"), _CODE + "_PACKAGE")
    roots = (adopted_digest, trust.identity(), package["manifest"], *(document[role] for role in _ROOTS))
    blocked = trust.withdrawn | trust.advisories
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots)
            and blocked.isdisjoint((*roots, *candidate.values())), _CODE + "_ROOTS")
    consumed = {SELECTION_PATH}

    def original(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        raw = artifacts[path]
        consumed.add(path)
        return raw

    read = original_reader(original, blocked, prefix=_CODE)
    policy_raw = read(document["policy"], LIMITS.bytes)
    materials = {pin: read(pin) for pin in _roster(document["policy_materials"], _CODE + "_POLICY_MATERIALS")}
    policy = prepare_package_policy(policy_raw, materials, trust_provider=lambda: trust, clock=lambda: now, max_age=max_age)
    requests = document["requests"]
    require(type(requests) is dict, _CODE + "_REQUESTS")
    attachments = {pin: read(pin) for pin in _roster(document["attachments"], _CODE + "_ATTACHMENTS")}
    require(not set(attachments).intersection((adopted_digest, document["workflow"], document["source"],
                                               document["producer_attestation"], document["review_attestation"])),
            _CODE + "_ATTACHMENTS")
    request_bytes = {name: read(pin) for name, pin in requests.items()}
    manifest, sources = package["manifest"], _roster(package["sources"], _CODE + "_SOURCES")
    try:
        library = SourcePackage(read(manifest, LIMITS.bytes), manifest, tuple(read(pin) for pin in sources))
        admitted, = policy.authorize([library.identity])
    except LanguageError as error:
        raise VerificationError(error.code) from error
    admission = admitted["admission"]
    require(blocked.isdisjoint((*admission.values(), *policy.bindings)), _CODE + "_RESTRICTED")
    producer, admission_reviews, latest_review = _admission_reviews(policy_raw, materials, admission, manifest)
    reviewer = document["reviewer"]
    issuers = trust.issuers
    require(document["producer"] == producer and producer in issuers and type(reviewer) is str and reviewer in issuers,
            _CODE + "_PARTIES")
    require_independent_reviewer(issuers, reviewer, producer)
    scope = {
        "candidate": candidate, "policy": document["policy"], "package": manifest,
        "source": document["source"], "workflow": document["workflow"], "binding": admission["binding"],
        "producer": producer, "reviewer": reviewer, "requests": requests, "attachments": document["attachments"],
    }
    producer_pin, review_pin = (document[role] for role in ("producer_attestation", "review_attestation"))
    options = dict(subject=document["workflow"], trust=trust, now=now, max_age=max_age, read=read,
                   occupied=set(roots) | set(materials) | set(attachments) | set(requests.values()) | set(sources),
                   prefix=_CODE)
    authored_at, origin = authenticate(producer_pin, deployment_statement(scope), signer=producer, purpose="origin",
                                       **options)
    reviewed_at, review = authenticate(review_pin, deployment_statement(scope, producer_attestation=producer_pin),
                                       signer=reviewer, purpose="review", **options)
    require(latest_review <= authored_at <= reviewed_at, _CODE + "_CHRONOLOGY")
    profile_admission = None
    if "profile_admission" in document:
        profile_admission = _prepare_origin_pair(document["profile_admission"], policy, admission, materials,
                                                  read, options["occupied"])
    retained = decode(read(document["workflow"], LIMITS.bytes), LIMITS)
    source = read(document["source"], LIMITS.bytes)
    try:
        resolution = modules.resolve(source, library.sources)
    except LanguageError as error:
        raise VerificationError(error.code) from error
    require(raw_digest(library.root_source) in {row.source_sha256 for row in resolution.dependency_order[:-1]},
            _CODE + "_PACKAGE_UNUSED")
    replayed = replay_workflow(source, retained, source_packages=(library,), source_package_policy=policy,
                               requests=request_bytes, attachments=attachments)
    require(replayed["layers"]["replay"]["status"] == "REPLAYED"
            and replayed["source"]["source_packages"] == [admitted]
            and type(replayed["evidence"]["execution"]) is dict
            and replayed["evidence"]["execution"]["outcome"] == "SUCCESS"
            and canonical(replayed, LIMITS) == canonical(retained, LIMITS), _CODE + "_WORKFLOW_REPLAY")
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")
    return {
        "format": PROFILE, "status": "INDEPENDENT_PACKAGE_DEPLOYMENT_REPLAYED", "selection_sha256": adopted_digest,
        "candidate": dict(candidate), "admission": admission, "workflow_sha256": document["workflow"],
        "workflow_identity": replayed["identity"], "execution_value": replayed["evidence"]["execution"]["value"],
        "origin": {**origin, "issued_at": authored_at}, "review": {**review, "issued_at": reviewed_at},
        "admission_reviews": admission_reviews, "original_module_count": len(sources),
        "formal_intake": "GEOLEAN-IN-W40-A01", "profile_admission": profile_admission, "kernel_checked": False,
    }, tuple(sorted(consumed))
