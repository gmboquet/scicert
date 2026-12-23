"""Reopen separately adopted original manuscript targets and signed submissions."""

from ..core.codec import decode
from ..core.errors import require
from ..core.store import ContentStore
from .formal_target_preparation import _name, prepare_formal_target_review
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, authenticate, fields
from .statistical_decision_review import _host_context, _reserve, _signers


SELECTION = "scicert-formal-manuscript-selection/1"
ADOPTION = "scicert-formal-manuscript-adoption/1"
TARGET_STATEMENT = "scicert-formal-manuscript-adoption-statement/1"
SUBMISSION_STATEMENT = "scicert-formal-manuscript-submission-statement/1"
RESULT = "scicert-formal-manuscript-preparation/1"
_CODE = "FORMAL_MANUSCRIPT"
_EVIDENCE = ("adoption_sha256", "adoption_attestation_sha256", "submission_sha256", "submission_attestation_sha256")
_TARGET_ROOTS = ("target_request_sha256", "paper_sha256", "independent_comparison_source_sha256")


def adoption_statement(adoption_sha256):
    """Prepare the detached statement for the independent target reviewer."""
    return {"format": TARGET_STATEMENT, "adoption_sha256": adoption_sha256}


def submission_statement(submission_sha256, adoption_sha256, adoption_attestation_sha256):
    """Prepare the detached statement for the submitter's response to the fixed target."""
    return {
        "format": SUBMISSION_STATEMENT, "submission_sha256": submission_sha256,
        "adoption_sha256": adoption_sha256, "adoption_attestation_sha256": adoption_attestation_sha256,
    }


def prepare_manuscript_target(selection, *, adopted_digest, trust_raw, trust_sha256, original, now, max_age):
    """Bind source and comparison roles before the named native checks are scheduled."""
    selected, trust, read, occupied = _host_context(
        selection, SELECTION, (*_EVIDENCE, "target_reviewer", "submitter"), adopted_digest=adopted_digest,
        trust_raw=trust_raw, trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    _reserve([selected[key] for key in _EVIDENCE], occupied, _CODE)
    adoption_pin, approval_pin, submission_pin, origin_pin = (selected[key] for key in _EVIDENCE)
    adoption = fields(decode(read(adoption_pin, LIMITS.bytes), LIMITS),
                      ("format", "candidate", *_TARGET_ROOTS, "comparison_declarations"), _CODE + "_ADOPTION")
    require(adoption["format"] == ADOPTION and adoption["candidate"] == selected["candidate"], _CODE + "_ADOPTION")
    request_pin, paper_pin, statement_pin = (adoption[key] for key in _TARGET_ROOTS)
    _reserve([request_pin, paper_pin, statement_pin], occupied, _CODE)
    blocked = trust.withdrawn | trust.advisories
    require(occupied.isdisjoint(blocked), _CODE + "_RESTRICTED")
    reviewer, submitter = selected["target_reviewer"], selected["submitter"]
    _signers(trust, [submitter], [reviewer], _CODE)
    issuers = trust.issuers
    require(all(issuers[issuer]["valid_from"] <= now <= issuers[issuer]["valid_until"]
                for issuer in (reviewer, submitter)), _CODE + "_ISSUERS")
    adopted_at, approval = authenticate(
        approval_pin, adoption_statement(adoption_pin), signer=reviewer, purpose="protocol-commitment",
        subject=adoption_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE,
    )
    submitted_at, origin = authenticate(
        origin_pin, submission_statement(submission_pin, adoption_pin, approval_pin), signer=submitter,
        purpose="origin", subject=submission_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied,
        prefix=_CODE,
    )
    require(adopted_at < submitted_at, _CODE + "_CHRONOLOGY")

    class SelectedOriginals(dict):
        def __missing__(self, pin):
            return read(pin)

    request_raw = read(request_pin, LIMITS.bytes)
    request = fields(decode(request_raw, LIMITS),
                     ("format", "foundation", "paper", "definitions", "challenge", "claims"), _CODE + "_REQUEST")
    require(fields(request["paper"], ("sha256", "bytes"), _CODE + "_PAPER")["sha256"] == paper_pin, _CODE + "_PAPER")
    prepared = prepare_formal_target_review(
        request_raw, read(submission_pin, LIMITS.bytes), SelectedOriginals(),
        adopted_expected_sha256=request_pin, restricted=blocked,
    )
    require(statement_pin not in {prepared["proof_source_sha256"], prepared["foundation_sha256"],
                                  prepared["toolchain_selection_sha256"], *prepared["definition_sources"].values()},
            _CODE + "_COMPARISON_SOURCE")
    comparison = fields(adoption["comparison_declarations"], ("challenge", "claims"), _CODE + "_COMPARISONS")
    coverage = prepared["claims"]
    formal_roles = {role for role, claim in coverage.items() if claim["kind"] == "formal"}
    names = fields(comparison["claims"], formal_roles, _CODE + "_COMPARISONS")
    declarations = [comparison["challenge"], *names.values()]
    submitted_declarations = {prepared["challenge"]["declaration"],
                              *(coverage[role]["declaration"] for role in formal_roles)}
    require(all(map(_name, declarations)) and len(declarations) == len(set(declarations))
            and submitted_declarations.isdisjoint(declarations), _CODE + "_COMPARISONS")
    read(statement_pin, LIMITS.bytes)
    dependencies = {name: {**definition, "source_sha256": prepared["definition_sources"][name]}
                    for name, definition in request["definitions"].items()}
    return {
        **prepared, "format": RESULT, "status": "MANUSCRIPT_TARGET_ADOPTED_AWAITING_KERNEL",
        "selection_sha256": adopted_digest, "adoption_sha256": adoption_pin, "candidate": selected["candidate"],
        "trust_sha256": trust_sha256, "paper_sha256": paper_pin,
        "approval": {"issuer": reviewer, "issued_at": adopted_at, **approval},
        "submission": {"issuer": submitter, "issued_at": submitted_at, **origin},
        "independent_comparison_source_sha256": statement_pin,
        "independent_challenge_comparison": comparison["challenge"],
        "dependency_sources": dependencies,
        "claims": {role: {**claim, "independent_comparison_declaration": names.get(role)}
                   for role, claim in coverage.items()},
        "independent_native_comparison_established": False, "empirical_validation_established": False,
    }


def prepare_from_installed_paths(args):
    from time import time

    from .host_originals import HostOriginals

    def selected(path, pin):
        return HostOriginals(path.parent, diagnostic_prefix=_CODE).read(
            {"path": path.name, "sha256": pin}, limit=LIMITS.bytes,
        )

    prepare = prepare_manuscript_target
    options = {}
    if args.command == "prepare-manuscript-kernel":
        from .formal_manuscript_kernel import prepare_manuscript_kernel

        prepare = prepare_manuscript_kernel
    elif args.command == "stage-manuscript-kernel":
        from .formal_manuscript_staging import publish_manuscript_kernel_inputs

        prepare = publish_manuscript_kernel_inputs
        options = {"plan_sha256": args.plan_sha256, "output": args.output_directory}
    elif args.command == "audit-manuscript-kernel":
        from ..core.proof_environment import ProofEnvironment
        from .formal_manuscript_compiler import publish_manuscript_audit

        prepare = publish_manuscript_audit
        options = {
            "publication": args.publication, "publication_sha256": args.publication_sha256,
            "plan_sha256": args.plan_sha256, "output": args.output_directory, "seconds": args.seconds,
            "environment": ProofEnvironment(args.environment_root, args.environment_manifest, args.environment_sha256),
        }
    store = ContentStore(args.store)
    return prepare(
        selection=selected(args.selection, args.selection_sha256), adopted_digest=args.selection_sha256,
        trust_raw=selected(args.trust, args.trust_sha256), trust_sha256=args.trust_sha256,
        original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
        now=int(time()), max_age=args.max_age, **options,
    )
