"""Replay a host-selected campaign from a pinned installed distribution."""

from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import sys

from ..core.budget import Budget, Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.lean_cli import selected_lean
from ..evidence.host_originals import HostOriginals
from ..policy.trust_snapshot import read_trust_snapshot
from .forecast_register import ForecastRegister


SELECTION = "scicert-installed-campaign-selection/1"
RESULT = "scicert-installed-campaign-replay/1"
LIMITS = Limits(bytes=16_384, depth=8, nodes=128, string_chars=1024)
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
REPLAY_METHODS = {
    "proxy": "replay_proxy",
    "stratigraphy": "replay_stratigraphy",
    "planned-reading": "replay_planned_reading",
}
IDENTITIES = (
    "checker_build", "registry", "issue", "validation_receipt", "audit_head", "proof_environment_sha256",
)


def open_selection(path, expected_sha256):
    with path.open("rb") as stream:
        raw = stream.read(LIMITS.bytes + 1)
    require(0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == expected_sha256,
            "CAMPAIGN_SELECTION_DIGEST")
    selected = decode(raw, LIMITS)
    require(type(selected) is dict and set(selected) == {
        "format", "profile", "max_trust_age", "originals", *IDENTITIES,
    } and selected["format"] == SELECTION, "CAMPAIGN_SELECTION_FIELDS")
    require(type(selected["profile"]) is str and selected["profile"] in REPLAY_METHODS,
            "CAMPAIGN_SELECTION_PROFILE")
    require(all(type(selected[name]) is str and DIGEST.fullmatch(selected[name]) for name in IDENTITIES)
            and type(selected["max_trust_age"]) is int and selected["max_trust_age"] >= 0,
            "CAMPAIGN_SELECTION_IDENTITIES")
    originals = selected["originals"]
    require(type(originals) is dict and set(originals) == {"wheel", "register", "trust_snapshot"},
            "CAMPAIGN_SELECTION_ORIGINALS")
    return selected


def replay_selected(args, *, now):
    """Validate the installed bytes and reopen the exact standalone recorder."""
    from ..installed_originals import MAX_EXPANDED_BYTES, wheel_package
    from ..installed_originals import _installed_files, _installed_root, _loaded_project_imports

    selected = open_selection(args.selection, args.selection_sha256)
    require(args.lean is not None and args.proof_environment_digest == selected["proof_environment_sha256"],
            "CAMPAIGN_SELECTION_PROOF_ENVIRONMENT")
    require(not args.output.exists() and not args.output.is_symlink(), "OUTPUT_EXISTS")
    require(args.output.resolve() not in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()),
            "CAMPAIGN_REPLAY_OUTPUT_PATH")

    originals = selected["originals"]
    reader = HostOriginals(args.selection.parent, diagnostic_prefix="CAMPAIGN_REPLAY")
    trust_raw = reader.read(originals["trust_snapshot"])
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code="CAMPAIGN_REPLAY_TRUST")
    require(trust.fresh(now, selected["max_trust_age"]), "CAMPAIGN_REPLAY_TRUST")
    wheel = reader.read(originals["wheel"], limit=MAX_EXPANDED_BYTES)
    require(type(originals["register"]) is dict and type(originals["register"].get("sha256")) is str,
            "CAMPAIGN_REPLAY_ORIGINAL_REFERENCE")
    pins = {role: original["sha256"] for role, original in originals.items()}
    protected = {args.selection_sha256, *pins.values(), *(selected[name] for name in IDENTITIES)}
    require(protected.isdisjoint(trust.withdrawn | trust.advisories), "CAMPAIGN_REPLAY_WITHDRAWN")

    expected, checker, registry = wheel_package(wheel, Budget())
    require(checker == selected["checker_build"] and registry == selected["registry"],
            "CAMPAIGN_REPLAY_DISTRIBUTION")
    root = _installed_root()
    files = _installed_files(root, expected, Budget())
    _loaded_project_imports(root, files, sys.modules)

    with TemporaryDirectory(prefix="scicert-campaign-") as scratch:
        snapshot = reader.database(originals["register"], Path(scratch) / "forecasts.sqlite")
        register = ForecastRegister(snapshot, read_only=True)
        installation = selected_lean(args)
        review = getattr(register, REPLAY_METHODS[selected["profile"]])
        result = review(
            selected["issue"], selected["validation_receipt"],
            trust=trust, now=now, max_age=selected["max_trust_age"],
            expected_audit_head=selected["audit_head"], installation=installation,
            proof_path=args.proof_source, exact_snapshot=True,
        )

    proof = result.get("native_validation", {}).get("proof", {})
    require(result.get("issue") == selected["issue"]
            and result.get("validation_receipt") == selected["validation_receipt"]
            and result.get("recorder_replay", {}).get("head") == selected["audit_head"]
            and proof.get("kernel_checked") is True
            and proof.get("checker_build") == checker and proof.get("registry") == registry
            and proof.get("proof_environment", {}).get("manifest_sha256") == selected["proof_environment_sha256"],
            "CAMPAIGN_REPLAY_PROOF_BINDING")

    files = _installed_files(root, expected, Budget())
    imports = _loaded_project_imports(root, files, sys.modules)
    return {
        "format": RESULT,
        "selection_sha256": args.selection_sha256,
        "profile": selected["profile"],
        "checker_build": checker,
        "registry": registry,
        "proof_environment_sha256": selected["proof_environment_sha256"],
        "issue": selected["issue"],
        "validation_receipt": selected["validation_receipt"],
        "audit_head": selected["audit_head"],
        "originals": pins,
        "installed_imports": imports,
        "reviewed_at": now,
        "review": result,
    }
