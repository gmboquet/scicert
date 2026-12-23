"""Authenticate a conditional DF04 finite-law proof for an observed original schedule."""

import argparse
from pathlib import Path
import re
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.store import ContentStore
from ..language.v1.ast import LanguageError
from ..language.v1.cli import write_bytes_new
from ..language.v1.moving_box_ensemble_publication import OBSERVED_REVIEW, PROOF_INPUTS_REVIEW, PROOF_REQUEST
from ..numerics.rational import rational
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, MAX_AXIOM_LOG_BYTES, MAX_ORIGINAL_BYTES, authenticate, fields
from .host_originals import HostOriginals
from .spatial_transfer_geolean_intake import _COMMAND, _environment, _imports, _review_audits
from .statistical_decision_review import SCHEDULE_RESULT, _host_context, review_registered_scientific_schedule
from .workload_measurement import _digest


_WIRE = "scicert-df04-finite-law-geolean"
_CODE = "DF04_FINITE_LAW_GEOLEAN"
SELECTION = _WIRE + "-selection/1"
HANDOFF = _WIRE + "-handoff/1"
PREPARED_SELECTION = _WIRE + "-selection/2"
PREPARED_HANDOFF = _WIRE + "-handoff/2"
PREPARATION = "geolean-df04-moving-box-finite-law-preparation/1"
IMPORTS = _WIRE + "-imports/1"
RESULT = _WIRE + "-intake/1"
TASK = "GL-W44-LANG01-HANDOFF"
METHOD = "GeoLean.Statistics.MovingBoxFiniteLaw"
DECLARATIONS = (
    "GeoLean.DF04MovingBoxSelected.selected_originals",
    "GeoLean.DF04MovingBoxSelected.nominal_enclosure",
    METHOD + ".Accepted.event_mass_enclosed",
)
_SELECTED = (
    "schedule_selection_sha256", "geolean_revision", "proof_environment_sha256", "proof_source_sha256",
    "handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256",
)
_PREPARATION_PIN = "proof_preparation_sha256"
_PROOF_OUTPUTS = ("compiler_sha256", "proof_object_sha256", "import_inventory_sha256", "axiom_log_sha256")


def return_statement(handoff_sha256, proof_request_sha256, *, origin_attestation_sha256=None):
    """Return a detached statement for the native author or separate reviewer."""
    body = {"format": _WIRE + ("-origin/1" if origin_attestation_sha256 is None else "-review/1"),
            "handoff_sha256": handoff_sha256, "proof_request_sha256": proof_request_sha256}
    if origin_attestation_sha256 is not None:
        body["origin_attestation_sha256"] = origin_attestation_sha256
    return body


def _scope(schedule, selection):
    code = _CODE + "_SCHEDULE"
    proof_inputs = schedule.get("proof_inputs")
    require(schedule.get("format") == SCHEDULE_RESULT and schedule.get("status") == "OPEN"
            and type(proof_inputs) is dict and proof_inputs.get("format") == PROOF_INPUTS_REVIEW
            and proof_inputs.get("status") == "PROOF_INPUTS_REPRODUCED", code)
    report = schedule["conditional_schedule"]
    request = proof_inputs["request"]
    require(report["format"] == OBSERVED_REVIEW and request["format"] == PROOF_REQUEST
            and request["related_statistical_intake"] == "GEOLEAN-IN-W44-LANG01"
            and report["manifest_sha256"] == proof_inputs["ensemble_manifest_sha256"] == request["ensemble_manifest_sha256"]
            and report["event_target"] == request["event_target"]
            and report["nominal_event_probability_enclosure"] == request["nominal_event_probability_enclosure"]
            and len(request["cases"]) == 2
            and raw_digest(canonical(request, LIMITS)) == proof_inputs["proof_request_sha256"]
            and request["candidate"] == schedule["candidate"], code)
    enclosure = fields(request["nominal_event_probability_enclosure"], ("lower", "upper"), code)
    lower, upper = (rational(enclosure[key], LIMITS.input_integer_bits) for key in ("lower", "upper"))
    require(0 <= lower <= upper <= 1, code)
    return {
        "candidate": schedule["candidate"],
        "schedule_selection_sha256": schedule["selection_sha256"],
        "schedule_registration_sha256": schedule["registration_sha256"],
        "schedule_execution_sha256": schedule["execution_sha256"],
        "ensemble_manifest_sha256": proof_inputs["ensemble_manifest_sha256"],
        "proof_manifest_sha256": proof_inputs["proof_manifest_sha256"],
        "proof_request_sha256": proof_inputs["proof_request_sha256"],
        "proof_environment_sha256": selection["proof_environment_sha256"],
        "geolean_revision": selection["geolean_revision"],
        "method": METHOD,
        "declarations": list(DECLARATIONS),
        "nominal_event_probability_enclosure": enclosure,
    }


def _review_preparation(pin, scope, proof_inputs, proof_source, read):
    expected = {
        "format": PREPARATION, "status": "CONDITIONAL_FINITE_LAW_SOURCE_PREPARED", "method": METHOD,
        "producer_task": "GL-W43-LANG01-HANDOFF", "statistical_scope": "GL-W44-LANG01",
        "native_claims": scope["declarations"], "publication_sha256": scope["proof_manifest_sha256"],
        "proof_request_sha256": scope["proof_request_sha256"],
        "ensemble_manifest_sha256": scope["ensemble_manifest_sha256"], "candidate": scope["candidate"],
        "proof_source_sha256": proof_source, "event_target": proof_inputs["request"]["event_target"],
        "nominal_event_probability_enclosure": scope["nominal_event_probability_enclosure"],
        "originals": proof_inputs["original_byte_counts"],
        "kernel_checked": False, "same_case_solver_qoi_validated": False,
        "statistical_independence_established": False, "empirical_qualification_established": False,
    }
    require(read(pin, LIMITS.bytes) == canonical(expected, LIMITS), _CODE + "_PREPARATION")


def review_finite_law_return(selection_raw, *, adopted_digest, trust_raw, trust_sha256, original,
                             publication_path, now, max_age):
    """Bind an approved native proof return to the exact observed two-case DF04 request."""
    # A v1 return authenticates the replay statements. A v2 return also binds
    # the preparer's exact original inventory and generated source identity.
    require(type(selection_raw) is bytes and 0 < len(selection_raw) <= LIMITS.bytes, _CODE + "_SELECTION")
    header = decode(selection_raw, LIMITS)
    prepared = type(header) is dict and header.get("format") == PREPARED_SELECTION
    fields_to_read = (*_SELECTED, _PREPARATION_PIN) if prepared else _SELECTED
    selected, trust, read, occupied = _host_context(
        selection_raw, PREPARED_SELECTION if prepared else SELECTION, fields_to_read,
        adopted_digest=adopted_digest, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    revision = selected["geolean_revision"]
    require(selection_raw == canonical(selected, LIMITS) and type(revision) is str
            and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    roots = tuple(selected[key] for key in fields_to_read if key != "geolean_revision")
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots)
            and set(roots).isdisjoint(occupied | blocked), _CODE + "_SELECTION_ROOTS")
    occupied.update(roots)
    schedule_pin = selected["schedule_selection_sha256"]
    schedule = review_registered_scientific_schedule(
        read(schedule_pin, LIMITS.bytes), adopted_digest=schedule_pin, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, publication_path=publication_path,
    )
    scope = _scope(schedule, selected)
    schedule_roots = {scope[key] for key in ("schedule_registration_sha256", "schedule_execution_sha256",
                                             "proof_manifest_sha256", "proof_request_sha256", "ensemble_manifest_sha256")}
    proof_inputs = schedule["proof_inputs"]
    request = proof_inputs["request"]
    schedule_roots.update(request["ensemble_originals"].values())
    for row in request["cases"]:
        schedule_roots.update(pin for name, pin in row.items() if name.endswith("_sha256"))
    if prepared:
        schedule_roots.update(proof_inputs["original_byte_counts"])
    require(schedule_roots.isdisjoint(occupied | blocked), _CODE + "_SCHEDULE_ROOTS")
    occupied.update(schedule_roots)
    if prepared:
        preparation_pin = selected[_PREPARATION_PIN]
        _review_preparation(preparation_pin, scope, proof_inputs, selected["proof_source_sha256"], read)
        scope[_PREPARATION_PIN] = preparation_pin

    handoff_pin = selected["handoff_sha256"]
    raw = read(handoff_pin, LIMITS.bytes)
    returned = fields(decode(raw, LIMITS), ("format", "task_id", "scope", "origin_issuer", "review_issuer", "proof"),
                      _CODE + "_HANDOFF")
    require(raw == canonical(returned, LIMITS) and returned["format"] == (PREPARED_HANDOFF if prepared else HANDOFF)
            and returned["task_id"] == TASK
            and returned["scope"] == scope, _CODE + "_HANDOFF")
    origin, reviewer = returned["origin_issuer"], returned["review_issuer"]
    require(all(type(name) is str and name in trust.issuers for name in (origin, reviewer)), _CODE + "_ISSUERS")
    require_independent_reviewer(trust.issuers, reviewer, origin)
    origin_pin, review_pin = selected["origin_attestation_sha256"], selected["review_attestation_sha256"]
    proof_request = scope["proof_request_sha256"]
    authority = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read,
                     occupied=occupied, prefix=_CODE)
    originated, origin_record = authenticate(origin_pin, return_statement(handoff_pin, proof_request),
                                              signer=origin, purpose="origin", **authority)
    reviewed, review_record = authenticate(review_pin, return_statement(
        handoff_pin, proof_request, origin_attestation_sha256=origin_pin,
    ), signer=reviewer, purpose="review", **authority)
    proof = fields(returned["proof"], (
        "command", "exit_code", "started_at", "finished_at", "proof_source_sha256", *_PROOF_OUTPUTS,
    ), _CODE + "_PROOF")
    begin, end = proof["started_at"], proof["finished_at"]
    require(proof["command"] == _COMMAND and type(proof["exit_code"]) is int and proof["exit_code"] == 0
            and proof["proof_source_sha256"] == selected["proof_source_sha256"]
            and type(begin) is type(end) is int and schedule["timing"]["recorded"] <= begin <= end
            <= originated <= reviewed, _CODE + "_PROOF")
    pins = tuple(proof[key] for key in _PROOF_OUTPUTS)
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins) and set(pins).isdisjoint(occupied | blocked),
            _CODE + "_PROOF_ROOTS")
    occupied.update(pins)
    environment_pin = selected["proof_environment_sha256"]
    environment, compiler_pin = _environment(environment_pin, read, blocked, prefix=_CODE)
    require(compiler_pin == proof["compiler_sha256"], _CODE + "_COMPILER")
    count = _imports(read(proof["import_inventory_sha256"], LIMITS.bytes), METHOD, environment,
                     environment_pin, blocked | occupied, imports_format=IMPORTS, prefix=_CODE)
    read(proof["proof_source_sha256"], LIMITS.bytes)
    read(proof["proof_object_sha256"])
    audits = _review_audits(read(proof["axiom_log_sha256"], MAX_AXIOM_LOG_BYTES), DECLARATIONS,
                           scope="finite-event-mass", prefix=_CODE)
    return {
        "format": RESULT, "status": "AUTHENTICATED_CONDITIONAL_FINITE_LAW_RETURN",
        "task_id": "GEOLEAN-IN-W44-LANG01", "producer_task": TASK, "scope": scope,
        "selection_sha256": adopted_digest, "handoff_sha256": handoff_pin, "trust_snapshot_sha256": trust_sha256,
        "proof": {**proof, "named_axiom_audits": audits, "import_count": count},
        "origin": {"issuer": origin, "attested_at": originated, **origin_record},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review_record},
        "external_geolean_replay_authenticated": True,
        "exact_preparation_bound": prepared,
        "local_kernel_replay_established": False, "history_radius_correspondence_established": False,
        "statistical_independence_established": False, "empirical_qualification_established": False,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("selection", "trust"):
        parser.add_argument(f"--{role}", type=Path, required=True)
        parser.add_argument(f"--{role}-sha256", required=True)
    for role in ("store", "publication", "output"):
        parser.add_argument(f"--{role}", type=Path, required=True)
    parser.add_argument("--max-age", type=int, required=True)
    args = parser.parse_args(argv)
    try:
        def selected_read(path, pin):
            return HostOriginals(path.parent, diagnostic_prefix=_CODE).read(
                {"path": path.name, "sha256": pin}, limit=LIMITS.bytes,
            )

        require(args.store.is_dir(), _CODE + "_ORIGINAL_STORE")
        store = ContentStore(args.store)
        result = review_finite_law_return(
            selected_read(args.selection, args.selection_sha256), adopted_digest=args.selection_sha256,
            trust_raw=selected_read(args.trust, args.trust_sha256), trust_sha256=args.trust_sha256,
            original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
            publication_path=args.publication, now=int(time()), max_age=args.max_age,
        )
        write_bytes_new(args.output, canonical(result, LIMITS))
    except (OSError, TypeError, ValueError, VerificationError, LanguageError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
