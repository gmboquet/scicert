"""Run one approved recorded producer workflow through durable confirmation custody."""

from pathlib import Path
from sqlite3 import Error as SQLiteError
from time import time

from scicert.core.budget import Limits
from scicert.core.codec import decode
from scicert.core.errors import VerificationError, require
from scicert.evidence.geolean_handoff_common import fields
from scicert.evidence.host_originals import WithheldHostOriginals, read_guarded_original
from scicert.evidence.planned_artifacts import canonical_path
from scicert.evidence.workload_measurement import _digest

from .api import run_workflow
from .campaign_source_sampling import IDENTITY_ROLE, MAX_BINDINGS, selected_requests, valid_binding
from .stochastic_source import REQUEST_LIMITS
from .campaigns import CampaignConfirmationStore, CampaignLedger, Observation
from .confirmation_authority import ConfirmationAuthority
from .producer_host import ProducerHost


FORMAT = "scicert-language-confirmation-workflow-selection/1"
CAPTURE_SELECTION = "scicert-language-confirmation-workflow-selection/2"
AUTHORIZED_SELECTION = "scicert-language-confirmation-workflow-selection/3"
SAMPLING_SELECTION = "scicert-language-confirmation-workflow-selection/4"
CAPTURE = "scicert-language-confirmation-workflow-capture/1"
_CODE = "WORKFLOW_CONFIRMATION"
_LIMITS = Limits(bytes=262_144, nodes=8192, depth=16)
_MAX_FILES = 256


def run_selected(selection_path, pin, *, sealed_originals, observation_clock=None,
                 authority_selection=None, authority_trust=None, max_approval_age=None):
    """Open only the selected originals, committing one access before the protected read."""
    sealed = tuple(Path(original).absolute() for original in sealed_originals)
    require(0 < len(sealed) <= _MAX_FILES and len(sealed) == len(set(sealed)), _CODE + "_SEALED")
    path = Path(selection_path).resolve(strict=True)
    raw = read_guarded_original(path, pin, withheld_paths=sealed, limit=_LIMITS.bytes, diagnostic_prefix=_CODE)
    selected = decode(raw, _LIMITS)
    require(type(selected) is dict, _CODE + "_SELECTION")
    samples = selected.get("format") == SAMPLING_SELECTION
    base = ("format", "campaign", "observation", "source", "dependencies", "registry",
            "public_originals", "sealed_originals")
    fields(selected, (*base, "sampling_requests") if samples else base, _CODE + "_SELECTION")
    require(selected["format"] in (FORMAT, CAPTURE_SELECTION, AUTHORIZED_SELECTION, SAMPLING_SELECTION),
            _CODE + "_SELECTION")
    authorized = selected["format"] in (AUTHORIZED_SELECTION, SAMPLING_SELECTION)
    approval_inputs = (authority_selection, authority_trust, max_approval_age)
    require(all(value is not None for value in approval_inputs) if authorized
            else all(value is None for value in approval_inputs), _CODE + "_AUTHORITY_REQUIRED")
    capture_workflow = selected["format"] != FORMAT
    clock = observation_clock if observation_clock is not None else lambda: int(time())
    root = path.parent
    protected = selected["sealed_originals"]
    require(type(protected) is dict and len(protected) == len(sealed), _CODE + "_SEALED")
    observation = Observation.from_dict(selected["observation"])
    require(observation.kind == "ACCESS" and observation.role == "CONFIRMATION"
            and observation.subject_identity in protected, _CODE + "_OBSERVATION")

    campaign = fields(selected["campaign"], ("store", "identity", "head"), _CODE + "_CAMPAIGN")
    require(canonical_path(campaign["store"]) and _digest(campaign["identity"]) and _digest(campaign["head"]),
            _CODE + "_CAMPAIGN")
    store_path = (root / campaign["store"]).resolve(strict=True)
    require(store_path.is_relative_to(root) and store_path.is_file() and not store_path.samefile(path)
            and not any(original.exists() and store_path.samefile(original) for original in sealed), _CODE + "_STORE")
    dependencies = selected["dependencies"]
    public = selected["public_originals"]
    sampling = selected.get("sampling_requests", {})
    require(not samples or (type(sampling) is dict and 0 < len(sampling) <= MAX_BINDINGS
                            and all(valid_binding(name) for name in sampling)), _CODE + "_SAMPLING")
    require(type(dependencies) is list and type(public) is dict
            and len(dependencies) + len(public) + len(protected) + len(sampling) <= _MAX_FILES - 2, _CODE + "_ORIGINALS")
    refs = (selected["source"], selected["registry"], *dependencies, *public.values(),
            *protected.values(), *sampling.values())
    by_pin = {}
    for ref in refs:
        fields(ref, ("path", "sha256"), _CODE + "_ORIGINALS")
        original_pin = ref["sha256"]
        require(canonical_path(ref["path"]) and _digest(original_pin) and original_pin not in by_pin,
                _CODE + "_ORIGINALS")
        by_pin[original_pin] = ref
    require(pin not in by_pin and all(ref["sha256"] == identity for identity, ref in public.items()),
            _CODE + "_ORIGINALS")
    require(all(ref["sha256"] == identity for identity, ref in protected.items())
            and {root / ref["path"] for ref in protected.values()} == set(sealed), _CODE + "_SEALED")
    originals = WithheldHostOriginals(root, by_pin, (), withheld_digests=list(protected), diagnostic_prefix=_CODE,
                                      max_originals=_MAX_FILES, withheld_paths=(store_path,))
    authority = None
    if authorized:
        authority_path, authority_pin = authority_selection
        trust_path, trust_pin = authority_trust
        authority = ConfirmationAuthority(Path(authority_path), authority_pin, Path(trust_path), trust_pin,
                                          max_approval_age, (*sealed, store_path))
    custody = CampaignConfirmationStore(store_path, campaign_identity=campaign["identity"])
    try:
        head, checkpoint = custody.snapshot(expected_head=campaign["head"])
        ledger = CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=campaign["identity"])
        require(ledger._confirmation_subjects == protected.keys(), _CODE + "_SEALED_ROSTER")
        require(authorized == (ledger._confirmation_authorities is not None), _CODE + "_AUTHORITY_REQUIRED")
        require(samples == (IDENTITY_ROLE in dict(ledger.campaign.execution.data)), _CODE + "_SAMPLING")
        sampling_requests = {name: originals.read(ref["sha256"], limit=REQUEST_LIMITS.bytes)
                             for name, ref in sampling.items()}
        if samples:
            _, sampling_pins = selected_requests(sampling_requests, ledger.campaign.execution)
        else:
            sampling_pins = None
        source = originals.read(selected["source"]["sha256"], limit=1_000_000)
        imported = tuple(originals.read(ref["sha256"], limit=1_000_000) for ref in dependencies)
        registry = originals.read(selected["registry"]["sha256"])
        # Check public materials under the same inode exclusions before
        # spending the authorization.
        public_material = {identity: originals.read(identity) for identity in public}
        host = ProducerHost.from_confirmation(
            registry, public_material, source=source, dependencies=imported, custody=custody, expected_head=head,
            execution=ledger.campaign.execution, observation=observation, read_original=originals.read,
            observation_clock=clock, capture_workflow=capture_workflow, authority=authority, selection_sha256=pin,
            sampling_request_pins=sampling_pins,
        )
        report = run_workflow(source, dependencies=imported, producer_host=host, requests=sampling_requests)
        if capture_workflow:
            accounting = custody.capture_workflow_result(
                report, observation_id=observation.observation_id, clock=clock, producer_host=host,
                sampling_requests=sampling_requests,
            )
            return {"format": CAPTURE, "selection_sha256": pin, "workflow": report, "accounting": accounting}
        return report
    except SQLiteError as error:
        raise VerificationError(_CODE + "_STORE") from error
