"""Publish the host-selected scientific-chain inputs for GeoLean composition."""

import argparse
from io import BytesIO
from pathlib import Path
from time import time

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..policy.trust_snapshot import read_trust_snapshot
from . import scientific_chain_replay as replay
from .geolean_handoff_common import fields
from .host_originals import HostOriginals
from .published_originals import PublishedOriginals, open_publication, validate_file_inventory, write_publication
from .scientific_chain import MEASUREMENT_BINDINGS, SCIENTIFIC_CHAIN_FORMAT
from .scientific_chain_semantic import REQUEST_FORMAT
from .workload_measurement import _digest


APPROVAL = "scicert-scientific-chain-publication-approval/1"
PUBLICATION = "scicert-scientific-chain-geolean-inputs/1"
MANIFEST = "scientific-chain-geolean-inputs.json"
_CODE = "SCIENTIFIC_CHAIN_PUBLICATION"
_LIMITS = replay.DISCOVERY_LIMITS
_TOTAL = replay.MAX_TOTAL_ARTIFACT_BYTES + 5 * _LIMITS.bytes
_SELECTED = ("packet", "replay_selection", "physics", "trust")
_ROLES = (*_SELECTED, "approval", "source", "request")


def _observation_roster(study, code):
    declared = []
    for section, collection in (("chronology_observations", "dated_controls"), ("fossil_observations", "observations")):
        branch = study.get(section)
        require(type(branch) is dict and type(branch.get(collection)) is list
                and all(type(row) is dict for row in branch[collection]), code + "_SOURCE")
        declared.extend(row["acquisition_attachment"] for row in branch[collection] if "acquisition_attachment" in row)
    if "climate_proxy" in study:
        proxy = study["climate_proxy"]
        require(type(proxy) is dict and "acquisition_attachment" in proxy, code + "_SOURCE")
        declared.append(proxy["acquisition_attachment"])

    roster = {}
    for item in declared:
        ref = fields(item, ("format", "sha256", "bytes", "representation"), code + "_OBSERVATIONS")
        require(_digest(ref["sha256"]) and type(ref["bytes"]) is int and 0 < ref["bytes"] <= _LIMITS.bytes
                and roster.get(ref["sha256"], ref["bytes"]) == ref["bytes"], code + "_OBSERVATIONS")
        roster[ref["sha256"]] = ref["bytes"]
    return roster


def _selected_claim(raw, packet_sha256, blocked, code):
    claim = fields(decode(raw, _LIMITS), ("format", "packet_sha256", "scope", "expected_scientific_sha256"),
                   code + "_SELECTION")
    expected = claim["expected_scientific_sha256"]
    require(claim["format"] == replay.REQUEST_FORMAT and claim["packet_sha256"] == packet_sha256
            and claim["scope"] == replay.NATIVE_SCOPE and (expected is None or _digest(expected)), code + "_SELECTION")
    require(expected not in blocked, code + "_RESTRICTED")
    return claim


def _check_study(source_raw, request_raw, source_pin, observations, blocked, code):
    study = decode(source_raw, _LIMITS)
    claim = decode(request_raw, _LIMITS)
    require(type(study) is dict and study.get("format") == SCIENTIFIC_CHAIN_FORMAT
            and type(study.get("request")) is dict and type(study.get("coupled_physics")) is dict, code + "_SOURCE")
    claim_fields = {"format", "source", "claim"}
    require(type(claim) is dict and claim_fields <= claim.keys() <= claim_fields | {"measurement_binding"}
            and ("measurement_binding" not in claim or (type(claim["measurement_binding"]) is str
                 and claim["measurement_binding"] in MEASUREMENT_BINDINGS))
            and claim["format"] == REQUEST_FORMAT and claim["source"] == source_pin
            and type(claim.get("claim")) is dict
            and canonical(claim["claim"], _LIMITS) == canonical(study["request"], _LIMITS), code + "_CLAIM")
    require(replay._premise_digests(study, claim).isdisjoint(blocked), code + "_RESTRICTED")
    require({ref["sha256"]: ref["bytes"] for ref in observations} == _observation_roster(study, code),
            code + "_OBSERVATIONS")
    return study


def publish_from_files(path, pin, *, output, evaluation_time):
    """Open selected originals under current trust, then publish their exact byte closure."""
    path = Path(path)
    reader = HostOriginals(path.parent, diagnostic_prefix=_CODE, total_limit=_TOTAL)
    raw = reader.read({"path": path.name, "sha256": pin}, limit=_LIMITS.bytes)
    approval = fields(decode(raw, _LIMITS), ("format", "candidate", "trust_max_age", "originals"), _CODE + "_APPROVAL")
    require(approval["format"] == APPROVAL and type(approval["trust_max_age"]) is int
            and approval["trust_max_age"] >= 0, _CODE + "_APPROVAL")
    candidate = {"checker_build": build_identity(), "registry_digest": registry_identity()}
    require(approval["candidate"] == candidate, _CODE + "_CANDIDATE")
    refs = fields(approval["originals"], (*_SELECTED, "artifacts"), _CODE + "_ORIGINALS")
    artifacts = refs["artifacts"]
    require(type(artifacts) is dict and 2 <= len(artifacts) <= replay.MAX_ARTIFACTS, _CODE + "_INVENTORY")
    for ref in (*(refs[role] for role in _SELECTED), *artifacts.values()):
        fields(ref, ("path", "sha256"), _CODE + "_ORIGINALS")
        require(_digest(ref["sha256"]), _CODE + "_ORIGINALS")
    require(all(identity == ref["sha256"] for identity, ref in artifacts.items()), _CODE + "_INVENTORY")
    selected = {role: refs[role]["sha256"] for role in _SELECTED}
    require(len({pin, *selected.values(), *artifacts}) == 1 + len(_SELECTED) + len(artifacts),
            _CODE + "_ORIGINAL_ALIAS")

    trust_raw = reader.read(refs["trust"], limit=_LIMITS.bytes)
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    require(trust.fresh(evaluation_time, approval["trust_max_age"]), _CODE + "_TRUST")
    blocked = trust.advisories | trust.withdrawn
    require({pin, trust.identity(), *selected.values(), *candidate.values(), *artifacts,
             replay.PROFILE, "profile:" + replay.PROFILE}.isdisjoint(blocked),
            _CODE + "_RESTRICTED")

    packet = reader.read(refs["packet"], limit=_LIMITS.bytes)
    selection = reader.read(refs["replay_selection"], limit=_LIMITS.bytes)
    claim_selector = _selected_claim(selection, selected["packet"], blocked, _CODE)
    source, request, observations = replay._inventory(decode(packet, _LIMITS), Budget(_LIMITS))
    require(artifacts.keys() == {ref["sha256"] for ref in (source, request, *observations)}, _CODE + "_INVENTORY")

    def reopen(ref):
        original = reader.read(artifacts[ref["sha256"]], limit=ref["bytes"])
        require(len(original) == ref["bytes"] and original, _CODE + "_ORIGINAL_LENGTH")
        return original

    source_raw, request_raw = reopen(source), reopen(request)
    study = _check_study(source_raw, request_raw, source["sha256"], observations, blocked, _CODE)
    physics = reader.read(refs["physics"], limit=_LIMITS.bytes)
    require(physics == canonical(study["coupled_physics"], _LIMITS), _CODE + "_PHYSICS")
    material = {ref["sha256"]: reopen(ref) for ref in observations}
    contents = {
        pin: raw, selected["trust"]: trust_raw, selected["packet"]: packet, selected["replay_selection"]: selection,
        selected["physics"]: physics, source["sha256"]: source_raw, request["sha256"]: request_raw, **material,
    }
    files = {digest: {"path": "objects/" + digest.removeprefix("sha256:"),
                      "sha256": digest, "bytes": len(original)} for digest, original in sorted(contents.items())}
    validate_file_inventory(files, max_files=replay.MAX_ARTIFACTS + 5, max_file_bytes=_LIMITS.bytes,
                            total_limit=_TOTAL, diagnostic_prefix=_CODE)
    require(candidate == {"checker_build": build_identity(), "registry_digest": registry_identity()}, _CODE + "_CANDIDATE")
    manifest = {
        "format": PUBLICATION, "consumer_task": "GEOLEAN-IN-W48-SCI01", "candidate": candidate,
        "producer_task": "GL-W48-SCI01-HANDOFF", "status": "ORIGINAL_INPUTS_PREPARED",
        "trust_snapshot_sha256": trust.identity(), "evaluation_time": evaluation_time,
        "roles": {**selected, "approval": pin, "source": source["sha256"], "request": request["sha256"]},
        "observations": observations, "requested_scope": claim_selector["scope"],
        "expected_scientific_sha256": claim_selector["expected_scientific_sha256"], "files": files,
        "native_proof_established": False, "empirical_validation_established": False,
        "training_credit_authorized": False,
    }
    write_publication(output, MANIFEST, canonical(manifest, _LIMITS), contents, files)
    return manifest


def open_geolean_inputs(path, *, publication_sha256, trust_raw, trust_sha256, now, max_age,
                       selected_replay=None):
    """Reopen an independently selected publication as exact GeoLean command inputs."""
    code = "SCIENTIFIC_CHAIN_FORMAL_INPUT"
    require(_digest(publication_sha256) and _digest(trust_sha256), code + "_IDENTITY")
    require(type(trust_raw) is bytes and 0 < len(trust_raw) <= _LIMITS.bytes and raw_digest(trust_raw) == trust_sha256,
            code + "_TRUST")
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=code + "_TRUST")
    require(trust.fresh(now, max_age), code + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    candidate = {"checker_build": build_identity(), "registry_digest": registry_identity()}
    host_roots = {publication_sha256, trust_sha256, trust.identity(), *candidate.values(),
                  replay.PROFILE, "profile:" + replay.PROFILE, "scientific-chain/v1", "profile:scientific-chain/v1"}
    require(host_roots.isdisjoint(blocked), code + "_RESTRICTED")

    with open_publication(path, MANIFEST, manifest_limit=_LIMITS.bytes, diagnostic_prefix=code) as (raw, directory):
        require(raw_digest(raw) == publication_sha256, code + "_IDENTITY")
        manifest = fields(decode(raw, _LIMITS), (
            "format", "consumer_task", "producer_task", "candidate", "status", "evaluation_time",
            "trust_snapshot_sha256", "roles", "observations", "requested_scope", "expected_scientific_sha256", "files",
            "native_proof_established", "empirical_validation_established", "training_credit_authorized",
        ), code + "_MANIFEST")
        require(manifest["format"] == PUBLICATION and manifest["status"] == "ORIGINAL_INPUTS_PREPARED"
                and manifest["consumer_task"] == "GEOLEAN-IN-W48-SCI01"
                and manifest["producer_task"] == "GL-W48-SCI01-HANDOFF"
                and manifest["requested_scope"] == replay.NATIVE_SCOPE
                and all(manifest[key] is False for key in ("native_proof_established",
                        "empirical_validation_established", "training_credit_authorized")), code + "_MANIFEST")
        require(manifest["candidate"] == candidate, code + "_CANDIDATE")
        roles = fields(manifest["roles"], _ROLES, code + "_ROLES")
        require(all(_digest(pin) for pin in roles.values()) and len(set(roles.values())) == len(roles), code + "_ROLES")
        if selected_replay is not None:
            packet_raw, selection_raw = selected_replay
            require((roles["packet"], roles["replay_selection"]) == (raw_digest(packet_raw), raw_digest(selection_raw)),
                    code + "_SELECTED_REPLAY")
        files = manifest["files"]
        validate_file_inventory(files, max_files=replay.MAX_ARTIFACTS + 5, max_file_bytes=_LIMITS.bytes,
                                total_limit=_TOTAL, diagnostic_prefix=code)
        require(set(roles.values()) <= files.keys() and _digest(manifest["trust_snapshot_sha256"]), code + "_INVENTORY")
        selected_roots = {*files, manifest["trust_snapshot_sha256"]}
        require(selected_roots.isdisjoint(blocked), code + "_RESTRICTED")
        originals = PublishedOriginals(directory, files, max_file_bytes=_LIMITS.bytes, diagnostic_prefix=code)
        published_trust = read_trust_snapshot(BytesIO(originals.read(roles["trust"])), error_code=code + "_TRUST")
        approval = fields(decode(originals.read(roles["approval"]), _LIMITS),
                          ("format", "candidate", "trust_max_age", "originals"), code + "_APPROVAL")
        published_at = manifest["evaluation_time"]
        require(approval["format"] == APPROVAL and approval["candidate"] == candidate
                and published_trust.identity() == manifest["trust_snapshot_sha256"]
                and published_trust.fresh(published_at, approval["trust_max_age"])
                and published_at <= now, code + "_APPROVAL")
        refs = fields(approval["originals"], (*_SELECTED, "artifacts"), code + "_APPROVAL")
        for role in _SELECTED:
            ref = fields(refs[role], ("path", "sha256"), code + "_APPROVAL")
            require(ref["sha256"] == roles[role], code + "_APPROVAL")
        blocked |= published_trust.withdrawn | published_trust.advisories
        require((host_roots | selected_roots).isdisjoint(blocked), code + "_RESTRICTED")

        packet = originals.read(roles["packet"])
        selected = originals.read(roles["replay_selection"])
        require(selected_replay is None or (packet, selected) == selected_replay, code + "_SELECTED_REPLAY")
        claim_selector = _selected_claim(selected, roles["packet"], blocked, code)
        require(claim_selector["expected_scientific_sha256"] == manifest["expected_scientific_sha256"], code + "_SELECTION")
        source, request, observations = replay._inventory(decode(packet, _LIMITS), Budget(_LIMITS))
        require((source["sha256"], request["sha256"]) == (roles["source"], roles["request"])
                and canonical(manifest["observations"], _LIMITS) == canonical(observations, _LIMITS), code + "_INVENTORY")
        artifacts = {ref["sha256"]: ref["bytes"] for ref in (source, request, *observations)}
        require(set(files) == set(roles.values()) | artifacts.keys()
                and len(files) == len(roles) + len(observations)
                and all(files[pin]["bytes"] == size for pin, size in artifacts.items()), code + "_INVENTORY")
        require(type(refs["artifacts"]) is dict and refs["artifacts"].keys() == artifacts.keys(), code + "_APPROVAL")
        for pin, ref in refs["artifacts"].items():
            require(fields(ref, ("path", "sha256"), code + "_APPROVAL")["sha256"] == pin, code + "_APPROVAL")

        inputs = {role: originals.read(roles[role]) for role in ("source", "request", "physics")}
        study = _check_study(inputs["source"], inputs["request"], roles["source"], observations, blocked, code)
        require(canonical(study["coupled_physics"], _LIMITS) == inputs["physics"], code + "_PHYSICS")
        attachments = {item["sha256"]: originals.read(item["sha256"]) for item in observations}
        originals.verify_remaining()

    require(candidate == {"checker_build": build_identity(), "registry_digest": registry_identity()}, code + "_CANDIDATE")
    return {
        "publication_sha256": publication_sha256, "current_trust_sha256": trust_sha256,
        "manifest": manifest,
        "candidate": candidate, "packet": packet, "replay_selection": selected,
        "expected": {role: roles[role] for role in inputs}, "inputs": inputs, "attachments": attachments,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--approval", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = publish_from_files(args.approval, args.approval_sha256, output=args.output, evaluation_time=int(time()))
    except (OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(canonical(result, _LIMITS).decode())
    return 0
