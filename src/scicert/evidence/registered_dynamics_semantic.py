"""Bind the three registered dynamics profiles through original release inputs."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.registered_dynamics import FORMATS, verify_registered_dynamics
from .shared_identity import DIGEST
from .geolean_handoff_common import LIMITS, fields


CHECK_ID = "W43-A03"
PROFILE = "scicert-w43-registered-dynamics-originals/1"
SELECTION_FORMAT = "scicert-w43-registered-dynamics-selection/1"
RESULT_FORMAT = "scicert-w43-registered-dynamics-projection/1"
PREFIX = "release/w43-registered-dynamics/"
SELECTION_PATH = PREFIX + "selection.json"
RESULT_PATH = PREFIX + "projection.json"


def profile_paths(profile):
    directory = PREFIX + profile + "/"
    return directory + "request.json", directory + "packet.json"


def original_path(pin):
    return PREFIX + "originals/" + pin.removeprefix("sha256:") + ".bin"


def revalidate_registered_dynamics(artifacts, *, adopted_digest, candidate, restricted):
    """Recompute all admitted workload profiles and retain exactly the bytes used."""
    opened = {}

    def material(path, code, expected_digest=None):
        raw = artifacts.get(path)
        require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes, code)
        actual_digest = raw_digest(raw)
        require(expected_digest is None or actual_digest == expected_digest, code)
        require(actual_digest not in restricted, "ACCEPTANCE_EVIDENCE_WITHDRAWN")
        opened[path] = None
        return raw

    selection_raw = material(SELECTION_PATH, "REGISTERED_DYNAMICS_HOST_SELECTION", adopted_digest)
    selection = fields(decode(selection_raw, LIMITS), ("format", "candidate", "profiles"),
                       "REGISTERED_DYNAMICS_HOST_SELECTION")
    require(selection["format"] == SELECTION_FORMAT, "REGISTERED_DYNAMICS_HOST_SELECTION")
    require(selection["candidate"] == candidate, "REGISTERED_DYNAMICS_HOST_CANDIDATE")
    roster = fields(selection["profiles"], FORMATS.keys(), "REGISTERED_DYNAMICS_HOST_PROFILE_ROSTER")
    retained = material(RESULT_PATH, "REGISTERED_DYNAMICS_HOST_PROJECTION")
    results = {}
    for profile in FORMATS:
        selected = fields(roster[profile], ("request_sha256", "packet_sha256", "originals"),
                          "REGISTERED_DYNAMICS_HOST_PROFILE")
        require(all(type(selected[key]) is str and DIGEST.fullmatch(selected[key])
                    for key in ("request_sha256", "packet_sha256")), "REGISTERED_DYNAMICS_HOST_PROFILE")
        pins = selected["originals"]
        require(type(pins) is list and all(type(pin) is str and DIGEST.fullmatch(pin) for pin in pins),
                "REGISTERED_DYNAMICS_HOST_ORIGINAL_ROSTER")
        require(len(pins) == len(set(pins)), "REGISTERED_DYNAMICS_HOST_ORIGINAL_ROSTER")
        if profile == "vector-quadratic":
            require(len(pins) == 1, "REGISTERED_DYNAMICS_HOST_TRAJECTORY_DEMAND")
        request_path, packet_path = profile_paths(profile)
        request = material(request_path, "REGISTERED_DYNAMICS_HOST_REQUEST", selected["request_sha256"])
        packet = material(packet_path, "REGISTERED_DYNAMICS_HOST_PACKET", selected["packet_sha256"])
        attachments = {}
        byte_count = len(request) + len(packet)
        for pin in pins:
            raw = material(original_path(pin), "REGISTERED_DYNAMICS_HOST_ORIGINAL", pin)
            byte_count += len(raw)
            require(byte_count <= LIMITS.bytes, "BYTE_LIMIT")
            attachments[pin] = raw
        result = verify_registered_dynamics(
            request, packet, adopted_digest=selected["request_sha256"], attachments=attachments, limits=LIMITS,
        )
        require(result["selected_profile"] == profile, "REGISTERED_DYNAMICS_HOST_PROFILE")
        require(result["original_digests"] == sorted(pins), "REGISTERED_DYNAMICS_HOST_ORIGINAL_ROSTER")
        if profile == "vector-quadratic":
            require("trajectory_demand" in result, "REGISTERED_DYNAMICS_HOST_TRAJECTORY_DEMAND")
        results[profile] = result

    projection = {"format": RESULT_FORMAT, "profiles": results}
    require(retained == canonical(projection, LIMITS), "REGISTERED_DYNAMICS_HOST_RESULT_MISMATCH")
    return projection, tuple(opened)
