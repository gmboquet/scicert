"""Bind an adopted validation criterion to signed, partitioned measurement releases."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import rational
from ..policy.trust_snapshot import TrustSnapshot
from . import station_calibration_lineage
from .geolean_handoff_common import LIMITS, authenticate, fields, original_reader, verify_source_index
from .validation_allowances import FORMAT as ALLOWANCE_REQUEST, verify_adopted_validation
from .workload_measurement import _digest

REQUEST = "scicert-validation-provenance-request/1"
DESIGN = "scicert-validation-acquisition-design/1"
RELEASE = "scicert-validation-measurement-release/1"
ADOPTION = "scicert-validation-acquisition-design-adoption/1"
ORIGIN = "scicert-validation-measurement-release-origin/1"
FAMILY = "scicert-validation-acquisition-family/1"
_PREFIX = "VALIDATION_PROVENANCE"
_PARTITIONS = {"calibration", "validation", "replication"}


def prospective_criterion(packet, target):
    """Project the criterion before held-out CSV bytes or scores become available."""
    inventory = target["observations"]
    return {
        **{key: target[key] for key in
           ("version", "intended_use", "validation_profile", "threshold", "threshold_unit", "threshold_basis")},
        "method": packet["discrepancy"]["method"],
        "intended_regimes": packet["scope"]["regimes"],
        "observations": {
            row["id"]: {
                "partition": inventory[row["id"]]["partition"], "basis": inventory[row["id"]]["basis"],
                "definition": {key: value for key, value in row.items() if key != "source_digest"},
            }
            for row in packet["observations"]
        },
    }


def _text(value):
    return type(value) is str and bool(value)


def _source_index_pin(reference):
    code = _PREFIX + "_SOURCE_INDEX"
    selected = fields(reference, ("sha256", "bytes"), code)
    require(_digest(selected["sha256"]) and type(selected["bytes"]) is int
            and 0 < selected["bytes"] <= LIMITS.bytes, code)
    return selected["sha256"]


def _declared_observations(value, target):
    code = _PREFIX + "_CRITERION"
    require(type(value) is dict and type(value.get("scope")) is dict and "regimes" in value["scope"]
            and type(value.get("discrepancy")) is dict and "method" in value["discrepancy"], code)
    rows, inventory = value.get("observations"), target["observations"]
    require(type(rows) is list and rows and type(inventory) is dict and len(rows) == len(inventory), code)
    observations = {}
    for row in rows:
        require(type(row) is dict and _text(row.get("id")) and _text(row.get("study"))
                and all(_digest(row.get(key)) for key in ("source_digest", "operator_digest", "calibration_digest")),
                code)
        identifier = row["id"]
        item = fields(inventory.get(identifier), ("basis", "partition", "measurement"), code)
        require(identifier not in observations and _text(item["partition"])
                and item["partition"] in _PARTITIONS and _digest(item["basis"]), code)
        observations[identifier] = {**row, "partition": item["partition"]}
    return observations


def _sessions(registration, observations, original):
    code = _PREFIX + "_SESSIONS"
    require(type(registration) is dict and registration, code)
    assigned, sessions = set(), {}
    for name, entry in registration.items():
        fields(entry, ("partition", "study", "regime", "family", "method", "observations"), code)
        role = entry["partition"]
        ids = entry["observations"]
        require(_text(name) and _text(role) and role in _PARTITIONS
                and _text(entry["study"]) and _text(entry["regime"])
                and type(ids) is list and ids and all(_text(identifier) for identifier in ids)
                and len(ids) == len(set(ids)) and assigned.isdisjoint(ids) and set(ids) <= observations.keys(), code)
        family, family_raw = original(entry["family"])
        record = fields(decode(family_raw, LIMITS), ("format", "independence_cluster"), code)
        require(record["format"] == FAMILY and _text(record["independence_cluster"]), code)
        method, _ = original(entry["method"])
        require(family != method, _PREFIX + "_ALIAS")
        for identifier in ids:
            row = observations[identifier]
            require((row["partition"], row["study"]) == (role, entry["study"]), code)
        sessions[name] = {"partition": role, "family": family, "method": method,
                          "regime": entry["regime"], "observations": ids, "cluster": record["independence_cluster"]}
        assigned.update(ids)
    require(assigned == observations.keys(), code)
    return sessions


def verify_validation_provenance(packet, *, request, selection, adopted_selection_sha256, attachments,
                                 trust, now, max_age, expected_checkpoint=None, protected_originals=None,
                                 checkpoint_gate=None):
    """Verify signed original measurement lineage for a point or censored validation packet."""
    budget = Budget(LIMITS)
    code = _PREFIX + "_REQUEST"
    require(isinstance(attachments, Mapping) and all(type(raw) is bytes for raw in (packet, request, selection)), code)
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _PREFIX + "_TRUST")
    packet_pin, request_pin, selection_pin = map(raw_digest, (packet, request, selection))
    require(selection_pin == adopted_selection_sha256, _PREFIX + "_SELECTION")
    selected = fields(decode(selection, LIMITS), ("format", "request_sha256", "design", "adoption", "releases"), code)
    target = decode(request, LIMITS)
    require(selected["format"] == REQUEST and selected["request_sha256"] == request_pin
            and type(target) is dict and target.get("format") == ALLOWANCE_REQUEST, code)
    fields(target, ("format", "version", "intended_use", "validation_profile", "threshold", "threshold_unit",
                    "threshold_basis", "observations"), code)
    require(_digest(target["threshold_basis"]), code)
    value = decode(packet, LIMITS)
    observations = _declared_observations(value, target)

    blocked = trust.withdrawn | trust.advisories
    occupied = {packet_pin, request_pin, selection_pin, trust.identity()}
    held_out_sources = {row["source_digest"] for row in observations.values() if row["partition"] != "calibration"}
    host_protected = frozenset() if protected_originals is None else protected_originals
    require(type(host_protected) is frozenset and all(_digest(pin) for pin in host_protected)
            and (protected_originals is None or held_out_sources <= host_protected), _PREFIX + "_PROTECTED_ORIGINALS")
    require(blocked.isdisjoint(occupied | held_out_sources), _PREFIX + "_RESTRICTED")
    require(occupied.isdisjoint(held_out_sources | host_protected), _PREFIX + "_ALIAS")
    permanently_blocked = blocked | occupied
    review_only = set(permanently_blocked)
    review_only.update(held_out_sources, host_protected)
    opened_metadata = set()

    def get_metadata(pin):
        opened_metadata.add(pin)
        return attachments[pin]

    read = original_reader(get_metadata, review_only, prefix=_PREFIX)

    def original(ref):
        pin = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return pin, read(pin, ref["bytes"])

    def witness(ref, body, signer, purpose, subject):
        pin, _ = original(ref)
        require(pin not in occupied, _PREFIX + "_ALIAS")
        occupied.add(pin)
        issued_at, origins = authenticate(
            pin, body, signer=signer, purpose=purpose, subject=subject, trust=trust,
            now=now, max_age=None, read=read, occupied=occupied, prefix=_PREFIX,
        )
        return {"signer": signer, "issued_at": issued_at, **origins}

    design_pin, design_raw = original(selected["design"])
    design = fields(decode(design_raw, LIMITS), ("format", "checkpoint", "criterion", "sessions", "authorities"), code)
    require(design["format"] == DESIGN and
            canonical(design["criterion"], LIMITS) == canonical(prospective_criterion(value, target), LIMITS),
            _PREFIX + "_CRITERION")
    if expected_checkpoint is not None:
        _source_index_pin(expected_checkpoint)
        require(expected_checkpoint == design["checkpoint"], _PREFIX + "_CHECKPOINT")
    checkpoint, checkpoint_raw = original(design["checkpoint"])
    require(design_pin != checkpoint, _PREFIX + "_ALIAS")

    regimes = value["scope"]["regimes"]
    require(type(regimes) is list and regimes and all(_text(regime) for regime in regimes)
            and len(regimes) == len(set(regimes)), _PREFIX + "_SCOPE")
    sessions = _sessions(design["sessions"], observations, original)
    roles = {entry["partition"] for entry in sessions.values()}
    require({"calibration", "validation"} <= roles, _PREFIX + "_SESSIONS")
    authorities = fields(design["authorities"], ("candidate_producer", "criterion_owner", *roles),
                         _PREFIX + "_AUTHORITY")
    issuers = trust.issuers
    require(all(_text(signer) and signer in issuers for signer in authorities.values()), _PREFIX + "_AUTHORITY")
    keys = {issuers[signer]["public_key"] for signer in authorities.values()}
    require(len(keys) == len(authorities), _PREFIX + "_AUTHORITY_INDEPENDENCE")
    for signer in authorities.values():
        key = issuers[signer]["public_key"]
        require(blocked.isdisjoint({signer, "issuer:" + signer, key, "issuer-key:" + key,
                                    raw_digest(bytes.fromhex(key))}), _PREFIX + "_RESTRICTED")

    release_entries = fields(selected["releases"], sessions, _PREFIX + "_RELEASES")
    release_docs, source_pins = {}, set()
    partitions = {role: set() for role in roles}
    clusters = {}
    for name, session in sessions.items():
        role, cluster = session["partition"], session["cluster"]
        require(clusters.setdefault(cluster, role) == role, _PREFIX + "_PARTITION_LEAKAGE")
        entry = fields(release_entries[name], ("release", "origin"), _PREFIX + "_RELEASE")
        release_pin, release_raw = original(entry["release"])
        require(release_pin not in release_docs, _PREFIX + "_ALIAS")
        release = decode(release_raw, LIMITS)
        release_fields = ("format", "design_sha256", "session", "source", "upstream_originals",
                          "acquired_at", "available_at")
        station_release = type(release) is dict and release.get("format") == station_calibration_lineage.RELEASE
        fields(release, (*release_fields, "station_fit") if station_release else release_fields, _PREFIX + "_RELEASE")
        require(release["format"] == RELEASE or (station_release and role == "calibration" and checkpoint_gate is not None),
                _PREFIX + "_RELEASE")
        require(release["design_sha256"] == design_pin and release["session"] == name, _PREFIX + "_RELEASE")
        pin = _source_index_pin(release["source"])
        require(pin not in source_pins and all(observations[identifier]["source_digest"] == pin
                                                for identifier in session["observations"]),
                _PREFIX + "_SOURCE_BINDING")
        source_pins.add(pin)
        upstream = release["upstream_originals"]
        require(type(upstream) is list, _PREFIX + "_RELEASE")
        roots = {_source_index_pin(ref) for ref in upstream}
        require(len(roots) == len(upstream) and pin not in roots, _PREFIX + "_RELEASE")
        if station_release:
            station_calibration_lineage.station_fit_selection(
                release["station_fit"], source=release["source"], upstream=upstream,
                observation_ids=session["observations"],
            )
        partitions[role].update({pin, session["family"], *roots})
        release_docs[release_pin] = (name, role, release, entry["origin"])

    held_out = partitions["validation"] | partitions.get("replication", set())
    families = {session["family"] for session in sessions.values()}
    require(protected_originals is None or held_out - families <= host_protected,
            _PREFIX + "_PROTECTED_ORIGINALS")
    require((held_out - families).isdisjoint(opened_metadata), _PREFIX + "_PARTITION_LEAKAGE")
    review_only.update(held_out)

    # These references describe the frozen metrology and bounds. An allowance
    # or calibration may not source an outcome even if it is content addressed.
    basis_pins = {target["threshold_basis"], *(row["basis"] for row in target["observations"].values())}
    method_pins = {row[key] for row in observations.values() for key in ("calibration_digest", "operator_digest")}
    require((basis_pins | method_pins).isdisjoint(held_out), _PREFIX + "_PARTITION_LEAKAGE")
    criteria = set(basis_pins)
    for pin in sorted(basis_pins):
        basis = decode(read(pin, LIMITS.bytes), LIMITS)
        require(type(basis) is dict and _digest(basis.get("support_digest")), _PREFIX + "_CRITERION")
        criteria.add(basis["support_digest"])
    methods = set(method_pins)
    for pin in sorted({row["calibration_digest"] for row in observations.values()}):
        calibration = decode(read(pin, LIMITS.bytes), LIMITS)
        require(type(calibration) is dict and calibration.get("format") == "scicert-observation-calibration/0.2"
                and _digest(calibration.get("source_digest")), _PREFIX + "_SOURCE_SCOPE")
        methods.add(calibration["source_digest"])
    support = {design_pin, checkpoint, *criteria, *methods, *(row["method"] for row in sessions.values())}
    released = set(release_docs)
    require(released.isdisjoint(support | set().union(*partitions.values())), _PREFIX + "_ALIAS")
    require(checkpoint not in criteria | methods | partitions["calibration"], _PREFIX + "_ALIAS")
    protected = support | partitions["calibration"]
    if "replication" in roles:
        require(partitions["replication"].isdisjoint(protected | partitions["validation"]), _PREFIX + "_PARTITION_LEAKAGE")
    require(partitions["validation"].isdisjoint(protected), _PREFIX + "_PARTITION_LEAKAGE")

    occupied.update(support | released | set().union(*partitions.values()))
    adoption = witness(selected["adoption"], {"format": ADOPTION, "design_sha256": design_pin},
                       authorities["criterion_owner"], "protocol-commitment", design_pin)
    releases = []
    for pin, (name, role, release, origin) in release_docs.items():
        signer = authorities[role]
        body = {"format": ORIGIN, "design_sha256": design_pin, "release_sha256": pin}
        approved = witness(origin, body, signer, "origin", pin)
        start, available = release["acquired_at"], release["available_at"]
        require(type(start) is int and type(available) is int
                and issuers[signer]["valid_from"] <= start <= available <= approved["issued_at"],
                _PREFIX + "_ACQUISITION_ORDER")
        adopted = adoption["issued_at"]
        require((role == "calibration" and approved["issued_at"] <= adopted)
                or (role != "calibration" and adopted < start), _PREFIX + "_ACQUISITION_ORDER")
        releases.append({"session": name, "partition": role, "released_measurements_sha256": release["source"]["sha256"],
                         "release_sha256": pin, "acquired_at": start, "available_at": available, **approved})

    checkpoint_execution = None
    if checkpoint_gate is not None:
        calibration_releases = [row for row in releases if row["partition"] == "calibration"]
        station_releases = [row for row in calibration_releases
                            if release_docs[row["release_sha256"]][2]["format"] == station_calibration_lineage.RELEASE]
        if station_releases:
            require(len(station_releases) == len(calibration_releases) == 1, _PREFIX + "_STATION_CALIBRATION")
            station_review, = station_releases
            _, _, release, _ = release_docs[station_review["release_sha256"]]
            station_review["station_fit"] = station_calibration_lineage.verify_station_projection(
                release["station_fit"], release["source"],
                [observations[identifier] for identifier in sessions[station_review["session"]]["observations"]],
                original=original,
            )
        checkpoint_execution = checkpoint_gate(
            checkpoint=checkpoint, checkpoint_raw=checkpoint_raw, authorities=authorities, adoption=adoption,
            calibration=calibration_releases,
            original=original, witness=witness, occupied=occupied,
        )

    # The original numerical and upstream files only become reachable after
    # every enrolled signature and acquisition window has been authenticated.
    review_only.intersection_update(permanently_blocked)
    for _, _, release, _ in release_docs.values():
        for ref in (release["source"], *release["upstream_originals"]):
            original(ref)
    for pin in sorted(criteria | methods):
        read(pin)
    result = verify_adopted_validation(packet, request=request, attachments=attachments, budget=budget)
    require(result["source_bound_observations"] and result["source_bound_calibration"], _PREFIX + "_SOURCE_SCOPE")
    measured = {row["id"]: row for row in result["observation_records"]}
    for session in sessions.values():
        require(all(measured[identifier]["regime"] == session["regime"] for identifier in session["observations"]),
                _PREFIX + "_SESSIONS")

    interval = result.get("held_out_excess_interval")
    lower = result.get("held_out_excess_bound") if interval is None else interval[0]
    definite_excess = lower is not None and rational(lower) > rational(target["threshold"])
    measured_regimes = {row["regime"] for row in measured.values()
                        if row["partition"] != "calibration" and row.get("missing_data") != "unassessed"}
    return {
        "format": "scicert-validation-provenance-result/1", "status": "REJECTED" if definite_excess else "OPEN",
        "selection_sha256": selection_pin, "request_sha256": request_pin, "packet_sha256": packet_pin,
        "checkpoint_sha256": checkpoint, "design_sha256": design_pin, "evaluation_time": now,
        "trust_snapshot_sha256": trust.identity(), "adoption": adoption, "measurement_releases": releases,
        "signed_acquisition_partition_separation": True,
        "signed_criterion_precedes_held_out_acquisition": True,
        "independent_timestamp_established": False, "checkpoint_execution_established": False,
        **({"observed_checkpoint_execution": checkpoint_execution} if checkpoint_execution is not None else {}),
        "released_validation_regimes": sorted(measured_regimes),
        "unobserved_intended_regimes": sorted(set(regimes) - measured_regimes),
        "measurement_validation": result, "physical_qualification": "NOT_ESTABLISHED",
    }
