"""Conservative authority, identification and scientific target transport."""
from __future__ import annotations

import re
from fractions import Fraction
from typing import Any, Mapping

from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .store import StoredAttachments
from ..numerics.rational import format_q, probability, rational


PUBLIC_AFFINE_TARGET_SET_FORMAT = "scicert-public-affine-target-set-transport/0.1"
PUBLIC_AFFINE_TARGET_SET_PROFILE = "public-target-transport/v1"


_RANK = {"operational": 0, "review": 1, "empirical": 2, "mathematical": 3}


def _fields(value: Any, names: set[str], code: str = "TRANSPORT_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def _target_attachment(attachments: Mapping[str, bytes] | StoredAttachments,
                       identity: str, budget: Budget) -> bytes | None:
    if isinstance(attachments, StoredAttachments):
        try:
            return attachments.get_bounded(identity, budget.limits.bytes)
        except VerificationError as error:
            if error.code == "STORE_SIZE_LIMIT":
                raise VerificationError("BYTE_LIMIT") from error
            raise
    raw = attachments.get(identity)
    require(type(raw) is not bytes or len(raw) <= budget.limits.bytes, "BYTE_LIMIT")
    return raw


def _endpoint(value: Any) -> dict[str, Any]:
    value = _fields(value, {"unit", "model", "target", "law", "world", "conditioning", "authority", "failure_budget", "numerical_error", "nonempty_witness"})
    require(type(value["unit"]) is list and len(value["unit"]) == 7 and
            all(type(exponent) is int for exponent in value["unit"]), "TRANSPORT_UNIT")
    for key in ("model", "target", "law", "world", "conditioning"):
        require(type(value[key]) is str and bool(value[key]), "TRANSPORT_IDENTITY")
    require(value["authority"] in _RANK, "TRANSPORT_AUTHORITY")
    probability(value["failure_budget"])
    require(rational(value["numerical_error"]) >= 0, "TRANSPORT_NUMERICAL_ERROR")
    _digest(value["nonempty_witness"], "EMPTY_WORLD")
    return value


def verify_scoped_scientific_transport(
    request: bytes, *, adopted_digest: str, approved_digest: str,
    attachments: Mapping[str, bytes], restricted=(), budget: Budget | None = None,
) -> dict[str, Any]:
    """Check original scientific scopes and independently adopted failure and error caps."""
    from ..evidence.scoped_scientific_transport import verify_scoped_scientific_transport as verify

    return verify(request, adopted_digest=adopted_digest, approved_digest=approved_digest,
                  attachments=attachments, restricted=restricted, budget=budget)


def verify_transport(value: Any) -> dict[str, Any]:
    value = _fields(value, {"format", "source", "destination", "effects", "maps", "discrepancy", "identification"})
    require(value["format"] == "scicert-scientific-transport/0.1", "TRANSPORT_FORMAT")
    source, destination = _endpoint(value["source"]), _endpoint(value["destination"])
    require(source["unit"] == destination["unit"], "TRANSPORT_UNIT")
    for key in ("law", "world", "conditioning"):
        require(source[key] == destination[key], "TRANSPORT_CONTEXT")
    require(_RANK[destination["authority"]] <= _RANK[source["authority"]], "AUTHORITY_PROMOTION")
    source_failure, destination_failure = probability(source["failure_budget"]), probability(destination["failure_budget"])
    require(destination_failure >= source_failure, "FAILURE_BUDGET_DROPPED")
    effects = value["effects"]
    classes = {"logical", "numerical", "statistical", "report", "physical"}
    require(type(effects) is dict and set(effects) == classes, "AUTHORITY_EFFECT_COVERAGE")
    for name in sorted(classes):
        effect = _fields(effects[name], {"status", "witness_digest"})
        require(effect["status"] in {"invariant", "weakened"}, "AUTHORITY_STRENGTHENING")
        _digest(effect["witness_digest"], "AUTHORITY_EFFECT_WITNESS")
    maps = value["maps"]
    require(type(maps) is dict and set(maps) == {"model", "target", "domain"}, "TRANSPORT_MAP_COVERAGE")
    for key in ("model", "target"):
        if source[key] != destination[key]:
            _digest(maps[key], "TRANSPORT_MAP")
        else:
            require(maps[key] is None, "UNNECESSARY_TRANSPORT_MAP")
    discrepancy = rational(value["discrepancy"])
    require(discrepancy >= 0, "TRANSPORT_DISCREPANCY")
    if maps["domain"] is None:
        require(discrepancy == 0, "DROPPED_DOMAIN_DISCREPANCY")
    else:
        _digest(maps["domain"], "DOMAIN_TRANSPORT")
    total_error = rational(source["numerical_error"]) + discrepancy
    require(rational(destination["numerical_error"]) >= total_error, "TRANSPORT_ERROR_DROPPED")

    identification = _fields(value["identification"], {"design", "mode", "lower", "upper", "theorem_warrant", "intervention_warrant"})
    require(identification["design"] in {"observational", "interventional"}, "IDENTIFICATION_DESIGN")
    require(identification["mode"] in {"point", "set-valued", "unresolved"}, "IDENTIFICATION_MODE")
    if identification["mode"] == "unresolved":
        require(identification["lower"] is None and identification["upper"] is None, "UNRESOLVED_IDENTIFIED_SET")
    else:
        lower, upper = rational(identification["lower"]), rational(identification["upper"])
        require(lower <= upper, "IDENTIFIED_SET")
        if identification["mode"] == "point":
            require(lower == upper, "POINT_IDENTIFICATION")
            _digest(identification["theorem_warrant"], "POINT_IDENTIFICATION_WARRANT")
            if identification["design"] == "observational":
                _digest(identification["intervention_warrant"], "CAUSAL_IDENTIFICATION_WARRANT")
    return {
        "status": "OPEN" if identification["mode"] == "unresolved" else "TRANSPORT_VERIFIED",
        "authority": destination["authority"],
        "identified_mode": identification["mode"],
        "total_error_lower_bound": total_error,
        "failure_budget": destination_failure,
        "qualification_status": "NOT_QUALIFIED",
    }


def _semantic_fields(
    value: Any, names: set[str], *, optional: set[str] | None = None,
) -> dict[str, Any]:
    """Compare scientific content, never an optional display label."""
    optional = optional or set()
    require(type(value) is dict and set(value) - {"label"} >= names and
            set(value) - {"label"} <= names | optional, "TARGET_DESCRIPTION_FIELDS")
    if "label" in value:
        require(type(value["label"]) is str, "TARGET_LABEL_TYPE")
    return {name: value[name] for name in names | (set(value) & optional)}


def _same_description(source: Any, destination: Any) -> bool:
    """Compare JSON scientific types as well as content, ignoring field order."""
    return canonical(source) == canonical(destination)


def _unit(value: Any) -> list[int]:
    require(type(value) is list and len(value) == 7 and
            all(type(exponent) is int for exponent in value), "TARGET_UNIT")
    return value


def _target_description(value: Any, *, rooted: bool = False) -> dict[str, Any]:
    value = _fields(value, {"model", "regime", "instrument", "domain", "target"})
    model_names = {"law", "state", "parameters"} | ({"root"} if rooted else set())
    model = _semantic_fields(value["model"], model_names)
    require(type(model["law"]) is str and bool(model["law"]) and
            type(model["state"]) is str and bool(model["state"]) and
            type(model["parameters"]) is dict, "MODEL_DESCRIPTION")
    if rooted:
        _digest(model["root"], "MODEL_ROOT")
    regime = _semantic_fields(value["regime"], {"kind", "conditions"})
    require(type(regime["kind"]) is str and bool(regime["kind"]) and
            type(regime["conditions"]) is dict, "REGIME_DESCRIPTION")
    instrument = _semantic_fields(
        value["instrument"], {"observable", "unit", "calibration"}, optional={"gain"})
    require(type(instrument["observable"]) is str and bool(instrument["observable"]),
            "INSTRUMENT_DESCRIPTION")
    _unit(instrument["unit"])
    _digest(instrument["calibration"], "INSTRUMENT_CALIBRATION")
    if "gain" in instrument:
        rational(instrument["gain"])
    domain = _semantic_fields(value["domain"], {"frame", "lower", "upper"})
    require(type(domain["frame"]) is str and bool(domain["frame"]), "DOMAIN_FRAME")
    lower, upper = rational(domain["lower"]), rational(domain["upper"])
    require(lower <= upper, "DOMAIN_ORDER")
    target = _semantic_fields(value["target"], {"quantity", "unit", "mode"})
    require(type(target["quantity"]) is str and bool(target["quantity"]) and
            target["mode"] in {"unique", "set-valued"}, "TARGET_DESCRIPTION")
    _unit(target["unit"])
    return {"model": model, "regime": regime, "instrument": instrument,
            "domain": domain, "target": target}


def _identity_correspondence(value: Any) -> None:
    require(type(value) is dict and set(value) == {"kind"} and
            value["kind"] == "identity", "IDENTITY_CORRESPONDENCE")


def _affine_correspondence(value: Any) -> tuple[Any, Any]:
    require(type(value) is dict and set(value) == {"kind", "scale", "offset"} and
            value["kind"] == "affine", "AFFINE_CORRESPONDENCE")
    return rational(value["scale"]), rational(value["offset"])


def _context_correspondence(
    context: str, value: Any, source: dict[str, Any], destination: dict[str, Any],
    attachments: Mapping[str, bytes] | StoredAttachments | None, budget: Budget,
) -> dict[str, Any]:
    """Check one authorized affine coordinate map and all unchanged semantics."""
    prefix = context.upper()
    if type(value) is dict and value.get("kind") == "identity":
        _identity_correspondence(value)
        require(_same_description(source, destination), f"{prefix}_CORRESPONDENCE")
        return {"kind": "identity", "coordinate": None, "scale": Fraction(1),
                "offset": Fraction(0), "evidence": None}
    value = _fields(value, {"kind", "coordinate", "scale", "offset", "evidence"},
                    f"{prefix}_CORRESPONDENCE_FIELDS")
    require(value["kind"] == "affine", f"{prefix}_CORRESPONDENCE")
    coordinate = value["coordinate"]
    require(type(coordinate) is str and bool(coordinate), f"{prefix}_MAP_COORDINATE")
    scale, offset = rational(value["scale"]), rational(value["offset"])
    require(scale != 0, f"{prefix}_MAP_SCALE")

    if context == "model":
        require(source["law"] == destination["law"] and
                source["state"] == destination["state"], "MODEL_CORRESPONDENCE")
        source_coordinates = source["parameters"]
        destination_coordinates = destination["parameters"]
    elif context == "regime":
        require(source["kind"] == destination["kind"], "REGIME_CORRESPONDENCE")
        source_coordinates = source["conditions"]
        destination_coordinates = destination["conditions"]
    else:
        require(coordinate == "gain" and "gain" in source and "gain" in destination,
                "INSTRUMENT_MAP_COORDINATE")
        require(source["observable"] == destination["observable"] and
                source["calibration"] == destination["calibration"],
                "INSTRUMENT_CORRESPONDENCE")
        require(source["unit"] == destination["unit"], "INSTRUMENT_UNIT")
        source_coordinates = {"gain": source["gain"]}
        destination_coordinates = {"gain": destination["gain"]}
    require(coordinate in source_coordinates and coordinate in destination_coordinates,
            f"{prefix}_MAP_COORDINATE")
    require(_same_description(
        {key: item for key, item in source_coordinates.items() if key != coordinate},
        {key: item for key, item in destination_coordinates.items() if key != coordinate},
    ), f"{prefix}_CORRESPONDENCE")
    mapped = scale * rational(source_coordinates[coordinate]) + offset
    require(mapped == rational(destination_coordinates[coordinate]),
            f"{prefix}_CORRESPONDENCE")
    if context == "model":
        require((source["root"] == destination["root"]) == _same_description(source, destination),
                "MODEL_ROOT_CORRESPONDENCE")

    evidence = _digest(value["evidence"], f"{prefix}_CORRESPONDENCE_EVIDENCE")
    require(isinstance(attachments, (Mapping, StoredAttachments)), f"{prefix}_CORRESPONDENCE_ATTACHMENT_REQUIRED")
    raw = _target_attachment(attachments, evidence, budget)
    require(type(raw) is bytes and raw_digest(raw) == evidence,
            f"{prefix}_CORRESPONDENCE_BYTE_BINDING")
    record = decode(raw, budget.limits)
    record = _fields(record, {
        "format", "context", "source", "destination", "coordinate", "scale", "offset",
        "authorization", "authorization_digest",
    }, f"{prefix}_CORRESPONDENCE_EVIDENCE")
    require(record["format"] == "scicert-affine-context-correspondence/0.1" and
            record["context"] == context and _same_description(record["source"], source) and
            _same_description(record["destination"], destination) and record["coordinate"] == coordinate and
            rational(record["scale"]) == scale and rational(record["offset"]) == offset,
            f"{prefix}_CORRESPONDENCE_EVIDENCE")
    require(record["authorization"] == "authorized-affine-context/v1",
            f"{prefix}_MAP_UNAUTHORIZED")
    _digest(record["authorization_digest"], f"{prefix}_MAP_UNAUTHORIZED")
    return {"kind": "affine", "coordinate": coordinate, "scale": scale,
            "offset": offset, "evidence": evidence}


def verify_affine_target_transport(
    value: Any, *, attachments: Mapping[str, bytes] | StoredAttachments | None = None,
    proof_backend: Any = None, budget: Budget | None = None,
) -> dict[str, Any]:
    """Verify scalar, retained-target-set or public-common-source transport."""
    if type(value) is dict and value.get("format") == "scicert-affine-target-set-transport/0.1":
        return verify_affine_target_set_transport(value, attachments=attachments, budget=budget)
    if type(value) is dict and value.get("format") == PUBLIC_AFFINE_TARGET_SET_FORMAT:
        return verify_affine_target_set_transport(
            value, attachments=attachments, proof_backend=proof_backend, budget=budget, public=True)
    value = _fields(value, {"format", "source", "destination", "correspondence",
                            "source_value", "source_estimate", "source_error",
                            "destination_value", "destination_estimate"})
    require(value["format"] == "scicert-affine-target-transport/0.1", "TRANSPORT_FORMAT")
    source = _target_description(value["source"])
    destination = _target_description(value["destination"])
    correspondence = _fields(value["correspondence"],
                             {"model", "regime", "instrument", "domain", "output"})
    for key, code in (("model", "MODEL_CORRESPONDENCE"),
                      ("regime", "REGIME_CORRESPONDENCE"),
                      ("instrument", "INSTRUMENT_CORRESPONDENCE")):
        _identity_correspondence(correspondence[key])
        require(_same_description(source[key], destination[key]), code)
    require(source["target"] == destination["target"], "TARGET_CORRESPONDENCE")

    domain_scale, domain_offset = _affine_correspondence(correspondence["domain"])
    require(domain_scale > 0, "DOMAIN_MAP_SCALE")
    require(source["domain"]["frame"] == destination["domain"]["frame"], "DOMAIN_FRAME")
    for endpoint in ("lower", "upper"):
        mapped = domain_scale * rational(source["domain"][endpoint]) + domain_offset
        require(mapped == rational(destination["domain"][endpoint]), "DOMAIN_CORRESPONDENCE")
    output_scale, output_offset = _affine_correspondence(correspondence["output"])
    require(output_scale != 0, "OUTPUT_MAP_SCALE")
    source_value = rational(value["source_value"])
    source_estimate = rational(value["source_estimate"])
    destination_value = rational(value["destination_value"])
    destination_estimate = rational(value["destination_estimate"])
    require(destination_value == output_scale * source_value + output_offset,
            "TARGET_VALUE_MAP")
    require(destination_estimate == output_scale * source_estimate + output_offset,
            "ESTIMATE_VALUE_MAP")
    source_error = rational(value["source_error"])
    require(source_error >= 0, "TRANSPORT_NUMERICAL_ERROR")
    require(abs(source_estimate - source_value) <= source_error, "SOURCE_ERROR_BOUND")
    destination_error = abs(output_scale) * source_error
    return {
        "format": "scicert-affine-target-transport-witness/0.1",
        "status": "TRANSPORT_VERIFIED",
        "destination_value": format_q(destination_value),
        "destination_estimate": format_q(destination_estimate),
        "destination_error_bound": format_q(destination_error),
        "name_based_transport": False,
        "empirical_correspondence_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }


def _retained_target_set(
    root: Any, description: dict[str, Any], attachments: Mapping[str, bytes] | StoredAttachments | None,
    *, proof_backend: Any = None, budget: Budget,
) -> dict[str, Any]:
    """Decode a finite target set and optionally check its public model root."""
    root = _digest(root, "TARGET_SET_ROOT")
    require(isinstance(attachments, (Mapping, StoredAttachments)), "TARGET_SET_ATTACHMENTS_REQUIRED")
    raw = _target_attachment(attachments, root, budget)
    require(type(raw) is bytes, "TARGET_SET_ATTACHMENT_REQUIRED")
    require(raw_digest(raw) == root, "TARGET_SET_BYTE_BINDING")
    record = decode(raw, budget.limits)
    require(type(record) is dict and record.get("format") in {
        "scicert-model-target-set/0.1", "scicert-public-model-target-set/0.1",
    }, "TARGET_SET_FORMAT")
    public = record["format"] == "scicert-public-model-target-set/0.1"
    names = {"format", "model_root", "target", "values", "membership_warrant"}
    if public:
        names |= {"program_digest", "request_digest"}
    record = _fields(record, names, "TARGET_SET_FIELDS")
    require(record["model_root"] == description["model"]["root"], "TARGET_SET_MODEL_ROOT")
    target = _semantic_fields(record["target"], {"quantity", "unit", "mode"})
    require(_same_description(target, description["target"]), "TARGET_SET_DESCRIPTION")
    _digest(record["membership_warrant"], "TARGET_SET_MEMBERSHIP_WARRANT")
    values = record["values"]
    require(type(values) is list and 0 < len(values) <= 1024, "TARGET_SET_VALUES")
    parsed = [rational(value) for value in values]
    require(all(left < right for left, right in zip(parsed, parsed[1:])),
            "TARGET_SET_CANONICAL_VALUES")
    if description["target"]["mode"] == "unique":
        require(len(parsed) == 1, "TARGET_SET_POINT_IDENTIFICATION")

    common = None
    if public:
        from ..frontend import model_graph
        program_digest = _digest(record["program_digest"], "TARGET_SET_PROGRAM")
        request_digest = _digest(record["request_digest"], "TARGET_SET_REQUEST")
        program_raw = _target_attachment(attachments, program_digest, budget)
        request_raw = _target_attachment(attachments, request_digest, budget)
        require(type(program_raw) is bytes and type(request_raw) is bytes,
                "TARGET_SET_COMMON_ATTACHMENT_REQUIRED")
        require(raw_digest(program_raw) == program_digest and
                raw_digest(request_raw) == request_digest, "TARGET_SET_COMMON_BYTE_BINDING")
        common = model_graph.verify(program_raw, request_raw, proof_backend=proof_backend,
                                    budget=budget)
        require(common["root"]["digest"] == record["model_root"],
                "TARGET_SET_COMMON_MODEL_ROOT")
        require(common["source_sha256"] == program_digest and
                common["request_sha256"] == request_digest, "TARGET_SET_COMMON_BYTE_BINDING")
        require(common["claim"].get("profile") in {"model-output/v1", "model-mean/v1"},
                "TARGET_SET_COMMON_PROFILE")
    return {**record, "root": root, "parsed_values": parsed, "common_check": common}


def verify_affine_target_set_transport(
    value: Any, *, attachments: Mapping[str, bytes] | StoredAttachments | None = None,
    proof_backend: Any = None, budget: Budget | None = None, public: bool = False,
) -> dict[str, Any]:
    """Transport every member of retained source and destination target sets.

    Unlike the legacy scalar profile, no source or destination ideal value is
    supplied in the request. Values come only from digest-bound target-set roots.
    Public records also run their exact program/request bytes through the common
    model-graph checker. Host-only public checks remain OPEN; neither host nor
    native graph checking proves the separate finite-set membership warrant.
    """
    budget = budget or Budget()
    value = _fields(value, {
        "format", "source", "destination", "correspondence", "source_target_set",
        "destination_target_set", "source_estimate", "source_error", "correspondence_error",
        "destination_estimate", "authority_transport",
    })
    expected_format = (PUBLIC_AFFINE_TARGET_SET_FORMAT if public else
                       "scicert-affine-target-set-transport/0.1")
    require(value["format"] == expected_format, "TRANSPORT_FORMAT")
    source = _target_description(value["source"], rooted=True)
    destination = _target_description(value["destination"], rooted=True)
    correspondence = _fields(value["correspondence"],
                             {"model", "regime", "instrument", "domain", "output"})
    context_maps = {
        key: _context_correspondence(
            key, correspondence[key], source[key], destination[key], attachments, budget)
        for key in ("model", "regime", "instrument")
    }
    require(source["target"] == destination["target"], "TARGET_CORRESPONDENCE")

    domain_scale, domain_offset = _affine_correspondence(correspondence["domain"])
    require(domain_scale > 0, "DOMAIN_MAP_SCALE")
    require(source["domain"]["frame"] == destination["domain"]["frame"], "DOMAIN_FRAME")
    for endpoint in ("lower", "upper"):
        mapped = domain_scale * rational(source["domain"][endpoint]) + domain_offset
        require(mapped == rational(destination["domain"][endpoint]), "DOMAIN_CORRESPONDENCE")
    output_scale, output_offset = _affine_correspondence(correspondence["output"])
    require(output_scale != 0, "OUTPUT_MAP_SCALE")

    source_set = _retained_target_set(
        value["source_target_set"], source, attachments, proof_backend=proof_backend, budget=budget)
    destination_set = _retained_target_set(
        value["destination_target_set"], destination, attachments, proof_backend=proof_backend,
        budget=budget)
    expected_set_format = ("scicert-public-model-target-set/0.1" if public else
                           "scicert-model-target-set/0.1")
    require(source_set["format"] == expected_set_format and
            destination_set["format"] == expected_set_format, "TARGET_SET_FORMAT")
    source_values = source_set["parsed_values"]
    destination_members = set(destination_set["parsed_values"])
    transported_values = sorted({output_scale * member + output_offset for member in source_values})
    require(all(member in destination_members for member in transported_values),
            "TARGET_SET_CORRESPONDENCE")

    source_estimate = rational(value["source_estimate"])
    destination_estimate = rational(value["destination_estimate"])
    require(destination_estimate == output_scale * source_estimate + output_offset,
            "ESTIMATE_VALUE_MAP")
    source_error = rational(value["source_error"])
    correspondence_error = rational(value["correspondence_error"])
    require(source_error >= 0 and correspondence_error >= 0, "TRANSPORT_NUMERICAL_ERROR")
    require(all(abs(source_estimate - member) <= source_error for member in source_values),
            "SOURCE_ERROR_BOUND")
    destination_error = abs(output_scale) * source_error + correspondence_error

    authority_value = value["authority_transport"]
    authority = verify_transport(authority_value)
    for side, description, target_root, error in (
        ("source", source, source_set["root"], source_error),
        ("destination", destination, destination_set["root"], destination_error),
    ):
        endpoint = authority_value[side]
        require(endpoint["unit"] == description["target"]["unit"], "TRANSPORT_UNIT_BINDING")
        require(endpoint["model"] == description["model"]["root"], "TRANSPORT_MODEL_ROOT")
        require(endpoint["target"] == target_root, "TRANSPORT_TARGET_ROOT")
        require(endpoint["law"] == description["model"]["law"], "TRANSPORT_LAW_BINDING")
        require(rational(endpoint["numerical_error"]) == error, "TRANSPORT_ERROR_BINDING")
    expected_model_map = (context_maps["model"]["evidence"]
                          if source["model"]["root"] != destination["model"]["root"] else None)
    require(authority_value["maps"]["model"] == expected_model_map,
            "TRANSPORT_MODEL_MAP_BINDING")
    require(rational(authority_value["discrepancy"]) == correspondence_error,
            "TRANSPORT_DISCREPANCY_BINDING")
    identification = authority_value["identification"]
    expected_mode = "point" if source["target"]["mode"] == "unique" else "set-valued"
    require(identification["mode"] == expected_mode, "IDENTIFICATION_MODE_BINDING")
    lower, upper = rational(identification["lower"]), rational(identification["upper"])
    if expected_mode == "point":
        require(len(transported_values) == 1 and lower == transported_values[0] == upper,
                "POINT_IDENTIFICATION_BINDING")
    else:
        require(lower <= transported_values[0] and transported_values[-1] <= upper,
                "IDENTIFIED_SET_BOUNDS")
    result = {
        "format": ("scicert-public-affine-target-set-transport-witness/0.1" if public else
                   "scicert-affine-target-set-transport-witness/0.1"),
        "status": "TRANSPORT_VERIFIED",
        "source_model_root": source["model"]["root"],
        "destination_model_root": destination["model"]["root"],
        "source_target_set_root": source_set["root"],
        "destination_target_set_root": destination_set["root"],
        "source_values": [format_q(member) for member in source_values],
        "destination_values": [format_q(member) for member in transported_values],
        "destination_member_values": [format_q(member)
                                      for member in destination_set["parsed_values"]],
        "destination_estimate": format_q(destination_estimate),
        "correspondence_error": format_q(correspondence_error),
        "destination_error_bound": format_q(destination_error),
        "identified_mode": authority["identified_mode"],
        "authority": authority["authority"],
        "failure_budget": format_q(authority["failure_budget"]),
        "source_membership_warrant": source_set["membership_warrant"],
        "destination_membership_warrant": destination_set["membership_warrant"],
        "context_maps": {key: {
            "kind": item["kind"], "coordinate": item["coordinate"],
            "scale": format_q(item["scale"]), "offset": format_q(item["offset"]),
            "evidence": item["evidence"],
        } for key, item in context_maps.items()},
        "nonidentity_context_transport": any(item["kind"] == "affine"
                                              for item in context_maps.values()),
        "membership_correspondence_checked": True,
        "correspondence_evidence_checked": True,
        "name_based_transport": False,
        "empirical_correspondence_established": False,
        "physical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
    }
    if public:
        checks = [source_set["common_check"], destination_set["common_check"]]
        kernel_checked = all(check["kernel_checked"] for check in checks)
        result.update(
            status="TRANSPORT_VERIFIED" if kernel_checked else "OPEN",
            resolution="NATIVE_SOURCE_CONFIRMED" if kernel_checked else "NATIVE_REPLAY_REQUIRED",
            kernel_checked=kernel_checked,
            transport_relation_checked=True,
            common_checking="model-proof-program/v1",
            common_checks=[{
                "program_digest": check["source_sha256"],
                "request_digest": check["request_sha256"],
                "model_root": check["root"]["digest"],
                "status": check["status"],
                "resolution": check["resolution"],
                "kernel_checked": check["kernel_checked"],
                "production_admitted": check["production_admitted"],
            } for check in checks],
            target_membership="EXTERNAL_WARRANTS_RETAINED_NOT_PROVED_BY_MODEL_GRAPH",
            production_admitted=False,
        )
    return result
