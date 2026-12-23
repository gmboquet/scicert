"""Host-designated signers for calibration references and their intended field use."""
import re
from types import MappingProxyType

from ..core.codec import canonical, digest, raw_digest
from ..core.errors import require
from ..evidence.attestations import verify_attestation
from . import calibration_epochs


ROLES = ("reference", "instrument")


def designate(authorities):
    if authorities is None:
        authorities = {}
    require(type(authorities) is dict, "METROLOGY_HOST_AUTHORITIES")
    result = {}
    for group, roles in authorities.items():
        require(type(group) is str and type(roles) is dict and set(roles) == set(ROLES) and
                all(type(v) is str and v for v in roles.values()) and roles["reference"] != roles["instrument"],
                "METROLOGY_HOST_AUTHORITIES")
        result[group] = MappingProxyType(dict(roles))
    return MappingProxyType(result)


def statement(plan, group, role, *, valid_from, valid_until):
    """Sign this body for the exact role, instruments, standards and application support."""
    calibration = plan["measurement_calibration"]
    spec = calibration["groups"][group]
    require(role in ROLES and type(valid_from) is int and type(valid_until) is int and
            0 <= valid_from <= valid_until, "METROLOGY_VALIDITY")
    if role == "reference":
        return {"format":"scicert-reference-standard-enclosures/1","group":group,"target":plan["target"],
                "reference_table":spec["references"],"unit":spec["reference_unit"],"point_semantics":plan["semantics"],
                "all_registered_reference_values_within_stated_bounds":True,"valid_from":valid_from,"valid_until":valid_until}
    timed = calibration["rule"] == calibration_epochs.RULE
    return {"format":"scicert-instrument-calibration-scope/2" if timed else "scicert-instrument-calibration-scope/1",
            "group":group,"target":plan["target"],
            "point_semantics":plan["semantics"],"correction_law":calibration["rule"],"standard_inputs":spec,
            "supports":sorted({r["support"] for r in plan["cases"] if r["instrument_group"] == group}),
            **({"one_correction_applies_within_each_bracketed_epoch":True,
                "standard_and_measurement_times_share_unix_seconds":True} if timed else
               {"one_correction_applies_to_calibration_and_heldout_measurements":True}),
            "all_applicable_standard_readings_included":True,"valid_from":valid_from,"valid_until":valid_until}


def capsule(envelope, attachments):
    """Package the signed reference without putting authority keys inside the protocol."""
    raw = attachments[envelope["signature"]["sha256"]]
    require(type(raw) is bytes and len(raw)==64, "METROLOGY_SIGNATURE")
    return {"envelope":envelope,"signature_hex":raw.hex()}


def check_design_time(plan, adopted_at):
    """All signatures frozen inside a scientific study must predate its adoption."""
    documents = plan.get("measurement_calibration",{}).get("certificates",{})
    for doc in documents.values():
        require(type(doc) is dict and type(adopted_at) is int, "METROLOGY_SIGNATURE_ORDER")
        for role in ROLES:
            cap = doc.get(role)
            require(type(cap) is dict and type(cap.get("envelope")) is dict and
                    type(cap["envelope"].get("issued_at")) is int and cap["envelope"]["issued_at"] <= adopted_at,
                    "METROLOGY_SIGNATURE_ORDER")


def verify(p, authorities, trust, *, now, adoption_time):
    plan = p.get("observed_scoring",{})
    cal = plan.get("measurement_calibration")
    if cal is None:
        return None
    groups = cal["groups"]
    signed = cal.get("certificates")
    if signed is None:
        require(set(groups).isdisjoint(authorities), "METROLOGY_CERTIFICATES_REQUIRED")
        return None
    require(type(signed) is dict and set(signed) == set(groups) and set(groups) <= authorities.keys(),
            "METROLOGY_HOST_AUTHORITIES")
    issuers = trust.issuers
    campaign_keys = {issuers[p[k]]["public_key"] for k in ("producer","adopter","evaluator","reviewer") if p[k] in issuers}
    dependencies, validated = set(),{}
    for group, doc in signed.items():
        require(type(doc) is dict and set(doc) == {"valid_from","valid_until",*ROLES}, "METROLOGY_CERTIFICATES")
        start, end = doc["valid_from"], doc["valid_until"]
        require(type(start) is int and type(end) is int and 0 <= start <= adoption_time <= now <= end, "METROLOGY_VALIDITY")
        public = set()
        roles = {}
        for role in ROLES:
            issuer = authorities[group][role]
            cap = doc[role]
            require(type(cap) is dict and set(cap) == {"envelope","signature_hex"} and type(cap["signature_hex"]) is str
                    and re.fullmatch(r"[0-9a-f]{128}",cap["signature_hex"]), "METROLOGY_SIGNATURE")
            env = cap["envelope"]
            require(type(env) is dict and env.get("signer_id") == issuer and issuer in issuers and
                    issuers[issuer]["valid_from"] <= now <= issuers[issuer]["valid_until"], "METROLOGY_ISSUER")
            require(all(type(env.get(k)) is dict and type(env[k].get("sha256")) is str for k in ("payload","signature")) and
                    type(env.get("issued_at")) is int and env["issued_at"] <= adoption_time, "METROLOGY_SIGNATURE_ORDER")
            body = statement(plan,group,role,valid_from=start,valid_until=end)
            raw = canonical(body)
            subject = raw_digest(raw)
            files = {subject:raw, env["signature"]["sha256"]:bytes.fromhex(cap["signature_hex"])}
            purpose = "origin" if role == "reference" else "review"
            require(verify_attestation(env,files,issuers,subject=subject,purpose=purpose,evaluation_time=now,
                                       withdrawn=trust.withdrawn) == body, "METROLOGY_SIGNATURE")
            key = issuers[issuer]["public_key"]
            public.add(key)
            envelope_id = raw_digest(canonical(env))
            dependencies.update((issuer,raw_digest(bytes.fromhex(key)),subject,envelope_id,env["signature"]["sha256"],
                                 digest({"kind":"attestation","schema_version":"0.2","payload":env})))
            roles[role] = {"issuer":issuer, "attestation":envelope_id,"statement":subject}
        require(len(public) == 2 and public.isdisjoint(campaign_keys), "METROLOGY_INDEPENDENCE")
        validated[group] = {"valid_from":start,"valid_until":end,**roles}
    require(dependencies.isdisjoint(trust.withdrawn | trust.advisories), "METROLOGY_WITHDRAWN")
    return {"groups":validated,"authority_dependencies":sorted(dependencies),
            "reference_bounds_and_field_transfer_attested":True,"independent_physical_confirmation_established":False}
