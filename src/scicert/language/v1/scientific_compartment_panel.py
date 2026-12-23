"""Assemble the ordinary sealed panel wire from checked compartment forecast originals."""

from dataclasses import dataclass

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import decode_compilation
from .scientific_compartment_projection import (CONTINUOUS, DISCRETE, PROJECTION, _check_projection_authority,
                                              _epoch, _principal, _review)
from .scientific_observation_comparison import native_sampling
from .scientific_prediction_projection import PANEL, _sampling
from .types import unit_info

POLICY = "scicert-compartment-panel-policy/1"
RECEIPT = "scicert-compartment-panel-producer-receipt/1"
_CODE = "SCI_RSI_COMPARTMENT_PANEL"
_HEADER = ("source_sha256", "compilation_sha256", "experiment_sha256")
_CLOCKS = ("issue_utc_s", "cutoff_utc_s", "deadline_utc_s")
_FIELDS = {"location", "unit", "sampling", "physical_support_utc_s", "step_s", "label_count", "response",
           "quantity_support"}


@dataclass(frozen=True)
class OriginProjection:
    """Retained input to the ordinary forecast verifier. No reader or locator."""

    source: bytes
    artifact: bytes | dict
    policy: dict
    normal_original: bytes
    adoption: tuple
    witness: tuple
    adopter: str
    completed_utc_s: int
    dependencies: tuple = ()


@dataclass(frozen=True)
class ProducedPanel:
    original: bytes
    receipt: bytes

    @property
    def identity(self):
        return raw_digest(self.original)


def _physical(value):
    require(type(value) is dict and value.keys() == _FIELDS and _principal(value["location"])
            and value["unit"] == "m^3/s" and value["sampling"] in {"mean", "point"}
            and _epoch(value["step_s"]) and value["step_s"] > 0 and _epoch(value["label_count"])
            and value["label_count"] > 0, _CODE + "_PHYSICAL")
    span = value["physical_support_utc_s"]
    require(type(span) is list and len(span) == 2 and all(map(_epoch, span)), _CODE + "_PHYSICAL")
    width = value["step_s"]
    mean = value["sampling"] == "mean"
    expected_end = span[0] + width * (value["label_count"] - 1 + int(mean))
    quantity = value["quantity_support"]
    require(span[1] == expected_end and value["response"] == native_sampling(width if mean else None)
            and type(quantity) is dict and {"space", "frame", "time"} <= quantity.keys()
            and type(quantity["space"]) is dict and quantity["space"].get("id") == value["location"]
            and type(quantity["time"]) is dict and (quantity["time"].get("clock"), quantity["time"].get("epoch")) ==
                ("utc", "unix"), _CODE + "_PHYSICAL")
    return raw_digest(canonical(value))


def panel_statement(physical, *, member, scenario, input_mode, semantics, author, producer, adopter, slots):
    """Construct a prospective origin/support roster without opening any forecast or referenced values.

    An already known per-origin policy pin may be fixed in its slot. Other
    origins still require their own signed dated policy by their data cutoff.
    """
    physical_pin = _physical(physical)
    require(type(member) is dict and member.keys() == set(_HEADER) and all(map(is_pin, member.values()))
            and is_pin(scenario) and all(map(_principal, (author, producer, adopter)))
            and adopter not in {author, producer} and input_mode in {"ungauged", "assisted"}
            and semantics in {DISCRETE, CONTINUOUS}
            and type(slots) in (list, tuple) and len(slots) == physical["label_count"], _CODE + "_POLICY")
    origins, grid = {}, []
    for ordinal, slot in enumerate(slots):
        support = _sampling(physical, ordinal).wire()
        require(type(slot) is dict and slot.keys() == {*_CLOCKS, "expected_policy"}
                and all(_epoch(slot[key]) for key in _CLOCKS)
                and slot["cutoff_utc_s"] <= slot["issue_utc_s"] <= slot["deadline_utc_s"] <= support[0]
                and (slot["expected_policy"] is None or is_pin(slot["expected_policy"])), _CODE + "_SLOT")
        origin = slot["issue_utc_s"]
        require(origin not in origins or canonical(origins[origin]) == canonical(slot),
                _CODE + "_ORIGIN_COLLISION")
        origins[origin] = slot
        grid.append({**slot, "ordinal": ordinal, "support_utc_s": support})
    return {"format": POLICY, "physical_sha256": physical_pin, "physical": physical, "member": member,
            "scenario": scenario, "input_mode": input_mode, "semantics": semantics, "author": author,
            "producer": producer, "adopter": adopter, "slots": grid}


def _checked_policy(policy):
    names = ("physical", "member", "scenario", "input_mode", "semantics", "author", "producer", "adopter")
    require(type(policy) is dict and set(names) | {"slots"} <= policy.keys() and type(policy["slots"]) is list
            and all(type(slot) is dict and {*_CLOCKS, "expected_policy"} <= slot.keys() for slot in policy["slots"]),
            _CODE + "_POLICY")
    selected = [{k: slot[k] for k in (*_CLOCKS, "expected_policy")} for slot in policy["slots"]]
    expected = panel_statement(**{k: policy[k] for k in names}, slots=selected)
    require(canonical(expected) == canonical(policy), _CODE + "_POLICY")
    return raw_digest(canonical(expected))


def _origin_policy(bundle, slot, panel):
    require(type(bundle) is OriginProjection and type(bundle.policy) is dict and type(bundle.normal_original) is bytes,
            _CODE + "_ORIGIN_BUNDLE")
    origin_policy = decode(canonical(bundle.policy))
    scoped = (*_CLOCKS, "author", "producer", "scenario", "input_mode", "semantics")
    require(all(origin_policy.get(key) == (slot[key] if key in _CLOCKS else panel[key]) for key in scoped),
            _CODE + "_ORIGIN_SCOPE")
    policy_pin = raw_digest(canonical(origin_policy))
    require(slot["expected_policy"] is None or slot["expected_policy"] == policy_pin, _CODE + "_ORIGIN_POLICY")
    return origin_policy, policy_pin


def _checked_origin(bundle, origin_policy, policy_pin, panel, *, trust, now, max_age, journal, budget):
    artifact = bundle.artifact if type(bundle.artifact) is bytes else canonical(bundle.artifact)
    checked, basis, stamped = _check_projection_authority(
        bundle.source, artifact, origin_policy, bundle.normal_original, adoption=bundle.adoption,
        witness=bundle.witness, adopter=bundle.adopter, completed_utc_s=bundle.completed_utc_s,
        trust=trust, now=now, max_age=max_age, journal=journal, dependencies=bundle.dependencies, budget=budget,
    )
    physical = panel["physical"]
    observable = checked["observable"]
    measured_support = physical["quantity_support"]
    # The checked original binds this operator to the validated compiled graph.
    compiled = decode_compilation(artifact)
    measurement = next((row["observation"]["measurement"] for row in compiled["scientific"]["nodes"]
                        if row["identity"] == observable["operator"]), None)
    require(type(measurement) is dict, _CODE + "_OBSERVABLE")
    support = measurement["support"]
    require(checked["format"] == PROJECTION and checked["policy"] == policy_pin
            and checked["semantics"] == panel["semantics"]
            and canonical(observable["space"]) == canonical(measured_support["space"])
            and canonical(support["frame"]) == canonical(measured_support["frame"])
            and observable["sampling"] == physical["response"]
            and observable["unit"] == list(unit_info(physical["unit"])[0])
            and (support["time"]["clock"], support["time"]["epoch"]) == ("utc", "unix"), _CODE + "_OBSERVABLE")
    record = {"status": "CHECKED_ORDINARY_PROJECTION", "policy": policy_pin, "checked_projection": checked["identity"],
              "source": origin_policy["source"], "compilation": origin_policy["compilation"],
              "experiment": origin_policy["experiment"], "operator": observable["operator"],
              "model": origin_policy["model"], "native_original": raw_digest(bundle.normal_original)}
    if "outlet_correspondence" in observable:
        correspondence = observable["outlet_correspondence"]
        require(is_pin(correspondence), _CODE + "_OUTLET_CORRESPONDENCE")
        record["outlet_correspondence"] = correspondence
    for key in ("native_receipt", "native_witness", "adoption", "rollout", "affine_check", "authority"):
        record[key] = checked[key]
    indexed = {(row["label_utc_s"], tuple(row["support_utc_s"])): row for row in checked["readouts"]}
    require(len(indexed) == len(checked["readouts"]), _CODE + "_NATIVE_ROSTER")
    return record, indexed, basis, stamped


def _assemble_panel(policy, origins, *, adoption, trust, now, max_age, journal, budget=None,
                    retained_refusals=None, sealed_at=None):
    """Build or recheck a panel and retain the current-scoped verification basis."""
    policy = decode(canonical(policy))
    policy_pin = _checked_policy(policy)
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and type(journal) is CustodyJournal,
            _CODE + "_TRUST")
    signer = policy["adopter"]
    issuers = trust.issuers
    require(all(name in issuers for name in (signer, policy["author"], policy["producer"])), _CODE + "_TRUST")
    require_independent_reviewer(issuers, signer, policy["author"], policy["producer"])
    adopted = _review(policy, adoption, signer, trust, now, max_age)
    require(adopted <= min(slot["cutoff_utc_s"] for slot in policy["slots"]), _CODE + "_LATE_ADOPTION")
    require(sealed_at is None or _epoch(sealed_at) and adopted <= sealed_at <= now, _CODE + "_SEAL_CLOCK")
    stamps = [adopted]
    expected = {slot["issue_utc_s"]: slot for slot in policy["slots"]}
    require(type(origins) is dict and all(_epoch(key) for key in origins) and origins.keys() == expected.keys(),
            _CODE + "_ORIGIN_ROSTER")
    origins = dict(origins)
    retained = {} if retained_refusals is None else retained_refusals
    require(retained.keys() <= origins.keys(), _CODE + "_ORIGIN_ROSTER")
    work = budget or Budget()
    checked, basis = {}, {policy_pin, policy["physical_sha256"], policy["scenario"], *policy["member"].values(),
                          policy["author"], policy["producer"]}
    envelope = adoption[0]
    adoption_pin = raw_digest(canonical(envelope))
    basis.update({adoption_pin, *attestation_dependencies(envelope, issuers[signer])})
    for origin, slot in sorted(expected.items()):
        bundle = origins[origin]
        retained_reason = retained.get(origin)
        if bundle is None:
            require(retained_reason is None, _CODE + "_MISSING_RETAINED_ORIGINAL")
            record, rows = {"status": "OPEN_MISSING_ORIGIN"}, None
        else:
            origin_policy, policy_pin_for_origin = _origin_policy(bundle, slot, policy)
            if retained_reason is None:
                try:
                    record, rows, pins, signed_times = _checked_origin(
                        bundle, origin_policy, policy_pin_for_origin, policy, trust=trust, now=now, max_age=max_age,
                        journal=journal, budget=work,
                    )
                    require(sealed_at is None or signed_times[-1] <= sealed_at, _CODE + "_LATE_ORIGIN_WITNESS")
                    basis.update(pins)
                    stamps.extend(signed_times)
                except VerificationError as error:
                    if error.code not in RESOURCE_CODES or sealed_at is not None:
                        raise
                    retained_reason = error.code
            if retained_reason is not None:
                # Rebind the attempted original and preserve its sealed null disposition.
                record, rows = {"status": "OPEN_ORIGIN_VERIFICATION_BUDGET", "reason": retained_reason,
                                "policy": policy_pin_for_origin, "native_original": raw_digest(bundle.normal_original)}, None
        if slot["expected_policy"] is not None:
            basis.add(slot["expected_policy"])
        basis.update(filter(is_pin, record.values()))
        disposition = {"issue_utc_s": origin, **record}
        checked[origin] = ({**disposition, "identity": digest(disposition)}, rows)

    ledger, rows = [], []
    for target in policy["slots"]:
        producer, candidates = checked[target["issue_utc_s"]]
        support = target["support_utc_s"]
        key = support[1], tuple(support)
        require(candidates is None or key in candidates, _CODE + "_MISSING_ISSUED_SUPPORT")
        original = None if candidates is None else candidates[key]
        row = {"panel_policy": policy_pin, "slot": target, "origin": producer["identity"], "checked_row": original}
        row_pin = digest(row)
        ledger.append({**row, "identity": row_pin})
        rows.append({"support_utc_s": support, "bounds_si": None if original is None else original["bounds_si"],
                     "producer_row_sha256": row_pin})
    producer_receipt = canonical({"format": RECEIPT, "policy": policy_pin, "adoption": adoption_pin,
                                  "mode": policy["input_mode"], "semantics": policy["semantics"],
                                  "origins": [record for record, _ in checked.values()], "rows": ledger})
    original = canonical({"format": PANEL, "physical_sha256": policy["physical_sha256"], **policy["member"],
                          "producer_receipt_sha256": raw_digest(producer_receipt), "rows": rows})
    basis.update({raw_digest(original), raw_digest(producer_receipt), *(row["identity"] for row in ledger)})
    _, _, revoked = journal.snapshot()
    require(basis.isdisjoint(trust.withdrawn | trust.advisories | revoked), _CODE + "_WITHDRAWN")
    return ProducedPanel(original, producer_receipt), frozenset(basis), tuple(stamps)


def assemble_panel(policy, origins, *, adoption, trust, now, max_age, journal, budget=None):
    """Produce the exact bytes for the existing commitment, preserving unavailable origins."""
    product, _, _ = _assemble_panel(policy, origins, adoption=adoption, trust=trust, now=now,
                                    max_age=max_age, journal=journal, budget=budget)
    return product
