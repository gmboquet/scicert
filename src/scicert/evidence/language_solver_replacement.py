"""Join signed producer executions to the original typed solve readouts."""

from collections.abc import Mapping

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import rational
from ..policy.trust_snapshot import TrustSnapshot
from . import language_solver_readout as readout
from .code_qualification import evaluate_producer_replacement
from .geolean_handoff_common import LIMITS, authenticate, fields, original_reader
from .observed_producer_run import OUTPUT_RESULT, evaluate_observed_producer_run
from .workload_measurement import _digest


SELECTION = "scicert-language-solver-replacement-selection/1"
PROTOCOL = "scicert-language-solver-replacement-protocol/1"
APPROVAL = "scicert-language-solver-replacement-approval/1"
SOLVE_INPUT = "scicert-language-solver-replacement-input/1"
RESULT = "scicert-language-solver-replacement-review/1"
_CODE = "LANGUAGE_SOLVER_REPLACEMENT"
_PRODUCERS = ("primary", "replacement")
_LOADS = ("baseline", "changed")
_CONTEXT = ("operator_sha256", "coordinate_scope_sha256", "law_sha256", "output_schema_sha256")
_INVOCATION = ("configuration_sha256", "command_sha256", "environment_sha256")
_EXECUTION_PINS = ("registration_sha256", "observation_sha256", "attestation_sha256", "run_sha256")


def approval_statement(protocol_sha256):
    return {"format": APPROVAL, "protocol_sha256": protocol_sha256}


def review_solver_replacement(selection, *, adopted_sha256, originals, registry, trust, now, max_age):
    """Check both observed implementations against the same two enrolled loads."""
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    require(type(selection) is bytes and raw_digest(selection) == adopted_sha256
            and isinstance(originals, Mapping), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    require({adopted_sha256, trust.identity()}.isdisjoint(blocked), _CODE + "_RESTRICTED")
    read = original_reader(originals.__getitem__, blocked, prefix=_CODE)

    def document(pin, keys, issue):
        return fields(decode(read(pin, LIMITS.bytes), LIMITS), keys, _CODE + issue)

    selected = fields(decode(selection, LIMITS), ("format", "protocol_sha256", "approval_sha256", "producers"),
                      _CODE + "_SELECTION")
    require(selected["format"] == SELECTION, _CODE + "_SELECTION")
    protocol_pin, approval_pin = (selected[key] for key in ("protocol_sha256", "approval_sha256"))
    protocol = document(protocol_pin, ("format", "reviewer", *_CONTEXT, "loads", "producers"), "_PROTOCOL")
    require(protocol["format"] == PROTOCOL, _CODE + "_PROTOCOL")
    input_pins = fields(protocol["loads"], _LOADS, _CODE + "_PROTOCOL")
    authorities = fields(protocol["producers"], _PRODUCERS, _CODE + "_PROTOCOL")
    selections = fields(selected["producers"], _PRODUCERS, _CODE + "_SELECTION")
    bindings = []
    issuer_ids, invocation, readouts = [protocol["reviewer"]], set(), set()
    roots = [adopted_sha256, protocol_pin, approval_pin, *(protocol[key] for key in _CONTEXT), *input_pins.values()]
    for role in _PRODUCERS:
        actor = fields(authorities[role], ("binding", "producer", "observer", *_INVOCATION), _CODE + "_AUTHORITY")
        bindings.append(actor["binding"])
        issuer_ids.extend((actor["producer"], actor["observer"]))
        require(all(_digest(actor[key]) for key in _INVOCATION), _CODE + "_PROTOCOL")
        invocation.update(actor[key] for key in _INVOCATION)
        arm = fields(selections[role], ("readout_selection_sha256", *_LOADS), _CODE + "_SELECTION")
        require(_digest(arm["readout_selection_sha256"]), _CODE + "_READOUT")
        readouts.add(arm["readout_selection_sha256"])
        for load in _LOADS:
            roots.extend(fields(arm[load], _EXECUTION_PINS, _CODE + "_EXECUTION").values())
    roots.extend(bindings)
    # Separate observed runs may produce byte-identical typed readouts.
    readout_roots = readouts | invocation
    require(all(map(_digest, roots)) and len(roots) == len(set(roots)) and readout_roots.isdisjoint(roots)
            and invocation.isdisjoint(readouts) and blocked.isdisjoint({*roots, *readout_roots}),
            _CODE + "_ALIAS_OR_RESTRICTED")
    issuers = trust.issuers
    require(all(type(issuer) is str and issuer in issuers for issuer in issuer_ids), _CODE + "_AUTHORITY")
    keys = {issuers[issuer]["public_key"] for issuer in issuer_ids}
    require(len(keys) == len(issuer_ids) and all(
        issuers[issuer]["valid_from"] <= now <= issuers[issuer]["valid_until"] for issuer in issuer_ids
    ) and blocked.isdisjoint(
        {*issuer_ids, *keys, *("issuer:" + issuer for issuer in issuer_ids),
         *("issuer-key:" + key for key in keys), *(raw_digest(bytes.fromhex(key)) for key in keys)}
    ), _CODE + "_AUTHORITY")
    occupied = {*roots, *readout_roots}
    approved_at, approval = authenticate(
        approval_pin, approval_statement(protocol_pin), signer=protocol["reviewer"],
        purpose="protocol-commitment", subject=protocol_pin, trust=trust, now=now, max_age=None,
        read=read, occupied=occupied, prefix=_CODE + "_APPROVAL",
    )
    context = {key: protocol[key] for key in _CONTEXT}
    expected = {load: document(input_pins[load], ("format", "rhs", "qoi", "maximum_coordinate_radius"),
                               "_INPUT") for load in _LOADS}
    require(all(row["format"] == SOLVE_INPUT and rational(row["maximum_coordinate_radius"]) >= 0
                for row in expected.values())
            and all(expected["baseline"][key] == expected["changed"][key]
                    for key in ("qoi", "maximum_coordinate_radius")), _CODE + "_INPUT")

    receipts, runs = {}, {load: [] for load in _LOADS}
    for role in _PRODUCERS:
        arm = selections[role]
        selection_pin = arm["readout_selection_sha256"]
        raw = read(selection_pin, LIMITS.bytes)
        selection_value = fields(decode(raw, LIMITS), ("format", "pair_sha256", "projection"), _CODE + "_READOUT")
        pair = document(selection_value["pair_sha256"], ("format", *_CONTEXT[:2], *_LOADS), "_READOUT")
        require(all(pair[key] == context[key] for key in _CONTEXT[:2]), _CODE + "_MODEL")
        typed_registry, materials, support_pin = readout.prepare_solver_readout(
            raw, adopted_sha256=selection_pin, attachments=originals, unavailable=blocked,
        )
        executions = {}
        for load in _LOADS:
            witness = arm[load]
            checked = evaluate_observed_producer_run(
                read(witness["registration_sha256"], LIMITS.bytes), read(witness["observation_sha256"], LIMITS.bytes),
                adopted_registration_sha256=witness["registration_sha256"], expected_run_sha256=witness["run_sha256"],
                observer_attestation_sha256=witness["attestation_sha256"], attachments=originals, registry=registry,
                trust=trust, now=now, max_age=max_age, expected_output_sha256=pair[load]["packet_sha256"], limits=LIMITS,
            )
            run = decode(read(witness["run_sha256"], LIMITS.bytes), LIMITS)
            acquired = checked["execution_originals"]
            require(checked["format"] == OUTPUT_RESULT and run["producer"] == authorities[role]["producer"]
                    and run["binding"] == authorities[role]["binding"]
                    and checked["observer"]["issuer"] == authorities[role]["observer"]
                    and approved_at < checked["execution_interval"]["registered_at"]
                    and acquired["inputs_sha256"] == input_pins[load]
                    and acquired["model_sha256"] == context["operator_sha256"]
                    and acquired["law_sha256"] == context["law_sha256"]
                    and acquired["output_schema_sha256"] == context["output_schema_sha256"]
                    and all(acquired[key] == authorities[role][key] for key in _INVOCATION)
                    and run["witness"]["payload"].get("input_sha256") == input_pins[load], _CODE + "_EXECUTION")
            request = decode(read(pair[load]["request_sha256"], LIMITS.bytes), LIMITS)
            require(request["rhs"] == expected[load]["rhs"] and request["qoi"] == expected[load]["qoi"]
                    and rational(request["coordinate_radius"]) <= rational(expected[load]["maximum_coordinate_radius"]),
                    _CODE + "_LOAD")
            executions[load] = {**checked, "readout_request_sha256": pair[load]["request_sha256"]}
            runs[load].append(run)
        support = decode(materials[support_pin], LIMITS)
        receipts[role] = {"selection_sha256": selection_pin, "producer_registry_sha256": raw_digest(typed_registry),
                          "support_sha256": support_pin, "stale_response": support["refusal"], "executions": executions}
    comparison = {
        load: evaluate_producer_replacement(runs[load], registry, bindings, trust,
                                            expected_model=context["operator_sha256"], expected_law=context["law_sha256"],
                                            now=now, max_age=max_age)
        for load in _LOADS
    }
    return {
        "format": RESULT, "status": "OBSERVED_REPLACEMENT_READOUTS_BOUND", "selection_sha256": adopted_sha256,
        "protocol_sha256": protocol_pin, "approval": approval, "approved_at": approved_at,
        "trust_snapshot_sha256": trust.identity(), "loads": input_pins, "producers": receipts,
        "shared_witness_contracts": comparison, "execution_reproduced": False,
        "implementation_independence_established": False, "formal_result_established": False,
        "scientific_qualification_established": False,
    }
