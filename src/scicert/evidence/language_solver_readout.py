"""Prepare a typed readout of two original solves in the same finite dual norm."""

from collections.abc import Mapping
from dataclasses import replace
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..language.v1.producer_host import HOST_FORMAT
from ..numerics.csr import CSR
from ..numerics.rational import format_q
from ..numerics.solver_source import verify_certificate
from .geolean_handoff_common import LIMITS, fields, original_reader


SELECTION = "scicert-language-foreign-solver-readout-selection/1"
PAIR = "scicert-language-foreign-solver-pair/1"
BASIS = "scicert-language-foreign-solver-coordinate-scope/1"
SUPPORT = "scicert-language-foreign-solver-readout-support/1"
BINDING = "science.solver.recorded_coefficients"
THEOREM = "GeoLean.Foundation.Coercivity.foreign_witness_refused_for_separated_load"
_CODE = "LANGUAGE_FOREIGN_SOLVER"
_LABELS = ("baseline", "changed")
_PROJECTION = ("code", "build", "environment")
_NORM = "euclidean/v1"


def prepare_solver_readout(selection, *, adopted_sha256, attachments, unavailable=()):
    """Reopen the original requests and check their finite stale-output separation."""
    require(type(selection) is bytes and raw_digest(selection) == adopted_sha256
            and adopted_sha256 not in unavailable, _CODE + "_SELECTION")
    require(isinstance(attachments, Mapping), _CODE + "_ORIGINALS")
    selected = fields(decode(selection, LIMITS), ("format", "pair_sha256", "projection"), _CODE + "_SELECTION")
    require(selected["format"] == SELECTION, _CODE + "_SELECTION")
    projection = fields(selected["projection"], _PROJECTION, _CODE + "_PROJECTION")
    read = original_reader(attachments.__getitem__, {*unavailable, adopted_sha256}, prefix=_CODE)
    pair = fields(decode(read(selected["pair_sha256"], LIMITS.bytes), LIMITS),
                  ("format", "operator_sha256", "coordinate_scope_sha256", *_LABELS), _CODE + "_PAIR")
    require(pair["format"] == PAIR, _CODE + "_PAIR")
    model_pin = pair["operator_sha256"]
    scope_pin = pair["coordinate_scope_sha256"]
    operator = decode(read(model_pin, LIMITS.bytes), LIMITS)
    scope = fields(decode(read(scope_pin, LIMITS.bytes), LIMITS), (
        "format", "operator_sha256", "dimension", "basis", "load_unit", "candidate_unit", "residual_norm",
    ), _CODE + "_SCOPE")
    require(type(scope["dimension"]) is int and 0 < scope["dimension"] <= 64, _CODE + "_SCOPE")
    size = scope["dimension"]
    require(scope == {
        "format": BASIS, "operator_sha256": model_pin, "dimension": size,
        "basis": "real-euclidean-coordinate-dual/v1", "load_unit": "abstract-rational",
        "candidate_unit": "abstract-rational", "residual_norm": _NORM,
    }, _CODE + "_SCOPE")

    budget = Budget(LIMITS)
    values, witnesses = {}, {}
    by_case = {arm: fields(pair[arm], ("request_sha256", "packet_sha256"), _CODE + "_CASE") for arm in _LABELS}
    for arm, pins in by_case.items():
        remaining = LIMITS.steps - budget.steps
        require(remaining > 0, "RESOURCE_LIMIT")
        local = Budget(replace(LIMITS, steps=remaining))
        local.started = budget.started
        certificate = verify_certificate(
            read(pins["packet_sha256"], LIMITS.bytes), requested_claim=read(pins["request_sha256"], LIMITS.bytes),
            budget=local,
        )
        budget.tick(local.steps)
        budget.arithmetic_peak_bits = max(budget.arithmetic_peak_bits, local.arithmetic_peak_bits)
        requested = certificate.claim()
        packet = decode(certificate.document, LIMITS)
        require(operator == requested["operator"] and operator["n"] == size
                and packet["residual"]["norm"] == _NORM, _CODE + "_COMMON_OPERATOR")
        values[arm] = (
            [q(raw, budget) for raw in requested["rhs"]],
            [q(raw, budget) for raw in requested["candidate"]],
            q(packet["residual"]["upper"], budget),
        )
        witnesses[arm] = {
            **pins, "ordered_load": requested["rhs"], "ordered_candidate": requested["candidate"],
            "declared_residual_radius": packet["residual"]["upper"],
            "full_residual_squared": certificate.outcome()["residual_squared"],
        }

    old_load, stale, old_radius = values["baseline"]
    new_load, _, new_radius = values["changed"]

    def squared_distance(left, right):
        return budget.fraction(sum((budget.fraction((x - y)**2)
                                    for x, y in zip(left, right, strict=True)), Fraction()))

    separation = squared_distance(old_load, new_load)
    radius_sum_squared = budget.fraction((old_radius + new_radius)**2)
    require(separation > radius_sum_squared, _CODE + "_SEPARATION")
    matrix = CSR(size, operator["rows"], operator["columns"], operator["values"], budget)
    stale_squared = squared_distance(new_load, matrix.apply(stale))
    require(stale_squared > budget.fraction(new_radius**2), _CODE + "_STALE_RESIDUAL")
    support = canonical({
        "format": SUPPORT, "binding": BINDING, "selection_sha256": adopted_sha256, "pair_sha256": selected["pair_sha256"],
        "coordinate_scope_sha256": scope_pin, "coordinate_scope": scope, "cases": witnesses,
        "refusal": {
            "load_separation_squared": format_q(separation), "radius_sum_squared": format_q(radius_sum_squared),
            "changed_residual_squared_for_old_candidate": format_q(stale_squared),
            "changed_residual_squared_upper": format_q(new_radius**2), "verdict": "STALE_RESPONSE_REFUSED",
        },
        "formal_intake": "GEOLEAN-IN-W51-LANG01", "required_theorem": THEOREM,
        "formal_result_established": False, "physical_norm_correspondence_established": False,
        "fresh_producer_execution_established": False, "scientific_qualification_established": False,
        "semantics": "Recorded coefficient vectors only. Each original request retains its own affine quantity.",
    }, LIMITS)
    originals = {pin: read(pin) for pin in (*projection.values(), model_pin)}

    def retain(raw):
        pin = raw_digest(raw)
        originals[pin] = raw
        return pin

    def typed(vector):
        return [{"kind": "number", "value": format_q(value)} for value in vector]

    support_pin = retain(support)
    cases = []
    for arm, (load, candidate, _) in values.items():
        key = list(bytes.fromhex(by_case[arm]["request_sha256"].removeprefix("sha256:")))
        input_pin = retain(canonical({"request_digest": key, "load": typed(load)}, LIMITS))
        output_pin = retain(canonical(typed(candidate), LIMITS))
        cases.append({"inputs": input_pin, "output": output_pin})
    registry = canonical({
        "format": HOST_FORMAT, "installed": {},
        "recorded": [{
            "name": BINDING, "version": "1", "random_state": "deterministic",
            "parameters": [
                {"name": "request_digest", "type": {"unit": None, "shape": [32]}},
                {"name": "load", "type": {"unit": None, "shape": [size]}},
            ],
            "result": {"unit": None, "shape": [size]},
            "provenance": {**projection, "model": model_pin, "support": support_pin}, "cases": cases,
        }],
    }, LIMITS)
    return registry, originals, support_pin
