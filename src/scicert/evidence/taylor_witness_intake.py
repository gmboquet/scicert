"""Prepare the original Taylor witness and selected exact radius comparison."""

from dataclasses import replace

from ..api import verify
from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..numerics.exp_witness import exp_lower, hoeffding_exponent
from ..numerics.rational import format_q
from .bounded_iid import MAX_COUNT
from .geolean_handoff_common import fields


SELECTION = "scicert-original-taylor-witness-selection/1"
RADIUS = "scicert-taylor-fixed-radius/1"
PROOF_INPUT = "scicert-original-taylor-witness-proof-input/1"
_PREFIX = "ORIGINAL_TAYLOR"


def _radius_binding(raw, argument, lower, budget):
    radius = fields(decode(raw, budget.limits), ("format", "count", "support", "radius", "failure"),
                    _PREFIX + "_RADIUS")
    count = radius["count"]
    support = radius["support"]
    require(radius["format"] == RADIUS and type(count) is int and 0 < count <= MAX_COUNT
            and type(support) is list and len(support) == 2, _PREFIX + "_RADIUS")
    start, finish = (q(value, budget) for value in support)
    requested_radius, risk = (q(radius[field], budget) for field in ("radius", "failure"))
    require(start < finish and requested_radius >= 0 and 0 < risk <= 1, _PREFIX + "_RADIUS")
    expected = hoeffding_exponent(count, budget.fraction(finish - start), requested_radius, budget)
    floor = budget.fraction(2 / risk)
    require(argument == expected and lower >= floor, _PREFIX + "_RADIUS_BINDING")
    return {"sha256": raw_digest(raw), "count": count, "support": support, "radius": radius["radius"],
            "failure": radius["failure"], "argument": format_q(expected), "required_floor": format_q(floor)}


def _public_binding(selection, bundle_raw, witness, limits):
    selection = fields(selection, ("bundle_sha256", "root_sha256"), _PREFIX + "_PUBLIC_SELECTION")
    require(raw_digest(bundle_raw) == selection["bundle_sha256"], _PREFIX + "_PUBLIC_SELECTION")
    root = selection["root_sha256"]
    bundle = decode(bundle_raw, limits)
    require(type(bundle) is dict and type(bundle.get("objects")) is list, _PREFIX + "_PUBLIC_ROOT")
    matching = [entry for entry in bundle["objects"] if type(entry) is dict and entry.get("digest") == root]
    require(len(matching) == 1, _PREFIX + "_PUBLIC_ROOT")
    entry = matching[0].get("object")
    require(type(entry) is dict and entry.get("kind") == "certificate", _PREFIX + "_PUBLIC_ROOT")
    payload = entry.get("payload")
    require(type(payload) is dict and payload.get("rule") == "exp-lower/v1"
            and canonical(payload.get("witness"), limits) == canonical(witness, limits),
            _PREFIX + "_PUBLIC_WITNESS")
    receipt = verify(bundle_raw, backend="exact-rational", limits=limits)
    roots = [row for row in receipt.get("roots", []) if row["root"]["digest"] == root]
    require(len(roots) == 1, _PREFIX + "_PUBLIC_ROOT")
    accepted = roots[0]
    require(accepted["status"] == "ACCEPTED" and not accepted["kernel_checked"]
            and not accepted["assumptions"]
            and all(accepted["details"].get(key) == witness[key] for key in ("argument", "lower")),
            _PREFIX + "_PUBLIC_RECEIPT")
    return {**selection, "conclusion": accepted["conclusion"], "status": accepted["status"],
            "backend": receipt["backend"]}


def prepare_original_taylor_witness(selection_raw, witness_raw, *, adopted_digest,
                                    radius_raw=None, public_bundle_raw=None, budget=None):
    """Prepare the exact selected GeoLean witness, with optional original consumer roles."""
    budget = budget or Budget()
    limits = budget.limits
    sources = (selection_raw, witness_raw) + tuple(raw for raw in (radius_raw, public_bundle_raw) if raw is not None)
    require(all(type(raw) is bytes for raw in sources), _PREFIX + "_BYTES")
    require(sum(map(len, sources)) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, _PREFIX + "_SELECTION")
    selected = fields(decode(selection_raw, limits), ("format", "witness_sha256", "radius_sha256", "public"),
                      _PREFIX + "_SELECTION")
    require(selected["format"] == SELECTION and selected["witness_sha256"] == raw_digest(witness_raw)
            and selected["radius_sha256"] == (None if radius_raw is None else raw_digest(radius_raw))
            and (selected["public"] is None) == (public_bundle_raw is None), _PREFIX + "_ORIGINAL_BINDING")

    witness_limits = replace(limits, bytes=min(limits.bytes, 1024), depth=min(limits.depth, 4),
                             nodes=min(limits.nodes, 32), string_chars=min(limits.string_chars, 128))
    witness = fields(decode(witness_raw, witness_limits), ("argument", "degree", "lower"), _PREFIX + "_WITNESS")
    degree = witness["degree"]
    require(type(degree) is int and 0 <= degree <= 128, "EXP_DEGREE")
    argument, lower = (q(witness[field], budget) for field in ("argument", "lower"))
    partial_sum = exp_lower(argument, degree, lower, budget)
    radius = None if radius_raw is None else _radius_binding(radius_raw, argument, lower, budget)
    public = None if public_bundle_raw is None else _public_binding(selected["public"], public_bundle_raw, witness, limits)
    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "witness_sha256": selected["witness_sha256"],
        "witness": witness,
        "exact_partial_sum": format_q(partial_sum),
        "fixed_radius": radius,
        "public_host_receipt": public,
        "formal_intake": "GEOLEAN-IN-W12-A01",
        "required_theorems": [
            "GeoLean.Scientific.Roots.CheckedTaylorWitness.original",
            "GeoLean.Scientific.Roots.CheckedTaylorWitness.sound",
        ],
        "native_witness_established": False,
        "sampling_law_established": False,
    }
