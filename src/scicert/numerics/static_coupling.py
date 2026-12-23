"""Check the selected exact sum-and-difference relation over real pairs."""

from collections.abc import Mapping

from ..core.budget import Budget, Limits
from ..core.codec import raw_digest
from ..core.errors import require
from .dynamics_certificates import _fields
from .model_relations import PACKET as PACKET
from .model_relations import REQUEST as REQUEST
from .model_relations import _relation_documents, _relation_indices
from .rational import format_q, rational


RESULT = "scicert-static-coupling-result/1"
_RELATION_FIELDS = {"kind", "total", "difference", "fixed_left"}


def _answer(relation, budget):
    bits = min(256, budget.limits.input_integer_bits)
    total = rational(relation["total"], bits)
    difference = rational(relation["difference"], bits)
    left = budget.fraction((total + difference) / 2)
    right = budget.fraction((total - difference) / 2)
    fixed_left = relation["fixed_left"]
    if fixed_left is not None and rational(fixed_left, bits) != left:
        return {"kind": "static_infeasible"}
    require(all(max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits for value in (left, right)),
            "STATIC_COUPLING_REPORT_LIMIT")
    return {"kind": "static_solution", "left": format_q(left), "right": format_q(right)}


def verify_static_coupling(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                           attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Recompute the verdict for the structured declaration and bind its original roles."""
    budget = Budget(limits)
    declaration, report, used_bytes = _relation_documents(
        request_raw, packet_raw, adopted_digest, attachments, budget, "STATIC_COUPLING",
    )
    require(declaration["authority"] == "static_algebra", "STATIC_COUPLING_AUTHORITY")
    require(declaration["truncation"] == "not_applicable" and declaration["correlated_remainder"] == "not_applicable",
            "STATIC_COUPLING_ERROR_SCOPE")
    relation = _fields(declaration["relation"], _RELATION_FIELDS, "STATIC_COUPLING_RELATION")
    require(relation["kind"] == "static_constraint", "STATIC_COUPLING_RELATION")
    originals = _relation_indices(declaration, attachments, budget, used_bytes, "STATIC_COUPLING")
    expected = _answer(relation, budget)
    require(report == expected, "STATIC_COUPLING_REPORT_MISMATCH")
    return {
        "format": RESULT,
        "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "originals": originals,
        "relation": relation,
        "report": expected,
        "native_kernel_checked": False,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
