"""Prepare reconstruction error budgets on an original FEM mesh and request."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..numerics.equilibrated_flux_certificates import verify_mixed_boundary_source
from ..numerics.fem_certificates import verify_geometry_and_assembly
from ..numerics.fem_transfer import _energy, _nodal_values
from ..numerics.rational import format_q
from .geolean_handoff_common import fields


REQUEST = "scicert-fem-reconstruction-proof-request/1"
RECONSTRUCTED = "scicert-fem-reconstructed-nodal-field/1"
PROOF_INPUT = "scicert-fem-reconstruction-proof-input/1"


def prepare_fem_reconstruction(packet_raw, bound_request_raw, field_raw, request_raw, *, budget=None):
    """Check the original reliability bound and the delivered P1 reconstruction."""
    budget = budget or Budget()
    limits = budget.limits
    originals = (packet_raw, bound_request_raw, field_raw, request_raw)
    require(all(type(raw) is bytes for raw in originals), "FEM_RECONSTRUCTION_ORIGINALS")
    require(all(len(raw) <= limits.bytes for raw in originals), "BYTE_LIMIT")
    roots = {
        "packet_sha256": raw_digest(packet_raw),
        "bound_request_sha256": raw_digest(bound_request_raw),
        "field_sha256": raw_digest(field_raw),
    }
    request = fields(decode(request_raw, limits), (
        "format", *roots, "reconstruction_radius", "maximum_total_energy_radius", "maximum_total_output_radius",
    ), "FEM_RECONSTRUCTION_REQUEST")
    require(request["format"] == REQUEST and all(request[key] == pin for key, pin in roots.items()),
            "FEM_RECONSTRUCTION_BINDING")
    field = fields(decode(field_raw, limits), ("format", "mesh_sha256", "nodal_values"),
                   "FEM_RECONSTRUCTION_FIELD")
    require(field["format"] == RECONSTRUCTED, "FEM_RECONSTRUCTION_FIELD")

    verified = verify_mixed_boundary_source(packet_raw, requested_claim=bound_request_raw, budget=budget)
    packet = decode(packet_raw, limits)
    mesh = packet["mesh"]
    mesh_root = raw_digest(canonical(mesh, limits))
    require(field["mesh_sha256"] == mesh_root, "FEM_RECONSTRUCTION_MESH")
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    delivered = _nodal_values(field["nodal_values"], geometry.stiffness.n, "FEM_RECONSTRUCTION_NODES", budget)
    for datum in packet["dirichlet_values"]:
        require(delivered[datum["vertex"]] == q(datum["value"], budget), "FEM_RECONSTRUCTION_DIRICHLET")
    certified = _nodal_values(packet["candidate_nodal_values"], geometry.stiffness.n,
                              "FEM_RECONSTRUCTION_NODES", budget)
    difference = [budget.fraction(left - right) for left, right in zip(delivered, certified, strict=True)]
    squared = _energy(geometry.stiffness, difference, budget)
    reconstruction = q(request["reconstruction_radius"], budget)
    require(reconstruction >= 0 and 0 <= squared <= budget.fraction(reconstruction ** 2),
            "FEM_RECONSTRUCTION_ENERGY")
    flux_radius = q(verified["continuum_energy_error"], budget)
    total = budget.fraction(flux_radius + reconstruction)
    require(total <= q(request["maximum_total_energy_radius"], budget), "FEM_RECONSTRUCTION_ENERGY_CAP")

    output = None
    qoi = verified["qoi"]
    if qoi is not None:
        reconstruction_output = budget.fraction(q(qoi["dual_constant_bound"], budget) * reconstruction)
        original_output = q(qoi["output_radius"], budget)
        total_output = budget.fraction(original_output + reconstruction_output)
        require(total_output <= q(request["maximum_total_output_radius"], budget),
                "FEM_RECONSTRUCTION_OUTPUT_CAP")
        output = {
            "certified_candidate_radius": format_q(original_output),
            "reconstruction_radius": format_q(reconstruction_output),
            "total_radius": format_q(total_output),
        }
    else:
        require(request["maximum_total_output_radius"] is None, "FEM_RECONSTRUCTION_OUTPUT_SCOPE")
    return {
        "format": PROOF_INPUT, **roots, "request_sha256": raw_digest(request_raw), "mesh_sha256": mesh_root,
        "scope": "Exact assembly and reconstruction on the selected mathematical P1 mesh.",
        "minimum_jacobian": format_q(geometry.minimum_jacobian),
        "assembled_nonzeros": geometry.assembled_nonzeros,
        "energy": {
            "flux_residual_radius": format_q(flux_radius),
            "reconstruction_squared": format_q(squared),
            "reconstruction_radius": format_q(reconstruction),
            "total_radius": format_q(total),
        },
        "output": output,
        "quadrature": verified["quadrature_error"],
        "pending_formal_intake": ["GEOLEAN-IN-W42-A02", "GEOLEAN-IN-W42-A04"],
        "continuum_error_established": False,
        "physical_field_correspondence_established": False,
    }
