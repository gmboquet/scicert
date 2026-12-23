"""Prepare exact finite FEM refinement inputs for the W42 GeoLean handoff."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.fem_refinement_family import _level_state, verify_fem_refinement_family
from .geolean_handoff_common import fields


REQUEST = "scicert-fem-refinement-proof-request/1"
REFERENCE = "scicert-fem-refinement-independent-reference/1"
PROOF_INPUT = "scicert-fem-refinement-proof-input/1"
_CONVERGENCE = "GeoLean.FEM.RefinementConvergence."


def prepare_fem_refinement(family_raw, request_raw, reference_raw, *, budget=None):
    """Bind checked finite levels to a caller-selected reference and proof request."""
    budget = budget or Budget()
    require(all(type(raw) is bytes for raw in (family_raw, request_raw, reference_raw)),
            "FEM_REFINEMENT_INTAKE_ORIGINAL_BYTES")
    limits = budget.limits
    require(all(len(raw) <= limits.bytes for raw in (family_raw, request_raw, reference_raw)),
            "BYTE_LIMIT")
    request = fields(decode(request_raw, limits), ("format", "family_sha256", "reference_sha256"),
                     "FEM_REFINEMENT_INTAKE_REQUEST")
    require(request == {
        "format": REQUEST, "family_sha256": raw_digest(family_raw),
        "reference_sha256": raw_digest(reference_raw),
    }, "FEM_REFINEMENT_INTAKE_BINDING")
    reference = fields(decode(reference_raw, limits), ("format", "levels"),
                       "FEM_REFINEMENT_INTAKE_REFERENCE")
    require(reference["format"] == REFERENCE, "FEM_REFINEMENT_INTAKE_REFERENCE")

    family = decode(family_raw, limits)
    result = verify_fem_refinement_family(family, budget=budget)
    steps = family["steps"]
    states = [_level_state(steps[0], "parent"), *(_level_state(step, "child") for step in steps)]
    reference_levels = []
    levels = []
    for state, checked in zip(states, result["levels"], strict=True):
        expected = {
            "level": checked["level"],
            "mesh_sha256": raw_digest(canonical(state["mesh"], limits)),
            "state_sha256": raw_digest(canonical(state, limits)),
            "maximum_diameter_squared": checked["maximum_diameter_squared"],
            "squared_energy_error": checked["squared_energy_error"],
        }
        if "continuum_squared_energy_error" in checked:
            expected["continuum_squared_energy_error"] = checked["continuum_squared_energy_error"]
        reference_levels.append(expected)
        levels.append({**checked, **expected})
    require(canonical(reference["levels"], limits) == canonical(reference_levels, limits),
            "FEM_REFINEMENT_INTAKE_REFERENCE_BINDING")

    transfers = []
    for index, (step, checked) in enumerate(zip(steps, result["steps"], strict=True)):
        transfers.append({
            **checked,
            "transfer_sha256": raw_digest(canonical(step, limits)),
            "from_state_sha256": levels[index]["state_sha256"],
            "to_state_sha256": levels[index + 1]["state_sha256"],
            "target_relation": step.get("target_relation", "nested-p1-target/v1"),
        })
    return {
        "format": PROOF_INPUT,
        "family_sha256": request["family_sha256"],
        "request_sha256": raw_digest(request_raw),
        "reference_sha256": request["reference_sha256"],
        "levels": levels,
        "transfers": transfers,
        "uniform_bounds": result["uniform_bounds"],
        "continuum_target": result["continuum_target"],
        "finite_scope": "Selected finite refinement chain and the reference values for each checked state.",
        "formal": {
            "intake_task": "GEOLEAN-IN-W42-A03",
            "required_scope": [
                "Original mesh, load and boundary reconstruction and adjacent state transfer.",
                "Consistency and stability premises for the selected discrete problem and estimator.",
                "Geometric envelopes over the selected finite step roster.",
            ],
            "envelope_theorem": _CONVERGENCE + "geometric_envelope",
            "limit_theorem": _CONVERGENCE + "geometric_envelope_tendsto_zero",
            "limit_premise": result["conditional_asymptotic"]["hypothesis"],
            "future_steps_verified": False,
            "formal_intake_complete": False,
        },
    }
