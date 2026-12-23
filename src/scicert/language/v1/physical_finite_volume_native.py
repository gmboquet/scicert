"""Check original upwind request and witness bytes in the owned Lean environment."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.core.owned_library import ordered_imports
from scicert.numerics.rational import rational

from .physical_finite_volume import PROFILE
from .physical_models import _model_wire
from .physical_source import _LIMITS


MODULE = "SciCert.Language.V1.PhysicalUpwind"
NAMESPACE = "SciCertPhysicalUpwindInput"
DECLARATION = NAMESPACE + ".replayOriginalStencil"
CODE = "PHYSICAL_NATIVE_UPWIND"
FORMAT = "scicert-native-physical-upwind-review/1"
SCOPE = "ORIGINAL_DISCRETE_STENCIL_FROM_HOST_LOWERED_TYPED_DECLARATION"
_SOURCE_LIMIT = 8_000_000


def _q(value, budget):
    number = budget.fraction(rational(value, budget.limits.arithmetic_bits))
    return f"({hex(number.numerator)} / {hex(number.denominator)} : Rat)"


def _list(values):
    return "[" + ", ".join(values) + "]"


def _quantities(values, budget):
    return _list(_q(value, budget) for value in values)


def _step(row, budget):
    lower, upper = (_q(value, budget) for value in row["interval_s"])
    fields = (
        f"({lower}, {upper})", _q(row["maximum_courant_number"], budget),
        _quantities(row["face_flux_si"], budget), _quantities(row["cell_balance_residuals_si"], budget),
        _q(row["signed_boundary_change_si"], budget), _q(row["inventory_change_si"], budget),
    )
    return "⟨" + ", ".join(fields) + "⟩"


def _expected(report, budget):
    defects = {row["code"] for row in report["violations"]}
    fields = (
        json.dumps(report["state"]), _q(report["velocity_m_per_s"], budget), _q(report["inflow_state_si"], budget),
        _list(map(str, report["inventory_dimension"])), _list(map(str, report["face_flux_dimension"])),
        _quantities(report["inventory_si"], budget), str("PHYSICAL_FINITE_VOLUME_INITIAL" not in defects).lower(),
        str("PHYSICAL_FINITE_VOLUME_NEGATIVE" not in defects).lower(),
        _list(_step(row, budget) for row in report["steps"]),
    )
    return "⟨" + ", ".join(fields) + "⟩"


def render_upwind_review(model, request, mesh, witness, result, budget):
    """Render only typed source-lowered, original byte, and exact rational terms."""
    model_value = _model_wire(model)
    denotation = canonical(model_value, _LIMITS)
    model_digest = digest(model_value, _LIMITS)
    report = result["finite_volume"]
    require(result["physical_model_digest"] == model_digest == model.digest
            and result["request_sha256"] == raw_digest(request) and report["profile"] == PROFILE
            and report["mesh_sha256"] == raw_digest(mesh) == model.upwind_mesh_sha256
            and report["witness_sha256"] == raw_digest(witness), CODE + "_BINDING")
    require((result["status"] == "LOCAL_DECISION_VERIFIED") is report["candidate_verified"], CODE + "_DECISION")
    source = SourceLines(_SOURCE_LIMIT)
    source.extend([
        f"import {MODULE}", "set_option maxRecDepth 50000", "set_option maxHeartbeats 12000000",
        "set_option linter.unusedTactic false", "set_option linter.unreachableTactic false",
        f"namespace {NAMESPACE}", f"open {MODULE}",
        f"def wireLimits : SciCert.Wire.Limits := ⟨{_LIMITS.bytes}, {_LIMITS.depth}, {_LIMITS.nodes}, {_LIMITS.string_chars}⟩",
    ])
    for name, original in (("modelBytes", denotation), ("requestBytes", request), ("meshBytes", mesh),
                           ("witnessBytes", witness)):
        budget.tick(len(original))
        source.append(f"def {name} : List UInt8 := {byte_source(original)}")
    pin_values = (model.source_sha256, model_digest, report["mesh_sha256"], report["witness_sha256"])
    pins = "⟨" + ", ".join(map(json.dumps, pin_values)) + "⟩"
    answer = str(report["candidate_verified"]).lower()
    statement = f"checked = (some expected, some {answer})"
    source.extend([
        f"def expected : Report := {_expected(report, budget)}",
        f"def selected : Pins := {pins}",
        "def checked : Option Report × Option Bool :=",
        "  let reviewed := replay selected modelBytes requestBytes meshBytes witnessBytes wireLimits",
        "  (reviewed, reviewed.map accepted)",
        "theorem replayOriginalStencil : " + statement + " := " + kernel_decision(statement, CODE),
        f"#print axioms {DECLARATION}", f"end {NAMESPACE}",
    ])
    return source.source()


def certify_upwind_review(model, request, attachments, result, *, installation, budget=None):
    """Kernel-check the exact typed stencil for the installed physical source path."""
    require(isinstance(installation, LeanInstallation), CODE + "_ENVIRONMENT")
    report = result["finite_volume"]
    mesh, witness = (attachments[report[key]] for key in ("mesh_sha256", "witness_sha256"))
    budget = Budget(Limits(seconds=360)) if budget is None else budget
    source = render_upwind_review(model, request, mesh, witness, result, budget)
    with TemporaryDirectory(prefix="scicert-upwind-") as folder:
        checked = check_owned_source(
            installation, ordered_imports(installation, (MODULE,), budget),
            ("SciCert.Wire.Fields.decodeBytes_sound", f"{MODULE}.replay", f"{MODULE}.accepted"),
            (DECLARATION,), source, Path(folder) / "UpwindInput.lean", budget,
            helpers=(Path(__file__), Path(__file__).with_name("physical_finite_volume.py"),
                     Path(__file__).with_name("physical_models.py"), Path(__file__).with_name("physical_source.py")),
            source_limit=_SOURCE_LIMIT,
        )
    environment = installation.proof_environment.identity
    require(checked["kernel_checked"] is True and checked["proof_environment"]["manifest_sha256"] == environment
            and checked["proof_source_sha256"] == raw_digest(source.encode("utf-8")), CODE + "_RECEIPT")
    proof = {key: checked[key] for key in (
        "proof_source_sha256", "proof_object_sha256", "checker_build", "registry", "method_sources", "helper_sources",
    )}
    return {
        "format": FORMAT, "scope": SCOPE, "kernel_checked": True, "checked_declaration": DECLARATION,
        "source_sha256": model.source_sha256, "model_digest": result["physical_model_digest"],
        "request_sha256": result["request_sha256"], "mesh_sha256": report["mesh_sha256"],
        "witness_sha256": report["witness_sha256"], "proof_environment_sha256": environment, "proof": proof,
        "candidate_verified": report["candidate_verified"], "source_lowering_verified": False,
        "discretization_error_bound_established": False, "physical_qualification_established": False,
    }
