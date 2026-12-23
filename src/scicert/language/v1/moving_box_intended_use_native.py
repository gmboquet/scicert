"""Reopen a typed stock transport with native histories and original discrepancy inputs."""

from pathlib import Path
from tempfile import TemporaryDirectory

from ...core.budget import Budget, Limits
from ...core.codec import decode, raw_digest
from ...core.errors import require
from ...core.lean_bridge import LeanInstallation
from ...core.owned_kernel import check_owned_source
from ...numerics import moving_box_intended_use
from . import moving_box_history_native as history_native, moving_grid_native as wire
from .scientific import bind_source


METHOD = "SciCert.Dynamics.MovingBoxIntendedUse"
METHODS = [METHOD + "." + name for name in ("addBand_sound", "subBand_sound", "transport_sound")]
_PREFIX = "NATIVE_MOVING_BOX_INTENDED_USE"
_NUMERICAL_OPEN = "OPEN_NUMERICAL_SUPPORT"
_ROLES = ("calibration", "intended")


def _render(request, packet, original, report, supported):
    selections = report["history_selections"]
    observation = report["observable"]
    strings = (raw_digest(request), *(selections[role]["history_request_digest"] for role in _ROLES),
               report["originals"]["reference_digest"], report["originals"]["discrepancy_digest"])
    identity = ",".join(map(wire._text, strings))
    observable = ",".join((*map(wire._text, (observation[key] for key in ("receiver_grid_digest", "frame", "time_datum"))),
                           wire._rat(observation["time_s"]), wire._text(observation["box"])))
    pins = [row["basis_digest"] for row in report["structural_discrepancy_channels"].values()
            if row["basis_digest"] is not None]
    materials = [request, packet, original(strings[3]), original(strings[4]), *(original(pin) for pin in pins)]
    require(sum(map(len, materials)) <= 18_000, _PREFIX + "_BYTE_LIMIT")
    premises = ",".join(f"({wire._text(pin)},{wire._raw(raw)})" for pin, raw in zip(pins, materials[4:], strict=True))

    def band(value):
        return "(" + ",".join(map(wire._rat, value)) + ")"

    def optional(value):
        return "none" if value is None else "some " + band(value)

    unbounded = "[" + ",".join(map(wire._text, report["unbounded_mechanisms"])) + "]"
    projection = ",".join((band(report["observed_discrepancy_kg"]),
                           optional(report["structural_discrepancy_shift_kg"]), optional(report["prediction_interval_kg"]),
                           unbounded, wire._text(report["status"])))
    proof = f"""import {METHOD}
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
namespace MovingBoxIntendedUseInput
open {METHOD}
open SciCert.Geometry.MovingGrid (Bytes)
def selected : Selection := ⟨{identity},⟨{observable}⟩⟩
def request : Bytes := {wire._raw(request)}
def report : Bytes := {wire._raw(packet)}
def reference : Bytes := {wire._raw(materials[2])}
def discrepancy : Bytes := {wire._raw(materials[3])}
def premises : List (String × Bytes) := [{premises}]
def observedModel : Band := {band(report['observed_model_interval_kg'])}
def intendedModel : Band := {band(report['intended_model_interval_kg'])}
def expected : Projection := ⟨{projection}⟩
theorem original_discrepancy_inputs :
    derive selected request reference discrepancy premises observedModel intendedModel {str(supported).lower()} = some expected := by
  decide +kernel
theorem original_report_agrees : reportProjection selected report = some expected := by
  decide +kernel
"""
    names = ["original_discrepancy_inputs", "original_report_agrees"]
    if report["prediction_interval_kg"] is not None:
        proof += f"""def referenceBand : Band := {band(report['reference_interval_kg'])}
def shiftBand : Band := {band(report['structural_discrepancy_shift_kg'])}
def predictionBand : Band := {band(report['prediction_interval_kg'])}
theorem original_interval_transport (r o i d : ℝ) (hr : contains referenceBand r) (ho : contains observedModel o)
    (hi : contains intendedModel i) (hd : contains shiftBand d) : contains predictionBand (i + (r - o) + d) := by
  have exactBand : addBand (addBand intendedModel (subBand referenceBand observedModel)) shiftBand = predictionBand := by
    decide +kernel
  rw [← exactBand]
  exact transport_sound _ _ _ _ r o i d hr ho hi hd
"""
        names.append("original_interval_transport")
    proof += "\n".join(f"#print axioms {name}" for name in names) + "\nend MovingBoxIntendedUseInput\n"
    return proof, ["MovingBoxIntendedUseInput." + name for name in names]


def review_intended_use(source, request, packet, *, source_sha256, request_sha256, packet_sha256, attachments,
                        binding, installation):
    """Check the transport independently of the claimed justification for each bound."""
    require((source_sha256, request_sha256, packet_sha256) == tuple(map(raw_digest, (source, request, packet)))
            and len({source_sha256, request_sha256, packet_sha256}) == 3, _PREFIX + "_ORIGINALS")
    require(isinstance(installation, LeanInstallation) and installation.artifact_directory is not None, _PREFIX + "_PROOF_STORE")
    adopted = bind_source(source).binding(binding)
    require(adopted.profile == "dynamics.moving_box_intended_use"
            and adopted.value == {"request_digest": request_sha256, "packet_digest": packet_sha256}, _PREFIX + "_SOURCE")
    report = moving_box_intended_use.verify_moving_box_intended_use(request, packet, adopted_digest=request_sha256,
                                                                    attachments=attachments)

    def original(pin):
        raw = attachments.get(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, _PREFIX + "_ORIGINALS")
        return raw

    supported = report["status"] != _NUMERICAL_OPEN
    source_text, names = _render(request, packet, original, report, supported)
    budget = Budget(Limits(seconds=3 * installation.timeout))
    children = {}
    with TemporaryDirectory(prefix="scicert-moving-box-intended-use-") as directory:
        for role, field in zip(_ROLES, ("observed_model_interval_kg", "intended_model_interval_kg"), strict=True):
            case = report["history_selections"][role]
            request_pin, source_pin = (case[key] for key in ("history_request_digest", "history_source_digest"))
            receipt = history_native.certify_moving_box_history(
                original(source_pin), original(request_pin), adopted_digest=request_pin, attachments=attachments,
                binding=case["binding"], installation=installation, proof_path=Path(directory) / (role + ".lean"), budget=budget,
            )
            history = receipt["history"]
            require(receipt["kernel_checked"] and receipt["originals"]["packet"] == case["history_report_digest"]
                    and receipt["originals"]["receiver"] == report["observable"]["receiver_grid_digest"]
                    and all(history["target"][name] == report["observable"][name] for name in ("box", "time_s"))
                    and history["target"]["enclosure_kg"] == report[field], _PREFIX + "_HISTORY", role)
            children[role] = receipt
        require(supported == all(child["history"]["status"] == "CONDITIONAL_FINITE_STOCK_BOUND" for child in children.values()),
                _PREFIX + "_HISTORY_STATUS")
        native = check_owned_source(
            installation, [*wire.WIRE, wire.GEOMETRY, METHOD], METHODS, names, source_text,
            Path(directory) / "Discrepancy.lean", budget,
            helpers=[Path(__file__), Path(moving_box_intended_use.__file__), Path(history_native.__file__)],
        )
        require(all(child["native"][key] == native[key] for child in children.values()
                    for key in ("checker_build", "registry", "proof_environment")), _PREFIX + "_ENVIRONMENT")
    return {
        "format": "scicert-native-moving-box-intended-use/1", "status": report["status"],
        "source_sha256": source_sha256, "request_sha256": request_sha256, "packet_sha256": packet_sha256,
        "report": report, "histories": children, "native": native, "native_correspondence_established": True,
        "structural_premises_independently_justified": False, "empirical_qualification_established": False,
    }
