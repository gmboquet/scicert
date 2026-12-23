"""Owned original-byte proof for a finite stock history on two moving strips."""

from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.owned_kernel import check_owned_source
from scicert.numerics import moving_box_history, moving_grid_transfer, multirate_coupling

from . import moving_grid_native as grid_native
from .parser import parse
from .scientific import bind_source


METHOD = "SciCert.Dynamics.MovingBoxHistory"
SOURCE = METHOD + "Source"
METHODS = [
    "SciCert.Wire.Grammar.decoder_sound", "SciCert.Wire.Fields.decodeBytes_sound",
    *[METHOD + "." + name for name in (
        "advance_total", "advance_encloses", "path_encloses", "observed_path_total", "positive_affine_mean",
    )],
    METHOD + ".Source.liftStep",
]
INPUTS = ["SciCertMovingBox." + name for name in (
    "originals_determine_history", "observed_closing", "reported_radii", "inventory_conserved", "closing_stock_error",
)]
EVENT_METHOD = METHOD + ".Source.stock_interval"
EVENT_READING = "SciCertMovingBox.originals_determine_event"
EVENT_INTERVAL = "SciCertMovingBox.event_stock_interval"
EVENT_CONSEQUENCE = "SciCertMovingBox.event_threshold_consequence"
_NATIVE_MAX_EXCHANGES = 64
_NATIVE_MAX_ORIGINAL_BYTES = 18_000


def _original(attachments, pin):
    require(type(pin) is str, "NATIVE_MOVING_BOX_ORIGINAL")
    raw = attachments.get(pin)
    require(type(raw) is bytes and 0 < len(raw) <= _NATIVE_MAX_ORIGINAL_BYTES,
            "NATIVE_MOVING_BOX_ORIGINAL", pin)
    require(raw_digest(raw) == pin, "NATIVE_MOVING_BOX_ORIGINAL", pin)
    return raw


def _pair(values):
    first, second = map(grid_native._rat, values)
    return f"({first},{second})"


def _stocks(row):
    return Fraction(row["left"]), Fraction(row["right"])


def _rat(value):
    return grid_native._rat(value)


def _rows(model, checked):
    opening = _stocks(model["opening_stocks_kg"])
    opening_error = _stocks(model["opening_error_radii_kg"])
    events = {row["time_s"]: row for row in model["events"]}
    rows = []
    previous = opening
    combined_radii = opening_error
    for row in checked["stages"]:
        geometry = row["geometry"]
        weights = (Fraction(geometry["left_to_right_fraction"]), Fraction(geometry["right_to_left_fraction"]))
        flows = row["directed_transfers_kg"]
        forward, reverse = Fraction(flows["left_to_right"]), Fraction(flows["right_to_left"])
        residual = forward - reverse - (weights[0] * previous[0] - weights[1] * previous[1])
        event = row["event_left_to_right_kg"]
        received = Fraction(0) if event is None else Fraction(event)
        event_argument = "none" if event is None else f"some {_rat(event)}"
        prescribed = events.get(row["interval_s"][1])
        expected = Fraction(0) if prescribed is None else Fraction(prescribed["signed_left_to_right_kg"])
        radius = Fraction(model["exchange_error_radius_kg"])
        if prescribed is not None:
            radius += Fraction(prescribed["error_radius_kg"])
        previous = _stocks(row["closing_stocks_kg"])
        radii = [_stocks(row["error_radii_kg"][key]) for key in ("opening", "exchange", "event")]
        combined_radii = tuple(map(sum, zip(*radii, strict=True)))
        fields = [
            _pair(row["interval_s"]), _pair(weights), _pair((forward, reverse)), event_argument,
            _rat(expected), _rat(residual + received), _rat(radius), _pair(previous),
            "⟨" + ",".join(map(_pair, radii)) + "⟩",
        ]
        rows.append("⟨" + ",".join(fields) + "⟩")
    return opening, opening_error, rows, previous, combined_radii


def _event_proof(original, case_name, checked, identities):
    code = "NATIVE_MOVING_BOX_EVENT"
    ensemble = decode(original)
    require(type(case_name) is str and case_name and type(ensemble) is dict
            and ensemble.get("format") == "scicert-moving-box-ensemble-request/1"
            and type(ensemble.get("cases")) is list, code)
    expected_case = {"id": case_name, "history_request_digest": identities["request"],
                     "history_report_digest": identities["packet"]}
    matches = [row for row in ensemble["cases"] if type(row) is dict and row.get("id") == case_name]
    require(matches == [expected_case], code + "_CASE")
    event, target = ensemble.get("event_target"), checked["target"]
    require(type(event) is dict and event.keys() == {"receiver_grid_digest", "box", "time_s", "minimum_kg"}
            and event["box"] == target["box"] and event["time_s"] == target["time_s"]
            and event["receiver_grid_digest"] == identities["receiver"], code + "_TARGET")
    minimum = Fraction(event["minimum_kg"])
    lower, upper = map(Fraction, target["enclosure_kg"])
    status = "ENCLOSURE_STRADDLES_THRESHOLD"
    if checked["status"] == "OPEN":
        status = "UNRESOLVED_HISTORY"
    elif minimum <= lower:
        status = "CERTAIN_AT_OR_ABOVE"
    elif upper < minimum:
        status = "CERTAIN_BELOW"
    component = 1 if target["box"] == "left" else 2
    # Use a numeral in the projection so each generated claim names the actual selected component.
    actual = f"(exactPath steps truth).{component}"
    case = grid_native._text(case_name)
    result = f"⟨{_rat(minimum)},{_rat(lower)},{_rat(upper)},{grid_native._text(status)}⟩"
    source = f"""def ensembleOriginal : SciCert.Geometry.MovingGrid.Bytes := {grid_native._raw(original)}
def eventExpected : EventReading := {result}
theorem originals_determine_event : evaluateEvent identities {case} ensembleOriginal expected = some eventExpected := by
  decide +kernel
theorem event_stock_interval (truth : ℝ × ℝ)
    (initial : Encloses truth (realPair expected.opening) (realPair expected.openingRadii)) :
    (eventExpected.lower : ℝ) ≤ {actual} ∧ {actual} ≤ (eventExpected.upper : ℝ) := by
  have window := stock_interval _ _ _ (closing_stock_error truth initial).{component}
  norm_num [eventExpected, expected, realPair] at window ⊢
  exact window
"""
    names = [EVENT_READING, EVENT_INTERVAL]
    if status in ("CERTAIN_AT_OR_ABOVE", "CERTAIN_BELOW"):
        above = status == "CERTAIN_AT_OR_ABOVE"
        condition = f"(eventExpected.minimum : ℝ) ≤ {actual}" if above else f"{actual} < (eventExpected.minimum : ℝ)"
        source += f"""theorem event_threshold_consequence (truth : ℝ × ℝ)
    (initial : Encloses truth (realPair expected.opening) (realPair expected.openingRadii)) :
    {condition} := by
  have endpoint := (event_stock_interval truth initial).{1 if above else 2}
  norm_num [eventExpected] at endpoint ⊢
  linarith
"""
        names.append(EVENT_CONSEQUENCE)
    return source, names, {"case": case_name, "ensemble_request_sha256": raw_digest(original),
                           "target": event, "enclosure_kg": target["enclosure_kg"], "status": status}


def _render_moving_box_history_proof(source, request, *, adopted_digest, attachments, binding, ensemble=None):
    """Generate one owned theorem from seven raw, content-addressed originals."""
    require(type(source) is bytes and type(request) is bytes and isinstance(attachments, Mapping),
            "NATIVE_MOVING_BOX_INPUT")
    require(0 < len(source) <= _NATIVE_MAX_ORIGINAL_BYTES and 0 < len(request) <= _NATIVE_MAX_ORIGINAL_BYTES,
            "NATIVE_MOVING_BOX_BYTE_LIMIT")
    require(raw_digest(request) == adopted_digest, "NATIVE_MOVING_BOX_REQUEST_PIN")
    admitted = bind_source(source).binding(binding)
    require(admitted.profile == "dynamics.moving_box_history", "NATIVE_MOVING_BOX_SOURCE")
    selected = admitted.value
    packet = _original(attachments, selected["packet_digest"])
    schedule = _original(attachments, selected["geometry_request_digest"])
    model = _original(attachments, selected["model_digest"])
    geometry = decode(schedule)
    require(type(geometry) is dict, "NATIVE_MOVING_BOX_SCHEDULE")
    donor = _original(attachments, geometry.get("source_grid"))
    receiver = _original(attachments, geometry.get("destination_grid"))
    raw = (source, request, packet, schedule, model, donor, receiver)
    require(sum(map(len, raw)) <= _NATIVE_MAX_ORIGINAL_BYTES, "NATIVE_MOVING_BOX_BYTE_LIMIT")
    checked = admitted.verify(request=request, attachments={raw_digest(item): item for item in raw[2:]})["moving_box_history"]
    require(0 < len(checked["stages"]) <= _NATIVE_MAX_EXCHANGES, "NATIVE_MOVING_BOX_STAGE_LIMIT")
    opening, opening_error, rows, closing, radii = _rows(decode(model), checked)
    target = checked["target"]
    geometry_identity = checked["geometry_schedule"]
    identities = {"request": adopted_digest, "packet": selected["packet_digest"],
                  "schedule": selected["geometry_request_digest"], "model": selected["model_digest"],
                  "donor": geometry_identity["source_grid"], "receiver": geometry_identity["destination_grid"]}
    identities_wire = ",".join(grid_native._text(value) for value in identities.values())
    raw_wire = ",".join(grid_native._raw(item) for item in raw)
    row_names = [f"row{index}" for index in range(len(rows))]
    definitions = "\n".join(f"def {name} : Row := {row}" for name, row in zip(row_names, rows, strict=True))
    steps = ",".join(f"liftStep {name} (by decide +kernel)" for name in row_names)
    simplify = ",".join(row_names)
    target_wire = "⟨" + ",".join((_rat(target["time_s"]), grid_native._text(target["box"]),
                                  _rat(target["maximum_absolute_error_kg"]))) + "⟩"
    expected = "⟨" + ",".join((_pair(opening), _pair(opening_error), "[" + ",".join(row_names) + "]",
                               _rat(checked["constant_inventory_kg"]), _pair(closing), _pair(radii), target_wire,
                               str(checked["status"] != "OPEN").lower())) + "⟩"
    module = parse(source)
    name, version, binding_name = map(grid_native._text, (module.name, module.version, binding))
    event_source, event_names, event = "", [], None
    if ensemble is not None:
        ensemble_pin, case = ensemble
        event_source, event_names, event = _event_proof(_original(attachments, ensemble_pin), case, checked, identities)
    names = [*INPUTS, *event_names]
    audits = "\n".join(f"#print axioms {name.rsplit('.', 1)[-1]}" for name in names)
    proof = f"""import {SOURCE}
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
namespace SciCertMovingBox
open {METHOD} {METHOD}.Source
def originals : Originals := ⟨{raw_wire}⟩
def identities : Identity := ⟨{identities_wire}⟩
{definitions}
def expected : Result := {expected}
noncomputable def steps : List Step := [{steps}]
theorem originals_determine_history : evaluate {name} {version} {binding_name} identities originals = some expected := by
  decide +kernel
theorem observed_closing : observedPath steps (realPair expected.opening) = realPair expected.closing := by
  apply Prod.ext <;> norm_num [steps, observedPath, realPair, liftStep, advance, expected, {simplify}]
theorem reported_radii : radiusPath steps (realPair expected.openingRadii) = realPair expected.radii := by
  apply Prod.ext <;> norm_num [steps, radiusPath, realPair, liftStep, nextRadii, advance, expected, {simplify}]
theorem inventory_conserved : total (realPair expected.closing) = (expected.inventory : ℝ) := by
  rw [← observed_closing, observed_path_total] <;> norm_num [total, realPair, expected]
theorem closing_stock_error (truth : ℝ × ℝ)
    (initial : Encloses truth (realPair expected.opening) (realPair expected.openingRadii)) :
    Encloses (exactPath steps truth) (realPair expected.closing) (realPair expected.radii) := by
  rw [← observed_closing, ← reported_radii]
  exact path_encloses steps _ _ _ initial
{event_source}{audits}
end SciCertMovingBox
"""
    return proof, checked, identities, names, event


def render_moving_box_history_proof(source, request, *, adopted_digest, attachments, binding):
    """Generate the ordinary history theorem without a selected ensemble event."""
    proof, checked, identities, _, _ = _render_moving_box_history_proof(
        source, request, adopted_digest=adopted_digest, attachments=attachments, binding=binding,
    )
    return proof, checked, identities


def certify_moving_box_history(source, request, *, adopted_digest, attachments, binding,
                               installation, proof_path, budget=None, ensemble=None):
    """Check original-wire correspondence and the realized finite endpoint enclosure."""
    proof, checked, identities, names, event = _render_moving_box_history_proof(
        source, request, adopted_digest=adopted_digest, attachments=attachments, binding=binding, ensemble=ensemble,
    )
    from scicert.packages import catalog, dynamics

    modules = [*grid_native.WIRE, grid_native.GEOMETRY, grid_native.MODULE, METHOD, SOURCE]
    helpers = [Path(module.__file__) for module in (
        grid_native, moving_box_history, moving_grid_transfer, multirate_coupling, catalog, dynamics,
    )]
    methods = [*METHODS, EVENT_METHOD] if event is not None else METHODS
    result = check_owned_source(
        installation, modules, methods, names, proof, proof_path,
        budget or Budget(Limits(seconds=installation.timeout)), helpers=[Path(__file__), *helpers],
    )
    return {
        "format": "scicert-native-moving-box-history/1",
        "source_sha256": raw_digest(source),
        "originals": identities,
        "kernel_checked": True,
        "scope": "finite recurrence on a fixed two-box strip with every original grid knot and crossing on the selected exchange partition",
        "binding": binding,
        "history": checked,
        **({"event": event} if event is not None else {}),
        "native": result,
        "continuum_correspondence_established": False,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
