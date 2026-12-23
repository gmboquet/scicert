"""Adopt and reconstruct one source-selected conservative mesh transfer."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.numerics.material_transfer import evaluate_material_transfer

from .compiler import validate_compilation
from .exact_wire import format_rational
from .modules import _expression_path
from .scientific_support import _coordinate, fields, label, need, unit
from .studies.archive_support import open_prediction_archive
from .types import unit_info


FORMAT = "scicert-scientific-material-transfer/1"
RECEIPT = "scicert-scientific-material-transfer-read/1"
_ROLES = ("donor", "receiver", "field")
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "forecast_receipts"}
_VOLUME = list(unit_info("m^3")[0])


def _pin(node):
    value = label(node)
    need(is_pin(value), "TRANSFER_ORIGINAL", "bind a content identity for the geometry or method warrant", node)
    return value


def _dataset(node, rows, role):
    path = _expression_path(node)
    selected = rows.get(path[0], {}) if path and len(path) == 1 else {}
    document = selected.get("source_contract")
    need(selected.get("category") == "dataset" and document is not None and selected["data_role"] == "issue",
         "TRANSFER_SOURCE", "select a version-bound issue-time transfer operand", node)
    source = Source.from_wire(document)
    need(role == "field" or source.kind == "configuration", "TRANSFER_SOURCE",
         "a mesh must be an original geometry configuration", node)
    return selected["identity"], source.original


def lower_mesh_transfer(node, rows, cutoff):
    spec = fields(node, {*_ROLES, "quantity", "topology", "geometry"})
    need(type(cutoff) is int, "TRANSFER_CLOCK", "a forecast-time mesh transfer needs an exact cutoff", node)
    inputs = {role: _dataset(spec[role], rows, role) for role in _ROLES}
    need(inputs["field"][1] not in {inputs[role][1] for role in ("donor", "receiver")}, "TRANSFER_SOURCE",
         "the donor field must be distinct from the mesh originals", node)
    quantity = fields(spec["quantity"], {"id", "unit", "representation"})
    kind = label(quantity["representation"])
    need(kind in {"intensive", "extensive"}, "TRANSFER_QUANTITY",
         "declare cell-volume mean intensity or cell-total inventory", quantity["representation"])
    chart = unit(quantity["unit"])
    topo = fields(spec["topology"], {"kind", "basis"}, {"receiver_epoch"})
    kind_topology = label(topo["kind"])
    need(kind_topology in {"remesh", "declared_topology_change", "tracked_motion"}
         and ("receiver_epoch" in topo) == (kind_topology == "tracked_motion"), "TRANSFER_TOPOLOGY",
         "declare a remesh, a topology change or tracked motion with its receiver epoch", topo["kind"])
    topology = {"kind": kind_topology, "basis": _pin(topo["basis"])}
    if "receiver_epoch" in topo:
        topology["receiver_epoch"] = _pin(topo["receiver_epoch"])
    geometry = fields(spec["geometry"], {"frame", "epoch", "overlap_volume_l1", "receiver_volume", "basis"})
    overlap, receiving = (_coordinate(geometry[key], _VOLUME) for key in ("overlap_volume_l1", "receiver_volume"))
    need(min(overlap, receiving) >= 0, "TRANSFER_GEOMETRY", "geometry errors must be nonnegative", spec["geometry"])
    return {"format": FORMAT, "status": "OPEN_CUSTODY", "cutoff_utc_s": cutoff,
            "inputs": {role: {"dataset": identity, "original": source} for role, (identity, source) in inputs.items()},
            "quantity": {"id": label(quantity["id"]), "representation": kind, "dimension": chart["dimension"],
                         "declared_unit": chart["expression"]},
            "topology": topology,
            "geometry": {"frame": _pin(geometry["frame"]), "epoch": _pin(geometry["epoch"]),
                         "overlap_volume_l1_si": format_rational(overlap), "receiver_volume_si": format_rational(receiving),
                         "basis": _pin(geometry["basis"])}}


def execute_mesh_transfer(source, artifact, *, custody=None, dependencies=()):
    checked = validate_compilation(source, artifact, dependencies)
    graph = checked["scientific"]
    rows = {row["identity"]: row for row in graph["nodes"]}
    study = rows[graph["study"]]
    prediction, = (edge["producer"] for edge in study["reference_sites"] if edge["field"] == "prediction")
    experiment = rows[prediction]
    want = experiment.get("mesh_transfer")
    require(type(want) is dict and want["format"] == FORMAT and want["status"] == "OPEN_CUSTODY",
            "SCI_RSI_TRANSFER_NOT_DECLARED")
    require({value["dataset"] for value in want["inputs"].values()} <= {edge["identity"] for edge in experiment["dependencies"]},
            "SCI_RSI_TRANSFER_ROSTER")
    statement = {"format": RECEIPT, "experiment": prediction, "compilation": checked["identity"],
                 "transfer_subject": raw_digest(canonical(want))}
    if custody is None:
        return {**statement, "status": "OPEN_CUSTODY"}
    require(type(custody) is dict and custody.keys() == _CUSTODY, "SCI_RSI_TRANSFER_CUSTODY")
    from .scientific_access import scientific_asset_reader

    reader = scientific_asset_reader(source, checked, dependencies=dependencies, phase="predict", root=prediction, **custody)
    originals, reads = [], {}
    for role in _ROLES:
        data = want["inputs"][role]
        key = data["dataset"]
        version = Source.from_wire(rows[key]["source_contract"])
        require(version.original == data["original"], "SCI_RSI_TRANSFER_ROSTER")
        if key not in reads:
            reads[key] = open_prediction_archive(reader, key, version, cutoff=want["cutoff_utc_s"])
        originals.append(reads[key])
    calculated = evaluate_material_transfer(*(item.raw for item in originals), quantity=want["quantity"],
                                            topology=want["topology"], geometry=want["geometry"])
    result = {**statement, "transfer": calculated, "input_readiness": [item.wire() for item in originals],
              "status": calculated["status"], "forecast_established": False}
    return {**result, "receipt_sha256": raw_digest(canonical(result))}
