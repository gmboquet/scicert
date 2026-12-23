"""Bind exact affine images of named closed faces and their boundary conditions."""

from ..core.codec import canonical, decode
from ..core.errors import require
from ..numerics.rational import rational
from .closed_context_originals import original_consumer_row
from .constructor_matrix_transports import _enclosure, replay_region_images, transport_geometry
from .geolean_handoff_common import LIMITS, fields
from .workload_measurement import _digest


WITNESS = "scicert-w38-boundary-transport-witness/1"
_CODE = "W38_CONSTRUCTOR_BOUNDARY_TRANSPORT"
_AXES = ("x", "y", "z")


def _face_box(face, box, budget):
    fixed_axis = _AXES.index(face["axis"])
    coordinate = rational(face["coordinate"], budget.limits.input_integer_bits)
    region = list(box)
    region[fixed_axis] = (coordinate, coordinate)
    return region


def _faces(source, destination, geometry, budget):
    source_box, destination_box, forward, reverse = geometry
    require(source["condition"] == destination["condition"], _CODE + "_CONDITION")
    candidates = {
        index: (face, _face_box(face, destination_box, budget))
        for index, face in enumerate(destination["faces"])
    }
    bindings, proofs = [], []
    for face in source["faces"]:
        budget.tick()
        face_box = _face_box(face, source_box, budget)
        image = _enclosure(face_box, forward, budget)
        matching = [index for index, (_, candidate) in candidates.items()
                    if image == candidate and _enclosure(candidate, reverse, budget) == face_box]
        require(len(matching) == 1, _CODE + "_FACE")
        other, other_box = candidates.pop(matching[0])
        bindings.append({"source": face, "destination": other})
        proofs.append((face_box, other_box))
    require(not candidates, _CODE + "_FACE_COVERAGE")
    return {"source_region": source["region"], "destination_region": destination["region"],
            "condition": source["condition"], "faces": bindings}, proofs


def _region_pairs(raw, transport, domain_transport, source, destination, geometry, budget):
    roles = ("format", "boundary_witness", "domain_witness", "source_layout", "destination_layout", "regions")
    witness = fields(decode(raw, LIMITS), roles, _CODE + "_WITNESS")
    expected = {"format": WITNESS, "boundary_witness": transport["witness"]["boundary"],
                "domain_witness": domain_transport["map"]["domain_witness"],
                "source_layout": source["request"], "destination_layout": destination["request"]}
    require(raw == canonical(witness, LIMITS) and all(witness[key] == value for key, value in expected.items()),
            _CODE + "_WITNESS")
    targets = {item["region"]: item for item in destination["regions"]}
    pairs = witness["regions"]
    require(type(pairs) is list and len(pairs) == len(source["regions"]) == len(targets), _CODE + "_REGIONS")
    bindings, proofs = [], []
    for pair, incoming in zip(pairs, source["regions"], strict=True):
        fields(pair, ("source", "destination"), _CODE + "_REGION")
        name = pair["destination"]
        require(pair["source"] == incoming["region"] and type(name) is str and name in targets, _CODE + "_REGION")
        binding, proof = _faces(incoming, targets.pop(name), geometry, budget)
        bindings.append(binding)
        proofs.append(proof)
    return bindings, proofs


def bind_boundary_transports(selections, *, contexts, rows, layouts, transports, read, installation, budget, blocked):
    """Join the original declaration to same-context layout and transport proofs."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    by_layout = {(item["context"], item["request"]): item for item in layouts}
    by_transport = {(item["context"], item["transport"]["identifier"]): item for item in transports}
    indexed = {pin: {} for pin in contexts}
    for item in rows:
        indexed[item["context"]][item["identifier"]] = item
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "transport", "domain_transport", "source_layout", "destination_layout", "witness"),
               _CODE + "_SELECTION")
        context, pin = selected["context"], selected["witness"]
        require(_digest(context) and context in contexts and _digest(pin), _CODE + "_SELECTION")
        declaration, view = original_consumer_row(contexts[context], indexed[context], selected["transport"],
                                                   "transport", budget, code=_CODE + "_DECLARATION")
        key = (context, declaration["identifier"])
        require(key not in bound, _CODE + "_DUPLICATE")
        domain_id = selected["domain_transport"]
        source_pin, destination_pin = selected["source_layout"], selected["destination_layout"]
        require(type(domain_id) is str and (context, domain_id) in by_transport
                and all(map(_digest, (source_pin, destination_pin)))
                and (context, source_pin) in by_layout and (context, destination_pin) in by_layout, _CODE + "_INPUTS")
        domain_transport = by_transport[context, domain_id]
        source, destination = (by_layout[context, request] for request in (source_pin, destination_pin))
        require(source["boundary"]["identifier"] == view["source_declaration"]
                and destination["boundary"]["identifier"] == view["destination"]
                and source["domain"] == domain_transport["source"] and destination["domain"] == domain_transport["destination"],
                _CODE + "_CONTEXT")
        roles = view["witness"]
        require("boundary" in roles and roles.get("domain") == domain_transport["map"]["domain_witness"]
                and ("frame" not in roles or roles["frame"] == domain_transport["map"]["frame_witness"]), _CODE + "_ROLES")
        geometry = transport_geometry(domain_transport, budget)
        raw = read(pin, LIMITS.bytes)
        bindings, face_groups = _region_pairs(raw, view, domain_transport, source, destination, geometry, budget)
        consumed = {"boundary", "domain", "frame"}
        result = {"context": context, "transport": declaration, "domain_transport": domain_transport["transport"],
                  "source_layout": source_pin, "destination_layout": destination_pin, "witness_sha256": pin,
                  "domain_witness_sha256": domain_transport["witness_sha256"],
                  "regions": bindings, "remaining_roles": sorted(roles.keys() - consumed),
                  "field_trace_and_flux_established": False}
        if installation is not None:
            native = replay_region_images(domain_transport, geometry, read=read, installation=installation,
                                          budget=budget, blocked=blocked, face_groups=face_groups)
            native["upstream_proofs"] = {role: item["native"]["proof_object_sha256"] for role, item in (
                ("source_layout", source), ("destination_layout", destination), ("domain_transport", domain_transport),
            )}
            result["native"] = native
        bound[key] = result
    return [item for _, item in sorted(bound.items())]
