"""Join original variational endpoints to the checked transport of every role."""

from ..core.codec import digest
from ..core.errors import require
from ..core.source_correspondence import decode_request
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import fields
from .workload_measurement import _digest


_CODE = "W38_CONSTRUCTOR_VARIATIONAL_TRANSPORT"
_ROLES = ("frame", "domain", "law", "boundary")


def _record(context, rows, identifier, kind, read, budget):
    identity, value = original_consumer_row(context, rows, identifier, kind, budget, code=_CODE + "_DECLARATION")
    source_raw, request_raw = (read(identity[role], budget.limits.bytes) for role in ("source", "request"))
    request = decode_request(request_raw, source_digest=identity["source"], limits=budget.limits)
    record = {**identity, "requested_target": request.target,
              "source_bytes": len(source_raw), "request_bytes": len(request_raw), "assumptions": list(request.assumptions)}
    return record, value


def _endpoint(selected, name, context, rows, read, budget):
    selection = fields(selected, ("target", "qoi"), _CODE + "_ENDPOINT")

    def record(identifier, kind):
        return _record(context, rows, identifier, kind, read, budget)

    model, _ = record(name, "model")
    payload = context.declarations[name].payload
    space, space_view = record(payload["space"], "space")
    require(space_view["boundary"] == payload["boundary"], _CODE + "_SPACE_BOUNDARY")
    role_names = {"frame": space_view["frame"], "domain": space_view["domain"],
                  "law": payload["law"], "boundary": payload["boundary"]}
    roles = {kind: record(identifier, kind)[0] for kind, identifier in role_names.items()}
    target, target_view = record(selection["target"], "target")
    qoi, qoi_view = record(selection["qoi"], "qoi")
    require(target_view["model"] == name and qoi_view["model"] == name
            and qoi_view["target"] == target["identifier"] and qoi_view["functional"] == "state-integral/v1"
            and qoi_view.get("dimension") == target_view["dimension"]
            and qoi_view["values"]["of"] == target_view["values"], _CODE + "_TARGET")
    return {
        "model": model, "space": space, **roles, "target": target, "qoi": qoi,
        "target_binding": context.bind_model_target(target["identifier"]),
        "mode": target_view["mode"], "output_unit": context.declarations[target["identifier"]].payload["output_unit"],
        "space_unit": space_view["dimension"], "functional": qoi_view["functional"],
    }


def _role_binding(kind, verified, incoming, outgoing, expected, context, budget):
    declaration = verified["transport"]
    value = context.consumer_view(declaration["identifier"], "transport")["denotation"]
    require(value["source_declaration"] == incoming["identifier"]
            and value["destination"] == outgoing["identifier"]
            and value["witness"].get(kind) == expected, _CODE + "_ROLE", kind)
    stable = {name: entry for name, entry in verified.items() if name != "native"}
    return {"role": kind, "name": expected, "source": incoming["source"], "destination": outgoing["source"],
            "transport": declaration, "witness_sha256": verified["witness_sha256"],
            "checked_scope_sha256": digest(stable, budget.limits)}


def _roles(selected, source, destination, view, context, checked, budget):
    actual = fields(selected, ("domain", "boundary", "law"), _CODE + "_ROLES")
    verified = {}
    for kind, name in actual.items():
        require(type(name) is str and (context.identity, name) in checked[kind], _CODE + "_ROLE", kind)
        verified[kind] = checked[kind][context.identity, name]
    domain, boundary, law = (verified[kind] for kind in ("domain", "boundary", "law"))
    require(boundary["domain_transport"] == domain["transport"] and law["scope"] == "law", _CODE + "_ROLE_COMPOSITION")
    witnesses = view["witness"]
    require(witnesses.get("dimension") == "equal" and set(_ROLES) <= witnesses.keys(), _CODE + "_WITNESSES")
    require(domain["source_frames"][-1]["source"] == source["frame"]["source"]
            and domain["destination_frames"][-1]["source"] == destination["frame"]["source"]
            and domain["map"]["frame_witness"] == witnesses["frame"], _CODE + "_FRAME")
    bindings = {kind: _role_binding(kind, verified[kind], source[kind], destination[kind], witnesses[kind],
                                    context, budget) for kind in ("domain", "law", "boundary")}
    bindings["frame"] = {**bindings["domain"], "role": "frame", "name": witnesses["frame"],
                         "source": source["frame"]["source"], "destination": destination["frame"]["source"]}
    return bindings


def bind_variational_transports(selections, *, contexts, rows, domain, boundary, law, read, budget):
    """Prepare only original linear-output targets with all four role witnesses joined."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    indexed = {pin: {} for pin in contexts}
    for row in rows:
        indexed[row["context"]][row["identifier"]] = row
    checked = {kind: {(item["context"], item["transport"]["identifier"]): item for item in entries}
               for kind, entries in (("domain", domain), ("boundary", boundary), ("law", law))}
    bindings = {}
    for entry in selections:
        budget.tick()
        selected = fields(entry, ("context", "transport", "source", "destination", "roles"), _CODE + "_SELECTION")
        pin = selected["context"]
        require(_digest(pin) and pin in contexts, _CODE + "_CONTEXT")
        context, group = contexts[pin], indexed[pin]
        transport, view = _record(context, group, selected["transport"], "transport", read, budget)
        key = (pin, transport["identifier"])
        require(key not in bindings, _CODE + "_DUPLICATE")
        source = _endpoint(selected["source"], view["source_declaration"], context, group, read, budget)
        destination = _endpoint(selected["destination"], view["destination"], context, group, read, budget)
        require(source["mode"] == destination["mode"] and source["output_unit"] == destination["output_unit"]
                and source["space_unit"] == destination["space_unit"], _CODE + "_MODE_UNIT")
        roles = _roles(selected["roles"], source, destination, view, context, checked, budget)
        bindings[key] = {
            "context": pin, "transport": transport, "source": source, "destination": destination, "roles": roles,
            "formal_intake": "GEOLEAN-IN-W38-A03", "whole_space_transport_established": False,
            "remaining_premises": [
                "Interpret the original models and original integral QoIs on the actual variational problems.",
                "Supply the continuous linear state equivalence and exact form and load transport.",
                "Bind each selected role check to that same state map.",
                "Prove the output correspondence, injectivity on the original image, and both declared target modes.",
            ],
        }
    return [binding for _, binding in sorted(bindings.items())]
