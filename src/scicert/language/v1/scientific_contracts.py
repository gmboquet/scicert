"""Ports, forecasts and validation interfaces for the scientific dependency graph."""

from .ast import export
from .compiler import digest
from .modules import _expression_path
from .questions import semantic_tree
from .scientific_boundary import boundary_contract
from .scientific_cad import lower_geometry
from .scientific_layering import lower_layering, region_space
from .scientific_sensor import lower_sensor
from .scientific_support import elements, equal_support, fields, frame, label, need, space, support, time, transform, uncertainty, unit


def _members(node):
    """Read a record's keys while allowing the operation to own its schema."""
    if node.kind != "record_value":
        return {}
    options = {}
    for row in node["members"]:
        name = row["name"]
        need(name not in options, "FIELD", f"repeated field {name}", row)
        options[name] = row["value"]
    return options


def model_port_contracts(props, members, initializers, *, block, ordinary, links, origins):
    frame_value = frame(props["frame"])
    clock = time(props["time"])
    domain = props["domain"]
    domain_fields = _members(domain)
    footprint = domain_fields.get("space")
    domain_space = space(footprint, frame_value) if footprint is not None else {
        "id": digest(semantic_tree(domain)), "kind": "nominal",
    }
    scope = support(frame_value, domain_space, clock)
    geometry = lower_layering(domain_fields["layers"], scope) if "layers" in domain_fields else None
    inventory = domain_fields.get("inventory")
    if inventory is not None:
        need("faces" not in domain_fields and geometry is None, "LUMPED_INVENTORY_SUPPORT",
             "a lumped inventory uses separately declared integrated exterior rates", inventory)
    ports = {member["name"]: member for member in members if member["kind"] == "model_variable"}
    overrides, override_sites = {}, {}
    if "port_supports" in props:
        for item in elements(props["port_supports"]):
            binding = fields(item, {"port", "time"}, {"space", "region"})
            need(len(binding.keys() & {"space", "region"}) == 1, "SUPPORT",
                 "declare a nominal or indexed space or select one material region", item)
            target = _expression_path(binding["port"])
            need(target and len(target) == 1 and target[0] in ports and target[0] not in overrides,
                 "REFERENCE", "select one model port exactly once", binding["port"])
            port_clock = time(binding["time"])
            if "region" in binding:
                need("faces" not in domain_fields or ports[target[0]]["role"] != "state",
                     "LAYER_BOUNDARY", "an exterior face schedule requires a domain-wide opening state", binding["region"])
                port_space = region_space(binding["region"], geometry, port_clock, binding["time"])
            else:
                port_space = space(binding["space"], frame_value)
            overrides[target[0]] = support(frame_value, port_space, port_clock)
            override_sites[target[0]] = binding["port"]
    for name, port in ports.items():
        port["support"] = overrides.get(name, scope)
    if "boundary_transitions" in props:
        need("faces" in domain_fields, "BOUNDARY_TRANSITION",
             "state dispositions require declared rectangular boundary faces", props["boundary_transitions"])
    ranges = None
    if "parameter_ranges" in props:
        from .scientific_parameters import parameter_contracts

        ranges = parameter_contracts(props["parameter_ranges"], ports, scope, initializers,
                                     ordinary=ordinary, origins=origins)
    from .scientific_component_bindings import bind_components

    bind_components(block, members, ordinary, links, origins, ranges or {})
    boundary = (boundary_contract(props, domain_fields["faces"], scope, ports, ranges)
                if "faces" in domain_fields else None)
    scheduled = {row["port_name"]: (face, row) for face in boundary["faces"] for row in face["conditions"]} if boundary else {}
    for name, port in ports.items():
        if name in scheduled:
            if name in override_sites:
                need(False, "BOUNDARY_PORT", "a face schedule supplies the exact port support", override_sites[name])
            face, condition = scheduled[name]
            footprint = {"id": face["face"], "kind": "face", "domain": domain_space, "axis": face["axis"],
                         "side": face["side"], "outward_native_sign": face["outward_native_sign"]}
            port["support"] = support(frame_value, footprint, clock)
            if condition["kind"] == "interface":
                port["boundary_interface"] = {
                    "opening_outward_flux_si": condition["segments"][0]["opening_outward_flux_si"],
                    "at": condition["segments"][0]["at"],
                }
            else:
                port["producer"] = "boundary_schedule"
                if face.get("treatment") == "characteristic_schedule":
                    port["boundary_activation"] = [
                        {"time": segment["time"], "activation": segment.get("activation", "active")}
                        for segment in condition["segments"]
                    ]
        contract = {"format": "scicert-scientific-port/1", "name": name, "role": port["role"],
                    "type": port["type"], "unit": port["unit"], "support": port["support"]}
        if "boundary_activation" in port:
            contract["boundary_activation"] = port["boundary_activation"]
        if geometry is not None:
            contract["geometry"] = geometry["identity"]
        if "boundary_interface" in port:
            contract["interface_opening_outward_flux_si"] = port["boundary_interface"]["opening_outward_flux_si"]
        if ranges is not None and name in ranges:
            parameter = ranges[name]
            contract["parameter_range"] = {key: parameter[key] for key in
                                           ("admissible_si", "spatial_status", "value_status")}
            if "value_si" in parameter:
                contract["parameter_range"]["value_si"] = parameter["value_si"]
            if "configuration" in parameter:
                contract["parameter_range"]["configuration_sha256"] = parameter["configuration"]["identity"]
            if "schedule" in parameter:
                contract["parameter_range"]["schedule"] = [{key: row[key] for key in ("time", "value_si")}
                                                           for row in parameter["schedule"]]
        port["contract_identity"] = digest(contract)
    result = {"space_time": scope, "ports": list(ports.values())}
    if geometry is not None:
        result["geometry"] = geometry
    if inventory is not None:
        from .scientific_lumped_inventory import lower as lower_inventory

        result["inventory_domain"] = lower_inventory(inventory, scope, ports, props)
    if ranges is not None:
        result["parameter_contracts"] = [{**row, "port": ports[name]["contract_identity"]}
                                         for name, row in ranges.items()]
    if boundary is not None:
        for face in boundary["faces"]:
            for row in face["conditions"]:
                row["port"] = ports[row["port_name"]]["contract_identity"]
        result["boundary_contract"] = boundary
    from .scientific_conservation import lower_conservation

    if "assumptions" in props:
        from .scientific_model_assumptions import lower_model_assumptions

        result["assumption_contracts"] = lower_model_assumptions(props["assumptions"], scope, ports, members)
    laws = lower_conservation(props["conserves"], result)
    if laws:
        from .scientific_law_tangents import lower as law_variations

        result["conservation"] = laws
        result["variations"] = law_variations(block, result, ordinary, origins)
    return result


def dataset_contract(props):
    frame_value, clock = frame(props["frame"]), time(props["time"])
    layout = _members(props["layout"])
    measured = None
    if layout.keys() & {"unit", "space", "sampling"}:
        need({"unit", "space"} <= layout.keys(), "FIELD", "a measured layout needs unit and space", props["layout"])
        measured = {"unit": unit(layout["unit"]), "support": support(frame_value, space(layout["space"], frame_value), clock)}
        if "sampling" in layout:
            from .scientific_observation_comparison import lower_sampling

            measured["sampling"] = lower_sampling(layout["sampling"], clock)
    result = {"frame": frame_value, "time": clock, "measurement": measured,
              "uncertainty": uncertainty(props["uncertainty"])}
    if "shared_calibration" in layout:
        from .scientific_observation_comparison import lower_shared_calibration

        result["shared_calibration"] = lower_shared_calibration(layout["shared_calibration"], measured, result["uncertainty"])
    if "geometry" in layout:
        need(measured is None, "CAD_SUPPORT", "a geometry original has a separate measured layout", props["layout"])
        result["geometry"] = lower_geometry(layout["geometry"], frame_value, clock)
    return result


def observation_contract(props, rows, *, checker, ordinary, origins):
    select = _expression_path(props["target"])
    producer = rows[select[0]]
    model = producer.get("model")
    source_port = None
    if model is not None and len(select) == 2:
        source_port = next((port for port in model["ports"] if port["name"] == select[1]), None)
        need(source_port is not None, "REFERENCE", "an observation must identify a model value", props["target"])
    origin = source_port["support"] if source_port is not None else (model["space_time"] if model else None)
    frame_value = frame(props["frame"]) if "frame" in props else (origin["frame"] if origin else None)
    clock = time(props["clock"])
    region = _members(props["footprint"]).get("region")
    if region is not None:
        fields(props["footprint"], {"region"})
        need(model is not None and frame_value == origin["frame"], "LAYER_SUPPORT",
             "a material-region footprint uses its target model frame", props["footprint"])
        footprint = region_space(region, model.get("geometry"), clock, props["clock"])
    else:
        footprint = space(props["footprint"], frame_value)
    operator = _members(props["operator"])
    measured = None
    if operator.keys() & {"unit", "method", "sampling", "correspondence"}:
        from .scientific_conserved_outlet import METHOD as CONSERVED_OUTLET
        from .scientific_source_observation import METHOD as SOURCE_RESPONSE

        method = label(operator["method"]) if "method" in operator else None
        source_response = method == SOURCE_RESPONSE
        conserved_outlet = method == CONSERVED_OUTLET
        operands = {"function", "reading", "input_domain"} if source_response else set()
        if conserved_outlet:
            operands = {"sampling", "correspondence"}
        spec = fields(props["operator"], {"unit", "method", *operands},
                      () if source_response or conserved_outlet else {"sampling"})
        measured = {"unit": unit(spec["unit"]), "support": support(frame_value, footprint, clock),
                    "method": label(spec["method"])}
        if "sampling" in spec:
            from .scientific_observation_comparison import lower_sampling, require_model_coverage

            need(measured["method"] in {"identity", "temporal_kernel", CONSERVED_OUTLET}, "OBSERVATION_SAMPLING",
                 "select a typed temporal kernel or a conserved outlet", spec["sampling"])
            measured["sampling"] = lower_sampling(spec["sampling"], clock)
            if measured["method"] in {"temporal_kernel", CONSERVED_OUTLET}:
                require_model_coverage(source_port, measured, spec["sampling"], conserved_outlet=conserved_outlet)
            else:
                need(measured["sampling"]["kind"] == "point", "OBSERVATION_SAMPLING",
                     "an identity observation cannot introduce a time average", spec["sampling"])
        elif measured["method"] == "temporal_kernel":
            need(False, "OBSERVATION_SAMPLING", "a temporal kernel requires explicit sampling", props["operator"])
        if measured["method"] == "identity":
            need(source_port is not None and source_port["unit"] is not None, "TYPE",
                 "the identity observation requires a typed model port", props["target"])
            need(source_port["unit"]["dimension"] == measured["unit"]["dimension"]
                 and source_port["unit"]["scale"] == measured["unit"]["scale"],
                 "UNIT", "the identity observation cannot convert units", spec["unit"])
            equal_support(origin, measured["support"], props["footprint"],
                          "the identity observation cannot change space or time support")
    errors = uncertainty(props["error"])
    record = {"measurement": measured, "footprint": footprint, "time": clock,
              "source_contract": source_port["contract_identity"] if source_port is not None else None,
              "error": errors}
    if measured is not None and conserved_outlet:
        from .scientific_conserved_outlet import lower_outlet

        record["outlet_map"] = lower_outlet(spec["correspondence"], rows, producer, source_port, measured)
    if measured is not None and source_response:
        from .scientific_source_observation import lower_source_observation

        measured["sampling"] = {"kind": "point"}
        record["source_response"] = lower_source_observation(props["operator"], props, rows, measured, source_port, errors,
                                                             checker=checker, ordinary=ordinary, origins=origins)
    if measured is not None and measured["method"] == "calibrated_sensor":
        from .scientific_observation_comparison import sensor_sampling

        record["instrument"] = lower_sensor(props, rows, measured, source_port, errors)
        measured["sampling"] = sensor_sampling(record["instrument"])
    return record


def _input_binding(item, participants, rows):
    binding = fields(item, {"port", "source"}, {"transform"})
    path = _expression_path(binding["port"])
    need(path and len(path) == 2 and path[0] in participants, "REFERENCE",
         "a forcing binding must name an input port on this system", binding["port"])
    model, port_name = path
    selected = next((row for row in rows[model]["model"]["ports"] if row["name"] == port_name), None)
    need(selected is not None and selected["role"] == "input", "REFERENCE",
         "the selected forcing port is not an external input", binding["port"])
    need(selected.get("producer") != "boundary_schedule", "BOUNDARY_PORT",
         "a source-declared boundary schedule already supplies this input", binding["port"])
    need("boundary_interface" not in selected, "BOUNDARY_INTERFACE_PORT",
         "an interface input must be routed from a face output in a coupled model", binding["port"])
    ref = _expression_path(binding["source"])
    need(ref and len(ref) == 1 and ref[0] in rows and rows[ref[0]]["category"] == "dataset", "REFERENCE",
         "bind each forcing port to a declared dataset", binding["source"])
    source = rows[ref[0]]
    measured = source["dataset"]["measurement"]
    chart = selected["unit"]
    mapping = binding.get("transform")
    if measured is None or chart is None:
        need(mapping is None, "SUPPORT", "a forcing transform needs typed supports at both endpoints", item)
        status = "OPEN_SUPPORT"
    elif mapping is not None:
        mapping = transform(mapping, ref[0], ".".join(path), measured["support"], selected["support"], measured["unit"], chart)
        status = "OPEN_ADOPTION"
    else:
        supplied = measured["unit"]
        need(supplied["dimension"] == chart["dimension"] and supplied["scale"] == chart["scale"], "UNIT",
             "forcing unit conversions must be explicit", binding["source"])
        equal_support(measured["support"], selected["support"], binding["source"],
                      "forcing support must match its port or name a transform")
        status = "DECLARED_COMMON_SUPPORT"
    return path, {"port": selected["contract_identity"], "dataset": source["identity"],
                  "mapping": mapping, "status": status, "at": export(item.span)}


def experiment_contract(props, rows, declarations):
    system = _expression_path(props["system"])[0]
    method = _expression_path(props["method"])[0]
    need(rows[method]["method"]["system"] == rows[system]["identity"], "METHOD",
         "the numerical method must be declared against this exact system", props["method"])
    solve = rows[system].get("solve")
    participants = set(solve["models"]) if solve else {system}
    driven = {tuple(interface["into"]) for interface in solve["interfaces"]} if solve else set()
    attached, untyped = {}, []
    for item in elements(props["inputs"]):
        if item.kind != "record_value":
            path = _expression_path(item)
            need(path and len(path) == 1 and path[0] in rows and rows[path[0]]["category"] == "dataset", "REFERENCE",
                 "select a nominal dataset or bind a typed source to an input port", item)
            untyped.append(rows[path[0]]["identity"])
            continue
        port, contract = _input_binding(item, participants, rows)
        need(port not in attached and port not in driven, "FLUX",
             "a forcing port already has a producer in this system", item)
        attached[port] = contract
    unresolved = [
        port["contract_identity"]
        for model in sorted(participants)
        for port in rows[model]["model"]["ports"]
        if port["role"] == "input" and (model, port["name"]) not in attached
        and (model, port["name"]) not in driven
        and port.get("producer") != "boundary_schedule" and port["term"]["fields"].get("value") is None
    ]
    for value in elements(props["observables"]):
        operator = _expression_path(value)[0]
        target = _expression_path(declarations[operator]["target"])[0]
        need(target in participants | {system}, "REFERENCE",
             "the selected observation targets a different physical system", value)
    result = {"system": rows[system]["identity"], "method": rows[method]["identity"],
              "inputs": list(attached.values()), "untyped_data": untyped, "unresolved_ports": unresolved}
    geometries = [
        {"model": rows[name]["identity"], "geometry": rows[name]["model"]["geometry"],
         "status": "OPEN_GEOMETRY_METHOD_APPLICABILITY"}
        for name in sorted(participants) if "geometry" in rows[name]["model"]
    ]
    if geometries:
        result["domain_geometries"] = geometries
    if "boundary_admissibility" in rows[method]["method"]:
        result["boundary_admissibility"] = rows[method]["method"]["boundary_admissibility"]
    if "conservation_admissibility" in rows[method]["method"]:
        result["conservation_admissibility"] = rows[method]["method"]["conservation_admissibility"]
    result["method_work"] = rows[method]["method"]["work"]
    if "selection" in rows[method]["method"]:
        result["method_selection"] = rows[method]["method"]["selection"]
    if "spatial" in rows[method]["method"]:
        result["spatial"] = rows[method]["method"]["spatial"]
    if "temporal" in rows[method]["method"]:
        result["temporal"] = rows[method]["method"]["temporal"]
    if "numerical_work" in rows[method]["method"]:
        result["numerical_work"] = rows[method]["method"]["numerical_work"]
    if "coupling_admissibility" in rows[method]["method"]:
        result["coupling_admissibility"] = rows[method]["method"]["coupling_admissibility"]
    if solve is not None:
        open_interfaces = solve.get("open_boundary_interfaces", [])
    else:
        open_interfaces = [{"model": system, "port": port["name"], "contract": port["contract_identity"],
                            "status": "OPEN_INTERFACE_BINDING"}
                           for port in rows[system]["model"]["ports"] if "boundary_interface" in port]
    if open_interfaces:
        result["open_boundary_interfaces"] = open_interfaces
    return result


def validation_contract(props, rows, declarations):
    ref = _expression_path(props["reference"])[0]
    prediction = _expression_path(props["prediction"])[0]
    chosen = _expression_path(props["operator"])
    declared = declarations[prediction]["observables"]["items"]
    need(chosen in {_expression_path(item) for item in declared}, "SUPPORT",
         "validation must use an operator declared by the prediction", props["operator"])
    observed = rows[chosen[0]]["observation"]
    observation = observed["measurement"]
    reference = rows[ref]["dataset"]
    measurement = reference["measurement"]
    status = "OPEN_SUPPORT"
    mapping = props.get("transform")
    if observation is not None and measurement is not None:
        if mapping is not None:
            mapping = transform(mapping, ref, chosen[0], measurement["support"], observation["support"],
                                measurement["unit"], observation["unit"])
            status = "OPEN_ADOPTION"
        else:
            a, b = observation["unit"], measurement["unit"]
            need(a["dimension"] == b["dimension"] and a["scale"] == b["scale"], "UNIT",
                 "reference unit conversions must be explicit", props["reference"])
            equal_support(measurement["support"], observation["support"], props["reference"],
                          "reference and prediction need the same observation support or an explicit transform")
            status = "DECLARED_COMMON_SUPPORT"
    elif mapping is not None:
        need(False, "SUPPORT", "a transform needs declared source and destination supports", mapping)
    result = {"status": status, "prediction": rows[prediction]["identity"],
              "reference": rows[ref]["identity"], "operator": rows[chosen[0]]["identity"], "map": mapping,
              "at": export(props["operator"].span)}
    from .scientific_observation_comparison import lower_observation_comparison

    matched = lower_observation_comparison(observed, reference, props["reference"], support_status=status)
    result["observable"] = matched
    if "instrument" in observed:
        result["metrology"] = matched["metrology"]
    return result
