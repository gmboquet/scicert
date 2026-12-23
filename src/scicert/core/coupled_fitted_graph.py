"""Bind a fitted coupled trajectory observable to its original study and typed projection."""
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require


def _quantity(spec, operator, request, budget, prefix):
    from ..language.v1 import answer_reference_profiles as profiles
    from ..packages.outer_interval_answers import OuterIntervalUnion
    from ..packages import CATALOG
    from ..packages.answer_outputs import AttainableBounds, Category, Enclosure, reference_endpoint

    require(type(spec) is dict and type(spec.get("output")) is str, prefix + "_QUANTITY")
    output = spec["output"]
    native_format, flags = profiles.check_requested(operator, output, request)
    descriptor = CATALOG.answer_outputs[operator][output]
    fields = {"output"}
    if getattr(descriptor, "time_datum_field", ""):
        fields.add("time_datum")
        window = request.get("window")
        require(type(window) is dict and spec.get("time_datum") == window.get("time_datum"), prefix + "_CLOCK")
    if isinstance(descriptor, Enclosure):
        fields.update(("unit", "bounds"))
        if descriptor.member_slot:
            fields.add(descriptor.member_slot)
            descriptor.selected_member(spec)
        require(spec.keys() == fields and type(spec["unit"]) is str and spec["unit"],
                prefix + "_QUANTITY")
        descriptor.check_request_unit(request, spec["unit"])
        value = spec["bounds"]
        if value is not None:
            require(type(value) is dict and value.keys() == {"lower", "upper"} and
                    reference_endpoint(value["lower"]) <= reference_endpoint(value["upper"]), prefix + "_BOUNDS")
    elif isinstance(descriptor, (AttainableBounds, OuterIntervalUnion)):
        fields.update(("unit", "intervals"))
        if isinstance(descriptor, AttainableBounds):
            fields.add("target_coordinate")
            require(spec.get("unit") == "canonical-state-coordinates" and type(spec.get("target_coordinate")) is dict,
                    prefix + "_QUANTITY")
        else:
            if descriptor.member_slot:
                fields.add(descriptor.member_slot)
                descriptor.selected_member(spec)
            descriptor.check_request_unit(request, spec.get("unit"))
        require(spec.keys() == fields, prefix + "_QUANTITY")
        value = spec["intervals"]
        if value is not None:
            require(type(value) is list, prefix + "_INTERVALS")
            previous = None
            for pair in value:
                budget.tick()
                require(type(pair) is list and len(pair) == 2, prefix + "_INTERVALS")
                lo, hi = map(reference_endpoint, pair)
                require(lo <= hi and (previous is None or previous < lo), prefix + "_INTERVALS")
                previous = hi
    else:
        require(isinstance(descriptor, Category), prefix + "_QUANTITY")
        fields.add("value")
        if descriptor.member_slot:
            fields.add(descriptor.member_slot)
            descriptor.selected_member(spec)
        require(spec.keys() == fields, prefix + "_QUANTITY")
        value = spec["value"]
        require(value is None or value in descriptor.available, prefix + "_QUANTITY")
    if value is not None:
        flags += profiles.assessable_flags(operator, output, request["format"])
    return descriptor, native_format, flags


def _project(descriptor, spec, finding, prefix):
    quantity = {"output": spec["output"]}
    if getattr(descriptor, "member_slot", ""):
        name = descriptor.selected_member(spec)
        roster, reports = finding.get(descriptor.roster_field), finding.get(descriptor.field)
        require(type(roster) is dict and name in roster and type(reports) is dict and name in reports,
                prefix + "_" + descriptor.member_slot.upper())
        quantity[descriptor.member_slot] = name
    if descriptor.kind in ("enclosure", "outer_interval_union", "exact_interval_union"):
        reference = descriptor.read(finding, slot=spec)
        if "diagnostic" in reference:
            d = reference["diagnostic"]
            raise VerificationError(d["code"], d["message"], d["path"])
        return {**quantity, **reference}
    if descriptor.kind == "interval_set":
        return {**quantity, "unit": finding["reported_interval_units"], "target_coordinate": finding["target_coordinate"],
                "intervals": descriptor.read(finding)}
    return {**quantity, "value": descriptor.read(finding, slot=spec)}


def shared_window(node, predecessor, dependency_id):
    """Compare the dated-fit and window authenticated by each node's independent replay."""
    reports = [record["native_receipt"]["finding"] for record in (node, predecessor)]
    quantities = [record["native_result"]["quantity"] for record in (node, predecessor)]
    fitted_outputs = {"fit_status", "world_fit_status", "conditioned_mean", "attainable_means", "passage_status",
                      "world_passage_status", "first_attainment_time", "world_first_attainment_time", "terminal_state",
                      "world_terminal_state", "terminal_state_regions", "world_terminal_state_regions"}
    require(all(q["output"] in fitted_outputs for q in quantities),
            "NATIVE_GRAPH_FITTED_WINDOW_UNCONDITIONED")
    world = quantities[0].get("world")
    require(world == quantities[1].get("world"), "NATIVE_GRAPH_FITTED_WINDOW_WORLD")
    fields = ("fit_request_sha256", "fit_finding_sha256", "model_digest", "physical_model", "target_id",
              "target_state", "target_coordinate", "steps", "window", "registered_worlds", "originals")
    first, second = reports
    require(all(first[k] == second[k] for k in fields), "NATIVE_GRAPH_FITTED_WINDOW_CONTEXT")
    return {"dependency_id": dependency_id, "from_node_id": node["node_id"], "to_node_id": predecessor["node_id"],
            "fit_request_sha256": first["fit_request_sha256"], "fit_finding_sha256": first["fit_finding_sha256"],
            "model_digest": first["model_digest"], "target_id": first["target_id"], "target_state": first["target_state"],
            "window": first["window"], "world": world}


def passage_dependency(response, passage, dependency_id):
    context = shared_window(response, passage, dependency_id)
    original = response["native_receipt"]["finding"]
    event = passage["native_result"]
    require(original["passage_request_sha256"] == event["request_sha256"]
            and original["passage_finding_sha256"] == event["finding_sha256"], "NATIVE_GRAPH_GUARDED_PASSAGE_BINDING")
    return {**context, "passage_request_sha256": event["request_sha256"], "passage_finding_sha256": event["finding_sha256"]}


def observation_dependency(observed, response, dependency_id):
    result = observed["native_receipt"]["finding"]
    parent = response["native_result"]
    quantity = observed["native_result"]["quantity"]
    world = quantity.get("world")
    require(world == parent["quantity"].get("world")
            and result["guarded_request_sha256"] == parent["request_sha256"]
            and result["guarded_finding_sha256"] == parent["finding_sha256"], "NATIVE_GRAPH_TERMINAL_OBSERVATION_BINDING")
    return {"dependency_id": dependency_id, "from_node_id": observed["node_id"], "to_node_id": response["node_id"],
            "observations_digest": result["observations_digest"], "guarded_request_sha256": parent["request_sha256"],
            "guarded_finding_sha256": parent["finding_sha256"], "world": world,
            **({"reading": quantity["reading"]} if "reading" in quantity else {})}


def replay(node, source, claim, attachments, installation, budget, *, operator, claim_format, prefix):
    from .native_evidence_graph import _checked_source_receipt, _digest, _posterior_inputs
    from ..evidence.dissipative_window_mean import fit_request
    from ..language.v1 import answer_reference_profiles as profiles
    from ..language.v1.answer_reference_native import _proof_file
    from ..language.v1.ast import LanguageError
    from ..language.v1.scientific import bind_source

    observed = operator in profiles.OBSERVED_OPERATORS
    guarded = observed or operator == profiles.GUARDED_RESPONSE
    lineage_fields = ("fit_request_sha256", "fit_finding_sha256")
    binding_fields = ("model_digest", "target_id")
    if guarded:
        lineage_fields += ("passage_request_sha256", "passage_finding_sha256")
    if observed:
        lineage_fields += ("guarded_request_sha256", "guarded_finding_sha256", "observations_digest")
        binding_fields += ("observations_digest",)
    adopted, request, evidence, modules = _posterior_inputs(
        node, claim, attachments, budget, claim_format=claim_format, code_prefix=prefix,
        extra_fields=(*lineage_fields, "quantity"))
    for field in lineage_fields:
        _digest(adopted[field], prefix + "_FIT")
    doc = decode(request, budget.limits)
    descriptor, native_format, flags = _quantity(adopted["quantity"], operator, doc, budget, prefix)
    driver, theorem = profiles.fitted_driver(native_format)
    fields = (*binding_fields, "steps", "window")
    if guarded or operator == profiles.THRESHOLD_PASSAGE:
        fields += ("guard",)
    if guarded:
        fields += ("response",)
    try:
        binding = bind_source(source, dependencies=modules).binding(adopted["binding"])
        require(binding.category == "inference" and binding.profile == operator
                and binding.language_source_sha256 == node["source_sha256"]
                and binding.module_lock_sha256 == adopted["module_lock_sha256"], prefix + "_SOURCE")
        require(all(doc.get(k) == binding.value[k] for k in binding_fields)
                and type(doc.get("steps")) is int and 1 <= doc["steps"] <= 4096, prefix + "_REQUEST")
        fit_pin = raw_digest(fit_request(binding.value, doc["steps"], budget))
        require(adopted["fit_request_sha256"] == fit_pin, prefix + "_FIT")
        code, audits, finding, lock = driver.render_study(binding, request, adopted["request_sha256"], evidence, budget)
        require(finding.get("status") == "OPEN" and "diagnostic" not in finding
                and finding.get("format") == profiles.result_format(operator, doc["format"])
                and all(finding.get(k) == doc[k] for k in fields)
                and finding["model_digest"] in evidence and finding["physical_model"] in evidence
                and finding.get("originals") == sorted(evidence) and finding.get("fit_request_sha256") == fit_pin,
                prefix + "_STUDY")
        if guarded:
            from ..evidence.coupled_guarded_response import passage_request
            require(finding["passage_request_sha256"] == raw_digest(passage_request(doc, budget)), prefix + "_PASSAGE")
        if observed:
            from ..evidence.coupled_guarded_observations import guarded_request
            require(finding["guarded_request_sha256"] == raw_digest(guarded_request(doc, budget))
                    and finding["observations_digest"] in evidence, prefix + "_OBSERVATIONS")
        result = {"format": claim_format, "binding": binding.name, "module_lock_sha256": lock,
                  "request_sha256": finding["request_sha256"], "finding_sha256": raw_digest(canonical(finding, budget.limits)),
                  **{key: finding[key] for key in lineage_fields},
                  "quantity": _project(descriptor, adopted["quantity"], finding, prefix)}
        require(canonical(result, budget.limits) == canonical(adopted, budget.limits), "NATIVE_GRAPH_CLAIM_BINDING")
        if guarded:
            from ..language.v1 import coupled_guarded_response_native as prefit
            from ..language.v1 import coupled_threshold_native as child
            original_theorems = {f"{prefit.NAMESPACE}.passageRequest", f"{child.NAMESPACE}.{child.ORIGINAL_THEOREM}"}
            if observed:
                original_theorems.update((f"{driver.NAMESPACE}.guardedRequest", f"{prefit.NAMESPACE}.{prefit.ORIGINAL_THEOREM}"))
        else:
            child = driver
            original_theorems = set()
        original_theorems.update((f"{driver.NAMESPACE}.{theorem}", f"{child.NAMESPACE}.fitRequest",
                                  f"{child.CHILD}.originalCoupledHistory"))
        require(original_theorems.issubset(audits), prefix + "_ORIGINAL_THEOREM")
        with _proof_file(installation) as path:
            receipt = driver.certify_rendered(
                source, binding=binding.name, adopted_digest=adopted["request_sha256"], installation=installation,
                proof_path=path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    except LanguageError as error:
        raise VerificationError(error.code, error.message, node["node_id"]) from error
    _checked_source_receipt(node, receipt, result, finding, lock, native_format, flags, code, audits, prefix + "_RECEIPT")
    if guarded:
        audits = receipt["native"]["input_audits"]
        driver.checked_prior_age_receipt(receipt, finding, audits)
        if observed:
            chains = driver.chain_claims(finding, audits)
            require(all(receipt.get(k) == v for k, v in chains.items()), prefix + "_CALIBRATIONS")
    return result, receipt
