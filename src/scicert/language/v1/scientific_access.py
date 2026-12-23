"""Select phase readers from a classified scientific graph and host custody."""

from dataclasses import dataclass

from scicert.campaign.input_custody import InputInventory
from scicert.campaign.scientific_provenance import Source, authenticate, eligibility, is_pin
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import require_independent_reviewer, verify_attestation
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import validate_compilation
from .parser import parse
from .scientific_forecast_vintages import VintageReader, admit_vintages, edition_identity, editions, vintage_statement
from .scientific_study_graph import FORMAT, selected_study
from .scientific_splits import split_access
from .scientific_source_observation import ARCHIVE_FORMAT as SOURCE_OBSERVATION


_PHASES = {
    "predict": {"training": "predict", "calibration": "predict", "selection": "predict", "issue": "predict"},
    "development": {"development": "develop"},
    "score": {"validation": "validate", "confirmation": "confirm"},
}
_ADOPTION = "scicert-scientific-input-adoption/1"
_COMMITMENT = "scicert-scientific-prediction-commitment/1"


def _signed(statement, pair, signer, purpose, trust, now, max_age):
    envelope, attachments = pair
    require(type(envelope) is dict and envelope.get("signer_id") == signer, "SCI_RSI_CUSTODY_SIGNER")
    subject = raw_digest(canonical(statement))
    body = verify_attestation(envelope, attachments, trust.issuers, subject=subject, purpose=purpose,
                              evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories)
    require(body == statement and raw_digest(canonical(envelope)) not in trust.withdrawn | trust.advisories,
            "SCI_RSI_CUSTODY_SIGNED_SUBJECT")
    return envelope["issued_at"]


def _closure(nodes, root):
    visited, pending = set(), [root]
    while pending:
        key = pending.pop()
        if key in visited:
            continue
        visited.add(key)
        pending.extend(edge["identity"] for edge in nodes[key]["dependencies"])
    return visited


def _selected(graph, phase, root_id, slots, inventory):
    require(phase in _PHASES and type(inventory) is InputInventory and type(slots) is dict,
            "SCI_RSI_INPUT_SELECTION")
    nodes = {row["identity"]: row for row in graph["nodes"]}
    require(root_id in _closure(nodes, graph["study"]), "SCI_RSI_INPUT_ROOT")
    root = nodes[root_id]
    root_kind = "experiment" if phase == "predict" else "validation"
    require(root["category"] == root_kind, "SCI_RSI_INPUT_ROOT")
    if phase != "predict":
        expected = "development" if phase == "development" else "held"
        require(root["comparison"]["phase"] == expected, "SCI_RSI_ROLE")

    if phase == "predict":
        selected = {key: nodes[key] for key in _closure(nodes, root_id) if nodes[key]["category"] == "dataset"}
    elif phase == "score" and "score_archive" in root:
        archive = root["score_archive"]
        require(inventory.comparison == root_id, "SCI_RSI_SCORE_COMPARISON")
        selected = {key: nodes[key] for key in archive["dependencies"]}
    else:
        # Forecast, calibrations and controls were committed on the other
        # side of the boundary. Only the reference has a score-side reader.
        key = root["comparison"]["reference"]
        selected = {key: nodes[key]}

    require(set(slots) == selected.keys() and len(set(slots.values())) == len(slots), "SCI_RSI_INPUT_ROSTER")
    permitted = _PHASES[phase]
    declarations = {}
    for key, row in selected.items():
        asset = inventory.requirement(slots[key])
        role = row["data_role"]
        require(row["category"] == "dataset" and role in permitted
                and set(row["effective_roles"]) <= permitted.keys()
                and (asset.role, asset.use) == (role, permitted[role]), "SCI_RSI_ROLE")
        if phase == "score" and "score_archive" not in root:
            require(inventory.statement(slots[key])["asset"]["status"] == "sealed", "SCI_RSI_ROLE")
        declarations[key] = {"role": role, "slot": slots[key], "selection": inventory.selection(slots[key])}
    return root, declarations, nodes


def adoption_statement(compilation, root, phase, inventory, selected, *, split=None, exposure_head=None):
    """Exact public subject. The host signs it outside the author environment."""
    body = {"format": _ADOPTION, "compilation": compilation, "root": root, "phase": phase,
            "input_plan": inventory.identity, "selected_inputs": raw_digest(canonical(selected))}
    if split is not None:
        require(is_pin(exposure_head), "SCI_RSI_SPLIT_EXPOSURE_HEAD")
        body.update(split=split, exposure_head=exposure_head)
    return body


def prediction_commitment(compilation, root, candidate, forecast, recorded_at):
    """Bind exact original prediction bytes before the held reader can open."""
    return {"format": _COMMITMENT, "compilation": compilation, "prediction": root,
            "candidate": candidate, "forecast": forecast, "recorded_at": recorded_at}


def _bound_source(row, file, inventory, *, original_error):
    source = Source.from_wire(row["source_contract"])
    statement = inventory.statement(file["slot"])
    asset, selected = statement["asset"], statement["requirement"]
    require((source.original, source.family, source.version, source.provider, source.consumer) ==
            (asset["original"], asset["group"], asset["version"], asset["provider"], selected["consumer"])
            and set(source.ancestors) == set(asset["ancestors"]), original_error)
    return source, asset


def _forecast_proof(row, file, proof, *, inventory, cutoff, held_lineage, trust, now, max_age):
    require("source_contract" in row, "SCI_RSI_CUTOFF_OPEN", "missing typed source chronology")
    source, asset = _bound_source(row, file, inventory, original_error="SCI_RSI_FORECAST_ORIGINAL")
    require(type(proof) is dict and set(proof) == {"clocks", "observer", "origin", "receipt", "attachments"},
            "SCI_RSI_FORECAST_RECEIPT")
    observer = proof["observer"]
    require(type(observer) is str and observer in trust.issuers, "SCI_RSI_CUSTODY_SIGNER")
    require_independent_reviewer(trust.issuers, observer, inventory._proposer, asset["producer"])
    provenance = authenticate(source, proof["clocks"], scope=file["selection"], trust=trust, now=now, max_age=max_age,
                              **{key: value for key, value in proof.items() if key != "clocks"})
    readiness = eligibility(provenance, cutoff=cutoff, phase="predict", held_lineage=held_lineage)
    require(readiness["status"] == "AVAILABLE", "SCI_RSI_FORECAST_" + readiness["status"],
            ", ".join(readiness["reasons"]))
    return {**provenance.wire(), "evidence": list(provenance.evidence), "source": source.identity}


@dataclass(frozen=True)
class _ScoreArchiveReader:
    read: object
    exposure: object
    projection: object
    panel_authority: object = None

    def __call__(self):
        return self.read()


def scientific_asset_reader(source, artifact, *, dependencies=(), phase, root, slots, inventory,
                            access, adopter, adoption, author, commitment=None,
                            candidate_bytes=None, prediction_bytes=None, forecast_receipts=None, vintage_snapshot=None,
                            decision_exposure=None, projection_authority=None):
    """Make a reader limited to one adopted graph phase and exact original slots.

    Typed held archives receive their complete original roster in one no-argument
    operation. Hosts can supply an independently approved grouped roster as
    access["grouped_bundle"] when the selected score needs multiple custody
    groups. Ordinary phases accept one adopted dataset identity per call.
    """
    require(type(source) is bytes and selected_study(parse(source)) is not None, "SCI_RSI_PROFILE")
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    require(graph["format"] == FORMAT, "SCI_RSI_PROFILE")
    node, files, nodes = _selected(graph, phase, root, slots, inventory)
    score_archive = phase == "score" and "score_archive" in node
    decision_score = score_archive and "decision_score" in node["score_archive"]
    require(decision_score == (decision_exposure is not None), "SCI_RSI_EXPOSURE_SCOPE")
    checked_panels = score_archive and "authority" in node["score_archive"].get("prediction_projection", {})
    require(checked_panels == (projection_authority is not None), "SCI_RSI_COMPARTMENT_PANEL_AUTHORITY_SCOPE")
    exposure, projection, panel_authority = None, None, None
    decision_basis = frozenset()
    split, lineage = split_access(graph, phase, files)
    local = dict(access)
    group_request = local.pop("grouped_bundle", None)
    groups, group_approval = None, None
    if group_request is not None:
        require(score_archive and type(group_request) is dict and group_request.keys() == {"groups", "approval"},
                "SCI_RSI_GROUPED_SCORE_SCOPE")
        statement = inventory.sealed_grouped_bundle_statement(
            group_request["groups"], expected_head=local["expected_head"])
        groups = {name: tuple(members) for name, members in statement["groups"].items()}
        roster = {slot for members in groups.values() for slot in members}
        require(roster == {file["slot"] for file in files.values()} and len(roster) == len(files),
                "SCI_RSI_GROUPED_SCORE_ROSTER")
        group_approval = group_request["approval"]
    require(not ({"split_lineage", "split_evidence"} & local.keys()), "SCI_RSI_SPLIT_ACCESS_OVERRIDE")
    if split is not None:
        require(phase == "predict" or inventory.comparison == root, "SCI_RSI_SPLIT_COMPARISON")
        for key in lineage:
            _bound_source(nodes[key], files[key], inventory, original_error="SCI_RSI_SPLIT_ORIGINAL")
    trust, max_age = local["trust"], local["max_age"]
    clock = local["clock"]
    require(type(trust) is TrustSnapshot and callable(clock), "SCI_RSI_CUSTODY_TRUST")
    now = clock()
    require(trust.fresh(now, max_age) and author == inventory._proposer and adopter == inventory._evaluator
            and author in trust.issuers and adopter in trust.issuers, "SCI_RSI_CUSTODY_TRUST")
    require_independent_reviewer(trust.issuers, adopter, author)
    selection = adoption_statement(compiled["identity"], root, phase, inventory, files,
                                   split=split, exposure_head=local["expected_head"] if split is not None else None)
    adopted_at = _signed(selection, adoption, adopter, "review", trust, now, max_age)
    split_evidence = None if split is None else frozenset({local["expected_head"], *split["policy_originals"]})

    request = node.get("archive", {})
    compartment = node.get("experiment", {}).get("compartment", {}) if phase == "predict" else {}
    optional_compartment = {period[key]["node"]: "SCI_RSI_FORECAST_COMPARTMENT_RECEIPT_OPEN"
                            for period in compartment.get("slabs", ()) for key in ("forcing", "review")}
    if "threshold" in compartment:
        optional_compartment[compartment["threshold"]["node"]] = "SCI_RSI_FORECAST_COMPARTMENT_RECEIPT_OPEN"
    continuous = compartment.get("continuous_warrant", {}).get("node")
    if continuous is not None:
        optional_compartment[continuous] = "SCI_RSI_FORECAST_COMPARTMENT_CONTINUOUS_OPEN"
    outlet = compartment.get("measurement", {}).get("outlet_map", {}).get("binding", {}).get("node")
    if outlet is not None:
        optional_compartment[outlet] = "SCI_RSI_FORECAST_COMPARTMENT_OUTLET_OPEN"
    versioned = phase == "predict" and "revision_policy" in request
    source_observation = phase == "predict" and request.get("format") == SOURCE_OBSERVATION
    require(versioned == (vintage_snapshot is not None), "SCI_RSI_FORECAST_VINTAGE_SCOPE")
    active, choices, vintage_basis = set(files), (), frozenset()
    antecedent_open = {}

    def check_forecast(key, checked_at):
        cut = node["availability"]["cutoff_utc_s"]
        require(type(cut) is int and local["cutoff"] == cut, "SCI_RSI_CUTOFF_OPEN")
        held_lineage = frozenset().union(*(Source.from_wire(row["source_contract"]).lineage for row in nodes.values()
                                         if row.get("data_role") in {"validation", "confirmation"}
                                         and "source_contract" in row))
        proof = forecast_receipts[key]
        try:
            result = _forecast_proof(nodes[key], files[key], proof, inventory=inventory,
                                     cutoff=cut, held_lineage=held_lineage, trust=trust, now=checked_at, max_age=max_age)
        except VerificationError as error:
            if key not in (continuous, outlet) or error.code not in {"SCI_RSI_FORECAST_EXCLUDED_ROLE",
                                                                     "SCIENTIFIC_PROVENANCE_WITHDRAWN",
                                                                     "WITHDRAWN_ATTESTATION"}:
                raise
            raise VerificationError(optional_compartment[key], error.code) from error
        if versioned or compartment:
            require(proof["receipt"]["issued_at"] <= cut, "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT")
        elif source_observation:
            require(proof["receipt"]["issued_at"] <= cut, "SCI_RSI_SOURCE_OBSERVATION_RETROSPECTIVE_RECEIPT")
        return result

    def check_snapshot(at):
        require(_signed(snapshot, (envelope, attachments), adopter, "review", trust, at, max_age)
                == snapshot["cutoff_utc_s"], "SCI_RSI_FORECAST_VINTAGE_SNAPSHOT_TIME")

    if phase == "predict":
        require(commitment is candidate_bytes is prediction_bytes is None, "SCI_RSI_INPUT_PHASE")
        require(type(forecast_receipts) is dict, "SCI_RSI_FORECAST_RECEIPT_ROSTER")
        require(type(node["availability"]["cutoff_utc_s"]) is int
                and node["availability"]["cutoff_utc_s"] == local["cutoff"], "SCI_RSI_CUTOFF_OPEN")
        if versioned:
            require(type(vintage_snapshot) is dict and set(vintage_snapshot) == {"states", "envelope", "attachments"},
                    "SCI_RSI_FORECAST_VINTAGE_SCOPE")
            envelope, attachments = vintage_snapshot["envelope"], vintage_snapshot["attachments"]
            snapshot = vintage_statement(compiled["identity"], root, request, inventory=inventory,
                                         selected=files, states=vintage_snapshot["states"])
            alternatives = {edition_identity(item): (item["message"], item["index"]) for item in editions(request)}
            producers = {author}
            for key in {key for pair in alternatives.values() for key in pair}:
                producers.add(Source.from_wire(nodes[key]["source_contract"]).provider)
                producer = inventory.statement(files[key]["slot"])["asset"]["producer"]
                if producer is not None:
                    producers.add(producer)
            require_independent_reviewer(trust.issuers, adopter, *producers)
            check_snapshot(now)
            vintage_basis = frozenset({raw_digest(canonical(envelope)), envelope["subject"],
                                       envelope["payload"]["sha256"], envelope["signature"]["sha256"]})
            def check_permission_and_readiness(key):
                check_forecast(key, now)
                inventory._authorize(files[key]["slot"], trust=trust, now=now, max_age=max_age, cutoff=local["cutoff"],
                                     signatures=local["signatures"], attachments=local["attachments"])

            from .scientific_forecast_opening import ANTECEDENT_FORMAT

            opening = request.get("opening_state", {})
            partial_open = dict(optional_compartment)
            if opening.get("format") == ANTECEDENT_FORMAT:
                partial_open.update({key: "SCI_RSI_FORECAST_ANTECEDENT_RECEIPT_OPEN" for key in opening["datasets"]})
            active, choices = admit_vintages(
                request, snapshot["edition_states"], alternatives, files, inventory,
                forecast_receipts, check_permission_and_readiness, partial_open=partial_open,
                on_open=antecedent_open.__setitem__,
            )
        elif optional_compartment:
            from .scientific_forecast_vintages import admit_fixed_inputs

            require(optional_compartment.keys() <= files.keys()
                    and files.keys() - optional_compartment.keys() <= forecast_receipts.keys() <= files.keys(),
                    "SCI_RSI_FORECAST_RECEIPT_ROSTER")
            active = admit_fixed_inputs(files, files, optional_compartment, inventory, forecast_receipts,
                                       lambda key: check_forecast(key, now), on_open=antecedent_open.__setitem__)
        else:
            require(set(forecast_receipts) == files.keys(), "SCI_RSI_FORECAST_RECEIPT_ROSTER")
            for key in files:
                check_forecast(key, now)
    elif phase == "score":
        require(forecast_receipts is None, "SCI_RSI_INPUT_PHASE")
        require(commitment is not None and candidate_bytes == source and type(candidate_bytes) is bytes
                and type(prediction_bytes) is bytes and bool(prediction_bytes), "SCI_RSI_UNCOMMITTED_FORECAST")
        require(type(commitment) is dict and set(commitment) == {"envelope", "attachments", "time", "signer"}
                and type(commitment["time"]) is int, "SCI_RSI_UNCOMMITTED_FORECAST")
        registered = node["comparison"]["prediction"]
        custodian = commitment["signer"]
        if score_archive:
            assets = []
            for key, file in files.items():
                status = inventory.statement(file["slot"])["asset"]["status"]
                require(status not in {"unknown", "unavailable", "requested", "restricted"}, "CUSTODY_" + status.upper())
                require(status == "sealed", "SCI_RSI_ROLE")
                _, asset = _bound_source(nodes[key], file, inventory, original_error="SCI_RSI_SCORE_ORIGINAL")
                assets.append(asset)
        else:
            assets = [inventory.statement(next(iter(files.values()))["slot"])["asset"]]
        require(custodian in trust.issuers and all(custodian == asset["custodian"] for asset in assets),
                "SCI_RSI_CUSTODY_SIGNER")
        require_independent_reviewer(trust.issuers, custodian, author, adopter)
        expected = prediction_commitment(compiled["identity"], registered, raw_digest(candidate_bytes),
                                         raw_digest(prediction_bytes), commitment["time"])
        signed_at = _signed(expected, (commitment["envelope"], commitment["attachments"]),
                            custodian, "protocol-commitment", trust, now, max_age)
        release_times = [asset["not_before"] for asset in assets]
        require(adopted_at <= signed_at == commitment["time"]
                and all(type(stamp) is int and signed_at < stamp <= now for stamp in release_times),
                "SCI_RSI_SCORE_CHRONOLOGY")
        if decision_score or checked_panels:
            from .scientific_prediction_projection import load_projection_pair, projection_scope
            from .scientific_score_archive_contract import CAMELS, NATIVE_UNIT

            archive = node["score_archive"]
            mean = archive["adapter"] == CAMELS
            scope = projection_scope(compiled, node, archive, mean=mean)
            projection = load_projection_pair(prediction_bytes, scope)
        if checked_panels:
            from .scientific_compartment_panel_authority import recheck_panel_pair

            outlet_requirement = node["comparison"]["observable"].get("forecast_support_correspondence", {})
            panel_authority = recheck_panel_pair(
                projection, projection_authority, sealed_at=signed_at, trust=trust, now=now, max_age=max_age,
                journal=local["journal"], required_candidate_outlet=outlet_requirement.get("identity"),
            )
            held_lineage = {item for asset in assets for item in
                            (asset["original"], asset["normalized"], asset["group"], *asset["ancestors"])}
            require(panel_authority.basis.isdisjoint(held_lineage),
                    "SCI_RSI_COMPARTMENT_PANEL_AUTHORITY_HELD_LINEAGE")
        if decision_score:
            from .scientific_forecast_exposure import authenticate_exposure, policy_statement

            reference = archive["reference"]
            policy = policy_statement(graph, node, archive, nodes, mean=mean, unit=NATIVE_UNIT)
            exposure = authenticate_exposure(policy, projection, decision_exposure, reference=reference,
                                               inputs={"access": local, "inventory": inventory, "slots": slots,
                                                       "author": author, "adopter": adopter, "commitment": commitment})
            decision_basis = frozenset({exposure.identity, *filter(is_pin, exposure.basis),
                                        projection.identity, projection.baseline.identity, projection.candidate.identity,
                                        *projection.baseline.lineage, *projection.candidate.lineage})
    else:
        require(commitment is candidate_bytes is prediction_bytes is forecast_receipts is None, "SCI_RSI_INPUT_PHASE")

    def check_access(checked_at):
        require(trust.fresh(checked_at, max_age) and checked_at >= now, "SCI_RSI_CUSTODY_TRUST")
        require(_signed(selection, adoption, adopter, "review", trust, checked_at, max_age) == adopted_at,
                "SCI_RSI_INPUT_CHANGED")
        if phase == "score":
            require(_signed(expected, (commitment["envelope"], commitment["attachments"]),
                            custodian, "protocol-commitment", trust, checked_at, max_age) == signed_at,
                    "SCI_RSI_INPUT_CHANGED")
        if panel_authority is not None:
            panel_authority.check(trust, checked_at, max_age, local["journal"])
        if versioned:
            check_snapshot(checked_at)

    def read_score_archive():
        check_access(clock())
        require(all(inventory.selection(file["slot"]) == file["selection"] for file in files.values()),
                "SCI_RSI_INPUT_CHANGED")
        scope = {} if split is None else {"split_lineage": frozenset().union(*lineage.values()),
                                          "split_evidence": split_evidence}
        if exposure is not None:
            exposure.check_age(clock(), max_age)
            scope["split_evidence"] = (split_evidence or frozenset()) | decision_basis
        if panel_authority is not None:
            scope["split_evidence"] = (scope.get("split_evidence") or frozenset()) | panel_authority.reservation_pins
        if groups is None:
            originals = inventory.open_sealed_bundle(tuple(file["slot"] for file in files.values()), **local, **scope)
        else:
            originals = inventory.open_sealed_grouped_bundle(groups, approval=group_approval, **local, **scope)
        after = clock()
        check_access(after)
        if exposure is not None:
            exposure.check_age(after, max_age)
        reports = {}
        for key, file in files.items():
            raw, receipt = originals[file["slot"]]
            reports[key] = raw, {**receipt, "compilation": compiled["identity"], "node": key, "phase": phase}
        return reports

    if score_archive:
        if exposure is None and panel_authority is None:
            return read_score_archive
        return _ScoreArchiveReader(read_score_archive, exposure, projection, panel_authority)

    def read(dataset_identity):
        require(dataset_identity not in antecedent_open,
                antecedent_open.get(dataset_identity, "SCI_RSI_INPUT_NOT_ADOPTED"))
        require(dataset_identity in active, "SCI_RSI_INPUT_NOT_ADOPTED")
        chosen = files[dataset_identity]
        checked_at = clock()
        check_access(checked_at)
        require(inventory.selection(chosen["slot"]) == chosen["selection"], "SCI_RSI_INPUT_CHANGED")
        readiness = check_forecast(dataset_identity, checked_at) if phase == "predict" else None
        scope = {} if split is None else {"split_lineage": lineage.get(dataset_identity),
                                          "split_evidence": split_evidence}
        if vintage_basis:
            scope["split_evidence"] = (split_evidence or frozenset()) | vintage_basis
        raw, receipt = inventory.open(chosen["slot"], **local, **scope)
        local["expected_head"] = receipt["access_head"]
        report = {**receipt, "compilation": compiled["identity"], "node": dataset_identity, "phase": phase}
        if readiness is not None:
            report["forecast_readiness"] = readiness
        return raw, report

    return VintageReader(read, choices, raw_digest(canonical(snapshot))) if versioned else read
