"""Prepare a portable graph from one recorded signed field validation."""

from pathlib import Path
from tempfile import TemporaryDirectory

from ..core import coupled_posterior_graph, native_evidence_graph as graph, signed_validation_graph as signed
from ..core.budget import Budget
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..core.store import ContentStore
from . import planned_reading_validation as planned, source_validation, stratigraphic_validation as dates
from .database import audit_chain
from .forecast_register import ForecastRegister, _audit_disclosures, _pin

SIGNED_NODE = "signed-validation"
FIT_NODE = "fitted-posterior"


def _copy_rows(source, target, table, fields, select, budget):
    parameters = ",".join("?" for _ in fields.split(","))
    insert = f"INSERT INTO {table} ({fields}) VALUES ({parameters})"
    for row in source.execute(select):
        budget.tick()
        target.execute(insert, row)


def _snapshot(register, path, issue_id, receipt_id, checkpoint, budget):
    portable = ForecastRegister(path)
    with register.read_transaction() as source, portable.transaction() as target:
        head = audit_chain(source)["head"]
        require(head == checkpoint, "FORECAST_REPLAY_AUDIT_ANCHOR")
        source_validation._check_disclosure_index(source)
        position = source.execute("SELECT seq FROM audit WHERE digest=?", (head,)).fetchone()[0]
        disclosures = _audit_disclosures(source, position)
        require(disclosures["legacy"] == 0 and disclosures["audit_bound"] == disclosures["checkpoint_bound"],
                "FORECAST_REPLAY_CHECKPOINT_DISCLOSURES")

        row = source.execute("SELECT declaration FROM forecast_issues WHERE issue_id=?", (issue_id,)).fetchone()
        require(row is not None and raw_digest(row[0]) == issue_id, "FORECAST_ISSUE_UNKNOWN")
        issue_bytes = row[0]
        document = decode(issue_bytes)
        require(type(document) is dict and type(document.get("format")) is str, "FORECAST_ARCHIVE_ISSUE")
        profile = signed.validation_profile(document["format"], "FORECAST_ARCHIVE_ISSUE")
        issue, plan = profile.read_issue(issue_bytes)

        selected = source.execute("SELECT request FROM forecast_releases WHERE issue_id=?", (issue_id,)).fetchone()
        require(selected is not None, "FORECAST_REPLAY_RELEASE_NOT_RECORDED")
        selected = selected[0]
        validation_event = source_validation._recorded_event(
            source, profile.name + "_validation", issue_id, {"issue": issue_id, "result": receipt_id})
        require(validation_event <= position, "FORECAST_REPLAY_AUDIT_ANCHOR")

        prediction = decode(profile.get(source, issue_id, issue["prediction"]))
        release = profile.release(profile.get(source, issue_id, selected), issue_id)
        acquisition = release["native_acquisition"]
        material_ids = {issue["prediction"], selected, acquisition, receipt_id,
                        *prediction["originals"], *release["upstream"]}
        originals = {pin: profile.get(source, issue_id, pin) for pin in sorted(material_ids)}
        outcome = decode(originals[receipt_id])
        require(type(outcome) is dict and outcome.get("format") == profile.result_format
                and outcome.get("issue") == issue_id and outcome.get("release") == selected
                and outcome.get("acquisition") == acquisition and outcome.get("registered_fit") == prediction["fit"],
                "FORECAST_ARCHIVE_RECEIPT")

        # Other studies supply disclosure history. Their original observations,
        # forecasts and model attachments stay in their original registers.
        fields = ("issue_id,study,declaration,issued_at,feature_envelope,feature_body,feature_signature,"
                  "forecast_envelope,forecast_body,forecast_signature")
        _copy_rows(source, target, "forecast_issues", fields, f"""
            SELECT {fields} FROM forecast_issues
            WHERE issue_id IN (SELECT issue_id FROM forecast_releases)
            ORDER BY issue_id
        """, budget)
        for table, fields in (
            ("forecast_releases", "issue_id,request,envelope,body,signature,recorded_at"),
            ("forecast_disclosures", "issue_id,actor,public_key,seq,original_ids"),
        ):
            _copy_rows(source, target, table, fields, f"SELECT {fields} FROM {table} ORDER BY issue_id", budget)

        target.execute("""CREATE TABLE audit (
            seq INTEGER PRIMARY KEY, previous TEXT, kind TEXT NOT NULL,
            payload BLOB NOT NULL, digest TEXT NOT NULL UNIQUE)""")
        _copy_rows(source, target, "audit", "seq,previous,kind,payload,digest",
                   "SELECT seq,previous,kind,payload,digest FROM audit ORDER BY seq", budget)
        profile.schema(target)
        for pin, raw in originals.items():
            budget.tick()
            profile.save(target, issue_id, pin, raw)
        table = profile.name + "_issue_keys"
        keys = source.execute(f"SELECT keys FROM {table} WHERE issue_id=?", (issue_id,)).fetchone()
        require(keys is not None, profile.error("ISSUE_CUSTODY"))
        target.execute(f"INSERT INTO {table}(issue_id,keys) VALUES (?,?)", (issue_id, keys[0]))
    frozen = {pin: originals[pin] for pin in prediction["originals"]}
    return issue_bytes, plan, outcome, frozen, prediction


def _node(node_id, profile, source, claim, attachments, environment, *, dependencies=(), selected=True):
    return {"node_id": node_id, "profile": profile, "required": True, "selected": selected,
            "backend": {"identity": graph.BACKEND, "environment_sha256": environment},
            "source_sha256": raw_digest(source), "claim_sha256": raw_digest(claim),
            "attachments": [{"kind": role, "digest": raw_digest(raw)} for role, raw in sorted(attachments.items())],
            "dependencies": list(dependencies)}


def archive_validation(register, store, issue_id, receipt_id, *, checkpoint, environment, budget=None):
    """Publish only the bytes needed to replay one recorded validation and any fitted node."""
    require(isinstance(register, ForecastRegister) and isinstance(store, ContentStore), "FORECAST_ARCHIVE_INPUT")
    require(all(_pin(pin) for pin in (issue_id, receipt_id, checkpoint, environment)), "FORECAST_ARCHIVE_IDENTITY")
    budget = budget or Budget()
    with TemporaryDirectory(prefix="scicert-validation-archive-") as directory:
        path = Path(directory) / "recorder.sqlite"
        source, plan, outcome, frozen, prediction = _snapshot(register, path, issue_id, receipt_id, checkpoint, budget)
        with path.open("rb") as stream:
            recorder = stream.read(graph.MAX_ATTACHMENT_BYTES + 1)
        require(len(recorder) <= graph.MAX_ATTACHMENT_BYTES, "NATIVE_GRAPH_ATTACHMENT_CAPACITY")

    nodes, material, dependencies = [], {}, []
    is_planned = plan["format"] == planned.FORMAT
    is_dated_posterior = plan["format"] in dates._PROFILES and dates._operator(plan) == dates.POSTERIOR_OPERATOR
    if is_planned or is_dated_posterior:
        if is_planned:
            root, request, modules, binding, fit = planned.fitted_study(plan, frozen, budget=budget)
            lock = binding.module_lock_sha256
            require(lock == prediction["module_lock_sha256"], "FORECAST_ARCHIVE_FIT")
            profile, claim_format = coupled_posterior_graph.PROFILE, coupled_posterior_graph.CLAIM
            projection = {"quantity": signed.planned_quantity(fit)}
        else:
            root, request = frozen[plan["source"]], frozen[plan["request"]]
            model = dates._source_binding(root, plan["binding"], dates.POSTERIOR_OPERATOR)
            fit = dates.posterior.evaluate_source(model, frozen, request, budget=budget)
            modules, lock, projection = {}, None, {}
            profile, claim_format = graph.STRATIGRAPHIC_PROFILE, graph.STRATIGRAPHIC_CLAIM
        require(digest(fit) == outcome["registered_fit"], "FORECAST_ARCHIVE_FIT")
        fit_claim = canonical({"format": claim_format, "binding": plan["binding"], "request_sha256": plan["request"],
                               "module_lock_sha256": lock, "finding_sha256": raw_digest(canonical(fit, budget.limits)),
                               **projection}, budget.limits)
        attachments = {"request": request, **{"module:" + pin: raw for pin, raw in modules.items()},
                       **{"evidence:" + pin: frozen[pin] for pin in fit["originals"]}}
        fitted = _node(FIT_NODE, profile, root, fit_claim, attachments, environment, selected=False)
        nodes.append(fitted)
        material[FIT_NODE] = (root, fit_claim, attachments)
        link = "signed-planned-reading-uses-registered-coupled-fit" if is_planned else "signed-validation-uses-registered-fit"
        dependencies.append({"dependency_id": link, "node_id": FIT_NODE,
                             "source_sha256": fitted["source_sha256"], "claim_sha256": fitted["claim_sha256"],
                             "attachments_sha256": graph._attachments_identity(fitted, budget)})

    claim = canonical({"format": signed.CLAIM, "validation_receipt": receipt_id, "registered_fit": outcome["registered_fit"],
                       "release": outcome["release"], "acquisition": outcome["acquisition"],
                       "fit_node": FIT_NODE if dependencies else None}, budget.limits)
    attachments = {"recorder": recorder}
    nodes.append(_node(SIGNED_NODE, signed.PROFILE, source, claim, attachments, environment, dependencies=dependencies))
    material[SIGNED_NODE] = (source, claim, attachments)
    prefix = "planned-reading-validation:" if is_planned else "field-validation:"
    packet = canonical({"format": graph.FORMAT, "graph_id": prefix + receipt_id, "nodes": nodes}, budget.limits)

    # Use the verifier's ingress limits before publishing any attachment.
    _, reviewed, _ = graph._inventory(packet, budget)
    graph._byte_inputs({node: row[0] for node, row in material.items()}, reviewed, budget, "source")
    graph._byte_inputs({node: row[1] for node, row in material.items()}, reviewed, budget, "claim")
    graph._node_attachments({node: {raw_digest(raw): raw for raw in row[2].values()} for node, row in material.items()},
                            reviewed)
    for source, claim, attachments in material.values():
        for raw in (source, claim, *attachments.values()):
            budget.tick()
            store.put_attachment(raw)
    return packet
