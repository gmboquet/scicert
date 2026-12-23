"""Multi-owner adoption of a finite scientific training study before managed access.

Measured protocol /2 enumerates released records and their signed CSV selections.
Its intake basis fixes feature order, target column and unit, and the unit of the
maximum absolute error. The numeric threshold uses that unit, including scale.
Multiple cells from one acquisition share a family and contribute no independent
sampling claim. The generation and released datasets must cover the exact roster.
"""
from types import MappingProxyType

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.profile_registry import ProfileRegistry
from ..evidence.attestations import verify_attestation
from ..numerics.rational import format_q, rational
from ..policy import observed_training as observed, routed_interval_training as routed
from ..policy.training_import import validate_training_record
from . import calibrated_fit, interval_step, scientific_transfer, sealed_observations
from .database import append_event, audit_chain
from .generation_manifest import verify_generation
from .lineage import TrainingLineage, _attestation_identities, _digest, _identity, _stored_attestation

FORMAT = "scicert-scientific-training-protocol/1"
MEASURED_FORMAT = "scicert-scientific-training-protocol/2"
ROLES = ("domain", "data", "model")
_MATERIALS = ("generation_manifest", "request", "reward_contract", "checkpoint", "trainer_artifact",
              "reference_harness", "observation_model", "validation_protocol", "science_basis")
_FIELDS = {"format", "campaign", "generation", "trainer", "target", "data_origin", "datasets",
           "fit_families", "holdouts", "profiles", "compute", "criteria", *_MATERIALS}


def _interval_learning(d, files, reward):
    """Only the signed robust trainer descriptor opts this numerical study into checked updates."""
    if d["data_origin"] != "synthetic" or reward["required_profile"] != routed.PROFILE:
        return False
    from .measured_fit import WIRE_LIMITS, canonical_doc
    raw = files[d["trainer_artifact"]]
    try:
        document = decode(raw, WIRE_LIMITS)
    except VerificationError:
        return False
    if type(document) is not dict or document.get("format") != interval_step.TRAINER:
        return False
    descriptor = canonical_doc(raw, ("config",), interval_step.TRAINER)
    _digest(descriptor["config"], "INTERVAL_FIT_ADOPTED_OBJECTIVE")
    return True


def _parse(raw):
    require(type(raw) is bytes, "SCIENTIFIC_PROTOCOL_BYTES")
    d = decode(raw)
    require(type(d) is dict and d.get("format") in (FORMAT, MEASURED_FORMAT),
            "SCIENTIFIC_PROTOCOL_FIELDS")
    fields = _FIELDS | ({"measured_rows"} if d["format"] == MEASURED_FORMAT else set())
    if d["format"] == MEASURED_FORMAT and "fit_calibration_materials" in d:
        fields.add("fit_calibration_materials")
        pins = d["fit_calibration_materials"]
        require(type(pins) is list and 0 < len(pins) <= 256 and all(type(p) is str for p in pins)
                and pins == sorted(set(pins)), "CALIBRATED_FIT_MATERIALS")
        for pin in pins:
            _digest(pin, "CALIBRATED_FIT_MATERIALS")
    if "evaluation_custody" in d:
        fields.add("evaluation_custody")
        custody = d["evaluation_custody"]
        require(type(custody) is dict and set(custody) == {"mode", "observations"}
                and custody["mode"] == sealed_observations.MODE and type(custody["observations"]) is dict
                and custody["observations"], "SCIENTIFIC_PROTOCOL_EVALUATION_CUSTODY")
        identities = set()
        for source, content in custody["observations"].items():
            _digest(source, "SCIENTIFIC_PROTOCOL_EVALUATION_CUSTODY")
            if content is not None:
                _digest(content, "SCIENTIFIC_PROTOCOL_EVALUATION_CUSTODY")
            require((content or source) not in identities, "SCIENTIFIC_PROTOCOL_DUPLICATE_EVALUATION_CONTENT")
            identities.add(content or source)
    if "transfer_design" in d:
        fields.add("transfer_design")
        require("promotion_roster" in d, "TRANSFER_CASE_COVERAGE")
    require(set(d) in (fields, fields | {"promotion_roster"}), "SCIENTIFIC_PROTOCOL_FIELDS")
    if d["format"] == MEASURED_FORMAT:
        require(d["data_origin"] == "owner-attested-measurements", "SCIENTIFIC_PROTOCOL_ORIGIN")
        rows = d["measured_rows"]
        require(type(rows) is list and 0 < len(rows) <= 128, "SCIENTIFIC_PROTOCOL_MEASURED_ROWS")
        cells, records, requests = set(), set(), set()
        for row in rows:
            keys = ("record", "request", "reward_contract", "measurement_origin", "source", "family")
            require(type(row) is dict and set(row) == {*keys, "locator"}, "SCIENTIFIC_PROTOCOL_MEASURED_ROWS")
            for k in keys:
                _digest(row[k], "SCIENTIFIC_PROTOCOL_MEASURED_ROWS")
            locator = row["locator"]
            require(type(locator) is dict and set(locator) == {"column", "value"} and
                    all(type(v) is str and v.strip() for v in locator.values()), "SCIENTIFIC_PROTOCOL_MEASURED_ROWS")
            cell = (row["source"], locator["column"], locator["value"])
            require(cell not in cells and row["record"] not in records and row["request"] not in requests,
                    "SCIENTIFIC_PROTOCOL_DUPLICATE_MEASUREMENT")
            cells.add(cell)
            records.add(row["record"])
            requests.add(row["request"])
        require(all(d[k] == rows[0][k] for k in ("request", "reward_contract")), "SCIENTIFIC_PROTOCOL_ROSTER_ANCHOR")
    if "promotion_roster" in d:
        roster = d["promotion_roster"]
        require(type(roster) is list and 0 < len(roster) <= 256, "SCIENTIFIC_PROTOCOL_PROMOTION_ROSTER")
        cases, families, members = set(), set(), set()
        for row in roster:
            require(type(row) is dict and set(row) == {"case_id", "family", "source", "members"}
                    and type(row["case_id"]) is str and row["case_id"].strip() and row["case_id"] not in cases
                    and type(row["members"]) is list and 0 < len(row["members"]) <= 256,
                    "SCIENTIFIC_PROTOCOL_PROMOTION_ROSTER")
            for item in (row["family"], row["source"], *row["members"]):
                _digest(item, "SCIENTIFIC_PROTOCOL_PROMOTION_ROSTER")
            require(row["source"] in row["members"] and row["family"] not in families and
                    row["members"] == sorted(set(row["members"])) and not members.intersection(row["members"]),
                    "SCIENTIFIC_PROTOCOL_PROMOTION_ROSTER")
            cases.add(row["case_id"])
            families.add(row["family"])
            members.update(row["members"])
        if "transfer_design" in d:
            scientific_transfer.validate(d["transfer_design"], cases)
    require(all(type(d[k]) is str and d[k] for k in ("campaign", "trainer", "target")), "SCIENTIFIC_PROTOCOL_ID")
    for k in ("generation", *_MATERIALS):
        _digest(d[k], "SCIENTIFIC_PROTOCOL_DIGEST")
    require(d["data_origin"] in ("synthetic", "owner-attested-measurements"), "SCIENTIFIC_PROTOCOL_ORIGIN")
    require(d["data_origin"] == "synthetic" or d["format"] == MEASURED_FORMAT,
            "SCIENTIFIC_PROTOCOL_MEASURED_ROSTER_REQUIRED")
    for key in ("datasets", "holdouts", "profiles"):
        items = d[key]
        require(type(items) is list and 0 < len(items) <= 256, "SCIENTIFIC_PROTOCOL_INVENTORY")
        for item in items:
            _digest(item, "SCIENTIFIC_PROTOCOL_DIGEST")
        require(len(items) == len(set(items)), "SCIENTIFIC_PROTOCOL_INVENTORY")
    families = d["fit_families"]
    require(type(families) is dict and families, "SCIENTIFIC_PROTOCOL_SPLITS")
    members = set()
    for family, rows in families.items():
        _digest(family, "SCIENTIFIC_PROTOCOL_SPLITS")
        require(type(rows) is list and rows, "SCIENTIFIC_PROTOCOL_SPLITS")
        for item in rows:
            _digest(item, "SCIENTIFIC_PROTOCOL_SPLITS")
            require(item not in members, "SCIENTIFIC_PROTOCOL_SPLITS")
            members.add(item)
    criteria = d["criteria"]
    require(type(criteria) is dict and set(criteria) == {"metric", "direction", "threshold", "unit", "target"}
            and criteria["metric"] == "maximum-absolute-error" and criteria["direction"] == "at-most"
            and criteria["target"] == d["target"] and rational(criteria["threshold"]) >= 0
            and type(criteria["unit"]) is list and len(criteria["unit"]) == 7
            and all(type(e) is int for e in criteria["unit"]), "SCIENTIFIC_PROTOCOL_CRITERIA")
    require(d["trainer_artifact"] != d["reference_harness"], "SCIENTIFIC_PROTOCOL_REFERENCE")
    if "transfer_design" in d:
        dimension, _ = _unit(d["transfer_design"]["error_unit"], difference=True)
        require(list(dimension) == d["criteria"]["unit"], "TRANSFER_SCORING_RULE")
    return d


def _unit(symbol, *, difference=False):
    try:
        return observed.symbol_scale(symbol, difference=difference)
    except VerificationError as error:
        raise VerificationError("SCIENTIFIC_PROTOCOL_MEASUREMENT_UNIT") from error


def _measured_roster(d, files, ledger, trust, now, max_age, first, owners):
    """Reopen the publisher's signed table for each independently adopted task and row."""
    from . import owner_criterion

    basis = decode(files[d["science_basis"]])
    verified = type(basis) is dict and basis.get("format") == owner_criterion.VERIFIED_INTAKE
    protected = verified or type(basis) is dict and basis.get("format") == owner_criterion.INTAKE
    charted = protected or type(basis) is dict and basis.get("format") == "scicert-training-measurement-intake/3"
    fields = {"format", "features", "target", "criterion_unit"} | ({"promotion_measurements"} if protected else set())
    if verified:
        fields.add("verified_learning")
    require(type(basis) is dict and set(basis) == fields and
            (charted or basis["format"] == "scicert-training-measurement-intake/2") and type(basis["target"]) is dict and
            set(basis["target"]) == ({"column", "unit", "chart"} if charted else {"column", "unit"}) and type(basis["features"]) is list and
            1 <= len(basis["features"]) <= 128 and
            all(type(f) is dict and set(f) == {"column", "unit"} for f in basis["features"]),
            "SCIENTIFIC_PROTOCOL_MEASUREMENT_INTAKE")
    dimensions, scale = _unit(basis["target"]["unit"])
    criterion_dimensions, criterion_scale = _unit(basis["criterion_unit"], difference=True)
    if charted:
        observed.validate_target_chart(basis["target"])
    if protected:
        owner_criterion.validate_promotion_measurements(basis, d.get("promotion_roster", []))
    require(criterion_dimensions == dimensions and (charted or criterion_scale == scale) and
            list(dimensions) == d["criteria"]["unit"], "SCIENTIFIC_PROTOCOL_MEASUREMENT_UNIT")
    for feature in basis["features"]:
        _unit(feature["unit"])
    manifest = decode(files[d["generation_manifest"]])
    require(manifest["version"] == 2, "SCIENTIFIC_PROTOCOL_ROSTER_GENERATION")
    require(len(manifest["task_policy"]) == len(d["measured_rows"]), "SCIENTIFIC_PROTOCOL_GENERATION_INVENTORY")
    issuers = trust.issuers
    reviewer_keys = {issuers[owner]["public_key"] for owner in owners}
    groups, events, dependencies = {}, set(), set()
    acquisitions, acquisition_cells = {}, set()
    for i, row in enumerate(d["measured_rows"]):
        req, contract = files[row["request"]], files[row["reward_contract"]]
        q, reward = decode(req), decode(contract)
        current = first if i == 0 else verify_generation(files[d["generation_manifest"]], ledger=ledger,
            generation=d["generation"], trust=trust, now=now, max_age=max_age,
            request=req, contract=contract, partition="fit")
        require(current["eligible_profiles"] == [observed.PROFILE] and
                q.get("target_id") == d["target"] and q.get("target") == basis["target"] and
                q.get("features") == basis["features"] and q.get("family") == row["family"] and
                q.get("source_digest") == row["source"] and q.get("locator") == row["locator"] and
                row["source"] in d["fit_families"].get(row["family"], ()) and
                reward["resource_budget"] == d["compute"], "SCIENTIFIC_PROTOCOL_MEASURED_TASK")
        publisher_key = issuers[q["publisher"]]["public_key"]
        require(publisher_key not in reviewer_keys,
                "SCIENTIFIC_PROTOCOL_PUBLISHER_REVIEWS_OWN_MEASUREMENT")
        # A copied/re-encoded acquisition cannot supply the same publisher cell
        # twice under issuer aliases of the same key.
        statement = _identity(observed.origin_statement(q))
        cell = (publisher_key, q["family"], q["acquisition"], q["locator"]["column"], q["locator"]["value"])
        require(acquisitions.setdefault(row["source"], statement) == statement and cell not in acquisition_cells,
                "SCIENTIFIC_PROTOCOL_DUPLICATE_MEASUREMENT")
        acquisition_cells.add(cell)
        groups.setdefault((row["source"], row["measurement_origin"]), []).append((row["record"], req, reward))
        events.add(current["reward_event_id"])
        for value in current["dependencies"].values():
            dependencies.update(value if type(value) is list else [value])
    require(len(events) == len(d["measured_rows"]) and events == set(manifest["task_policy"]),
            "SCIENTIFIC_PROTOCOL_GENERATION_INVENTORY")
    require(sum(len(files[source]) for source, _ in groups) <= 128 * 1024 * 1024,
            "SCIENTIFIC_PROTOCOL_MEASURED_SCAN_LIMIT")
    checked = {}
    for (source, origin), selections in groups.items():
        receipts = observed.verify_observed_scalars(files[source], [req for _, req, _ in selections],
                                                   origin=files[origin], trust=trust, now=now, max_age=max_age)
        for (record, _, reward), receipt in zip(selections, receipts, strict=True):
            outcome = receipt["outcome"]
            require(outcome["request_digest"] == reward["request_digest"], "SCIENTIFIC_PROTOCOL_MEASURED_TASK")
            checked[record] = (reward, outcome)
            dependencies.update(outcome["supporting_document_digests"].values())
    summary = {"roster_digest": _identity(d["measured_rows"]), "rows": len(checked),
               "tasks": [{k: row[k] for k in ("record", "request", "reward_contract")} for row in d["measured_rows"]],
               "fit_families": len(d["fit_families"]), "target": basis["target"],
               "features": basis["features"], "criterion_unit": basis["criterion_unit"],
               "absolute_error_scale_to_si": format_q(criterion_scale), "scope": "publisher-reported-fit-values",
               "physical_accuracy_established": False, "independent_sampling_established": False}
    if protected:
        summary["promotion_measurements"] = basis["promotion_measurements"]
        dependencies.update(owner_criterion.measurement_support(d["target"], coord) for coord in basis["promotion_measurements"])
    if verified:
        dependencies.update(owner_criterion.validate_learning_plan(basis, d))
        summary["verified_learning"] = basis["verified_learning"]
    calibrated = verified and summary["verified_learning"]["fit_replay"] == calibrated_fit.PROFILE
    require(calibrated == ("fit_calibration_materials" in d), "CALIBRATED_FIT_MATERIALS")
    if calibrated:
        descriptor = decode(files[d["trainer_artifact"]])
        require(type(descriptor) is dict and descriptor.get("format") == calibrated_fit.TRAINER,
                "CALIBRATED_FIT_TRAINER")
        summary["fit_calibration"] = calibrated_fit.study(d, basis, files, checked, trust.withdrawn | trust.advisories)
    return checked, dependencies, summary


class ScientificTrainingProtocols:
    """Host-owned owner roles and profile registry, evaluated in the training database."""

    def __init__(self, lineage, *, owners, profiles):
        require(type(lineage) is TrainingLineage and type(profiles) is ProfileRegistry and
                type(owners) is dict and set(owners) == set(ROLES) and
                all(type(owner) is str and owner for owner in owners.values()) and
                len(set(owners.values())) == len(ROLES), "SCIENTIFIC_PROTOCOL_HOST")
        self.lineage, self.profiles = lineage, profiles
        self.owners = MappingProxyType(dict(owners))
        with lineage.transaction() as con:
            con.execute("""CREATE TABLE IF NOT EXISTS science_owner_registry(
                singleton INTEGER PRIMARY KEY CHECK(singleton=1), identities BLOB NOT NULL)""")
            roles = canonical(owners)
            con.execute("INSERT OR IGNORE INTO science_owner_registry VALUES (1,?)", (roles,))
            require(con.execute("SELECT identities FROM science_owner_registry").fetchone() == (roles,),
                    "SCIENTIFIC_PROTOCOL_OWNER_REGISTRY")
            con.execute("""CREATE TABLE IF NOT EXISTS science_protocols(
                id TEXT PRIMARY KEY, original BLOB NOT NULL, adopted_at INTEGER)""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_owner_decisions(
                protocol TEXT NOT NULL REFERENCES science_protocols(id), role TEXT NOT NULL,
                attestation BLOB NOT NULL, payload BLOB NOT NULL, signature BLOB NOT NULL,
                PRIMARY KEY(protocol, role))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_protocol_materials(
                digest TEXT PRIMARY KEY, original BLOB NOT NULL)""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_protocol_reports(
                protocol TEXT NOT NULL REFERENCES science_protocols(id), report_id TEXT NOT NULL,
                report BLOB NOT NULL, PRIMARY KEY(protocol, report_id))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_future_families(
                family TEXT PRIMARY KEY, protocol TEXT NOT NULL REFERENCES science_protocols(id))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_future_members(
                source TEXT PRIMARY KEY, family TEXT NOT NULL REFERENCES science_future_families(family))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_protocol_holdouts(
                holdout TEXT PRIMARY KEY REFERENCES lineage_holdouts(holdout),
                protocol TEXT NOT NULL REFERENCES science_protocols(id))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_verified_learning(
                campaign TEXT NOT NULL, baseline TEXT NOT NULL, protocol TEXT NOT NULL REFERENCES science_protocols(id),
                PRIMARY KEY(campaign,baseline))""")
            con.execute("""CREATE TABLE IF NOT EXISTS science_interval_learning(
                campaign TEXT NOT NULL, baseline TEXT NOT NULL, protocol TEXT NOT NULL REFERENCES science_protocols(id),
                PRIMARY KEY(campaign,baseline))""")

    def _decisions(self, con, protocol, trust, now, max_age, supplied, attachments):
        approvals, blockers, dependencies = [], [], set()
        issuers = trust.issuers
        require(all(owner in issuers for owner in self.owners.values()) and
                len({issuers[owner]["public_key"] for owner in self.owners.values()}) == len(ROLES),
                "SCIENTIFIC_PROTOCOL_OWNER_INDEPENDENCE")
        for role in ROLES:
            stored = con.execute("SELECT attestation,payload,signature FROM science_owner_decisions "
                                 "WHERE protocol=? AND role=?", (protocol, role)).fetchone()
            if role in supplied:
                attestation = supplied[role]
                material = attachments
                fresh = max_age if stored is None else None
            elif stored:
                attestation, material = _stored_attestation(*stored)
                fresh = None
            else:
                blockers.append("MISSING_OWNER:" + role)
                continue
            body = verify_attestation(attestation, material, issuers, subject=protocol,
                                      purpose="protocol-commitment", evaluation_time=now,
                                      max_age=fresh, withdrawn=trust.withdrawn)
            require(attestation["signer_id"] == self.owners[role] and type(body) is dict and
                    set(body) == {"format", "role", "protocol", "decision", "reason"} and
                    body["format"] == "scicert-scientific-owner-decision/1" and body["role"] == role
                    and body["protocol"] == protocol and body["decision"] in ("ADOPT", "REFUSE") and
                    type(body["reason"]) is str and body["reason"].strip(), "SCIENTIFIC_PROTOCOL_OWNER_DECISION")
            require(now <= issuers[self.owners[role]]["valid_until"], "SCIENTIFIC_PROTOCOL_OWNER_EXPIRED")
            evidence = (canonical(attestation), material[attestation["payload"]["sha256"]],
                        material[attestation["signature"]["sha256"]])
            if stored is None:
                con.execute("INSERT INTO science_owner_decisions VALUES (?,?,?,?,?)", (protocol, role, *evidence))
                append_event(con, "scientific-owner-decision",
                             {"protocol": protocol, "role": role, "attestation": _identity(attestation),
                              "decision": body["decision"]})
            else:
                require(stored == evidence, "SCIENTIFIC_PROTOCOL_DECISION_CONFLICT")
            dependencies.update(_attestation_identities(attestation))
            approvals.append({"role": role, "owner": self.owners[role], "decision": body["decision"],
                              "reason": body["reason"]})
            if body["decision"] == "REFUSE":
                blockers.append("OWNER_REFUSED:" + role)
        return approvals, blockers, dependencies

    def _check(self, con, d, files, trust, now, max_age, sealed):
        current = verify_generation(files[d["generation_manifest"]], ledger=self.lineage,
                                    generation=d["generation"], trust=trust, now=now, max_age=max_age,
                                    request=files[d["request"]], contract=files[d["reward_contract"]], partition="fit")
        request, reward = decode(files[d["request"]]), decode(files[d["reward_contract"]])
        require(request.get("target_id") == d["target"] and reward["task_id"] == request.get("request_id") and
                reward["required_profile"] in current["eligible_profiles"] and
                canonical(d["compute"]) == canonical(reward["resource_budget"]), "SCIENTIFIC_PROTOCOL_TASK_BINDING")
        dependencies = {d["generation"], d["trainer"], *_material_ids(d), *d["profiles"], *d["holdouts"]}
        for value in current["dependencies"].values():
            dependencies.update(value if type(value) is list else [value])
        profiles = []
        for profile in d["profiles"]:
            active = ProfileRegistry.require_active(self.profiles, profile, trust)
            profiles.append(active.receipt_identity)
            dependencies.update({active.receipt_identity, active.admission_receipt["reviewer"],
                                 active.admission_receipt["review_payload"]})
        # Domain owners bind an inspectable forward observable, error model and
        # exact control/criterion to the same training target and suite digest.
        model = decode(files[d["observation_model"]])
        require(type(model) is dict and set(model) == {"format", "target", "observable", "unit", "error_model"}
                and model["format"] == "scicert-training-observation-model/1" and model["target"] == d["target"]
                and all(type(model[k]) is str and model[k].strip() for k in ("observable", "error_model"))
                and canonical(model["unit"]) == canonical(d["criteria"]["unit"]), "SCIENTIFIC_PROTOCOL_OBSERVATION")
        plan = decode(files[d["validation_protocol"]])
        expected = {"format": "scicert-training-confirmation-plan/1", "request": d["request"],
                    "target": d["target"], "observation_model": d["observation_model"],
                    "reference_harness": d["reference_harness"], "criteria": d["criteria"],
                    "science_basis": d["science_basis"]}
        measured, measurement_summary = {}, None
        if d["format"] == MEASURED_FORMAT:
            measured, more, measurement_summary = _measured_roster(
                d, files, self.lineage, trust, now, max_age, current, self.owners.values())
            dependencies.update(more)
            dependencies.update(raw_digest(bytes.fromhex(trust.issuers[owner]["public_key"]))
                                for owner in self.owners.values())
            expected.update(format="scicert-training-confirmation-plan/2",
                            measured_rows_sha256=measurement_summary["roster_digest"])
        require(canonical(plan) == canonical(expected), "SCIENTIFIC_PROTOCOL_VALIDATION")
        fit = {item for rows in d["fit_families"].values() for item in rows}
        require(reward["source_digest"] in fit, "SCIENTIFIC_PROTOCOL_FIT_SOURCE")
        custody_spec = d.get("evaluation_custody", {}).get("observations", {})
        seen, confirmation_sources = set(), set()
        baseline_members = set()
        for holdout in d["holdouts"]:
            declaration, custody, deps = self.lineage._holdout(con, holdout, trust)
            require(custody["generation"] == d["generation"] and custody["checkpoint"] == d["checkpoint"]
                    and custody["suite_digest"] == d["validation_protocol"] and custody["purpose"] == "confirmation"
                    and custody["family"] not in seen and custody["family"] not in d["fit_families"]
                    and not fit.intersection(custody["family_sources"]), "SCIENTIFIC_PROTOCOL_HOLDOUT_BINDING")
            seen.add(custody["family"])
            if custody_spec:
                require(all(member in custody_spec and declaration.get("canonical_json", {}).get(member) == custody_spec[member]
                            for member in declaration["members"]), "SCIENTIFIC_PROTOCOL_CUSTODY_HOLDOUT")
            baseline_members.update(declaration["members"])
            confirmation_sources.update(custody["family_sources"])
            confirmation_sources.update(declaration.get("canonical_json", {}).values())
            confirmation_sources.update(custody_spec[m] for m in declaration["members"] if custody_spec.get(m))
            dependencies.update(deps)
            # The custodian, not a trainer, supplies these bytes to the host's
            # adoption operation. No protected bytes are returned in a receipt.
            for member in set(declaration["members"]) - custody_spec.keys():
                available = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (member,)).fetchone()
                require(available is not None and raw_digest(available[0]) == member,
                        "SCIENTIFIC_PROTOCOL_HELDOUT_MATERIAL_REQUIRED", member)
            if sealed:
                require(con.execute("SELECT 1 FROM lineage_holdout_access WHERE holdout=?",
                                    (holdout,)).fetchone() is None, "SCIENTIFIC_PROTOCOL_HOLDOUT_EXPOSED")
        if custody_spec:
            primary = {case["source"] for case in d.get("promotion_roster", ())}
            require(custody_spec.keys() == primary | baseline_members, "SCIENTIFIC_PROTOCOL_CUSTODY_INVENTORY")
            require(not fit.intersection(confirmation_sources), "SCIENTIFIC_PROTOCOL_FIT_HOLDOUT")
        prospective = set()
        for case in d.get("promotion_roster", ()):
            case_inputs = {case["family"], *_reserved_members(case, custody_spec)}
            require(not case_inputs.intersection(seen | d["fit_families"].keys() | fit | confirmation_sources | prospective),
                    "SCIENTIFIC_PROTOCOL_PROMOTION_OVERLAP")
            dependencies.update(case_inputs)
            prospective.update(case_inputs)
            if sealed:
                require(con.execute("SELECT 1 FROM lineage_holdouts WHERE family=?",
                                    (case["family"],)).fetchone() is None, "SCIENTIFIC_PROTOCOL_FUTURE_ALREADY_BOUND")
                for member in case_inputs:
                    used = con.execute(
                        "SELECT 1 FROM lineage_sources WHERE source=? UNION ALL "
                        "SELECT 1 FROM lineage_holdout_members WHERE source=? UNION ALL "
                        "SELECT 1 FROM lineage_fit_inputs WHERE source=? UNION ALL "
                        "SELECT 1 FROM lineage_holdouts WHERE family=? UNION ALL "
                        "SELECT 1 FROM science_future_members WHERE source=? AND family<>? UNION ALL "
                        "SELECT 1 FROM science_future_families WHERE family=? AND family<>? LIMIT 1",
                        (member, member, member, member, member, case["family"], member, case["family"]),
                    ).fetchone()
                    require(used is None, "SCIENTIFIC_PROTOCOL_FUTURE_EXPOSED")
        if measurement_summary and "verified_learning" in measurement_summary:
            predictors = {r["predictor_source"] for r in measurement_summary["verified_learning"]["predictors"]}
            require(predictors.isdisjoint(prospective | fit | confirmation_sources | seen), "SCIENTIFIC_PROTOCOL_PREDICTOR_OVERLAP")
            prospective.update(predictors)
            learning = measurement_summary["verified_learning"]
            require(set(d.get("fit_calibration_materials", ())).isdisjoint(prospective | fit | confirmation_sources | seen),
                    "CALIBRATED_FIT_PROTECTED_INPUT")
            if "measurement_calibration" in learning:
                from .calibrated_promotion import pins
                require(pins(learning).isdisjoint(prospective | fit | confirmation_sources | seen),
                        "PROMOTION_CALIBRATION_REUSE")
        for member in fit:
            require(con.execute("SELECT 1 FROM lineage_holdout_members WHERE source=?", (member,)).fetchone()
                    is None, "SCIENTIFIC_PROTOCOL_FIT_HOLDOUT")
            if con.execute("SELECT 1 FROM lineage_sources WHERE source=?", (member,)).fetchone():
                ancestry = self.lineage._source_authority(con, [member], trust)
                for identities in ancestry.values():
                    dependencies.update(identities)
                for parent in ancestry["WITHDRAWN_SOURCE"]:
                    require(con.execute("SELECT 1 FROM lineage_holdout_members WHERE source=?", (parent,)).fetchone()
                            is None, "SCIENTIFIC_PROTOCOL_FIT_HOLDOUT")
        tables = {r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        require({"training_artifacts", "training_admitted_records", "training_dependencies",
                 "training_withdrawals"} <= tables, "SCIENTIFIC_PROTOCOL_TRAINING_STORE_REQUIRED")
        interval = _interval_learning(d, files, reward)
        if "transfer_design" in d:
            require(interval or (measurement_summary and "verified_learning" in measurement_summary),
                    "TRANSFER_VERIFIED_TRAINING_REQUIRED")
        generation = decode(files[d["generation_manifest"]]) if interval else None
        records, sources = set(), set()
        def check_training_artifact(kind, identity):
            row = con.execute("SELECT manifest FROM training_artifacts WHERE kind=? AND identity=?",
                              (kind, identity)).fetchone()
            require(row is not None, "SCIENTIFIC_PROTOCOL_TRAINING_ARTIFACT_REQUIRED", identity)
            # Check the release and checkpoint ancestry under the same transaction
            # as the adoption rather than trusting a detached current-use receipt.
            for parent_kind, parent, withdrawn in con.execute("""
                WITH RECURSIVE ancestry(kind,identity) AS (
                    SELECT ?,? UNION SELECT d.parent_kind,d.parent FROM training_dependencies d
                    JOIN ancestry a ON a.kind=d.kind AND a.identity=d.identity)
                SELECT a.kind,a.identity,w.reason FROM ancestry a LEFT JOIN training_withdrawals w
                ON w.kind=a.kind AND w.identity=a.identity
            """, (kind, identity)):
                require(withdrawn is None and parent not in trust.withdrawn, "SCIENTIFIC_PROTOCOL_WITHDRAWN")
                require(parent not in confirmation_sources | seen | prospective, "SCIENTIFIC_PROTOCOL_FIT_HOLDOUT")
                dependencies.add(parent)
            return row[0]
        checkpoint = decode(check_training_artifact("checkpoint", d["checkpoint"]))
        require(checkpoint["checkpoint"] == d["checkpoint"] and
                checkpoint["byte_length"] == len(files[d["checkpoint"]]), "SCIENTIFIC_PROTOCOL_CHECKPOINT")
        for dataset in d["datasets"]:
            require(check_training_artifact("dataset", dataset) == files[dataset], "SCIENTIFIC_PROTOCOL_DATASET")
            manifest = decode(files[dataset])
            require(type(manifest) is dict and set(manifest) == {"format", "records"} and
                    manifest["format"] == "scicert-training-release/1" and type(manifest["records"]) is list and
                    manifest["records"], "SCIENTIFIC_PROTOCOL_DATASET")
            for record in manifest["records"]:
                _digest(record, "SCIENTIFIC_PROTOCOL_RECORD")
                require(record not in records, "SCIENTIFIC_PROTOCOL_DUPLICATE_RECORD")
                records.add(record)
                row = con.execute("SELECT record,admission FROM training_admitted_records WHERE identity=?",
                                  (record,)).fetchone()
                require(row is not None, "SCIENTIFIC_PROTOCOL_TRAINING_ARTIFACT_REQUIRED")
                entry = validate_training_record(decode(row[0]))
                admission = decode(row[1])
                row_reward = reward
                if interval:
                    if generation["version"] == 2:
                        event = entry["reward_eligibility"]["reward_event_id"]
                        require(event in generation["reward_policy"], "SCIENTIFIC_PROTOCOL_RECORD_BINDING")
                        row_reward = {**generation["reward_policy"][event], "generation_id": d["generation"]}
                    require(row_reward["required_profile"] == routed.PROFILE and row_reward["resource_budget"] == d["compute"] and
                            admission.get("verified_profile") == routed.PROFILE and admission.get("decision_scope") == routed.CREDIT_SCOPE
                            and admission["supervision"]["kind"] == "model-conditional-numerical-interval"
                            and admission["supervision"]["quantity"]["dimension"] == d["criteria"]["unit"]
                            and entry["target"]["target_id"] == d["target"] and entry["target"]["value"] is None,
                            "INTERVAL_FIT_ADMISSION")
                if measured:
                    require(record in measured, "SCIENTIFIC_PROTOCOL_MEASURED_RECORD")
                    row_reward, actual = measured[record]
                    require(admission.get("verified_profile") == observed.PROFILE and
                            admission.get("source_roots") == actual["supporting_document_digests"] and
                            admission.get("decision_scope") == observed.CREDIT_SCOPE and
                            admission.get("claim_scope") == entry["claim_scope"] and
                            entry["claim_scope"].get("scope") == (observed.CHART_CLAIM_SCOPE if "chart" in actual["target"] else observed.CLAIM_SCOPE) and
                            admission.get("supervision", {}).get("measurement_chart") == actual["target"].get("chart") and
                            admission.get("supervision", {}).get("kind") == "publisher-reported-measurement" and
                            admission["supervision"].get("empirical_ground_truth") is False and
                            admission["supervision"].get("values") == actual["identified_target_values"] and
                            entry["target"]["target_id"] == d["target"] and
                            entry["target"]["features"] == actual["recorded_features"] and
                            [entry["target"]["value"]] == actual["identified_target_values"] and
                            entry["source"]["source_digest"] == actual["supporting_document_digests"]["source"],
                            "SCIENTIFIC_PROTOCOL_MEASURED_RECORD")
                require(entry["record_digest"] == record and admission["record_digest"] == record and
                        raw_digest(row[0]) == admission["record_bytes_digest"] and
                        _identity({k: v for k, v in admission.items() if k != "admission_digest"}) ==
                        admission["admission_digest"] and
                        admission["custody"]["authenticated_training_exposure"] is True and
                        admission["generation_lock"]["authenticated_reward_policy"] is True and
                        entry["generation"]["generation_id"] == d["generation"] and
                        entry["task"]["request_digest"] == row_reward["request_digest"] and
                        entry["task"]["contract_digest"] == _identity(row_reward) and
                        entry["source"]["source_digest"] in fit and
                        entry["origin"]["synthetic"] is (d["data_origin"] == "synthetic"),
                        "SCIENTIFIC_PROTOCOL_RECORD_BINDING")
                sources.add(entry["source"]["source_digest"])
        require(sources == fit, "SCIENTIFIC_PROTOCOL_FIT_INVENTORY")
        require(not measured or set(measured) == records, "SCIENTIFIC_PROTOCOL_MEASURED_RECORD_INVENTORY")
        dependencies.update(records)
        dependencies.update(confirmation_sources)
        return dependencies, profiles, sorted(baseline_members), measurement_summary

    def adopt(self, raw, *, decisions, attachments, trust, now, max_age):
        """Retain each owner decision and material. Adopt only before any local holdout access."""
        self.lineage._fresh(trust, now, max_age)
        d, identity = _parse(raw), raw_digest(raw)
        require(type(decisions) is dict and set(decisions) <= set(ROLES) and type(attachments) is dict and
                len(attachments) <= 2048 and all(type(v) is bytes for v in attachments.values()) and
                sum(map(len, attachments.values())) <= 128 * 1024 * 1024, "SCIENTIFIC_PROTOCOL_INPUT")
        with self.lineage.transaction() as con:
            audit_chain(con)
            con.execute("INSERT OR IGNORE INTO science_protocols VALUES (?,?,NULL)", (identity, raw))
            stored = con.execute("SELECT original,adopted_at FROM science_protocols WHERE id=?", (identity,)).fetchone()
            require(stored[0] == raw, "SCIENTIFIC_PROTOCOL_HISTORY")
            approvals, blockers, dependencies = self._decisions(con, identity, trust, now, max_age, decisions, attachments)
            files = {}
            materials = _material_ids(d)
            evaluation_sources = {case["source"] for case in d.get("promotion_roster", ())}
            all_holdouts_registered = True
            for holdout in d["holdouts"]:
                row = con.execute("SELECT declaration FROM lineage_holdouts WHERE holdout=?", (holdout,)).fetchone()
                if row:
                    declaration = decode(row[0])
                    require(_identity(declaration) == holdout, "HOLDOUT_HISTORY_CORRUPTION")
                    materials.update(declaration["members"])
                    evaluation_sources.update(declaration["members"])
                else:
                    all_holdouts_registered = False
            custody_spec = d.get("evaluation_custody", {}).get("observations", {})
            if custody_spec:
                require(evaluation_sources <= custody_spec.keys()
                        and (not all_holdouts_registered or evaluation_sources == custody_spec.keys()),
                        "SCIENTIFIC_PROTOCOL_CUSTODY_INVENTORY")
                received = sealed_observations.receive(con, identity, custody_spec, attachments)
                for pin, content in received.items():
                    require(pin in custody_spec and custody_spec[pin] == content, "SCIENTIFIC_PROTOCOL_OBSERVATION_CONTENT")
                blockers.extend("MISSING_MATERIAL:" + pin for pin in sorted(custody_spec.keys() - received.keys()))
                public_required = _material_ids(d, include_cases=False)
                public_required.update(m for case in d.get("promotion_roster", ())
                                       for m in case["members"] if m != case["source"])
                require(public_required.isdisjoint(custody_spec.keys() | {v for v in custody_spec.values() if v}),
                        "SCIENTIFIC_PROTOCOL_SEALED_MATERIAL")
            for item in sorted(materials - custody_spec.keys()):
                if item in attachments:
                    blob = attachments[item]
                    require(type(blob) is bytes and blob and raw_digest(blob) == item, "SCIENTIFIC_PROTOCOL_MATERIAL")
                    sealed_observations.index_public(con, item, blob)
                    con.execute("INSERT OR IGNORE INTO science_protocol_materials VALUES (?,?)", (item, blob))
                row = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (item,)).fetchone()
                if row is None:
                    blockers.append("MISSING_MATERIAL:" + item)
                else:
                    require(raw_digest(row[0]) == item, "SCIENTIFIC_PROTOCOL_HISTORY")
                    files[item] = row[0]
            if custody_spec:
                sealed_observations.check_public(con, custody_spec)
            measurement_summary = None
            if not blockers:
                try:
                    deps, _, _, measurement_summary = self._check(con, d, files, trust, now, max_age, sealed=stored[1] is None)
                    dependencies.update(deps)
                except VerificationError as exc:
                    if exc.code not in {"UNKNOWN_PROFILE", "UNKNOWN_GENERATION", "HOLDOUT_COMMITMENT_REQUIRED",
                                       "SCIENTIFIC_PROTOCOL_HOLDOUT_EXPOSED",
                                       "SCIENTIFIC_PROTOCOL_TRAINING_STORE_REQUIRED",
                                       "SCIENTIFIC_PROTOCOL_TRAINING_ARTIFACT_REQUIRED",
                                       "SCIENTIFIC_PROTOCOL_HELDOUT_MATERIAL_REQUIRED"}:
                        raise
                    blockers.append(exc.code)
            require(not ({identity} | dependencies).intersection(trust.withdrawn), "SCIENTIFIC_PROTOCOL_WITHDRAWN")
            if not blockers and stored[1] is None:
                interval = _interval_learning(d, files, decode(files[d["reward_contract"]]))
                if interval or (measurement_summary and "verified_learning" in measurement_summary):
                    from . import decision_study
                    require(decision_study.registered(con, d["campaign"], d["checkpoint"]) is None,
                            "SCIENTIFIC_PROTOCOL_LEARNING_ALREADY_ADOPTED")
                    # Adoption precedes any reservation or comparison from this campaign baseline.
                    # Previous generations starting from a different checkpoint remain independent.
                    for table, field, path in (("trainer_attempts", "request", "$.pre"),
                                               ("promotion_freezes", "protocol", "$.baseline")):
                        if con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)).fetchone():
                            require(not con.execute(f"SELECT 1 FROM {table} WHERE campaign=? AND "
                                    f"json_extract(CAST({field} AS TEXT),?)=? LIMIT 1",
                                    (d["campaign"], path, d["checkpoint"])).fetchone(), "SCIENTIFIC_PROTOCOL_LEARNING_ALREADY_STARTED")
                    table, other = (("science_interval_learning", "science_verified_learning") if interval else
                                    ("science_verified_learning", "science_interval_learning"))
                    require(con.execute(f"SELECT 1 FROM {other} WHERE campaign=? AND baseline=?",
                                        (d["campaign"], d["checkpoint"])).fetchone() is None,
                            "SCIENTIFIC_PROTOCOL_LEARNING_ALREADY_ADOPTED")
                    inserted = con.execute(f"INSERT OR IGNORE INTO {table} VALUES (?,?,?)",
                                           (d["campaign"], d["checkpoint"], identity))
                    require(inserted.rowcount == 1, "SCIENTIFIC_PROTOCOL_LEARNING_ALREADY_ADOPTED")
                for case in d.get("promotion_roster", ()):
                    sealed_observations.reserve_private_simulation_material(con, [case["family"], *_reserved_members(case, custody_spec)])
                    require(con.execute("SELECT 1 FROM science_future_families WHERE family=?",
                                        (case["family"],)).fetchone() is None, "SCIENTIFIC_PROTOCOL_FUTURE_REUSE")
                    con.execute("INSERT INTO science_future_families VALUES (?,?)", (case["family"], identity))
                    for member in _reserved_members(case, custody_spec):
                        require(con.execute("SELECT 1 FROM science_future_members WHERE source=?",
                                            (member,)).fetchone() is None, "SCIENTIFIC_PROTOCOL_FUTURE_REUSE")
                        con.execute("INSERT INTO science_future_members VALUES (?,?)", (member, case["family"]))
                for holdout in d["holdouts"]:
                    require(con.execute("SELECT 1 FROM science_protocol_holdouts WHERE holdout=?",
                                        (holdout,)).fetchone() is None, "SCIENTIFIC_PROTOCOL_HOLDOUT_REUSE")
                    con.execute("INSERT INTO science_protocol_holdouts VALUES (?,?)", (holdout, identity))
                con.execute("UPDATE science_protocols SET adopted_at=? WHERE id=?", (now, identity))
                append_event(con, "scientific-protocol-adopted", {"protocol": identity, "generation": d["generation"],
                                                                "owners": dict(self.owners)})
            report = {"scientific_protocol": identity, "status": "BLOCKED" if blockers else "ADOPTED",
                    "blockers": blockers, "owner_decisions": approvals, "data_origin": d["data_origin"],
                    "owner_attested_measured_study_adopted": not blockers and d["data_origin"] == "owner-attested-measurements",
                    "real_data_adoption_established": False, "production_qualified": False}
            if custody_spec:
                report["evaluation_observations_excluded_from_trainer_materials"] = not blockers
            if measurement_summary is not None:
                report["measured_study"] = measurement_summary
            report_id = _identity(report)
            saved = con.execute("INSERT OR IGNORE INTO science_protocol_reports VALUES (?,?,?)",
                                (identity, report_id, canonical(report)))
            if saved.rowcount:
                append_event(con, "scientific-protocol-assessed",
                             {"protocol": identity, "report": report_id, "status": report["status"]})
            return report

    def history(self, protocol_id):
        """Read historical owner decisions and blockers with their audited report hashes."""
        _digest(protocol_id, "SCIENTIFIC_PROTOCOL_DIGEST")
        with self.lineage.connect() as con:
            con.execute("BEGIN")
            audit_chain(con)
            reports = []
            for report_id, raw in con.execute("SELECT report_id,report FROM science_protocol_reports "
                                              "WHERE protocol=? ORDER BY rowid", (protocol_id,)):
                require(raw_digest(raw) == report_id, "SCIENTIFIC_PROTOCOL_HISTORY")
                reports.append(decode(raw))
            return reports

    def require_for_training(self, protocol_id, *, con, checkpoint, datasets, trainer, trainer_artifact,
                             reference_harness, trust, now, max_age, before_outcomes=True):
        """Revalidate signatures, operating inputs and the frozen study in the trainer transaction."""
        self.lineage._fresh(trust, now, max_age)
        self.lineage._promotion_transaction(con, trust)
        require(type(before_outcomes) is bool, "SCIENTIFIC_PROTOCOL_PHASE")
        stored = con.execute("SELECT original,adopted_at FROM science_protocols WHERE id=?", (protocol_id,)).fetchone()
        require(stored is not None and stored[1] is not None and raw_digest(stored[0]) == protocol_id,
                "SCIENTIFIC_PROTOCOL_REQUIRED")
        require(stored[1] <= now, "SCIENTIFIC_PROTOCOL_ADOPTION_TIME")
        d = _parse(stored[0])
        require((checkpoint, datasets, trainer, trainer_artifact, reference_harness) ==
                (d["checkpoint"], d["datasets"], d["trainer"], d["trainer_artifact"], d["reference_harness"]),
                "SCIENTIFIC_PROTOCOL_TRAINER_BINDING")
        decisions, blockers, authority = self._decisions(con, protocol_id, trust, now, max_age, {}, {})
        require(not blockers, "SCIENTIFIC_PROTOCOL_REQUIRED")
        files = {}
        custody_spec = d.get("evaluation_custody", {}).get("observations", {})
        if custody_spec:
            require(sealed_observations.commitments(con, protocol_id) == custody_spec, "SCIENTIFIC_PROTOCOL_HISTORY")
            sealed_observations.check_public(con, custody_spec)
        for item in _material_ids(d) - custody_spec.keys():
            row = con.execute("SELECT original FROM science_protocol_materials WHERE digest=?", (item,)).fetchone()
            require(row is not None and raw_digest(row[0]) == item, "SCIENTIFIC_PROTOCOL_HISTORY")
            files[item] = row[0]
        dependencies, profiles, confirmation_sources, measurement_summary = self._check(
            con, d, files, trust, now, max_age, sealed=before_outcomes)
        if measurement_summary and "verified_learning" in measurement_summary:
            require(con.execute("SELECT protocol FROM science_verified_learning WHERE campaign=? AND baseline=?",
                                (d["campaign"], checkpoint)).fetchone() == (protocol_id,), "SCIENTIFIC_PROTOCOL_HISTORY")
        expected_families = {r["family"] for r in d.get("promotion_roster", ())}
        stored_families = {r[0] for r in con.execute("SELECT family FROM science_future_families WHERE protocol=?",
                                                     (protocol_id,))}
        require(stored_families == expected_families, "SCIENTIFIC_PROTOCOL_HISTORY")
        for case in d.get("promotion_roster", ()):
            stored_members = [r[0] for r in con.execute("SELECT source FROM science_future_members WHERE family=? "
                                                        "ORDER BY source", (case["family"],))]
            require(stored_members == _reserved_members(case, custody_spec), "SCIENTIFIC_PROTOCOL_HISTORY")
        for holdout in d["holdouts"]:
            require(con.execute("SELECT protocol FROM science_protocol_holdouts WHERE holdout=?",
                                (holdout,)).fetchone() == (protocol_id,), "SCIENTIFIC_PROTOCOL_HISTORY")
        interval = _interval_learning(d, files, decode(files[d["reward_contract"]]))
        if interval:
            require(con.execute("SELECT protocol FROM science_interval_learning WHERE campaign=? AND baseline=?",
                                (d["campaign"], checkpoint)).fetchone() == (protocol_id,), "SCIENTIFIC_PROTOCOL_HISTORY")
        calibrated = measurement_summary is not None and "fit_calibration" in measurement_summary
        if interval or calibrated:
            authority.update(raw_digest(bytes.fromhex(trust.issuers[owner]["public_key"])) for owner in self.owners.values())
        dependencies.update(authority | {protocol_id})
        require(not dependencies.intersection(trust.withdrawn), "SCIENTIFIC_PROTOCOL_WITHDRAWN")
        conformance = {}
        if d["data_origin"] == "owner-attested-measurements":
            model = decode(files[d["observation_model"]])
            conformance = {"producer_conformance_scope": {
                "observation_model_sha256": d["observation_model"],
                "observable": model["observable"],
                "fit_roots": sorted(set(d["fit_families"]) | set(d.get("fit_calibration_materials", ()))
                                    | {pin for family in d["fit_families"].values() for pin in family}),
            }}
        return {"scientific_protocol": protocol_id, "campaign": d["campaign"], "generation": d["generation"],
                **({"measured_study": measurement_summary} if measurement_summary is not None else {}),
                **conformance,
                **({"routed_interval_learning": interval_step.PROFILE} if interval else {}),
                **({"compute": d["compute"]} if interval or calibrated or "transfer_design" in d else {}),
                **({"owner_authority_dependencies": sorted(authority)} if interval or calibrated else {}),
                "request_digest": d["request"],
                "reward_contract_digest": d["reward_contract"], "target": d["target"], "profiles": profiles,
                "data_origin": d["data_origin"], "authority_dependencies": sorted(dependencies),
                "holdouts": d["holdouts"], "confirmation_sources": confirmation_sources,
                "promotion_roster": d.get("promotion_roster", []),
                **({"transfer_design": d["transfer_design"]} if "transfer_design" in d else {}),
                **({"evaluation_custody": d["evaluation_custody"]} if custody_spec else {}),
                "suite_digest": d["validation_protocol"], "criteria": d["criteria"],
                "criteria_digest": _identity(d["criteria"]),
                "owner_decisions": decisions, "adopted_before_local_confirmation": True,
                "scope": "owner-adoption-of-local-protocol", "external_chronology_established": False,
                "owner_attested_measured_study_adopted": d["data_origin"] == "owner-attested-measurements",
                "real_data_adoption_established": False, "production_qualified": False}


def _reserved_members(case, custody_spec):
    content = custody_spec.get(case["source"])
    return sorted(set(case["members"]) | ({content} if content else set()))


def _material_ids(d, *, include_cases=True):
    return ({d[key] for key in _MATERIALS} | set(d["datasets"]) | set(d.get("fit_calibration_materials", ())) |
            {row[key] for row in d.get("measured_rows", ()) for key in ("request", "reward_contract", "measurement_origin", "source")} |
            {source for rows in d["fit_families"].values() for source in rows} |
            ({source for case in d.get("promotion_roster", ()) for source in case["members"]} if include_cases else set()))
