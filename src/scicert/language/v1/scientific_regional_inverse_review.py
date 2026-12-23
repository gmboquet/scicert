"""Admit a frozen regional inverse request against forecast-side originals."""

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.numerics import regional_inverse_support as inverse
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import validate_compilation
from .scientific_access import _bound_source, _forecast_proof, _selected, _signed, scientific_asset_reader
from .scientific_splits import split_access


FORMAT = "scicert-scientific-regional-inverse-execution/1"
REVIEW = "scicert-scientific-regional-inverse-review/1"
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "forecast_receipts"}
_OPTIONAL = {"vintage_snapshot", "regional_review"}
_FIT = {"training", "calibration"}
_HELD = {"validation", "confirmation"}
_OPEN = {"SCI_RSI_CUTOFF_OPEN", "SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE",
         "SCI_RSI_REGIONAL_LATE_EVIDENCE", "SCI_RSI_REGIONAL_SPLIT_OPEN", "SCI_RSI_REGIONAL_TARGET_COMPONENT_OPEN",
         "CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE", "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED", "CUSTODY_TOO_EARLY",
         "CUSTODY_LATE_INPUT"}


def _selected_plan(artifact):
    graph = artifact["scientific"]
    rows = {row["identity"]: row for row in graph["nodes"]}
    study = rows[graph["study"]]
    predictions = [edge["producer"] for edge in study["reference_sites"] if edge["field"] == "prediction"]
    require(len(predictions) == 1 and rows[predictions[0]]["category"] == "experiment",
            "SCI_RSI_REGIONAL_EXPERIMENT")
    experiment = rows[predictions[0]]
    inference = rows.get(experiment["experiment"].get("regional_inverse"))
    require(inference is not None and inference["category"] == "inference"
            and isinstance(inference.get("regional_inverse"), dict)
            and inference["identity"] in {edge["identity"] for edge in experiment["dependencies"]},
            "SCI_RSI_REGIONAL_NOT_DECLARED")
    plan = inference["regional_inverse"]
    request = plan["request"]
    require(plan["request_sha256"] == digest(request)
            and request["fit_cutoff_utc_s"] <= experiment["availability"]["cutoff_utc_s"] <= request["issue_utc_s"],
            "SCI_RSI_REGIONAL_REQUEST")
    return graph, experiment, inference, plan


def _group_components(splits, pin):
    require(is_pin(pin), "SCI_RSI_REGIONAL_GROUP_ORIGINAL")
    return {splits["membership"][name] for name, row in splits["blocks"].items() if pin in row["catchments"]}


def _target_component(splits, plan, declared):
    target = plan["bindings"]["target"]
    request = plan["request"]
    target_descriptor = request["target"]["descriptor_original"]
    fit_descriptors = {row["descriptor_original"] for row in request["donors"]}
    descriptor_node = plan["configuration_datasets"][target_descriptor]
    block = splits["dataset_blocks"].get(descriptor_node) if target_descriptor not in fit_descriptors else None
    matched = {splits["membership"][block]} if block is not None else set()
    if target.get("group_original") is not None:
        groups = _group_components(splits, target["group_original"])
        require(len(groups) == 1 and (not matched or matched == groups), "SCI_RSI_REGIONAL_TARGET_COMPONENT_OPEN")
        matched = groups
    if not matched:
        require(is_pin(declared) and declared in splits["components"], "SCI_RSI_REGIONAL_TARGET_COMPONENT_OPEN")
        return declared
    component, = matched
    require(declared is None or declared == component, "SCI_RSI_REGIONAL_TARGET_COMPONENT")
    return component


def _configuration(plan):
    request = plan["request"]
    fit = {row["fit_original"] for row in request["donors"]}
    design = {request["topology_original"], request["regional_warrant"],
              *(row["descriptor_original"] for row in request["donors"])}
    target = request["target"]["descriptor_original"]
    fits, configuration = plan["fit_datasets"], plan["configuration_datasets"]
    require(fits.keys() == fit and configuration.keys() == design | {target}
            and fit.isdisjoint(configuration)
            and len(set(fits.values()) | set(configuration.values())) == len(fits) + len(configuration),
            "SCI_RSI_REGIONAL_SOURCE_ROSTER")
    return design, target


def _stamp(record):
    readiness = record["readiness"]
    return readiness["latest_required_availability"][1]


class _Admission:
    def __init__(self, artifact, graph, experiment, plan, options, target_component):
        self.artifact, self.graph, self.experiment, self.plan = artifact, graph, experiment, plan
        self.request, self.options = plan["request"], options
        self.inventory, self.access = options["inventory"], options["access"]
        self.trust, self.clock, self.max_age = (self.access[key] for key in ("trust", "clock", "max_age"))
        self.journal = self.access["journal"]
        require(type(self.trust) is TrustSnapshot and type(self.journal) is CustodyJournal
                and callable(self.clock), "SCI_RSI_REGIONAL_CUSTODY")
        self.now = self.last_checked = self.clock()
        self.evidence_issued = []
        self.cutoff = experiment["availability"]["cutoff_utc_s"]
        require(self.trust.fresh(self.now, self.max_age) and self.access["cutoff"] == self.cutoff
                and self.journal.snapshot()[0] == self.access["expected_head"], "SCI_RSI_REGIONAL_CUSTODY")
        _, self.files, self.nodes = _selected(graph, "predict", experiment["identity"], options["slots"], self.inventory)
        self.split, _ = split_access(graph, "predict", self.files)
        require(self.split is not None, "SCI_RSI_REGIONAL_SPLIT_OPEN")
        splits = self.nodes[graph["study"]]["splits"]
        self.target_component = _target_component(splits, plan, target_component)
        self.held_lineage = frozenset().union(*(Source.from_wire(row["source_contract"]).lineage
                                                for row in self.nodes.values()
                                                if row.get("data_role") in _HELD and "source_contract" in row))
        held_blocks = [name for name, block in splits["blocks"].items()
                       if splits["populations"][block["population"]]["role"] in {"confirmation", "transfer", "operational"}]
        self.excluded = {self.target_component, *(splits["membership"][name] for name in held_blocks)}
        self.excluded_lineage = self.held_lineage | frozenset().union(*(
            splits["components"][splits["membership"][name]]["lineage"] for name in held_blocks))
        self.design, self.target = _configuration(plan)
        self.versions = {**plan["fit_datasets"], **plan["configuration_datasets"]}
        require(set(self.versions.values()) <= self.files.keys(), "SCI_RSI_REGIONAL_SOURCE_ROSTER")
        self.proofs = options["forecast_receipts"]
        require(type(self.proofs) is dict and set(self.versions.values()) <= self.proofs.keys(),
                "SCI_RSI_FORECAST_RECEIPT_ROSTER")
        self.donor_components = {}
        for donor in self.request["donors"]:
            key = plan["fit_datasets"][donor["fit_original"]]
            block = splits["dataset_blocks"].get(key)
            require(block is not None, "SCI_RSI_REGIONAL_SPLIT_OPEN")
            name = donor["id"]
            component = splits["membership"][block]
            declared_group = plan["bindings"]["donors"][name].get("group_original")
            if declared_group is not None:
                require(_group_components(splits, declared_group) == {component}, "SCI_RSI_REGIONAL_DONOR_COMPONENT")
            self.donor_components[name] = component
        self.basis = {artifact["identity"], plan["identity"], plan["request_sha256"], self.inventory.identity,
                      self.access["expected_head"], self.target_component, *self.split["policy_originals"], *self.versions}

    def provenance(self, original, cutoff, *, fit=False):
        key = self.versions[original]
        file, row = self.files[key], self.nodes[key]
        asset = self.inventory.statement(file["slot"])["asset"]
        require(asset["status"] == "released", "CUSTODY_" + asset["status"].upper())
        source, asset = _bound_source(row, file, self.inventory, original_error="SCI_RSI_REGIONAL_ORIGINAL")
        roles = _FIT if fit else {"issue", *_FIT}
        require(source.original == original and source.role == row["data_role"] and source.role in roles
                and set(row["effective_roles"]) <= roles
                and (source.kind == "observation" if fit else source.kind == "configuration"),
                "SCI_RSI_REGIONAL_ROLE")
        proof = self.proofs[key]
        readiness = _forecast_proof(row, file, proof, inventory=self.inventory, cutoff=cutoff,
                                    held_lineage=self.held_lineage, trust=self.trust, now=self.now, max_age=self.max_age)
        permission = self.inventory._authorize(
            file["slot"], trust=self.trust, now=self.now, max_age=self.max_age, cutoff=self.cutoff,
            signatures=self.access["signatures"], attachments=self.access["attachments"],
        )
        stamps = [proof[name]["issued_at"] for name in ("origin", "receipt")]
        require(max(*stamps, asset["received_at"], asset["available_at"]) <= cutoff,
                "SCI_RSI_REGIONAL_LATE_EVIDENCE")
        self.evidence_issued.extend(stamps)
        self.basis.update({key, file["selection"], source.identity, *source.lineage, *permission, *readiness["evidence"]})
        for name in ("origin", "receipt"):
            envelope = proof[name]
            self.basis.add(raw_digest(canonical(envelope)))
            self.basis.update(attestation_dependencies(envelope, self.trust.issuers[envelope["signer_id"]]))
        for purpose in ("origin", "review"):
            envelope = self.access["signatures"][file["slot"]][purpose]
            self.basis.add(raw_digest(canonical(envelope)))
            self.evidence_issued.append(envelope["issued_at"])
        return {"node": key, "selection": file["selection"], "source": source.identity, "roles": [source.role],
                "authorities": sorted(party for party in {source.provider, source.consumer, asset["producer"],
                                                          asset["custodian"]} if party is not None),
                "signed_by_utc_s": max(stamps), "readiness": readiness, "lineage": sorted(source.lineage),
                "event_end_utc_s": None if source.event is None else source.event.latest}

    def statement(self):
        request, records, donors = self.request, {}, {}
        cutoff = request["fit_cutoff_utc_s"]
        for original in sorted(self.design):
            records[original] = self.provenance(original, cutoff)
        for donor in request["donors"]:
            original, name = donor["fit_original"], donor["id"]
            fit = records[original] = self.provenance(original, cutoff, fit=True)
            lineage = sorted(set(fit["lineage"]) | set(records[donor["descriptor_original"]]["lineage"]))
            donors[name] = {"component": self.donor_components[name], "fit_original": original, "role": fit["roles"][0],
                            "event_end_utc_s": fit["event_end_utc_s"], "latest_usable_utc_s": _stamp(fit),
                            "lineage": lineage}
        replay = {"format": inverse.ADOPTION_REPLAY, "request": self.plan["request_sha256"],
                  "topology_original": request["topology_original"], "regional_warrant": request["regional_warrant"],
                  "checker": self.artifact["identity"], "target_component": self.target_component,
                  "design_latest_usable_utc_s": max(_stamp(records[key]) for key in self.design),
                  "excluded_components": sorted(self.excluded), "excluded_lineage": sorted(self.excluded_lineage),
                  "donors": donors}
        subject = {"format": REVIEW, "compilation": self.artifact["identity"], "experiment": self.experiment["identity"],
                   "regional_plan": self.plan["identity"], "input_plan": self.inventory.identity,
                   "split": self.split["design"], "reviewed_roster": replay, "ready_inputs": records}
        self.basis.update({*self.excluded, *self.excluded_lineage})
        return subject

    def assert_live(self, at):
        _, _, withdrawn = self.journal.snapshot()
        require(type(at) is int and at >= self.last_checked and self.trust.fresh(at, self.max_age)
                and all(0 <= at - stamp <= self.max_age for stamp in self.evidence_issued),
                "SCI_RSI_REGIONAL_CUSTODY_CLOCK")
        require(self.basis.isdisjoint(self.trust.withdrawn | self.trust.advisories | withdrawn),
                "SCI_RSI_REGIONAL_WITHDRAWN")
        self.last_checked = at


def regional_review_statement(source, artifact, *, custody, dependencies=(), target_component=None):
    """Prepare the exact adoption subject before contact with a fit original."""
    artifact = validate_compilation(source, artifact, dependencies)
    graph, experiment, _, plan = _selected_plan(artifact)
    require(type(custody) is dict and _CUSTODY <= custody.keys() <= _CUSTODY | _OPTIONAL,
            "SCI_RSI_REGIONAL_CUSTODY_SCOPE")
    admission = _Admission(artifact, graph, experiment, plan, custody, target_component)
    statement = admission.statement()
    admission.assert_live(admission.now)
    return statement


def _receipt(subject, numerical, reads, *, review=None, reason=None):
    result = {"format": FORMAT, "subject": subject, "status": numerical["status"], "inverse": numerical,
              "input_reads": reads, "regional_review": review, "reason": reason,
              "held_confirmation_used": False, "forecast_established": False}
    if reason is not None:
        result["status"] = "OPEN_INPUT_AVAILABILITY"
    return {**result, "receipt_sha256": raw_digest(canonical(result))}


def _review(admission, statement, proof, target):
    trust, now, max_age = admission.trust, admission.now, admission.max_age
    reviewer, envelope = proof["reviewer"], proof["envelope"]
    records = statement["ready_inputs"]
    require(type(reviewer) is str and reviewer in trust.issuers, "SCI_RSI_REGIONAL_REVIEWER")
    authorities = {admission.options["author"], *target["authorities"],
                   *(party for row in records.values() for party in row["authorities"])}
    require_independent_reviewer(trust.issuers, reviewer, *authorities)
    issued = _signed(statement, (envelope, proof["attachments"]), reviewer, "review", trust, now, max_age)
    require(max(row["signed_by_utc_s"] for row in records.values()) <= issued <= admission.request["fit_cutoff_utc_s"],
            "SCI_RSI_REGIONAL_REVIEW_CHRONOLOGY")
    pin = raw_digest(canonical(envelope))
    admission.evidence_issued.append(issued)
    admission.basis.update({pin, envelope["subject"], *attestation_dependencies(envelope, trust.issuers[reviewer])})
    replay = {**statement["reviewed_roster"], "proof": pin, "target_latest_usable_utc_s": _stamp(target)}
    admission.assert_live(now)
    return replay, {"proof": pin, "statement": envelope["subject"], "reviewed_at_utc_s": issued,
                    "target_readiness": target}


def execute_regional_inverse(source, artifact, *, custody=None, dependencies=()):
    """Execute the selected conditional fit after a signed regional roster is reopened."""
    artifact = validate_compilation(source, artifact, dependencies)
    graph, experiment, inference, plan = _selected_plan(artifact)
    request = plan["request"]
    steps = plan["budget"]
    require(type(steps) is int and steps > 0, "SCI_RSI_REGIONAL_BUDGET")
    limits = Limits(steps=min(steps, Limits().steps))
    subject = {"compilation": artifact["identity"], "experiment": experiment["identity"],
               "inference": inference["identity"], "request": plan["request_sha256"],
               "source": raw_digest(source), "limits": limits.to_dict()}
    if plan["bindings"]["target"]["clock_correspondence"] != "EXACT_UTC_OPENING":
        return _receipt(subject, inverse.infer(request), [], reason="SCI_RSI_REGIONAL_TARGET_CLOCK_OPEN")
    if custody is None:
        return _receipt(subject, inverse.infer(request), [])
    require(type(custody) is dict and _CUSTODY <= custody.keys() <= _CUSTODY | _OPTIONAL,
            "SCI_RSI_REGIONAL_CUSTODY_SCOPE")
    proof = custody.get("regional_review")
    if proof is None:
        return _receipt(subject, inverse.infer(request), [])
    require(type(proof) is dict and {"reviewer", "envelope", "attachments"} <= proof.keys()
            <= {"reviewer", "envelope", "attachments", "target_component"}, "SCI_RSI_REGIONAL_REVIEW")
    options = {key: value for key, value in custody.items() if key != "regional_review"}
    reads = []
    try:
        admission = _Admission(artifact, graph, experiment, plan, options, proof.get("target_component"))
        statement = admission.statement()
        target = (statement["ready_inputs"].get(admission.target)
                  or admission.provenance(admission.target, admission.cutoff))
        replay, review = _review(admission, statement, proof, target)
        original_read = admission.access["read"]

        def guarded_read(location):
            admission.assert_live(admission.clock())
            try:
                original = original_read(location)
            except FileNotFoundError as error:
                raise VerificationError("CUSTODY_UNAVAILABLE") from error
            require(original is not None, "CUSTODY_UNAVAILABLE")
            return original

        options["access"] = {**admission.access, "read": guarded_read}
        read = scientific_asset_reader(source, artifact, dependencies=dependencies, phase="predict",
                                      root=experiment["identity"], **options)
        fit_nodes = plan["fit_datasets"]

        def open_fit(original):
            key = fit_nodes.get(original)
            require(key is not None, "SCI_RSI_REGIONAL_FIT_ROSTER")
            raw, receipt = read(key)
            admission.assert_live(admission.clock())
            record = statement["ready_inputs"][original]
            require(receipt["original"] == original and receipt["selection"] == record["selection"]
                    and receipt["node"] == key and receipt["forecast_readiness"] == record["readiness"],
                    "SCI_RSI_REGIONAL_FIT_CUSTODY")
            reads.append({**receipt, "regional_review": replay["proof"]})
            return raw

        result = inverse.infer(request, adoption_pin=replay["proof"],
                               reopen_adoption=lambda pin, request_pin: replay
                               if (pin, request_pin) == (replay["proof"], plan["request_sha256"]) else None,
                               open_fit=open_fit, budget=Budget(limits))
        admission.assert_live(admission.clock())
    except VerificationError as error:
        if error.code not in _OPEN:
            raise
        return _receipt(subject, inverse.infer(request), reads, reason=error.code)
    return _receipt(subject, result, reads, review=review)
