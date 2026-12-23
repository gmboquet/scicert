"""Explain an independently endorsed held comparison from released score material."""

from scicert.campaign.input_custody import CustodyJournal, InputInventory
from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.numerics.rational import format_q, rational
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import compile_source, digest, validate_compilation
from .modules import resolve, validate_resolution
from .scientific_access import _bound_source, _selected, _signed, adoption_statement, prediction_commitment
from .scientific_claim_explanation import _Explanation, render_scientific_claim_explanation
from .scientific_forecast_exposure import authenticate_exposure, policy_statement
from .scientific_observation_comparison import compare_reported_bands
from .scientific_prediction_projection import load_projection_pair, projection_scope
from .scientific_score_archive import HeldArchiveView, RECEIPT, _root
from .scientific_score_archive_contract import CAMELS, NATIVE_UNIT
from .scientific_splits import split_access


FORMAT = "scicert-scientific-claim-held-assessment/1"
_STATEMENT = "scicert-scientific-claim-held-assessment-statement/1"
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "commitment",
            "candidate_bytes", "prediction_bytes"}


def _subject(source, artifact, subject, validation, dependencies, expected_lock):
    dependencies = tuple(dependencies)
    if artifact is None:
        compiled = compile_source(source, dependencies, expected_lock=expected_lock)
    else:
        if expected_lock is not None:
            validate_resolution(resolve(source, dependencies), expected_lock)
        compiled = validate_compilation(source, artifact, dependencies)
    query = _Explanation(compiled)
    explanation = query.report(query.select(subject))
    matches = [item for item in explanation["comparison_subjects"] if item["validation"] == validation]
    require(is_pin(validation) and len(matches) == 1, "SCI_RSI_CLAIM_EVIDENCE_VALIDATION")
    return compiled, explanation, matches[0]


def _hash(document):
    return raw_digest(canonical(document))


def _released_sample(record, expected):
    keys = {"support", "location", "unit", "sampling", "bounds", "ready", "reason", "trace"}
    require(type(record) is dict and record.keys() == keys and is_pin(record["trace"]) and record["ready"] is None
            and record["support"] == expected.support.wire() and record["location"] == expected.location
            and record["unit"] == expected.unit and record["sampling"] == expected.sampling,
            "SCI_RSI_CLAIM_EVIDENCE_SAMPLE")
    band = record["bounds"]
    if band is None:
        require(type(record["reason"]) is str and bool(record["reason"]), "SCI_RSI_CLAIM_EVIDENCE_SAMPLE")
        return None
    require(record["reason"] is None and type(band) is list and len(band) == 2, "SCI_RSI_CLAIM_EVIDENCE_SAMPLE")
    bounds = tuple(map(rational, band))
    require(bounds[0] <= bounds[1], "SCI_RSI_CLAIM_EVIDENCE_SAMPLE")
    return bounds


class _Custody:
    """Check the existing held authorization and journal. Supplies no byte accessor."""

    def __init__(self, source, compiled, validation, custody):
        require(type(custody) is dict
                and _CUSTODY <= custody.keys() <= _CUSTODY | {"decision_exposure", "projection_authority"},
                "SCI_RSI_CLAIM_EVIDENCE_CUSTODY")
        require(custody["candidate_bytes"] == source and type(custody["prediction_bytes"]) is bytes,
                "SCI_RSI_CLAIM_EVIDENCE_CANDIDATE")
        self.compiled = compiled
        graph = compiled["scientific"]
        self.row, self.request, rows = _root(graph, validation)
        require("prediction_projection" in self.request, "SCI_RSI_CLAIM_EVIDENCE_PROJECTION")
        self.scope = projection_scope(compiled, self.row, self.request, mean=self.request["adapter"] == CAMELS)
        self.projection = load_projection_pair(custody["prediction_bytes"], self.scope)
        inventory, slots, access = (custody[key] for key in ("inventory", "slots", "access"))
        require(type(inventory) is InputInventory and type(slots) is dict and type(access) is dict,
                "SCI_RSI_CLAIM_EVIDENCE_CUSTODY")
        self.clock, self.trust, self.max_age, self.journal, self.prior_head = (
            access[key] for key in ("clock", "trust", "max_age", "journal", "expected_head"))
        self.author, self.adopter = custody["author"], custody["adopter"]
        require(type(self.trust) is TrustSnapshot and type(self.journal) is CustodyJournal
                and callable(self.clock) and is_pin(self.prior_head), "SCI_RSI_CLAIM_EVIDENCE_CUSTODY")
        self.now = self.clock()
        self.issued_stamps = []
        self.issuers = self.trust.issuers
        require(self.trust.fresh(self.now, self.max_age)
                and self.author == inventory._proposer and self.adopter == inventory._evaluator
                and self.author in self.issuers and self.adopter in self.issuers, "SCI_RSI_CLAIM_EVIDENCE_TRUST")
        require_independent_reviewer(self.issuers, self.adopter, self.author)
        _, files, _ = _selected(graph, "score", validation, slots, inventory)
        split, _ = split_access(graph, "score", files)
        self.selected = {item["slot"]: item["selection"] for item in files.values()}
        self.source = {}
        self.assets = {}
        self.basis = {compiled["identity"], raw_digest(source), validation, inventory.identity, self.prior_head,
                      *self.selected.values(), self.projection.identity, self.projection.baseline.identity,
                      self.projection.candidate.identity, *self.projection.baseline.lineage, *self.projection.candidate.lineage}
        self.basis.update({self.scope["archive_request_sha256"], self.scope["physical_sha256"]})
        clock_adoption = self.request.get("clock_adoption")
        if is_pin(clock_adoption):
            self.basis.add(clock_adoption)
        for key, item in files.items():
            material, asset = _bound_source(rows[key], item, inventory, original_error="SCI_RSI_CLAIM_EVIDENCE_ORIGINAL")
            require(asset["status"] == "sealed" and not asset["fixture"], "SCI_RSI_CLAIM_EVIDENCE_HELD")
            self.basis.update(inventory._authorize(
                item["slot"], trust=self.trust, now=self.now, max_age=self.max_age, cutoff=access["cutoff"],
                signatures=access["signatures"], attachments=access["attachments"],
            ))
            for purpose in ("origin", "review"):
                permission = access["signatures"][item["slot"]][purpose]
                self.basis.add(_hash(permission))
                self.issued_stamps.append(permission["issued_at"])
            self.assets[key] = asset
            self.source[key] = material
            self.basis.add(material.identity)
        self.reference = self.request["reference"]
        self.reference_selection = files[self.reference]["selection"]
        self.inventory = inventory.identity
        self.bundle = _hash({"format": "scicert-sealed-input-bundle/1", "members": self.selected})
        if split is not None:
            self.basis.update(split["policy_originals"])
        declaration = adoption_statement(compiled["identity"], validation, "score", inventory, files,
                                         split=split, exposure_head=self.prior_head if split is not None else None)
        self.adopted = self.signed(declaration, custody["adoption"], self.adopter, "review")
        self.adoption_pin = _hash(custody["adoption"][0])
        self.commitment = custody["commitment"]
        require(type(self.commitment) is dict and self.commitment.keys() == {"signer", "time", "envelope", "attachments"},
                "SCI_RSI_CLAIM_EVIDENCE_COMMITMENT")
        self.custodian = self.commitment["signer"]
        require(self.custodian in self.issuers and all(asset["custodian"] == self.custodian for asset in self.assets.values()),
                "SCI_RSI_CLAIM_EVIDENCE_COMMITMENT")
        require_independent_reviewer(self.issuers, self.custodian, self.author, self.adopter)
        statement = prediction_commitment(compiled["identity"], self.scope["experiment_sha256"], raw_digest(source),
                                          self.projection.identity, self.commitment["time"])
        self.issued = self.signed(statement, (self.commitment["envelope"], self.commitment["attachments"]),
                                  self.custodian, "protocol-commitment")
        self.not_before = min(asset["not_before"] for asset in self.assets.values())
        self.all_released = max(asset["not_before"] for asset in self.assets.values())
        require(self.adopted <= self.issued == self.commitment["time"] < self.not_before <= self.now,
                "SCI_RSI_CLAIM_EVIDENCE_CHRONOLOGY")
        self.panel_authority = None
        panels = custody.get("projection_authority")
        require(("authority" in self.request["prediction_projection"]) == (panels is not None),
                "SCI_RSI_COMPARTMENT_PANEL_AUTHORITY_SCOPE")
        if panels is not None:
            from .scientific_compartment_panel_authority import recheck_panel_pair

            outlet_requirement = self.row["comparison"]["observable"].get("forecast_support_correspondence", {})
            self.panel_authority = recheck_panel_pair(
                self.projection, panels, sealed_at=self.issued, trust=self.trust, now=self.now,
                max_age=self.max_age, journal=self.journal,
                required_candidate_outlet=outlet_requirement.get("identity"),
            )
            held_lineage = {item for asset in self.assets.values() for item in
                            (asset["original"], asset["normalized"], asset["group"], *asset["ancestors"])}
            require(self.panel_authority.basis.isdisjoint(held_lineage),
                    "SCI_RSI_COMPARTMENT_PANEL_AUTHORITY_HELD_LINEAGE")
            self.basis.update(self.panel_authority.basis | {self.panel_authority.identity})
            self.issued_stamps.extend(self.panel_authority.stamps)
        self.exposure = None
        proofs = custody.get("decision_exposure")
        declared = "decision_score" in self.request
        require(declared == (proofs is not None), "SCI_RSI_CLAIM_EVIDENCE_DECISION_SCOPE")
        if declared:
            policy = policy_statement(graph, self.row, self.request, rows,
                                      mean=self.request["adapter"] == CAMELS, unit=NATIVE_UNIT)
            self.exposure = authenticate_exposure(policy, self.projection, proofs, inputs=custody, reference=self.reference)
            self.basis.update({self.exposure.identity, *self.exposure.basis})

    def signed(self, statement, pair, signer, purpose):
        require(type(pair) in (tuple, list) and len(pair) == 2 and all(type(item) is dict for item in pair),
                "SCI_RSI_CLAIM_EVIDENCE_ENVELOPE")
        issued = _signed(statement, pair, signer, purpose, self.trust, self.now, self.max_age)
        envelope = pair[0]
        self.issued_stamps.append(issued)
        self.basis.update({_hash(envelope), envelope["subject"], *attestation_dependencies(envelope, self.issuers[signer])})
        return issued

    def assert_current(self):
        at = self.clock()
        require(type(at) is int and at >= self.now and self.trust.fresh(at, self.max_age)
                and all(0 <= at - stamp <= self.max_age for stamp in self.issued_stamps),
                "SCI_RSI_CLAIM_EVIDENCE_TRUST")
        if self.exposure is not None:
            self.exposure.check_age(at, self.max_age)
        _, _, withdrawn = self.journal.snapshot()
        require(self.basis.isdisjoint(self.trust.withdrawn | self.trust.advisories | withdrawn),
                "SCI_RSI_CLAIM_EVIDENCE_WITHDRAWN")

    def held_access(self, score):
        require(type(score) is dict and score.get("receipt_sha256") == _hash(
            {key: value for key, value in score.items() if key != "receipt_sha256"}
        ), "SCI_RSI_CLAIM_EVIDENCE_SCORE")
        require(score.get("format") == RECEIPT and score.get("status") == "HELD_ORIGINALS_DECODED"
                and score.get("prediction_binding") == "SEALED_PROJECTION_ORIGINALS"
                and score.get("validation_established") is False
                and (score.get("compilation_sha256"), score.get("validation_sha256"), score.get("request_sha256"),
                     score.get("source_sha256"), score.get("candidate_sha256"), score.get("forecast_sha256")) ==
                    (self.compiled["identity"], self.row["identity"], self.scope["archive_request_sha256"],
                     self.scope["candidate_source_sha256"], self.scope["candidate_source_sha256"], self.projection.identity),
                "SCI_RSI_CLAIM_EVIDENCE_SCORE")
        head = score.get("held_access_sha256")
        require(is_pin(head), "SCI_RSI_CLAIM_EVIDENCE_ACCESS")
        with self.journal.read_transaction() as con:
            self.journal._snapshot(con)
            event = con.execute("SELECT previous,kind,payload FROM audit WHERE digest=?", (head,)).fetchone()
        require(event is not None and event[:2] == (self.prior_head, "custody-access"), "SCI_RSI_CLAIM_EVIDENCE_ACCESS")
        recorded = decode(event[2])
        require(recorded["private"] is True and recorded["selection"] == self.bundle
                and self.all_released <= recorded["at"] <= self.now
                and all(material.lineage <= set(recorded["lineage"]) for material in self.source.values()),
                "SCI_RSI_CLAIM_EVIDENCE_ACCESS")
        if self.exposure is not None:
            require(self.exposure.identity in recorded["basis"]
                    and score.get("decision_exposure") == "SIGNED_POLICY_WITH_PRIVATE_EXPOSURE",
                    "SCI_RSI_CLAIM_EVIDENCE_ACCESS")
        if self.panel_authority is not None:
            require(score.get("projection_authority") == self.panel_authority.identity
                    and self.panel_authority.reservation_pins <= set(recorded["basis"]),
                    "SCI_RSI_CLAIM_EVIDENCE_PROJECTION_AUTHORITY")
        self.basis.update({head, score["receipt_sha256"], *recorded["basis"]})
        return recorded["at"]

    def review(self, statement, endorsement, reviewer, accessed):
        require(type(reviewer) is str and reviewer in self.issuers, "SCI_RSI_CLAIM_EVIDENCE_REVIEWER")
        parties = {self.author, self.custodian, *(party for asset in self.assets.values()
                                                 for party in (asset["producer"], asset["provider"], asset["custodian"]))}
        require(parties <= self.issuers.keys(), "SCI_RSI_CLAIM_EVIDENCE_REVIEWER")
        require_independent_reviewer(self.issuers, reviewer, *parties)
        signed_at = self.signed(statement, endorsement, reviewer, "review")
        require(accessed <= signed_at, "SCI_RSI_CLAIM_EVIDENCE_REVIEW_CHRONOLOGY")
        self.assert_current()
        return signed_at


def _forecast_rows(context, ordinal):
    physical = context.scope["physical"]
    require(type(ordinal) is int and 0 <= ordinal < physical["label_count"], "SCI_RSI_CLAIM_EVIDENCE_LABEL")
    baseline, candidate = (panel.samples[ordinal] for panel in
                           (context.projection.baseline, context.projection.candidate))
    proof, issued = None, context.issued
    if context.exposure is not None:
        proof = context.exposure.identity
        issued, _ = context.exposure.records[ordinal]
    reference = context.assets[context.reference]
    require(type(issued) is int and issued < candidate.support.start
            and candidate.support.end <= min(reference["received_at"], reference["not_before"]),
            "SCI_RSI_CLAIM_EVIDENCE_TARGET_CLOCK")
    row = decode(context.projection.candidate.original)["rows"][ordinal]
    return baseline, candidate, row["producer_row_sha256"], issued, proof


def _discrepancy(comparison, observed, candidate):
    # The held comparison already defines the additive instrument budget.
    # Use one candidate in both slots to recover its marginal result without
    # attributing a prospective issue time to the baseline.
    exact = compare_reported_bands(comparison, observed, candidate, candidate)
    disposition = {"status": exact["status"]}
    if exact["status"] == "CONDITIONAL_PAIRED_COMPARISON":
        lo, hi = map(rational, exact["new_residual_si"])
        side = "ABOVE_REFERENCE" if lo > 0 else "BELOW_REFERENCE" if hi < 0 else "OVERLAP_INCONCLUSIVE"
        disposition |= {"reading_bounds_si": exact["reading_bounds_si"], "signed_bounds_si": exact["new_residual_si"],
                        "direction": side, "minimum_separation_si": format_q(max(0, lo, -hi))}
    return disposition


def _statement(context, report, score, ordinal, measurement):
    accessed = context.held_access(score)
    baseline, candidate, producer, issued, exposure = _forecast_rows(context, ordinal)
    measured = _released_sample(measurement, candidate)
    sample_sha256 = _hash(measurement)
    context.basis.update({sample_sha256, measurement["trace"], baseline.identity, candidate.identity, producer})
    material = context.source[context.reference]
    return {"format": _STATEMENT, "compilation": context.compiled["identity"], "claim": report["subject"]["identity"],
            "validation": context.row["identity"], "scope": _hash(context.scope), "ordinal": ordinal,
            "score_receipt": score, "adoption_sha256": context.adoption_pin, "input_plan_sha256": context.inventory,
            "forecast": {"sealed_pair_sha256": context.projection.identity,
                         "commitment_sha256": _hash(context.commitment["envelope"]), "committed_at_utc_s": context.issued,
                         "candidate_issued_at_utc_s": issued, "issued_exposure_sha256": exposure,
                         "baseline_sample_sha256": baseline.identity, "candidate_sample_sha256": candidate.identity,
                         "baseline_bounds_si": baseline.wire()["bounds"], "candidate_bounds_si": candidate.wire()["bounds"],
                         "producer_row_sha256": producer},
            "measurement": {"sample": measurement, "sample_sha256": sample_sha256, "dataset": context.reference,
                            "original_sha256": material.original, "source_contract_sha256": material.identity,
                            "selection_sha256": context.reference_selection, "accessed_at_utc_s": accessed},
            "disposition": _discrepancy(context.row["comparison"]["observable"], measured, candidate.bounds)}


def held_claim_evidence_statement(source, artifact, subject, *, validation, ordinal, score_receipt, view, custody,
                                  dependencies=(), expected_lock=None):
    """Prepare one explicitly selected sample for independent review inside the held evaluator."""
    compiled, report, _ = _subject(source, artifact, subject, validation, dependencies, expected_lock)
    context = _Custody(source, compiled, validation, custody)
    require(type(view) is HeldArchiveView and view.projection is not None and view.projection_access is not None
            and view.projection.identity == context.projection.identity and view.forecast_sha256 == context.projection.identity
            and view.candidate_sha256 == context.scope["candidate_source_sha256"]
            and view.comparison == context.row["comparison"]["observable"], "SCI_RSI_CLAIM_EVIDENCE_VIEW")
    require(type(ordinal) is int and 0 <= ordinal < len(view.samples), "SCI_RSI_CLAIM_EVIDENCE_LABEL")
    expected = view.compare_sample(ordinal)
    statement = _statement(context, report, score_receipt, ordinal, view.samples[ordinal].wire())
    receipts = {receipt["node"]: receipt for receipt in view.input_receipts}
    if expected["status"] == "CONDITIONAL_PAIRED_COMPARISON":
        require(expected["new_residual_si"] == statement["disposition"]["signed_bounds_si"],
                "SCI_RSI_CLAIM_EVIDENCE_VIEW")
    require(len(view.input_receipts) == len(receipts) and receipts.keys() == context.source.keys()
            and all(receipt["access_head"] == score_receipt["held_access_sha256"] and receipt["phase"] == "score"
                    and receipt["original"] == context.source[key].original
                    for key, receipt in receipts.items()), "SCI_RSI_CLAIM_EVIDENCE_VIEW")
    context.assert_current()
    return statement


def _numerical_enclosure(comparison, statement):
    forecast = statement["forecast"]
    observed = statement["measurement"]["sample"]
    budget = comparison.get("uncertainty") or {}
    numerical = budget.get("numerical") or {}
    clock = (comparison["predicted_support"] or {}).get("time", {})
    if ((clock.get("clock"), clock.get("epoch"), clock.get("kind")) != ("utc", "unix", "point")
            or numerical.get("status") != "CONDITIONAL_REDUCED_MODEL_ENCLOSURE"
            or numerical.get("datum") != forecast["producer_row_sha256"]
            or numerical.get("enclosure_si") != forecast["candidate_bounds_si"]):
        return None
    point = rational(clock["seconds"][0])
    sampling = comparison["predicted_sampling"]
    if sampling["kind"] == "point":
        support = (point, point)
    else:
        pieces = sampling["pieces"]
        support = point + rational(pieces[0]["relative_s"][0]), point + rational(pieces[-1]["relative_s"][1])
    if tuple(observed["support"]) != support:
        return None
    return {key: numerical[key] for key in ("datum", "numerical_enclosure_si", "conditional_centre_to_exact_radius_si",
                                           "coverage")}


def _causes(disposition, numerical, comparison):
    separated = disposition.get("direction") in {"ABOVE_REFERENCE", "BELOW_REFERENCE"}
    return [
        {"kind": "numerical", "status": "SEPARATED_UNDER_CONDITIONAL_NUMERICAL_ENCLOSURE" if separated and numerical
                                   else "OPEN_NUMERICAL_APPLICABILITY",
         "evidence": numerical, "discriminator": "Verify the exact producer's discretization, solver and publication bounds on this sample."},
        {"kind": "input", "status": "OPEN_AUTHORIZED_INPUT_IMAGE", "evidence": comparison["forecast_inputs"],
         "discriminator": "Propagate independently authenticated forecast-time forcing, opening and boundary intervals jointly."},
        {"kind": "instrument", "status": "SEPARATED_UNDER_DECLARED_MEASUREMENT_CORRECTIONS" if separated
                                    else "OPEN_INDEPENDENT_MEASUREMENT_DISCRIMINATION",
         "evidence": comparison["reference"]["accuracy"],
         "discriminator": "Use a separate reading or calibration review on the same response, support and clock."},
        {"kind": "process", "status": "OPEN_PHYSICAL_ATTRIBUTION", "evidence": None,
         "discriminator": "Compare admissible rival laws against independent process observations after constraining inputs and instrument error."},
    ]


def _finish(report, result):
    body = {key: value for key, value in report.items() if key != "identity"}
    body["held_evidence"] = result
    return {**body, "identity": digest(body)}


def explain_held_claim_evidence(source, artifact, subject, *, validation, evidence=None, custody=None, reviewer=None,
                                dependencies=(), expected_lock=None):
    """Reconcile an already released, independently signed held comparison row."""
    compiled, report, comparison = _subject(source, artifact, subject, validation, dependencies, expected_lock)
    if evidence is None or custody is None or reviewer is None:
        return _finish(report, {"format": FORMAT, "status": "OPEN_INDEPENDENT_ASSESSMENT", "raw_held_original_opened": False})
    require(type(evidence) is dict and evidence.keys() == {"statement", "endorsement"},
            "SCI_RSI_CLAIM_EVIDENCE_ENVELOPE")
    released = evidence["statement"]
    require(type(released) is dict and released.get("format") == _STATEMENT
            and type(released.get("measurement")) is dict and "sample" in released["measurement"],
            "SCI_RSI_CLAIM_EVIDENCE_STATEMENT")
    context = _Custody(source, compiled, validation, custody)
    statement = _statement(context, report, released.get("score_receipt"), released.get("ordinal"), released["measurement"]["sample"])
    require(statement == released, "SCI_RSI_CLAIM_EVIDENCE_SUBSTITUTION")
    signed = context.review(statement, evidence["endorsement"], reviewer, statement["measurement"]["accessed_at_utc_s"])
    disposition = statement["disposition"]
    numerical = _numerical_enclosure(comparison, statement)
    result = {"format": FORMAT, "status": "ATTESTED_CONDITIONAL_COMPARISON"
              if disposition["status"] == "CONDITIONAL_PAIRED_COMPARISON" else disposition["status"],
              "subject": statement["claim"], "validation": validation, "ordinal": statement["ordinal"],
              "support_utc_s": statement["measurement"]["sample"]["support"], "location": comparison["location"],
              "observation": comparison["observation"], "prediction": comparison["prediction"],
              "observation_support": comparison["predicted_support"],
              "reference_location": comparison["reference"]["location"],
              "reference_support": (comparison["reference"]["measurement"] or {}).get("support"),
              "region": statement["measurement"]["sample"]["location"], "unit": statement["measurement"]["sample"]["unit"],
              "sampling": statement["measurement"]["sample"]["sampling"], "disposition": disposition,
              "committed_prediction": statement["forecast"], "measurement_sample": statement["measurement"]["sample_sha256"],
              "reference_original": statement["measurement"]["original_sha256"],
              "affected_decisions": [item["identity"] for item in report["affected_decisions"]],
              "assessment": {"reviewer": reviewer, "issued_at_utc_s": signed, "statement_sha256": _hash(statement),
                             "review_envelope_sha256": _hash(evidence["endorsement"][0])},
              "applicable_numerical_enclosure": numerical, "authorized_input_image_si": None,
              "full_physical_prediction_image_si": None, "full_physical_remaining_gap_si": None,
              "candidate_causes": _causes(disposition, numerical, comparison), "physical_attribution": "UNRESOLVED",
              "joint_feasibility_established": False, "forecast_time_input_eligibility": "OPEN",
              "scope": "one_retained_label_under_declared_measurement_corrections",
              "raw_held_original_opened": False}
    return _finish(report, result)



def render_held_claim_evidence(report):
    """Use the same released sample, signed gap and discriminator rows as the machine view."""
    retained = report["held_evidence"]
    result = render_scientific_claim_explanation(report)
    lines = [result, f'Held assessment  {retained["status"]}']
    if "disposition" in retained:
        start, end = retained["support_utc_s"]
        lines.append(f'  {retained["region"]}  {retained["sampling"]}  {start} to {end} UTC s  {retained["unit"]}')
        disposition = retained["disposition"]
        if "signed_bounds_si" in disposition:
            lower, upper = disposition["signed_bounds_si"]
            lines.append(f'  Prediction minus observation  {lower} to {upper}')
            lines.append(f'  Minimum separation  {disposition["minimum_separation_si"]}  {disposition["direction"]}')
        lines.append(f'  Independent review  {retained["assessment"]["review_envelope_sha256"]}')
        for item in retained["candidate_causes"]:
            lines.append(f'  {item["kind"]}  {item["status"]}  {item["discriminator"]}')
    return "\n".join(lines)
