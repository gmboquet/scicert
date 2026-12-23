"""A prospective fixed-threshold exposure book for sealed native forecast rows."""

from dataclasses import dataclass

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.numerics.rational import rational

from .exact_wire import format_rational, parse_rational
from .scientific_forecast_producer import (
    OPENING_MODES, PRODUCER_MODES, RESERVOIR_RUN, procedure_identity, producer_binding_fields, producer_subject,
)
from .scientific_forecast_roster import open_producer_roster
from .scientific_support import _coordinate, budget, fields, label, need
from .types import unit_info

FORMAT = "fixed_threshold_exposure/1"
POLICY = "scicert-forecast-exposure-policy/1"
ISSUE = "scicert-forecast-exposure-issue/1"
DELIVERY = "scicert-forecast-exposure-delivery/1"
_CLOCK_FIELDS = ("first_origin_utc_s", "cadence_s", "target_lead_s", "issue_deadline_s",
                 "delivery_deadline_s", "minimum_notice_s")
_PIN_FIELDS = ("threshold_basis", "baseline_source", "audience")
_PROCEDURE_POLICY = "scicert-forecast-exposure-policy/2"
_DATED_POLICY = "scicert-forecast-exposure-policy/3"


def lower_exposure(node, *, step, first_support, unit):
    spec = fields(node, {"format", "threshold", *_CLOCK_FIELDS, *_PIN_FIELDS}, {"producer_binding", "producer_roster", "secant"})
    need(label(spec["format"]) == FORMAT, "FORECAST_EXPOSURE_FORMAT", "select fixed threshold exposure", node)
    pins = {name: label(spec[name]) for name in _PIN_FIELDS}
    need(all(map(is_pin, pins.values())), "FORECAST_EXPOSURE_BASIS",
         "pin the threshold basis, baseline source and delivery audience", node)
    clocks = {name: budget(spec[name]) for name in _CLOCK_FIELDS}
    first, cadence, lead, issue, delivery, notice = (clocks[name] for name in _CLOCK_FIELDS)
    need(cadence == step and first + lead == first_support and 0 <= issue <= delivery
         and 0 < notice <= lead - delivery, "FORECAST_EXPOSURE_CLOCK",
         "cover every native target with ordered UTC deadlines and positive notice before target start", node)
    threshold = _coordinate(spec["threshold"], list(unit_info(unit)[0]))
    need(threshold > 0, "FORECAST_EXPOSURE_THRESHOLD", "select a positive threshold", spec["threshold"])
    binding = {}
    if "secant" in spec:
        from .scientific_secant_origin import lower

        need("producer_binding" not in spec, "SECANT", "select a single forecast producer", node)
        binding["secant"] = lower(spec["secant"], unit)
    if "producer_binding" in spec:
        mode = label(spec["producer_binding"])
        need(mode in PRODUCER_MODES, "FORECAST_EXPOSURE_PRODUCER",
             "select signed native forecast inputs for issued rows", spec["producer_binding"])
        binding["producer_binding"] = mode
    if "producer_roster" in spec:
        pin = label(spec["producer_roster"])
        need(binding.get("producer_binding") in PRODUCER_MODES and is_pin(pin), "FORECAST_PRODUCER_ROSTER",
             "pin a dated roster for one enrolled native producer method", spec["producer_roster"])
        binding["producer_roster_sha256"] = pin
    return {"format": FORMAT, "threshold_si": format_rational(threshold), **pins, **clocks, **binding}


def policy_statement(graph, row, archive, nodes, *, mean, unit):
    """Select only information that can be committed before the first forecast origin."""
    comparison = row["comparison"]
    observable = comparison["observable"]
    reference = Source.from_wire(nodes[archive["reference"]]["source_contract"])
    experiment = nodes[comparison["prediction"]]
    fixed_experiment = {"experiment_sha256": experiment["identity"]}
    versioned = "revision_policy" in experiment.get("archive", {})
    if versioned:
        procedure = procedure_identity(experiment, nodes, graph["helper_identity"])
        require(procedure is not None, "SCI_RSI_EXPOSURE_PROCEDURE")
        fixed_experiment = {"forecast_procedure_sha256": procedure}
    if "secant" in archive["decision_score"]:
        require("archive" not in experiment and not experiment["experiment"]["inputs"]
                and not experiment["experiment"]["untyped_data"], "SECANT_INPUT_SCOPE")
    rule = archive["decision_score"]
    binding = rule.get("producer_binding")
    dated = "producer_roster_sha256" in rule
    require(binding not in PRODUCER_MODES or versioned, "SCI_RSI_EXPOSURE_PROCEDURE")
    if binding in OPENING_MODES:
        opening = experiment["archive"].get("opening_state")
        require(opening is not None and is_pin(opening.get("contract_sha256")), "SCI_RSI_ISSUE_OPENING_NOT_ADMITTED")
        fixed_experiment["opening_contract_sha256"] = opening["contract_sha256"]
    if binding == RESERVOIR_RUN:
        solver = experiment["archive"].get("conservative_run")
        first_label, end_label = archive["labels_utc_s"]
        require(solver is not None and is_pin(solver.get("regime_sha256"))
                and (dated or end_label - first_label == archive["step_s"]), "SCI_RSI_ISSUE_RESERVOIR_METHOD")
        fixed_experiment["conservative_regime_sha256"] = solver["regime_sha256"]
    first, end = archive["labels_utc_s"]
    decoder = {key: archive[key] for key in ("adapter", "label_role", "clock_adoption", "flow_flags", "sites") if key in archive}
    format_name = _DATED_POLICY if dated else _PROCEDURE_POLICY if versioned else POLICY
    return {"format": format_name, "rule": rule, "decoder": decoder, **({} if dated else fixed_experiment),
            "reference_provider": reference.provider, "reference_role": reference.role,
            "operator_sha256": comparison["operator"],
            "location": archive["site"], "unit": unit, "sampling": "mean" if mean else "point",
            "first_target_utc_s": archive["support_utc_s"][0], "label_count": (end - first) // archive["step_s"],
            "sampling_kernel": observable["predicted_sampling"], "reference_support": observable["reference_support"],
            "reference_accuracy": observable["reference_accuracy"]}


def opportunity(policy, ordinal):
    """Return the native target and deadlines for one enrolled decision, including quiet ones."""
    require(type(ordinal) is int and 0 <= ordinal < policy["label_count"], "SCI_RSI_EXPOSURE_ORDINAL")
    rule = policy["rule"]
    origin = rule["first_origin_utc_s"] + ordinal * rule["cadence_s"]
    left = policy["first_target_utc_s"] + ordinal * rule["cadence_s"]
    right = left + (rule["cadence_s"] if policy["sampling"] == "mean" else 0)
    return {"ordinal": ordinal, "origin_utc_s": origin, "target_utc_s": [left, right],
            "issue_deadline_utc_s": origin + rule["issue_deadline_s"],
            "delivery_deadline_utc_s": origin + rule["delivery_deadline_s"]}


def _side(band, threshold, *, above, below, open_):
    if band is None:
        return open_
    if band[0] >= threshold:
        return above
    return below if band[1] < threshold else open_


def _action(band, threshold):
    return _side(band, threshold, above="ALERT", below="QUIET", open_="ABSTAIN")


def issue_statement(policy, ordinal, projection_row, *, producer_review=None):
    """An issuer signs a single original row before any future panel exists."""
    selected = opportunity(policy, ordinal)
    require(type(projection_row) is dict and projection_row.keys() == {"support_utc_s", "bounds_si", "producer_row_sha256"}
            and projection_row["support_utc_s"] == selected["target_utc_s"]
            and is_pin(projection_row["producer_row_sha256"]), "SCI_RSI_EXPOSURE_ROW")
    band = projection_row["bounds_si"]
    if band is not None:
        require(type(band) is list and len(band) == 2, "SCI_RSI_EXPOSURE_BAND")
        band = tuple(map(rational, band))
        require(band[0] <= band[1], "SCI_RSI_EXPOSURE_BAND")
    threshold = parse_rational(policy["rule"]["threshold_si"])
    bound = policy["rule"].get("producer_binding") in PRODUCER_MODES
    require(is_pin(producer_review) if bound else producer_review is None, "SCI_RSI_EXPOSURE_PRODUCER")
    witness = {"producer_review_sha256": producer_review} if bound else {}
    return {"format": ISSUE, "policy_sha256": raw_digest(canonical(policy)), **selected, **witness,
            "row_sha256": raw_digest(canonical(projection_row)), "action": _action(band, threshold)}


def delivery_statement(policy, ordinal, issue_pin):
    """A recipient reviewer attests receipt of the exact signed issue and audience."""
    require(is_pin(issue_pin), "SCI_RSI_EXPOSURE_ISSUE")
    return {"format": DELIVERY, "policy_sha256": raw_digest(canonical(policy)), **opportunity(policy, ordinal),
            "issue_envelope_sha256": issue_pin, "audience": policy["rule"]["audience"]}


@dataclass(frozen=True)
class Exposure:
    """Opaque to the ordinary public receipt; contains no held observation values."""

    policy: bytes
    records: tuple[tuple[int | None, int | None], ...]
    basis: frozenset[str]
    adopted_at: int

    @property
    def identity(self):
        return raw_digest(canonical({"policy_sha256": raw_digest(self.policy), "adopted_utc_s": self.adopted_at,
                                     "stamps_sha256": _book_digest(list(record) for record in self.records),
                                     "authority_sha256": _book_digest(sorted(self.basis))}))


    def check_age(self, now, max_age):
        require(type(now) is int and self.adopted_at <= now <= self.adopted_at + max_age, "SCI_RSI_EXPOSURE_STALE")


def _book_digest(records):
    return raw_digest(b"".join(raw_digest(canonical(record)).encode("ascii") for record in records))


def _envelope(proof):
    require(type(proof) in (tuple, list) and len(proof) == 2 and all(type(part) is dict for part in proof),
            "SCI_RSI_EXPOSURE_PROOF")
    return proof[0]


def _proof_roster(proofs):
    allowed = {"adoption", "opportunities", "origins", "producer_roster"}
    require(type(proofs) is dict and {"adoption", "opportunities"} <= proofs.keys() <= allowed
            and type(proofs["opportunities"]) in (tuple, list), "SCI_RSI_EXPOSURE_ROSTER")
    return proofs["opportunities"]


def _proofs(evidence):
    require(type(evidence) is dict and {"issue", "delivery"} <= evidence.keys() <= {"issue", "delivery", "producer"},
            "SCI_RSI_EXPOSURE_PROOF")
    return evidence["issue"], evidence["delivery"], evidence.get("producer")


def _producer(proof):
    require(type(proof) is dict and proof.keys() == {"archive_original", "review"}
            and type(proof["archive_original"]) is bytes, "SCI_RSI_EXPOSURE_PRODUCER")
    return proof["archive_original"], proof["review"]


def authority_fingerprint(proofs):
    """Retain the exact optional exposure authority in ordinary scientific lineage."""
    roster = _proof_roster(proofs)

    def signature_row(evidence):
        if evidence is None:
            return None
        issue, delivery, producer = _proofs(evidence)
        row = [_envelope(issue), None if delivery is None else _envelope(delivery)]
        if producer is not None:
            original, review = _producer(producer)
            row.append({"archive_original": raw_digest(original), "review": _envelope(review)})
        return row

    authority = {"adoption": _envelope(proofs["adoption"]),
                 "ordered_opportunities_sha256": _book_digest(map(signature_row, roster))}
    if "origins" in proofs:
        origins = proofs["origins"]
        require(type(origins) in (tuple, list) and len(origins) == len(roster) <= 25000
                and all(type(item) is dict and item.keys() == {"records", "provider", "observer"}
                        for item in origins), "SECANT_ROSTER")
        authority["origins"] = _book_digest([_envelope(row["provider"]), _envelope(row["observer"]),
                                               raw_digest(canonical(row["records"]))] for row in origins)
    if "producer_roster" in proofs:
        original = proofs["producer_roster"]
        require(type(original) is bytes, "SCI_RSI_FORECAST_PRODUCER_ROSTER_ORIGINAL")
        authority["producer_roster_sha256"] = raw_digest(original)
    return raw_digest(canonical(authority))


def authenticate_exposure(policy, projection, proofs, *, inputs, reference):
    """Validate all issued-row evidence before the ordinary held read can open."""
    from .scientific_access import _signed

    access = inputs["access"]
    trust, now, max_age = access["trust"], access["clock"](), access["max_age"]
    count = policy["label_count"]
    roster = _proof_roster(proofs)
    require(len(roster) == count, "SCI_RSI_EXPOSURE_ROSTER")
    asset = inputs["inventory"].statement(inputs["slots"][reference])["asset"]
    release = asset["not_before"]
    last_end = opportunity(policy, count - 1)["target_utc_s"][1]
    require(type(release) is int and last_end <= release and trust.fresh(now, max_age) and last_end <= now,
            "SCI_RSI_EXPOSURE_RELEASE")
    evaluator, issuer = inputs["adopter"], inputs["commitment"]["signer"]
    require_independent_reviewer(trust.issuers, evaluator, inputs["author"], issuer, asset["provider"],
                                 asset["producer"], asset["custodian"])
    require_independent_reviewer(trust.issuers, issuer, inputs["author"])
    rule = policy["rule"]
    policy_pin = raw_digest(canonical(policy))
    basis = {policy_pin, *(rule[name] for name in _PIN_FIELDS)}
    require(decode(projection.baseline.original)["source_sha256"] == rule["baseline_source"],
            "SCI_RSI_EXPOSURE_BASELINE")

    def check(statement, proof, signer, purpose):
        envelope = _envelope(proof)
        at = _signed(statement, proof, signer, purpose, trust, now, max_age)
        pin = raw_digest(canonical(envelope))
        basis.update({pin, envelope["subject"], *attestation_dependencies(envelope, trust.issuers[signer])})
        return at, pin

    adopted, _ = check(policy, proofs["adoption"], evaluator, "review")
    require(adopted < min(rule["first_origin_utc_s"], release), "SCI_RSI_EXPOSURE_LATE_ADOPTION")
    require(("secant" in rule) == ("origins" in proofs), "SECANT_ROSTER")
    require(("producer_roster_sha256" in rule) == ("producer_roster" in proofs),
            "SCI_RSI_FORECAST_PRODUCER_ROSTER_ORIGINAL")
    producer_roster = open_producer_roster(proofs.get("producer_roster"), policy,
                                           producer_binding_fields(rule.get("producer_binding")), opportunity)
    if producer_roster is not None:
        basis.add(producer_roster.identity)
    if "secant" in rule:
        from .scientific_secant_origin import authenticate

        authenticate(policy, projection, proofs["origins"], check=check, inputs=inputs, asset=asset, basis=basis)
    rows = decode(projection.candidate.original)["rows"]
    stamps = []
    for ordinal, (row, evidence) in enumerate(zip(rows, roster, strict=True)):
        if evidence is None:
            stamps.append((None, None))
            continue
        issue_proof, delivery_proof, producer_proof = _proofs(evidence)
        requires_producer = rule.get("producer_binding") in PRODUCER_MODES
        require(requires_producer == (producer_proof is not None), "SCI_RSI_EXPOSURE_PRODUCER")
        reviewed, review_pin = None, None
        if producer_proof is not None:
            original, review = _producer(producer_proof)
            witness, provenance, completed = producer_subject(policy, opportunity(policy, ordinal), row, original,
                                                               roster=producer_roster)
            require_independent_reviewer(trust.issuers, evaluator, *witness["source_authorities"])
            reviewed, review_pin = check(witness, review, evaluator, "review")
            require(completed <= reviewed, "SCI_RSI_EXPOSURE_PRODUCER_CHRONOLOGY")
            basis.update(provenance)
        subject = issue_statement(policy, ordinal, row, producer_review=review_pin)
        issued, issue_pin = check(subject, issue_proof, issuer, "protocol-commitment")
        require(issued >= subject["origin_utc_s"], "SCI_RSI_EXPOSURE_ISSUE_CLOCK")
        require(reviewed is None or reviewed <= issued, "SCI_RSI_EXPOSURE_PRODUCER_CHRONOLOGY")
        delivered = None
        if delivery_proof is not None:
            delivered, _ = check(delivery_statement(policy, ordinal, issue_pin), delivery_proof, evaluator, "review")
            require(delivered >= issued, "SCI_RSI_EXPOSURE_DELIVERY_CLOCK")
        stamps.append((issued, delivered))
    _, _, revoked = access["journal"].snapshot()
    require(basis.isdisjoint(trust.withdrawn | trust.advisories | revoked), "SCI_RSI_EXPOSURE_WITHDRAWN")
    return Exposure(canonical(policy), tuple(stamps), frozenset(basis), adopted)


def assess(exposure, observed, baseline, candidate):
    """Count every enrolled label using marginal threshold bounds and authenticated timestamps."""
    policy = decode(exposure.policy)
    threshold = parse_rational(policy["rule"]["threshold_si"])
    accuracy = policy["reference_accuracy"]
    correction = None
    if accuracy["status"] == "DECLARED_ERROR_TERMS":
        terms = accuracy["terms_si"].values()
        correction = tuple(sum(parse_rational(term[side]) for term in terms) for side in range(2))
    require(len(observed) == len(baseline) == len(candidate) == len(exposure.records) == policy["label_count"],
            "SCI_RSI_EXPOSURE_ROSTER")
    counts = dict.fromkeys(("observed_high", "observed_quiet", "observed_open", "missing_issue", "missing_delivery",
                           "late_issue", "late_delivery", "timely_delivery", "short_delivered_alert",
                           "abstained", "useful_high", "authenticated_false_alert",
                           "high_without_timely_alert_evidence", "timely_quiet",
                           "candidate_absent", "baseline_absent", "paired_resolved", "quiet_missing_issue",
                           "quiet_missing_delivery", "candidate_threshold_hits", "baseline_threshold_hits"), 0)
    rows = []
    for ordinal, (reading, old, new, times) in enumerate(zip(observed, baseline, candidate, exposure.records, strict=True)):
        selected = opportunity(policy, ordinal)
        issued, delivered = times
        issue_valid = issued is not None and issued <= selected["issue_deadline_utc_s"]
        delivery_valid = delivered is not None and delivered <= selected["delivery_deadline_utc_s"]
        timely = issue_valid and delivery_valid
        action = _action(new.bounds, threshold)
        reported = None if reading.bounds is None or correction is None else tuple(
            value + error for value, error in zip(reading.bounds, correction, strict=True))
        outcome = _side(reported, threshold, above="high", below="quiet", open_="open")
        useful = timely and action == "ALERT"
        short = (delivered is not None and action == "ALERT"
                 and selected["target_utc_s"][0] - delivered < policy["rule"]["minimum_notice_s"])
        counts[f"observed_{outcome}"] += 1
        counts["missing_issue"] += issued is None
        counts["missing_delivery"] += delivered is None
        counts["late_issue"] += issued is not None and not issue_valid
        counts["late_delivery"] += delivered is not None and not delivery_valid
        counts["timely_delivery"] += timely
        counts["short_delivered_alert"] += short
        counts["abstained"] += action == "ABSTAIN"
        counts["useful_high"] += useful and outcome == "high"
        counts["authenticated_false_alert"] += delivered is not None and action == "ALERT" and outcome == "quiet"
        counts["high_without_timely_alert_evidence"] += not useful and outcome == "high"
        counts["timely_quiet"] += timely and action == "QUIET" and outcome == "quiet"
        baseline_action = _action(old.bounds, threshold)
        counts["candidate_absent"] += new.bounds is None
        counts["baseline_absent"] += old.bounds is None
        counts["quiet_missing_issue"] += outcome == "quiet" and issued is None
        counts["quiet_missing_delivery"] += outcome == "quiet" and delivered is None
        if outcome != "open" and action != "ABSTAIN" and baseline_action != "ABSTAIN":
            counts["paired_resolved"] += 1
            correct = "ALERT" if outcome == "high" else "QUIET"
            counts["candidate_threshold_hits"] += action == correct
            counts["baseline_threshold_hits"] += baseline_action == correct
        rows.append({**selected, "issued_utc_s": issued, "delivered_utc_s": delivered,
                     "issue_delay_s": None if issued is None else issued - selected["origin_utc_s"],
                     "transit_s": None if delivered is None else delivered-issued,
                     "remaining_notice_s": None if delivered is None else selected["target_utc_s"][0]-delivered,
                     "candidate_action": action, "baseline_action": baseline_action,
                     "observation": outcome})
    limits = [name for name in ("missing_issue", "missing_delivery", "observed_open", "late_issue",
                                "late_delivery", "candidate_absent", "baseline_absent") if counts[name]]
    mode = policy["rule"].get("producer_binding")
    opening_issues = len(rows) - counts["missing_issue"] if mode in OPENING_MODES else 0
    reservoir_issues = opening_issues if mode == RESERVOIR_RUN else 0
    if reservoir_issues:
        limits.append("physical_reservoir_regime_unverified")
    elif "secant" not in policy["rule"]:
        limits.append("mathematical_projection_unverified" if opening_issues else "opening_state_and_mathematical_projection_unverified")
    return {"status": "SIGNED_FIXED_THRESHOLD_EXPOSURE", "scope": "native_label_occupancy",
            "opportunities": len(rows), "counts": counts, "rows": rows, "exposure_sha256": exposure.identity,
            "incomplete_exposure": limits,
            "fixed_calendar_accounted_for": not limits,
            "baseline_delivery": "OPEN", "reference_accuracy_adoption": "OPEN",
            "issue_input_binding": ("SIGNED_NATIVE_ARCHIVE_READS" if mode in PRODUCER_MODES
                                    else "SIGNED_GAUGE_ORIGINS" if "secant" in policy["rule"] else "OPEN"),
            "opening_state_binding": ("SIGNED_TYPED_OPENING_ORIGINAL" if opening_issues
                                      else "DATED_GAUGE_HISTORY" if "secant" in policy["rule"] else "OPEN"),
            "opening_bound_issues": opening_issues, "computed_reservoir_issues": reservoir_issues,
            "mathematical_producer": ("EXACT_CONDITIONAL_RESERVOIR" if reservoir_issues
                                      else "EXACT_SECANT_AND_PERSISTENCE" if "secant" in policy["rule"] else "OPEN"),
            "prospective_skill_established": False}
