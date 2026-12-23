"""Independently reopen one completed retrospective model-outlet enclosure."""

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.numerics.conservative_compartment_relaxation import COMPLETE
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import canonical as artifact_bytes, decode_json, run_compiled
from .scientific_access import _signed
from .scientific_compartment_projection import _epoch, _pins, _principal
from .scientific_prepared_forecast_inputs import (
    RECEIPT as PREPARED_RECEIPT, SCOPE as PREPARED_SCOPE, _FIELDS as PREPARED_FIELDS,
    _antecedent_basis, _antecedent_report, _argument_originals, _arguments, _freeze as _prepare, _freeze_fields,
    _proofs as _prepare_proofs,
)
from .scientific_prepared_raw_transform import decoder_plan
from .scientific_retrospective_compartment_producer import (
    FREEZE, RECEIPT, SCOPE, _enclosure, _freeze, _PREPARED, _PREPARED_OPTIONS, _select, _signed_review,
    warrant_statement, witness_statement,
)
from .scientific_retrospective_continuous import ContinuousReview, _comparison, continuous_warrant_statement

CHECKED = "scicert-checked-retrospective-compartment-enclosure/1"
_CODE = "SCI_RSI_RETROSPECTIVE_COMPARTMENT_VERIFIER"


def _pin(document):
    return raw_digest(canonical(document))


def _include_signer(basis, proof, signer, issuers):
    envelope = proof[0]
    pin = _pin(envelope)
    basis.update({pin, envelope["subject"], *attestation_dependencies(envelope, issuers[signer])})
    return pin


def _receipt(original):
    report = decode(original)
    pins = {"identity", "freeze", "adoption", "warrant", "authority", "access_head", "custody_anchor", "affine_check"}
    require(type(report) is dict and canonical(report) == original and report.get("format") == RECEIPT
            and report.get("scope") == SCOPE and report.get("status") == COMPLETE
            and all(is_pin(report.get(key)) for key in pins) and type(report.get("readouts")) is list
            and bool(report["readouts"]) and type(report.get("rollout")) is dict and type(report.get("observable")) is dict
            and report.get("actual_historical_delivery_established") is False
            and report.get("field_validation_established") is False, _CODE + "_ORIGINAL")
    prepared = report.get("prepared")
    require(type(prepared) is dict and type(prepared.get("input_reads")) is list
            and all(type(row) is dict and all(is_pin(row.get(key)) for key in ("access_head", "selection", "original"))
                    and type(row.get("basis")) is list and _epoch(row.get("at")) and _epoch(row.get("checked_at"))
                    for row in prepared["input_reads"])
            and all(_epoch(item.get(key)) for item in (report, prepared) for key in ("started_utc_s", "completed_utc_s")),
            _CODE + "_ORIGINAL")
    require(report["identity"] == digest({key: value for key, value in report.items() if key != "identity"}),
            _CODE + "_ORIGINAL_IDENTITY")
    return report, prepared


def _preparation(prepared, body, *, trust, now, max_age, forbidden, basis):
    freeze = prepared["freeze"]
    require(type(freeze) is dict and PREPARED_FIELDS <= freeze.keys() and callable(prepared["reopen"]), _CODE + "_PREPARATION")
    dependencies = tuple(prepared.get("dependencies", ()))
    selected = {field: freeze[field] for field in _freeze_fields(freeze)}
    expected, compiled, sources, clocks, limits, lineage = _prepare(prepared["source"], prepared["artifact"],
                                                                   dependencies, selected)
    require(canonical(freeze) == canonical(expected) and expected["forbidden_lineage"] == sorted(forbidden),
            _CODE + "_PREPARATION")
    issuers, adopter, adoption = trust.issuers, prepared["adopter"], prepared["adoption"]
    require(_principal(adopter) and adopter in issuers and type(adoption) in (list, tuple) and len(adoption) == 2
            and all(type(item) is dict for item in adoption), _CODE + "_PREPARATION_SIGNER")
    parties = {expected["author"], expected["producer"],
               *(person for source in sources.values() for person in (source.provider, source.consumer)),
               *(row["observer"] for row in expected["originals"].values())}
    require_independent_reviewer(issuers, adopter, *parties)
    adopted = _signed(expected, adoption, adopter, "review", trust, now, max_age)
    require(expected["deadline_utc_s"] < adopted < body["started_utc_s"], _CODE + "_PREPARATION_CLOCK")
    freeze_pin = _pin(expected)
    adoption_pin = _include_signer(basis, adoption, adopter, issuers)
    availability = _prepare_proofs(expected, sources, clocks, prepared["proofs"], trust, now, max_age, basis)
    context = {"format": PREPARED_RECEIPT, "scope": PREPARED_SCOPE, "evaluation": expected["evaluation"],
               "target_support": expected["target_support"], "freeze": freeze_pin, "adoption": adoption_pin,
               "historical_cutoff_utc_s": expected["cutoff_utc_s"], "historical_issue_utc_s": expected["issue_utc_s"],
               "historical_deadline_utc_s": expected["deadline_utc_s"], "custody_anchor": expected["custody_head"],
               "source": expected["source"], "compilation": expected["compilation"],
               "historical_delivery_established": False, "external_validation_established": False}
    optional = {"raw_transforms", "antecedent"} & expected.keys()
    require(body.keys() == context.keys() | {"started_utc_s", "completed_utc_s", "access_head", "input_reads", "execution",
                                             "value", "authority", "identity"} | optional
            and canonical({key: body[key] for key in context}) == canonical(context)
            and all(is_pin(body.get(key)) for key in ("authority", "identity", "execution", "access_head"))
            and raw_digest(artifact_bytes({key: value for key, value in body.items() if key != "identity"})) == body["identity"],
            _CODE + "_PREPARATION_RECEIPT")
    basis.update({freeze_pin, adoption_pin, expected["module_lock"], *lineage,
                  *(row["source_sha256"] for row in compiled["lock"]["modules"])})
    if "antecedent" in expected:
        basis.update(_antecedent_basis(expected, sources, trust))
        basis.add(_pin(body["antecedent"]))
    decoder_selection, additional_pins = decoder_plan(expected, prepared.get("decoders"))
    basis.update(additional_pins)
    return expected, compiled, sources, limits, dependencies, lineage, availability, decoder_selection


def _check_reads(preparation, body, events, basis):
    expected, _, sources, _, _, _, availability, _ = preparation
    roster, reads = expected["originals"], body["input_reads"]
    require(list(roster) == [row["original"] for row in reads] and list(events) == [row["access_head"] for row in reads]
            and reads[-1]["access_head"] == body["access_head"], _CODE + "_READ_ORDER")
    previous = body["started_utc_s"]
    for read in reads:
        pin, head = read["original"], read["access_head"]
        row, event, source = roster[pin], events[head], sources[pin]
        hold, proof, origin_at, receipt_at = availability[pin]
        selection = _pin({"freeze": body["freeze"], "original": pin, "source": source.identity})
        read_basis = {body["freeze"], body["adoption"], selection, row["scope"], row["origin"], row["receipt"],
                      source.identity, *source.lineage, *proof}
        expected_read = {"original": pin, "source": source.identity, "role": source.role,
                         "support_utc_s": row["support_utc_s"], "historical_ready_utc_s": hold.wire(),
                         "historical_origin_signed_at": origin_at, "historical_receipt_signed_at": receipt_at,
                         "chronology_evidence": list(proof), "selection": selection, "access_head": head,
                         "basis": sorted(read_basis), "at": event["at"], "checked_at": read["checked_at"]}
        require(canonical(read) == canonical(expected_read) and event["selection"] == selection
                and event["lineage"] == sorted(source.lineage) and event["basis"] == sorted(read_basis)
                and _epoch(read["checked_at"]) and previous <= event["at"] <= read["checked_at"] <= body["completed_utc_s"],
                _CODE + "_READ_RECEIPT", pin)
        previous = read["checked_at"]
        basis.update({head, *read_basis})


def _require_current_custody(journal, current_head, basis, restricted):
    head, _, revoked = journal.snapshot()
    require(head == current_head, _CODE + "_CUSTODY_CHANGED")
    require(basis.isdisjoint(restricted | revoked), _CODE + "_RESTRICTED")


def _reopen_execution(prepared, selected, body, *, check_live):
    freeze, compiled, sources, limits, dependencies, _, availability, decoder_selection = selected
    used, raw_pins = _argument_originals(freeze)
    documents, grouped = {}, {}
    for pin, descriptor in freeze["originals"].items():
        check_live()
        try:
            raw = prepared["reopen"](pin)
        except FileNotFoundError as error:
            raise VerificationError(_CODE + "_ORIGINAL_UNAVAILABLE", pin) from error
        check_live()
        require(type(raw) is bytes and len(raw) == descriptor["size"] and raw_digest(raw) == pin, _CODE + "_ORIGINAL_BYTES", pin)
        if pin in used:
            documents[pin] = decode_json(raw)
        if pin in raw_pins:
            grouped[pin] = raw
    check_live()
    arguments, decoded = _arguments(freeze, documents, grouped, decoder_selection)
    check_live()
    require(canonical(decoded) == canonical(body.get("raw_transforms", [])), _CODE + "_DETERMINISTIC_DECODING")
    result = run_compiled(prepared["source"], compiled, dependencies=dependencies, inputs=arguments,
                          binding=freeze["output_binding"], limits=limits)
    check_live()
    require(result["outcome"] == "SUCCESS" and result["identity"] == body["execution"] and
            artifact_bytes(result["value"]) == artifact_bytes(body["value"]), _CODE + "_DETERMINISTIC_PREPARATION")
    if "antecedent" in freeze:
        antecedent = _antecedent_report(freeze, sources, documents, availability)
        require(canonical(antecedent) == canonical(body["antecedent"]), _CODE + "_DETERMINISTIC_ANTECEDENT")
        result = {**result, "antecedent": antecedent}
    return result


def check_retrospective_compartment_witness(source, artifact, original, *, freeze, evaluation, deadline_utc_s, prepared,
                                           adoption, adopter, warrant, witness, observer, trust, now, max_age,
                                           journal, current_head, forbidden_lineage, dependencies=(), continuous=None):
    """Verify modern witness, exact parent custody and deterministic conditional outlet bounds."""
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and type(journal) is CustodyJournal
            and is_pin(current_head) and is_pin(evaluation) and _epoch(deadline_utc_s)
            and type(freeze) is dict and freeze.get("format") == FREEZE
            and type(prepared) is dict and _PREPARED <= prepared.keys() <= _PREPARED | _PREPARED_OPTIONS
            and all(_principal(signer) for signer in (adopter, observer, prepared["adopter"])), _CODE + "_AUTHORITY")
    compiled, experiment, plan, held_sources = _select(source, artifact, dependencies)
    expected, forbidden, parties = _freeze(
        (compiled, experiment, plan, held_sources), prepared["freeze"], evaluation, deadline_utc_s,
        freeze["assumptions"], forbidden_lineage, freeze["author"], freeze["producer"], freeze["reviewer"],
        forcing_claim=freeze.get("forcing_claim"),
    )
    require(canonical(expected) == canonical(freeze), _CODE + "_FREEZE")
    report, operands = _receipt(original)
    require(all(report.get(key) == expected[key] for key in
                ("source", "compilation", "experiment", "model", "method", "target", "plan", "custody_anchor",
                 "historical_cutoff_utc_s", "historical_issue_utc_s", "historical_deadline_utc_s"))
            and report["freeze"] == _pin(expected) and report["observable"] == plan["measurement"]
            and report.get("forcing_claim") == expected.get("forcing_claim")
            and operands.get("freeze") == expected["prepared_freeze"] and operands.get("access_head") == report["access_head"],
            _CODE + "_MODEL_SCOPE")
    issuers, reviewer = trust.issuers, expected["reviewer"]
    signers = {adopter, reviewer, observer, prepared["adopter"]}
    require((parties | signers) <= issuers.keys(), _CODE + "_SIGNER")
    for signer in (adopter, reviewer):
        require_independent_reviewer(issuers, signer, *parties)
    require_independent_reviewer(issuers, observer, *parties, adopter, reviewer, prepared["adopter"])
    adopted = _signed_review(expected, adoption, adopter, trust, now, max_age)
    warranted = _signed_review(warrant_statement(expected), warrant, reviewer, trust, now, max_age)
    require(deadline_utc_s < adopted <= warranted < report["started_utc_s"]
            <= operands["started_utc_s"] <= operands["completed_utc_s"] <= report["completed_utc_s"] <= now,
            _CODE + "_MODERN_CHRONOLOGY")
    subject = witness_statement(original, freeze=expected, journal=journal, current_head=current_head)
    witnessed = _signed_review(subject, witness, observer, trust, now, max_age)
    require(report["completed_utc_s"] <= witnessed <= now, _CODE + "_WITNESS_CLOCK")

    basis = _pins(report) | _pins(expected) | _pins(subject) | {current_head, trust.identity(), *parties}
    basis.update(row["source_sha256"] for row in compiled["lock"]["modules"])
    for party in parties:
        key = issuers[party]["public_key"]
        basis.update({f"issuer:{party}", key, f"issuer-key:{key}"})
    adoption_pin = _include_signer(basis, adoption, adopter, issuers)
    warrant_pin = _include_signer(basis, warrant, reviewer, issuers)
    witness_pin = _include_signer(basis, witness, observer, issuers)
    require((report["adoption"], report["warrant"]) == (adoption_pin, warrant_pin), _CODE + "_REVIEW_RECEIPT")
    continuous_pin = None
    if continuous is not None:
        require(type(continuous) is ContinuousReview and _principal(continuous.reviewer)
                and continuous.reviewer in issuers, _CODE + "_CONTINUOUS_REVIEW")
        require_independent_reviewer(issuers, continuous.reviewer, *parties)
        statement = continuous_warrant_statement(expected, procedure=continuous.procedure,
                                                 applicability_originals=continuous.applicability_originals)
        reviewed = _signed_review(statement, continuous.proof, continuous.reviewer, trust, now, max_age)
        require(deadline_utc_s < reviewed < report["started_utc_s"], _CODE + "_CONTINUOUS_REVIEW_CLOCK")
        continuous_pin = _include_signer(basis, continuous.proof, continuous.reviewer, issuers)
        basis.update(_pins(statement))
    preparation = _preparation(prepared, operands, trust=trust, now=now, max_age=max_age, forbidden=forbidden, basis=basis)

    def snapshot():
        return journal.reviewed_forecast_reads(
            anchor=expected["custody_anchor"], execution_head=report["access_head"], current_head=current_head,
            started_at=operands["started_utc_s"], completed_at=operands["completed_utc_s"],
            allowed_originals=frozenset(expected["originals"]),
        )

    held, revoked, events = snapshot()
    _check_reads(preparation, operands, events, basis)
    restricted = held | forbidden | trust.withdrawn | trust.advisories
    require(basis.isdisjoint(restricted | revoked), _CODE + "_RESTRICTED")

    def check_live():
        _require_current_custody(journal, current_head, basis, restricted)

    rebuilt = _reopen_execution(prepared, preparation, operands, check_live=check_live)
    input_subject = digest({"freeze": report["freeze"], "opening_and_forcing_warrant": warrant_pin,
                            "prepared_derivation": operands["identity"], "plan": plan["identity"]})
    work = Budget(Limits(steps=plan["work"]))
    enclosed_inputs = {"value": rebuilt["value"]}
    if "antecedent" in rebuilt:
        enclosed_inputs["antecedent"] = rebuilt["antecedent"]
    rollout, affine, readouts = _enclosure(plan, enclosed_inputs, input_subject, work)
    require(rollout["status"] == COMPLETE and canonical(rollout) == canonical(report["rollout"])
            and affine == report["affine_check"] and canonical(readouts) == canonical(report["readouts"]),
            _CODE + "_DETERMINISTIC_ENCLOSURE")
    comparison = None
    if continuous_pin is not None:
        comparison = _comparison(plan, rebuilt["value"], rollout, prepared_derivation=operands["identity"],
                                 warrant=continuous_pin, budget=work)
    held, revoked, _ = snapshot()
    require(basis.isdisjoint(held | revoked | forbidden | trust.withdrawn | trust.advisories), _CODE + "_RESTRICTED")
    result = {"format": CHECKED, "scope": SCOPE, "status": "CHECKED_CONDITIONAL_MODEL_OUTLET",
              "evaluation": evaluation, "model": plan["model"],
              "method": plan["method"], "plan": plan["identity"], "target": plan["target"], "observable": plan["measurement"],
              "historical_cutoff_utc_s": plan["cutoff_utc_s"], "historical_issue_utc_s": plan["issue_utc_s"],
              "historical_deadline_utc_s": deadline_utc_s, "reported_original": raw_digest(original),
              "enclosure": report["identity"], "prepared_derivation": operands["identity"], "rollout": rollout["identity"],
              "affine_check": affine, "readouts": readouts, "witness": witness_pin, "witnessed_utc_s": witnessed,
              "checked_custody_head": current_head, "authority": digest(sorted(basis)),
              "actual_historical_delivery_established": False, "gauge_correspondence_established": False,
              "continuous_error_established": False, "field_validation_established": False}
    if "forcing_claim" in expected:
        result["forcing_claim"] = expected["forcing_claim"]
    if "antecedent" in rebuilt:
        result["antecedent"] = _pin(rebuilt["antecedent"])
    if comparison is not None:
        result["conditional_continuous_comparison"] = comparison
        result["continuous_error_established"] = comparison["status"] == "CONDITIONAL_CONTINUOUS_LAW_COMPARISON"
    return {**result, "identity": digest(result)}
