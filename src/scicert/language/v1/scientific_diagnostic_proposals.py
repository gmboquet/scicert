"""Bind exposed conditional diagnosis to the existing bounded author session."""

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import VerificationError
from scicert.evidence.attestations import require_independent_reviewer
from scicert.policy.trust_snapshot import TrustSnapshot

from .ast import LanguageError
from .scientific_access import _signed
from .scientific_diagnosis import CHANNELS, RESULT, _band, _label, _support
from .studies.diagnosis import PROFILE as NATIVE


ADOPTION = "scicert-development-proposal-adoption/1"
_KIND_CHANNEL = {
    "refinement": {"numerical"},
    "parameter_or_state_inference": {"parameter", "boundary"},
    "closure_replacement": {"model_form", "boundary"},
    "added_process": {"missing_process"},
    "proposed_observation": set(CHANNELS),
}
_EDIT_SCOPE = {
    "refinement": {"model", "procedure"},
    "parameter_or_state_inference": {"model"},
    "closure_replacement": {"model"},
    "added_process": {"model"},
    "proposed_observation": {"observation"},
}


def _need(condition, code, message):
    if not condition:
        raise LanguageError("AGENT_DIAGNOSIS_" + code, message)


def _roster(rows):
    _need(type(rows) is list and len(rows) <= 32, "ROSTER", "Use a bounded diagnostic roster")
    alternatives = {}
    for row in rows:
        _need(type(row) is dict and "id" in row, "ROSTER", "Select named diagnostic hypotheses")
        identity = _label(row["id"])
        _need(identity not in alternatives, "ROSTER", "Keep hypothesis identities distinct")
        alternatives[identity] = row
    return alternatives


def _native_report(report, parent):
    observation, challenge = report.get("observation"), report.get("challenge")
    _need(report.get("status") == "OPEN" and report.get("causal_identification") is False
          and report.get("field_action_authorized") is False
          and type(observation) is dict and observation.get("role") == "exposed-development"
          and type(challenge) is dict and challenge.get("source") == report.get("source_sha256")
          and is_pin(challenge.get("source")) and is_pin(parent),
          "SCOPE", "Bind the native development study, released observation and exact editable parent")
    support = {key: _label(observation.get(key)) for key in ("observable", "unit", "support")}
    alias = _label(observation.get("original"))
    decision, margin_unit = (_label(report.get(key)) for key in ("decision", "margin_unit"))
    rows = report.get("cases")
    _need(type(rows) is list and len(rows) <= 32 and all(type(row) is dict for row in rows),
          "ROSTER", "Use the native study's bounded hypothesis roster")
    cases = _roster([{**row, "id": row.get("name")} for row in rows])
    retained = report.get("retained")
    _need(type(retained) is list and all(type(item) is str and item in cases for item in retained)
          and len(retained) == len(set(retained)), "ROSTER", "Retain the exact native hypothesis roster")
    normalized = {**report, "closure": parent, "diagnosis_kind": NATIVE, "support": support,
                  "comparison_sha256": digest({"source": report["source_sha256"], "observation": observation,
                                               "alias": alias, "decision": decision}),
                  "sensitivity_sha256": digest(report), "decision_margin_unit": margin_unit, "possible": retained}
    return normalized, cases


def _report(raw, parent):
    report = decode(raw)
    _need(type(report) is dict and canonical(report) == raw, "SCOPE", "Use one exact development diagnosis")
    if report.get("profile") == NATIVE:
        return _native_report(report, parent)
    _need(report.get("format") == RESULT and report.get("audience") == "exposed-development"
          and report.get("improvement_credit") is False and report.get("promotion_authorized") is False
          and (parent is None or parent == report.get("closure")), "SCOPE", "Use one exact exposed development diagnosis")
    _need(all(is_pin(report.get(key)) for key in ("closure", "comparison_sha256", "sensitivity_sha256")),
          "SCOPE", "Bind the original source closure, comparison and sensitivity study")
    _label(report.get("decision"))
    _support(report.get("support"))
    alternatives = _roster(report.get("ranked"))
    possible = report.get("possible")
    _need(type(possible) is list and all(type(item) is str for item in possible)
          and len(set(possible)) == len(possible) and all(item in alternatives for item in possible),
          "ROSTER", "Retain the exact unresolved and marginally compatible alternatives")
    return {**report, "diagnosis_kind": RESULT}, alternatives


def _binding(raw):
    names = {"hypothesis", "site", "kind", "revision_scope"}
    _need(type(raw) is dict and names <= raw.keys() <= names | {"discriminator"},
          "BINDING", "Declare each hypothesis, edit site and proposal role")
    _label(raw["hypothesis"])
    if "discriminator" in raw:
        _label(raw["discriminator"])
    kind, role, site = (raw[key] for key in ("kind", "revision_scope", "site"))
    _need(type(kind) is type(role) is str and kind in _EDIT_SCOPE and role in _EDIT_SCOPE[kind],
          "ROLE", "Keep model, procedure and observation proposals in their registered roles")
    if role == "observation":
        _need(site is None, "SITE", "A proposed observation does not edit a program")
    else:
        _label(site)
    return raw


def _native_witness(report, row, binding):
    if row.get("diagnosis") != "NOT_EXCLUDED" or row["id"] not in report["possible"] or not row.get("channels"):
        return None
    key = binding.get("discriminator")
    challenge = report["challenge"]
    offer = challenge.get("offers", {}).get(key)
    if offer is None:
        return None
    probe = report.get("probes", {}).get(key)
    reading = row.get("probes", {}).get(key)
    labels = [name for name, hypothesis in challenge["labels"].items() if hypothesis == row["id"]]
    _need(len(labels) == 1 and type(probe) is dict and type(reading) is dict
          and offer["rule"] == probe and offer["operator"] == "strictly_greater"
          and type(reading["above"]) is bool and offer["predictions"][labels[0]] is reading["above"]
          and any(side is not reading["above"] for side in offer["predictions"].values()),
          "WITNESS", "Use the native challenge offer for this retained contender")
    expected = _band(reading["band"])
    cut, _ = _band([probe["above"], probe["above"]])
    _need(expected is not None and (expected[0] > cut if reading["above"] else expected[1] <= cut),
          "WITNESS", "Match the exact band and strict native challenge side")
    if _band(row.get("predicted_change")) is None or _band(row.get("margin_change")) is None:
        return None
    component = {"support": report["support"], "predicted_change": row["predicted_change"],
                 "decision_margin_change": row["margin_change"], "decision_margin_unit": report["decision_margin_unit"]}
    question = challenge.get("question")
    _need(type(question) is str and bool(question), "WITNESS", "Bind the original native challenge source")
    adverse = {"support": {k: _label(probe[k]) for k in ("observable", "unit", "support", "experiment")},
               "expected": reading["band"], "reject_if": "independent_matched_band_is_disjoint",
               "native_probe": key, "cut": probe["above"], "operator": offer["operator"],
               "expected_above": reading["above"], "challenge_assignment": offer["assignment"],
               "challenge_source_sha256": raw_digest(question.encode("utf-8")), "rival": labels[0]}
    return component, adverse


def _exposed_witness(report, row, binding):
    if (row.get("disposition") != "MARGINAL_OVERLAP" or row["id"] not in report["possible"]
            or row.get("open") != [] or "discriminator" in binding):
        return None
    component, discriminator = row.get("component"), row.get("discriminator")
    _need(type(component) is dict and component.keys() == {"support", "predicted_change"}
          and type(discriminator) is dict and {"support", "expected", "reject_if"} <= discriminator.keys(),
          "WITNESS", "Keep the predicted component and contrary matched observation")
    if (_band(component["predicted_change"]) is None or _band(discriminator["expected"]) is None
            or discriminator["reject_if"] != "independent_matched_band_is_disjoint"):
        return None
    _support(component["support"])
    _support(discriminator["support"])
    return component, discriminator


def _option(report, row, binding):
    witness = (_native_witness(report, row, binding) if report["diagnosis_kind"] == NATIVE
               else _exposed_witness(report, row, binding))
    if witness is None:
        return None
    channels = row.get("channels")
    _need(type(channels) is list and channels and all(type(item) is str and item in CHANNELS for item in channels)
          and len(set(channels)) == len(channels),
          "CHANNEL", "Retain the exact diagnosed error channels")
    if not set(channels) & _KIND_CHANNEL[binding["kind"]]:
        return None
    component, adverse = witness
    identity = {"hypothesis": row["id"], "comparison": report["comparison_sha256"],
                "component": component, "discriminator": adverse}
    if report["diagnosis_kind"] == RESULT:
        versions = row.get("versions")
        _need(type(versions) is dict and versions.keys() == set(CHANNELS) and all(map(is_pin, versions.values())),
              "WITNESS", "Bind the exact error-channel versions for this diagnostic")
        identity["versions"] = versions
    discriminator_id = digest(identity)
    _need(row.get("discriminator_sha256", discriminator_id) == discriminator_id,
          "WITNESS", "Bind the exact matched contrary observation")
    return {**binding, "hypothesis_kind": "single" if len(channels) == 1 else "joint", "channels": channels,
            "predicted_component": component, "adverse_outcome": adverse,
            "decision_effect": row.get("decision") if report["diagnosis_kind"] == NATIVE else row.get("predicted_decision"),
            "decision_possibility_change": row.get("decision_possibility_change"),
            "discriminator_sha256": discriminator_id, "conditional": True}


def _prepare(report_raw, *, reviewer, author, audience, budget, bindings, parent):
    try:
        report, hypotheses = _report(report_raw, parent)
    except VerificationError as error:
        raise LanguageError("AGENT_DIAGNOSIS_SCOPE", "Use a canonical exposed development diagnosis") from error
    for label in (reviewer, author, audience):
        _label(label)
    _need(type(budget) is int and 1 <= budget <= 4096
          and type(bindings) in (tuple, list) and len(bindings) <= 128, "BUDGET", "Freeze the author session budget and roster")
    options, declared = {}, {}
    for raw in bindings:
        binding = _binding(raw)
        key = digest(binding)
        _need(key not in declared and binding["hypothesis"] in hypotheses, "ROSTER", "Use one enrolled hypothesis per binding")
        declared[key] = binding
        selected = _option(report, hypotheses[binding["hypothesis"]], binding)
        if selected is not None:
            options[key] = {"id": key, **selected}
    statement = {"format": ADOPTION, "report_sha256": raw_digest(report_raw), "parent": report["closure"],
                 "comparison_sha256": report["comparison_sha256"], "sensitivity_sha256": report["sensitivity_sha256"],
                 "diagnosis_kind": report["diagnosis_kind"], "diagnosis_source_sha256": report.get("source_sha256"),
                 "decision": report["decision"], "matched_support": report["support"], "audience": audience,
                 "author": author, "reviewer": reviewer, "budget": budget,
                 "bindings": [declared[key] for key in sorted(declared)], "eligible_options": sorted(options)}
    return statement, options


def diagnostic_proposal_adoption(report_raw, *, reviewer, author, audience, budget, bindings, parent=None):
    """Return the subject for the host's independent development review."""
    statement, _ = _prepare(report_raw, reviewer=reviewer, author=author, audience=audience,
                            budget=budget, bindings=bindings, parent=parent)
    return statement


class DiagnosisProposalScope:
    """The trusted front door freezes and rechecks a reviewed development projection."""

    def __init__(self, report_raw, *, reviewer, author, audience, budget, bindings,
                 endorsement, trust, clock, max_age, parent=None):
        statement, options = _prepare(report_raw, reviewer=reviewer, author=author, audience=audience,
                                      budget=budget, bindings=bindings, parent=parent)
        _need(type(endorsement) in (tuple, list) and len(endorsement) == 2
              and type(endorsement[0]) is type(endorsement[1]) is dict and callable(clock)
              and (type(trust) is TrustSnapshot or callable(trust)) and type(max_age) is int and max_age >= 0,
              "AUTHORITY", "Use the independent evaluator's exact review and clock")
        envelope, attachments = endorsement
        self._statement = canonical(statement)
        self._options = canonical(options)
        self._envelope = canonical(envelope)
        self._attachments = dict(attachments)
        self._trust, self._clock, self._max_age = trust, clock, max_age
        self.identity = digest({"selection": raw_digest(self._statement), "review": raw_digest(self._envelope)})
        self.check()

    def check(self):
        statement = decode(self._statement)
        trust = self._trust() if callable(self._trust) else self._trust
        now = self._clock()
        reviewer, author = statement["reviewer"], statement["author"]
        _need(type(trust) is TrustSnapshot and trust.fresh(now, self._max_age)
              and {reviewer, author} <= trust.issuers.keys(), "AUTHORITY", "Current independent development review required")
        try:
            require_independent_reviewer(trust.issuers, reviewer, author)
            _signed(statement, (decode(self._envelope), self._attachments), reviewer, "review", trust, now, self._max_age)
        except VerificationError as error:
            raise LanguageError("AGENT_DIAGNOSIS_AUTHORITY", "The independent development review is unavailable") from error
        basis = {self.identity, statement["report_sha256"], statement["parent"], statement["comparison_sha256"],
                 statement["sensitivity_sha256"]}
        if statement["diagnosis_source_sha256"] is not None:
            basis.add(statement["diagnosis_source_sha256"])
        basis.update(item["discriminator_sha256"] for item in decode(self._options).values())
        _need(basis.isdisjoint(trust.withdrawn | trust.advisories), "AUTHORITY", "The approved diagnosis was withdrawn")

    def verify_development_release(self, statement, endorsement, *, basis=()):
        """Reopen an independent release from the evaluator of this diagnosis."""
        self.check()
        adoption = decode(self._statement)
        trust = self._trust() if callable(self._trust) else self._trust
        now = self._clock()
        _need(type(trust) is TrustSnapshot and trust.fresh(now, self._max_age) and all(map(is_pin, basis))
              and set(basis).isdisjoint(trust.withdrawn | trust.advisories),
              "AUTHORITY", "Use current released development evidence")
        reviewer, author = adoption["reviewer"], adoption["author"]
        _need(type(endorsement) in (tuple, list) and len(endorsement) == 2
              and all(type(item) is dict for item in endorsement),
              "AUTHORITY", "Supply the independent release envelope and detached attachments")
        try:
            issuers = trust.issuers
            _need({reviewer, author} <= issuers.keys(), "AUTHORITY", "Keep both enrolled issuers")
            require_independent_reviewer(issuers, reviewer, author)
            issued = _signed(statement, endorsement, reviewer, "review", trust, now, self._max_age)
            admitted = decode(self._envelope)["issued_at"]
            _need(admitted <= issued, "AUTHORITY", "Release findings after independent diagnosis adoption")
        except VerificationError as error:
            raise LanguageError("AGENT_DIAGNOSIS_AUTHORITY", "The independent development release is unavailable") from error
        return {"review": raw_digest(canonical(endorsement[0])), "issued_at": issued,
                "evaluator": raw_digest(bytes.fromhex(issuers[reviewer]["public_key"])),
                "author": raw_digest(bytes.fromhex(issuers[author]["public_key"]))}

    def bind(self, *, parent, audience, budget, sites):
        statement = decode(self._statement)
        _need((parent, audience, budget) == (statement["parent"], statement["audience"], statement["budget"])
              and all(item["site"] is None or item["site"] in sites for item in statement["bindings"]),
              "SESSION", "Use the approved parent, audience, budget and edit sites")

    def view(self):
        self.check()
        statement = decode(self._statement)
        options = list(decode(self._options).values())
        return {"status": "AVAILABLE" if options else "OPEN_MATCHED_DISCRIMINATOR",
                "adoption": self.identity, "parent": statement["parent"], "decision": statement["decision"],
                "comparison_sha256": statement["comparison_sha256"], "matched_support": statement["matched_support"],
                "report_sha256": statement["report_sha256"], "options": options, "evaluation_authorized": False}

    def proposal(self, request):
        self.check()
        options = decode(self._options)
        _need(bool(options), "DEPENDENCY_OPEN", "No matched and independently adopted discriminator is available")
        _need(type(request.get("option")) is str and request["option"] in options, "OPTION", "Select one approved diagnosis option")
        option = options[request["option"]]
        observation = option["revision_scope"] == "observation"
        fields = {"option"} if observation else {"option", "expression"}
        _need(request.keys() == fields, "FIELDS", "Supply exactly the selected option and its bounded edit when required")
        statement = decode(self._statement)
        evidence = {**option, "report_sha256": statement["report_sha256"], "adoption": self.identity,
                    "parent": statement["parent"], "comparison_sha256": statement["comparison_sha256"],
                    "decision": statement["decision"], "matched_support": statement["matched_support"],
                    "evaluation_authorized": False, "improvement_credit": False}
        if observation:
            return None, evidence
        identity = option["discriminator_sha256"]
        return {"site": option["site"], "expression": request["expression"],
                "prediction": f"Conditional component change bound to {identity}.",
                "adverse": f"An independently matched observation disjoint from the bound at {identity}."}, evidence
