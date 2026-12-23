"""Evaluator-side reconstruction of held native gauge values from exact sealed originals."""

from dataclasses import dataclass, replace

from scicert.campaign.input_custody import CustodyJournal, InputInventory
from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import validate_compilation
from .scientific_access import _signed, scientific_asset_reader
from .scientific_forecast_exposure import Exposure, assess, policy_statement
from .scientific_observation_comparison import compare_reported_bands, compare_shared_calibration
from .scientific_prediction_projection import RetainedProjection, load_projection_pair, projection_scope
from .scientific_sensor import _contains
from .scientific_score_archive_contract import CAMELS, FORMAT, NATIVE_UNIT, UK_FLOW15
from .studies.archive_support import Sample
from .studies.forecast_gauges import camels_means, uk_flow15_points

RECEIPT = "scicert-scientific-score-archive-read/1"
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "commitment",
            "candidate_bytes", "prediction_bytes"}
_UNAVAILABLE = {"CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE", "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED"}
_SHARED_REVIEW = "scicert-held-common-calibration-adoption/1"


@dataclass(frozen=True)
class _SharedCalibrationReview:
    statement: bytes
    release_at: int
    signer: str
    independent_of: tuple[str, ...]
    trust: TrustSnapshot
    clock: object
    max_age: int
    journal: CustodyJournal

    def verify(self, review, comparison):
        require(type(review) in (tuple, list) and len(review) == 2 and all(type(part) is dict for part in review),
                "SCI_RSI_SHARED_CALIBRATION_REVIEW")
        statement = decode(self.statement)
        require(statement["observable_sha256"] == raw_digest(canonical(comparison)), "SCI_RSI_SHARED_CALIBRATION_REVIEW")
        now = self.clock()
        require(self.trust.fresh(now, self.max_age), "SCI_RSI_SHARED_CALIBRATION_TRUST")
        require_independent_reviewer(self.trust.issuers, self.signer, *self.independent_of)
        approved_at = _signed(statement, review, self.signer, "review", self.trust, now, self.max_age)
        require(approved_at < self.release_at, "SCI_RSI_SHARED_CALIBRATION_LATE_REVIEW")
        selection = statement["shared_calibration"]
        review_pin = raw_digest(canonical(review[0]))
        required = {selection["original"], selection["warrant"], raw_digest(self.statement), review_pin,
                    statement["reference_original"], *statement["input_selections"].values()}
        _, _, revoked = self.journal.snapshot()
        require(required.isdisjoint(self.trust.withdrawn | self.trust.advisories | revoked),
                "SCI_RSI_SHARED_CALIBRATION_WITHDRAWN")
        return review_pin


def _paired_samples(observed, old, new):
    for prediction in (old, new):
        require(type(prediction) is Sample and prediction.support == observed.support
                and prediction.location == observed.location and prediction.unit == observed.unit
                and prediction.sampling == observed.sampling, "SCI_RSI_SCORE_ARCHIVE_SUPPORT")
    return observed.bounds, old.bounds, new.bounds


@dataclass(frozen=True)
class _RetainedProjectionAccess:
    trust: TrustSnapshot
    clock: object
    max_age: int
    journal: CustodyJournal
    basis: frozenset[str]
    panel_pins: tuple[str, str]
    sample_pins: tuple[tuple[str, ...], tuple[str, ...]]
    observation_pins: tuple[str, ...] = ()
    exposure_pin: str | None = None
    panel_authority: object = None

    def check(self):
        now = self.clock()
        require(self.trust.fresh(now, self.max_age), "SCI_RSI_PROJECTION_TRUST")
        if self.panel_authority is not None:
            self.panel_authority.check(self.trust, now, self.max_age, self.journal)
        _, _, revoked = self.journal.snapshot()
        require(self.basis.isdisjoint(self.trust.withdrawn | self.trust.advisories | revoked),
                "SCI_RSI_PROJECTION_WITHDRAWN")

    def selected(self, projection, observations, index=None):
        require(len(observations) == len(self.observation_pins), "SCI_RSI_PROJECTION_SUBSTITUTION")
        if index is None:
            require(tuple(item.identity for item in observations) == self.observation_pins,
                    "SCI_RSI_PROJECTION_SUBSTITUTION")
        else:
            require(observations[index].identity == self.observation_pins[index], "SCI_RSI_PROJECTION_SUBSTITUTION")
        panels = projection.baseline, projection.candidate
        require(tuple(panel.identity for panel in panels) == self.panel_pins, "SCI_RSI_PROJECTION_SUBSTITUTION")
        result = []
        for panel, expected in zip(panels, self.sample_pins, strict=True):
            require(len(panel.samples) == len(expected), "SCI_RSI_PROJECTION_SUBSTITUTION")
            if index is None:
                require(tuple(item.identity for item in panel.samples) == expected, "SCI_RSI_PROJECTION_SUBSTITUTION")
                result.append(panel.samples)
            else:
                item = panel.samples[index]
                require(item.identity == expected[index], "SCI_RSI_PROJECTION_SUBSTITUTION")
                result.append(item)
        return tuple(result)


@dataclass(frozen=True)
class HeldArchiveView:
    """Private, single-stage inputs for an evaluator. Keep these out of public results."""

    samples: tuple[Sample, ...]
    input_receipts: tuple[dict, ...]
    candidate_sha256: str
    forecast_sha256: str
    comparison: dict
    shared_review: _SharedCalibrationReview | None = None
    shared_status: str = "OPEN_SHARED_CALIBRATION_RESPONSE"
    projection: RetainedProjection | None = None
    projection_access: _RetainedProjectionAccess | None = None
    decision_exposure: Exposure | None = None

    def _projection_evidence(self, old, new):
        if self.projection is None:
            return {}
        require(old is None and new is None and self.projection_access is not None
                and self.projection.identity == self.forecast_sha256, "SCI_RSI_PROJECTION_SUBSTITUTION")
        self.projection_access.check()
        return self.projection.evidence()

    def compare_decisions(self):
        """Evaluate the exact signed roster against the authorized held native readings."""
        evidence = self._projection_evidence(None, None)
        exposure = self.decision_exposure
        if exposure is None:
            return {"status": "OPEN_DECISION_EXPOSURE", "prospective_skill_established": False}
        require(self.projection_access is not None and self.projection_access.exposure_pin == exposure.identity,
                "SCI_RSI_EXPOSURE_SUBSTITUTION")
        exposure.check_age(self.projection_access.clock(), self.projection_access.max_age)
        old, new = self.projection_access.selected(self.projection, self.samples)
        return {**assess(exposure, self.samples, old, new), **evidence}

    def compare_sample(self, index, old=None, new=None):
        """Compare the enrolled bands against one held observation."""
        require(type(index) is int and 0 <= index < len(self.samples), "SCI_RSI_SCORE_ARCHIVE_SAMPLE")
        evidence = self._projection_evidence(old, new)
        if self.projection is not None:
            old, new = self.projection_access.selected(self.projection, self.samples, index)
        return {**compare_reported_bands(self.comparison, *_paired_samples(self.samples[index], old, new)), **evidence}

    def compare_series(self, old=None, new=None, *, review=None):
        """Compare every enrolled label under one independently scoped common correction."""
        evidence = self._projection_evidence(old, new)
        if self.projection is not None:
            old, new = self.projection_access.selected(self.projection, self.samples)
        require(type(old) in (tuple, list) and type(new) in (tuple, list)
                and len(old) == len(new) == len(self.samples) and bool(self.samples), "SCI_RSI_SCORE_ARCHIVE_PANEL")
        rows = tuple(_paired_samples(observed, prior, revised)
                     for observed, prior, revised in zip(self.samples, old, new, strict=True))
        if self.shared_review is None or review is None:
            return {"status": self.shared_status, "label_count": len(rows), "validation_established": False, **evidence}
        proof = self.shared_review.verify(review, self.comparison)
        panel = {"reference": [sample.identity for sample in self.samples], "old": [sample.identity for sample in old],
                 "new": [sample.identity for sample in new]}
        return {**compare_shared_calibration(self.comparison, rows), "adoption": "SIGNED_CONDITIONAL_RESPONSE_REVIEW",
                "review_envelope_sha256": proof, "private_panel_sha256": raw_digest(canonical(panel)),
                "prediction_bands_independently_verified": False, **evidence}


def _receipt(value):
    return {**value, "receipt_sha256": raw_digest(canonical(value))}


def _root(graph, validation):
    rows = {row["identity"]: row for row in graph["nodes"]}
    study = rows[graph["study"]]
    registered = {edge["producer"] for edge in study["reference_sites"] if edge["field"] == "validation"}
    require(type(validation) is str and validation in registered, "SCI_RSI_SCORE_ARCHIVE_ROOT")
    row = rows[validation]
    request = row.get("score_archive")
    require(type(request) is dict and request["format"] == FORMAT and request["status"] == "OPEN_CUSTODY"
            and row["category"] == "validation" and row["comparison"]["phase"] == "held"
            and request["reference"] == row["comparison"]["reference"]
            and request["observable_status"] == row["comparison"]["observable"]["status"]
            and set(request["dependencies"]) <= {edge["identity"] for edge in row["dependencies"]},
            "SCI_RSI_SCORE_ARCHIVE_NOT_DECLARED")
    return row, request, rows


def score_projection_scope(source, artifact, *, validation, dependencies=()):
    """Describe the source-selected comparison before a producer packs its forecast originals."""
    compiled = validate_compilation(source, artifact, dependencies)
    row, request, _ = _root(compiled["scientific"], validation)
    require("prediction_projection" in request, "SCI_RSI_PROJECTION_NOT_DECLARED")
    return projection_scope(compiled, row, request, mean=request["adapter"] == CAMELS)


def forecast_decision_statement(source, artifact, *, validation, dependencies=()):
    """Build the exact preregistration subject without held values or future projection originals."""
    compiled = validate_compilation(source, artifact, dependencies)
    row, request, nodes = _root(compiled["scientific"], validation)
    require("decision_score" in request, "SCI_RSI_EXPOSURE_NOT_DECLARED")
    return policy_statement(compiled["scientific"], row, request, nodes,
                            mean=request["adapter"] == CAMELS, unit=NATIVE_UNIT)


def _retained_projection(compiled, row, request, inputs, projection=None):
    if "prediction_projection" not in request:
        return None, None
    if projection is None:
        scope = projection_scope(compiled, row, request, mean=request["adapter"] == CAMELS)
        projection = load_projection_pair(inputs["prediction_bytes"], scope)
    access, envelope = inputs["access"], inputs["commitment"]["envelope"]
    permissions = frozenset({projection.identity, projection.baseline.identity, projection.candidate.identity,
                             raw_digest(canonical(envelope)), envelope["subject"], envelope["signer_id"],
                             envelope["payload"]["sha256"], envelope["signature"]["sha256"], row["identity"],
                             *(inputs["inventory"].selection(slot) for slot in inputs["slots"].values())})
    panels = projection.baseline, projection.candidate
    for slot in inputs["slots"].values():
        asset = inputs["inventory"].statement(slot)["asset"]
        permissions |= frozenset(filter(is_pin, (asset["original"], asset["normalized"], asset["group"],
                                                 *asset["ancestors"])))
    permissions = permissions.union(*(panel.lineage for panel in panels))
    pins = tuple(panel.identity for panel in panels)
    bands = tuple(tuple(item.identity for item in panel.samples) for panel in panels)
    grant = _RetainedProjectionAccess(access["trust"], access["clock"], access["max_age"], access["journal"],
                                      permissions, pins, bands)
    grant.check()
    return projection, grant


def _shared_statement(compiled, row, request, nodes, inventory, slots):
    comparison = row["comparison"]["observable"]
    if comparison["status"] != "DECLARED_COMMON_OBSERVABLE":
        return "OPEN_OBSERVABLE", None
    declaration = comparison.get("shared_calibration")
    if declaration is None:
        return "OPEN_SHARED_CALIBRATION_RESPONSE", None
    accuracy = comparison["reference_accuracy"]
    if accuracy["status"] != "DECLARED_ERROR_TERMS":
        return accuracy["status"], None
    reference = Source.from_wire(nodes[request["reference"]]["source_contract"])
    if declaration["original"] not in reference.ancestors:
        return "OPEN_SHARED_CALIBRATION_ORIGINAL", None
    point = request["adapter"] == UK_FLOW15
    if not _contains(declaration["validity"], *request["support_utc_s"], (point, point)):
        return "OPEN_SHARED_CALIBRATION_VALIDITY", None
    require(type(inventory) is InputInventory and inventory.comparison == row["identity"] and type(slots) is dict
            and set(slots) == set(request["dependencies"]), "SCI_RSI_SHARED_CALIBRATION_SCOPE")
    return "OPEN_SHARED_CALIBRATION_ADOPTION", {"format": _SHARED_REVIEW, "compilation": compiled["identity"],
            "validation": row["identity"], "archive_request_sha256": raw_digest(canonical(request)),
            "observable_sha256": raw_digest(canonical(comparison)), "reference_original": reference.original,
            "input_plan": inventory.identity, "input_selections": {node: inventory.selection(key) for node, key in slots.items()},
            "shared_calibration": declaration, "common_term_bounds_si": accuracy["terms_si"][declaration["term"]]}


def shared_calibration_review_statement(source, artifact, *, validation, inventory, slots, dependencies=()):
    """Describe the exact private calibration subject for an evaluator to adopt before release."""
    compiled = validate_compilation(source, artifact, dependencies)
    row, request, nodes = _root(compiled["scientific"], validation)
    status, statement = _shared_statement(compiled, row, request, nodes, inventory, slots)
    require(statement is not None, "SCI_RSI_SHARED_CALIBRATION_OPEN", status)
    return statement


def _shared_scope(compiled, row, request, nodes, inputs):
    inventory, slots = inputs["inventory"], inputs["slots"]
    status, statement = _shared_statement(compiled, row, request, nodes, inventory, slots)
    if statement is None:
        return status, None
    assets = [inventory.statement(slot)["asset"] for slot in slots.values()]
    release = min(asset["not_before"] for asset in assets)
    independent_of = {inputs["author"], *(asset["producer"] for asset in assets),
                      *(asset["provider"] for asset in assets), *(asset["custodian"] for asset in assets)}
    access = inputs["access"]
    review = _SharedCalibrationReview(canonical(statement), release, inputs["adopter"], tuple(sorted(independent_of)),
                                      access["trust"], access["clock"], access["max_age"], access["journal"])
    return status, review


def _check_panel(samples, request):
    first, end = request["labels_utc_s"]
    step = request["step_s"]
    require(len(samples) == (end - first) // step, "SCI_RSI_SCORE_ARCHIVE_COVERAGE")
    mean = request["adapter"] == CAMELS
    origin = request["support_utc_s"][0]
    for tick, sample in enumerate(samples):
        label = origin + tick * step
        support = [label, label + step if mean else label]
        require(type(sample) is Sample and sample.location == request["site"] and sample.unit == "m^3/s"
                and sample.support.wire() == support and sample.sampling == ("mean" if mean else "point")
                and sample.availability is None, "SCI_RSI_SCORE_ARCHIVE_SUPPORT")


def execute_score_archive(source, artifact, *, validation, custody=None, dependencies=()):
    """Return a public phase receipt and a private panel for the authorized evaluator."""
    compiled = validate_compilation(source, artifact, dependencies)
    row, request, nodes = _root(compiled["scientific"], validation)
    public = {"format": RECEIPT, "scope": "held_archive_read", "source_sha256": raw_digest(source),
              "compilation_sha256": compiled["identity"], "validation_sha256": row["identity"],
              "request_sha256": raw_digest(canonical(request)), "comparison_support": row["comparison"]["status"],
              "observable_support": request["observable_status"],
              "reference_accuracy_declaration": row["comparison"]["observable"]["reference_accuracy"]["status"],
              "measurement_uncertainty": "OPEN", "validation_established": False}
    if custody is None:
        return _receipt({**public, "status": "OPEN_CUSTODY"}), None
    declared_exposure = "decision_score" in request
    declared_authority = "authority" in request.get("prediction_projection", {})
    expected = _CUSTODY | ({"decision_exposure"} if declared_exposure else set())
    if declared_authority:
        expected.add("projection_authority")
    require(type(custody) is dict and _CUSTODY <= custody.keys() <= expected,
            "SCI_RSI_SCORE_ARCHIVE_CUSTODY_SCOPE")
    inputs = dict(custody)
    decision_proofs = inputs.pop("decision_exposure", None)
    if declared_exposure and decision_proofs is None:
        return _receipt({**public, "status": "OPEN_DECISION_EXPOSURE"}), None
    if declared_authority and inputs.get("projection_authority") is None:
        return _receipt({**public, "status": "OPEN_PROJECTION_AUTHORITY"}), None
    try:
        open_adopted = scientific_asset_reader(source, compiled, dependencies=dependencies, phase="score",
                                               root=row["identity"], decision_exposure=decision_proofs, **inputs)
    except VerificationError as error:
        if error.code not in _UNAVAILABLE:
            raise
        return _receipt({**public, "status": "OPEN_INPUT_AVAILABILITY"}), None
    # The signed forecast has been checked. Reject a malformed or wrong-scope
    # projection while every held locator remains sealed.
    decision_exposure = open_adopted.exposure if declared_exposure else None
    projection, projection_access = _retained_projection(
        compiled, row, request, inputs, open_adopted.projection if declared_exposure or declared_authority else None)
    if declared_authority:
        authority = open_adopted.panel_authority
        projection_access = replace(projection_access, panel_authority=authority)
        projection_access.check()
        public["projection_authority"] = authority.identity
    if decision_exposure is not None:
        basis = projection_access.basis | decision_exposure.basis | {decision_exposure.identity}
        projection_access = replace(projection_access, basis=basis, exposure_pin=decision_exposure.identity)
        projection_access.check()
        public["decision_exposure"] = "SIGNED_POLICY_WITH_PRIVATE_EXPOSURE"
    opened = open_adopted()
    require(opened.keys() == set(request["dependencies"]), "SCI_RSI_SCORE_ARCHIVE_ROSTER")

    def original(key):
        require(key in opened, "SCI_RSI_INPUT_NOT_ADOPTED")
        return opened.pop(key)

    node = request["reference"]
    source = Source.from_wire(nodes[node]["source_contract"])
    first, end = request["labels_utc_s"]
    selection = {"node": node, "source": source, "site": request["site"], "first_label": first, "end_label": end}
    receipts = tuple(opened[key][1] for key in request["dependencies"])
    try:
        if request["adapter"] == CAMELS:
            samples = camels_means(original, **selection, label_role=request["label_role"],
                                   clock_adoption=request["clock_adoption"], flow_flags=request["flow_flags"])
        else:
            require(request["adapter"] == UK_FLOW15, "SCI_RSI_SCORE_ARCHIVE_FORMAT")
            metadata = request["metadata"]
            samples = uk_flow15_points(original, **selection, metadata_node=metadata, sites=request["sites"],
                                       metadata_source=Source.from_wire(nodes[metadata]["source_contract"]))
        _check_panel(samples, request)
        require(not opened, "SCI_RSI_SCORE_ARCHIVE_ROSTER")
    except (ValueError, VerificationError):
        # Private decoder diagnostics can include original fields. Keep the public outcome structural.
        raise VerificationError("SCI_RSI_SCORE_ARCHIVE_ORIGINAL_INVALID") from None
    candidate = raw_digest(inputs["candidate_bytes"])
    forecast = raw_digest(inputs["prediction_bytes"])
    shared_status, shared = _shared_scope(compiled, row, request, nodes, inputs)
    if projection is not None:
        projection_access = replace(projection_access, observation_pins=tuple(sample.identity for sample in samples))
        public["prediction_binding"] = "SEALED_PROJECTION_ORIGINALS"
        public["physical_model_replay"] = "OPEN"
    return (_receipt({**public, "status": "HELD_ORIGINALS_DECODED", "candidate_sha256": candidate,
                      "forecast_sha256": forecast, "held_access_sha256": receipts[0]["access_head"]}),
            HeldArchiveView(samples, receipts, candidate, forecast, row["comparison"]["observable"], shared, shared_status,
                            projection, projection_access, decision_exposure))
