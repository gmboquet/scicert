"""Check source and state correspondence for retained apparatus records."""

from collections.abc import Mapping

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError, export
from ..language.v1.parser import parse
from ..language.v1.runtime import ForeignBinding, execute
from ..language.v1.types import STRING, MathematicalObject, function_type
from ..numerics.rational import format_q, rational
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import authenticate, fields, original_reader
from .workload_measurement import _digest


SELECTION = "scicert-physical-interaction-selection/1"
RECONCILED_SELECTION = "scicert-physical-interaction-selection/2"
CONTRACT = "scicert-physical-interaction-contract/1"
LEASE = "scicert-physical-interaction-lease/1"
TRACE = "scicert-physical-interaction-trace/1"
RECONCILED_TRACE = "scicert-physical-interaction-trace/2"
REQUEST = "scicert-physical-interaction-request/1"
OUTCOME = "scicert-physical-interaction-outcome/1"
MEASUREMENT = "scicert-physical-interaction-measurement/1"
READING = "scicert-physical-interaction-reading/1"
APPARATUS_RECORD = "scicert-physical-interaction-apparatus-record/1"
RESULT = "scicert-physical-interaction-result/1"
RECONCILED_RESULT = "scicert-physical-interaction-result/2"
RECONCILIATION = "scicert-physical-interaction-reconciliation/1"
RECONCILIATION_REVIEW = "scicert-physical-interaction-reconciliation-review/1"
BINDING = "science.apparatus.retained"
RECONCILIATION_BINDING = "science.apparatus.reconciled"
_CODE = "PHYSICAL_INTERACTION"
_PENDING_DISPATCH = _CODE + "_PENDING_DISPATCH"
_LIMITS = Limits(bytes=1_048_576, nodes=24_000, depth=24)
_OPERATIONS = ("prepare", "split", "assay", "reset")
_CONTRACT_ORIGINALS = ("apparatus_sha256", "holder_sha256", "lease_sha256", "preparation_sha256")
_READING_FIELDS = ("request_sha256", "apparatus_sha256", "specimen_sha256", "acquisition_id", "value", "unit")


def _document(raw, names, expected_format, code):
    value = fields(decode(raw, _LIMITS), ("format", *names), code)
    require(value["format"] == expected_format, code)
    return value


def _label(value):
    return type(value) is str and 0 < len(value) <= 128 and value.strip() == value and value.isprintable()


def _revision(value):
    return type(value) is int and value >= 0


class _TraceReview:
    """Apply only transitions plausible under the selected exclusive lease."""

    def __init__(self, contract, contract_pin, operations, read):
        self.contract = contract
        self.contract_pin = contract_pin
        self.operations = operations
        self.read = read
        self.apparatus_revision = 0
        self.specimens = {}
        self.acquisitions = {}
        self.attempts = {}
        self.pending = None
        self.uncertain = None

    def start(self, request_pin):
        require(self.uncertain is None, _CODE + "_RECONCILIATION_REQUIRED")
        require(self.pending is None, _CODE + "_LEASE_CONFLICT")
        require(request_pin not in self.attempts and len(self.attempts) < self.contract["max_attempts"],
                _CODE + "_ATTEMPT")
        request = _document(
            self.read(request_pin, _LIMITS.bytes),
            ("contract_sha256", "operation", "apparatus_revision", "specimen_sha256",
             "specimen_revision", "children", "acquisition_id", "preparation_sha256"),
            REQUEST, _CODE + "_REQUEST",
        )
        operation, revision = request["operation"], request["apparatus_revision"]
        require(request["contract_sha256"] == self.contract_pin and operation in self.operations
                and _revision(revision) and revision == self.apparatus_revision, _CODE + "_REQUEST_SCOPE")
        specimen, specimen_revision = request["specimen_sha256"], request["specimen_revision"]
        children, acquisition = request["children"], request["acquisition_id"]
        require(type(children) is list and (operation == "split" or not children), _CODE + "_CHILDREN")
        require((operation == "assay" and _label(acquisition)) or
                (operation != "assay" and acquisition is None), _CODE + "_ACQUISITION")
        preparation = self.contract["preparation_sha256"] if operation in ("prepare", "split") else None
        require(request["preparation_sha256"] == preparation, _CODE + "_PREPARATION")
        if operation == "reset":
            require(specimen is None and specimen_revision is None, _CODE + "_RESET")
        else:
            self.read(specimen)
            require(_revision(specimen_revision), _CODE + "_SPECIMEN_REVISION")
            if operation == "prepare":
                require(specimen_revision == 0 and specimen not in self.specimens, _CODE + "_SPECIMEN_REUSED")
            else:
                prior = self.specimens.get(specimen)
                require(prior is not None and prior["revision"] == specimen_revision, _CODE + "_STALE_SPECIMEN")
                require(prior["available"], _CODE + "_SPECIMEN_CONSUMED")
        if operation == "split":
            require(len(children) == 2 and all(_digest(pin) for pin in children)
                    and len(set(children)) == 2 and not set(children).intersection(self.specimens),
                    _CODE + "_CHILDREN")
            for child in children:
                self.read(child)
        if operation == "assay":
            require(acquisition not in self.acquisitions, _CODE + "_ACQUISITION_REUSED")
            self.acquisitions[acquisition] = {"request_sha256": request_pin, "measurement_sha256": None}
        self.attempts[request_pin] = {
            "request_sha256": request_pin, "operation": operation, "status": "PENDING", "outcome_sha256": None,
            "specimen_sha256": specimen, "specimen_revision": specimen_revision,
            "apparatus_revision": revision, "children": children, "acquisition_id": acquisition,
        }
        self.pending = (request_pin, request)

    def _measurement(self, request_pin, request, measurement_pin):
        measurement = _document(
            self.read(measurement_pin, _LIMITS.bytes),
            ("request_sha256", "apparatus_sha256", "specimen_sha256", "acquisition_id",
             "reading_sha256", "value", "unit"),
            MEASUREMENT, _CODE + "_MEASUREMENT",
        )
        require(measurement["request_sha256"] == request_pin
                and measurement["apparatus_sha256"] == self.contract["apparatus_sha256"]
                and measurement["specimen_sha256"] == request["specimen_sha256"]
                and measurement["acquisition_id"] == request["acquisition_id"]
                and _label(measurement["unit"]), _CODE + "_MEASUREMENT_BINDING")
        require(type(measurement["value"]) is str
                and format_q(rational(measurement["value"])) == measurement["value"], _CODE + "_MEASUREMENT_VALUE")
        reading = _document(self.read(measurement["reading_sha256"], _LIMITS.bytes),
                            _READING_FIELDS, READING, _CODE + "_READING")
        require(all(reading[key] == measurement[key] for key in _READING_FIELDS), _CODE + "_READING_BINDING")
        self.acquisitions[request["acquisition_id"]].update(
            measurement_sha256=measurement_pin, value=measurement["value"], unit=measurement["unit"],
        )

    def finish(self, request_pin, outcome_pin, *, resolving=False):
        require(self.pending is not None and self.pending[0] == request_pin, _CODE + "_ATTEMPT_ORDER")
        _, request = self.pending
        outcome = _document(
            self.read(outcome_pin, _LIMITS.bytes),
            ("request_sha256", "status", "consumed", "measurement_sha256", "apparatus_record_sha256"),
            OUTCOME, _CODE + "_OUTCOME",
        )
        status, consumed, measurement = (outcome[key] for key in ("status", "consumed", "measurement_sha256"))
        require(outcome["request_sha256"] == request_pin and status in ("SUCCESS", "FAILED", "UNKNOWN"),
                _CODE + "_OUTCOME_BINDING")
        record_fields = ("request_sha256", "status", "consumed", "measurement_sha256")
        recorded = _document(self.read(outcome["apparatus_record_sha256"], _LIMITS.bytes),
                             ("apparatus_sha256", *record_fields), APPARATUS_RECORD, _CODE + "_APPARATUS_RECORD")
        require(recorded["apparatus_sha256"] == self.contract["apparatus_sha256"]
                and all(recorded[key] == outcome[key] for key in record_fields)
                and recorded["consumed"] is consumed, _CODE + "_APPARATUS_RECORD")
        operation, specimen = request["operation"], request["specimen_sha256"]
        measured = operation == "assay" and status == "SUCCESS"
        require((measured and _digest(measurement)) or (not measured and measurement is None),
                _CODE + "_MEASUREMENT_ROLE")
        destructive = operation in ("split", "assay")
        if status == "UNKNOWN":
            require(not resolving and consumed is None, _CODE + "_UNKNOWN_EFFECT")
            self.uncertain = self.pending
        else:
            require(type(consumed) is bool and (destructive or not consumed)
                    and (status != "SUCCESS" or consumed is destructive), _CODE + "_CONSUMPTION")
            if measured:
                self._measurement(request_pin, request, measurement)
            if consumed:
                state = self.specimens[specimen]
                state.update(revision=state["revision"] + 1, available=False, disposition=operation)
            if status == "SUCCESS":
                self._apply_success(request)
        if operation == "assay":
            self.acquisitions[request["acquisition_id"]]["status"] = status
        self.attempts[request_pin].update(
            status=status, outcome_sha256=outcome_pin, consumed=consumed, measurement_sha256=measurement,
            apparatus_record_sha256=outcome["apparatus_record_sha256"],
        )
        self.pending = None

    def reconcile(self, request_pin, reconciliation_pin, attestation_pin, authority, trust, now, max_age):
        code = _CODE + "_RECONCILIATION"
        require(self.pending is None and self.uncertain is not None and self.uncertain[0] == request_pin, code + "_ORDER")
        document = _document(
            self.read(reconciliation_pin, _LIMITS.bytes),
            ("contract_sha256", "request_sha256", "unknown_outcome_sha256", "resolved_outcome_sha256"),
            RECONCILIATION, code,
        )
        original = self.attempts[request_pin].copy()
        unknown, resolved = document["unknown_outcome_sha256"], document["resolved_outcome_sha256"]
        require(document["contract_sha256"] == self.contract_pin and document["request_sha256"] == request_pin
                and unknown == original["outcome_sha256"] and _digest(resolved)
                and _digest(attestation_pin), code + "_BINDING")
        occupied = {self.contract_pin, request_pin, unknown, resolved, reconciliation_pin, attestation_pin}
        require(len(occupied) == 6, code + "_ALIAS")
        reviewer = authority["reviewer"]
        issued_at, signature = authenticate(
            attestation_pin, {"format": RECONCILIATION_REVIEW, "reconciliation_sha256": reconciliation_pin},
            signer=reviewer, purpose="review", subject=reconciliation_pin, trust=trust, now=now, max_age=max_age,
            read=self.read, occupied=occupied, prefix=code,
        )

        self.pending = self.uncertain
        self.uncertain = None
        self.finish(request_pin, resolved, resolving=True)
        updated = self.attempts[request_pin]
        original["reconciliation"] = {
            "reconciliation_sha256": reconciliation_pin, "reviewer": reviewer, "issued_at": issued_at,
            "status": updated["status"], "outcome_sha256": resolved, "consumed": updated["consumed"],
            "measurement_sha256": updated["measurement_sha256"],
            "apparatus_record_sha256": updated["apparatus_record_sha256"], **signature,
        }
        self.attempts[request_pin] = original
        return resolved

    def _apply_success(self, request):
        operation, specimen = request["operation"], request["specimen_sha256"]
        if operation == "reset":
            self.apparatus_revision += 1
        if operation == "prepare":
            self.specimens[specimen] = {
                "revision": 0, "available": True, "disposition": "prepared", "parent_sha256": None,
            }
        if operation == "split":
            for child in request["children"]:
                self.specimens[child] = {
                    "revision": 0, "available": True, "disposition": "aliquot", "parent_sha256": specimen,
                }


def _check_source(source, contract_pin, remote, attempts, actions, reconciled, compiled_limits):
    """Replay the retained dispatches and stop at an operation awaiting an outcome."""
    final_reply = actions[-1][2]

    def run(runner):
        index = 0

        def binding(name, effects):
            def recorded(arguments):
                nonlocal index
                request = arguments["request"].value
                if index >= len(actions) or actions[index][:2] != (name, request):
                    raise LanguageError(_CODE + "_SOURCE_DISPATCH", "source call differs from the retained trace")
                reply = actions[index][2]
                index += 1
                if reply is None:
                    raise LanguageError(_PENDING_DISPATCH, "the selected operation has no retained outcome")
                return MathematicalObject(STRING, reply)

            signature = function_type((STRING,), STRING, effects, ("request",))
            return ForeignBinding(name, signature, recorded, contract_pin)

        effects = ("interact", "service") if remote else ("interact",)
        bindings = {BINDING: binding(BINDING, effects)}
        if reconciled:
            bindings[RECONCILIATION_BINDING] = binding(RECONCILIATION_BINDING, ("read",))
        try:
            result = runner(bindings, {"requests": tuple(attempts)})
        except LanguageError as error:
            if error.code == _PENDING_DISPATCH and final_reply is None and index == len(actions):
                return None, error.execution_steps, error.execution_trace
            raise VerificationError(error.code, error.message) from error
        require(index == len(actions) and result.value == final_reply, _CODE + "_SOURCE_RESULT")
        return result.value, result.steps, result.trace

    interpreted_value, interpreted_steps, interpreted_trace = run(lambda bindings, arguments: execute(
        parse(source), binding="review_case", arguments=arguments, bindings=bindings, limits=compiled_limits,
    ))
    if compiled_limits is None:
        return None

    from ..language.v1 import compiler

    def compiled_call(bindings, arguments):
        artifact = compiler.compile_source(source, bindings=bindings)
        compilation.update(identity=artifact["identity"], sha256=raw_digest(compiler.canonical(artifact)))
        return compiler.invoke_compiled(source, artifact, binding="review_case", arguments=arguments,
                                        bindings=bindings, limits=compiled_limits)

    compilation = {}
    value, steps, events = run(compiled_call)
    trace = export(events)
    reference = [{name: value for name, value in event.items() if name != "source_sha256"} for event in trace]
    require(value == interpreted_value and steps == interpreted_steps and reference == export(interpreted_trace),
            _CODE + "_COMPILED_TRACE_MISMATCH")
    return {"status": "OPEN_PENDING_OUTCOME" if final_reply is None else "MATCHED_RETAINED_DISPATCH",
            "compilation": compilation, "steps": steps, "trace": trace, "result_sha256": value}


def review_physical_interaction(selection, *, adopted_sha256, attachments, unavailable=(),
                                trust=None, now=None, max_age=None, compiled_limits=None):
    """Reopen one selected interaction trace without dispatching a physical action."""
    code = _CODE
    if compiled_limits is not None:
        from ..language.v1.compiler import _limits

        compiled_limits = _limits(compiled_limits)
    require(type(selection) is bytes and 0 < len(selection) <= _LIMITS.bytes
            and raw_digest(selection) == adopted_sha256, code + "_SELECTION")
    require(isinstance(attachments, Mapping) and type(unavailable) in (tuple, list, set, frozenset)
            and all(_digest(pin) for pin in unavailable), code + "_ORIGINALS")
    chosen = decode(selection, _LIMITS)
    require(type(chosen) is dict and chosen.get("format") in (SELECTION, RECONCILED_SELECTION), code + "_SELECTION")
    reconciled = chosen["format"] == RECONCILED_SELECTION
    selected_fields = ("format", "source_sha256", "contract_sha256", "trace_sha256")
    fields(chosen, (*selected_fields, "reconciliation_authority") if reconciled else selected_fields,
           code + "_SELECTION")
    blocked = frozenset(unavailable)
    if reconciled:
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), code + "_RECONCILIATION_TRUST")
        blocked |= trust.withdrawn | trust.advisories
        authority = fields(chosen["reconciliation_authority"], ("reviewer", "operator"),
                           code + "_RECONCILIATION_AUTHORITY")
        issuers = trust.issuers
        require(all(_label(issuer) and issuer in issuers and issuer not in blocked
                    and raw_digest(bytes.fromhex(issuers[issuer]["public_key"])) not in blocked
                    for issuer in authority.values()), code + "_RECONCILIATION_AUTHORITY")
        require_independent_reviewer(issuers, authority["reviewer"], authority["operator"])
    require(adopted_sha256 not in blocked, code + "_RESTRICTED")
    read = original_reader(attachments.__getitem__, blocked, prefix=code)
    contract_pin = chosen["contract_sha256"]
    contract = _document(
        read(contract_pin, _LIMITS.bytes), (*_CONTRACT_ORIGINALS, "remote", "max_attempts"),
        CONTRACT, code + "_CONTRACT",
    )
    require(type(contract["remote"]) is bool and type(contract["max_attempts"]) is int
            and 0 < contract["max_attempts"] <= 128, code + "_CONTRACT")
    for name in _CONTRACT_ORIGINALS:
        read(contract[name])
    lease = _document(read(contract["lease_sha256"], _LIMITS.bytes),
                      ("apparatus_sha256", "holder_sha256", "access", "operations"), LEASE, code + "_LEASE")
    operations = lease["operations"]
    require(lease["apparatus_sha256"] == contract["apparatus_sha256"]
            and lease["holder_sha256"] == contract["holder_sha256"] and lease["access"] == "exclusive"
            and type(operations) is list and bool(operations) and all(op in _OPERATIONS for op in operations)
            and len(set(operations)) == len(operations), code + "_LEASE")
    source = read(chosen["source_sha256"], _LIMITS.bytes)
    trace = _document(read(chosen["trace_sha256"], _LIMITS.bytes), ("contract_sha256", "events"),
                      RECONCILED_TRACE if reconciled else TRACE, code + "_TRACE")
    events = trace["events"]
    require(trace["contract_sha256"] == contract_pin and type(events) is list
            and 0 < len(events) <= (3 if reconciled else 2) * contract["max_attempts"], code + "_TRACE")
    review = _TraceReview(contract, contract_pin, operations, read)
    event_fields = {"start": (), "finish": ("outcome_sha256",)}
    if reconciled:
        event_fields["reconcile"] = ("reconciliation_sha256", "attestation_sha256")
    actions = []
    for event in events:
        require(type(event) is dict and type(event.get("kind")) is str and event["kind"] in event_fields,
                code + "_EVENT")
        kind = event["kind"]
        fields(event, ("kind", "request_sha256", *event_fields[kind]), code + "_EVENT")
        request_pin = event["request_sha256"]
        require(_digest(request_pin), code + "_REQUEST")
        if kind == "start":
            review.start(request_pin)
        elif kind == "finish":
            outcome_pin = event["outcome_sha256"]
            review.finish(request_pin, outcome_pin)
            actions.append((BINDING, request_pin, outcome_pin))
        else:
            resolved = review.reconcile(request_pin, event["reconciliation_sha256"], event["attestation_sha256"],
                                        authority, trust, now, max_age)
            actions.append((RECONCILIATION_BINDING, request_pin, resolved))
    source_checked = review.pending is None
    if review.pending is not None:
        actions.append((BINDING, review.pending[0], None))
    runtime = _check_source(source, contract_pin, contract["remote"], review.attempts, actions, reconciled,
                            compiled_limits)
    open_attempt = review.pending or review.uncertain
    unresolved = open_attempt[0] if open_attempt is not None else None
    return {
        "format": RECONCILED_RESULT if reconciled else RESULT,
        "status": "OPEN" if unresolved else "RETAINED_INTERACTION_TRACE_BOUND",
        "selection_sha256": adopted_sha256, "source_sha256": chosen["source_sha256"], "contract_sha256": contract_pin,
        "trace_sha256": chosen["trace_sha256"], "lease_sha256": contract["lease_sha256"],
        "apparatus_revision": review.apparatus_revision,
        "attempts": list(review.attempts.values()), "specimens": review.specimens, "acquisitions": review.acquisitions,
        "unreconciled_request_sha256": unresolved, "source_trace_correspondence_established": source_checked,
        **({"source_prefix_correspondence_established": True} if review.pending is not None else {}),
        "physical_execution_repeated": False, "custody_authenticated": False,
        "physical_validation_established": False, "statistical_independence_established": False,
        **({"reconciliation_trust_sha256": trust.identity()} if reconciled else {}),
        **({"compiled_replay": runtime} if compiled_limits is not None else {}),
    }
