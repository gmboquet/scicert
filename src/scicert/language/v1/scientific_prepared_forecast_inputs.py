"""Derive modern forecast operands from a frozen roster of historical originals."""

from dataclasses import asdict

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import ClockWindow, ConsumerClock, Source, authenticate, eligibility, is_pin
from scicert.core.budget import Budget, Limits as WireLimits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import attestation_dependencies, require_independent_reviewer
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import (
    _limits, _resolve_input_names, canonical as canonical_artifact, decode_json, decode_value, run_compiled,
    validate_compilation,
)
from .scientific_access import _signed
from .scientific_prepared_antecedent import (
    antecedent_report, check_antecedent, check_antecedent_authority, selected_antecedent_originals,
)
from .scientific_prepared_raw_transform import check_groups, decoder_plan, run_groups

FREEZE = "scicert-prepared-forecast-input-freeze/1"
RECEIPT = "scicert-prepared-forecast-input-derivation/1"
SCOPE = "exposed_historical_input_derivation"
_CODE = "SCI_RSI_PREPARED_FORECAST"
_ROLES = {"training", "calibration", "selection", "issue"}
_DESCRIPTOR = {"source", "support_utc_s", "size", "scope", "observer", "clocks", "origin", "receipt"}
_FIELDS = {"evaluation", "target_support", "cutoff_utc_s", "issue_utc_s", "deadline_utc_s", "originals",
           "arguments", "output_binding", "limits", "forbidden_lineage", "author", "producer", "custody_head"}


def _epoch(value):
    return type(value) is int and 0 <= value < 2**63


def _principal(value):
    return type(value) is str and 0 < len(value) <= 160 and value.isascii() and value.isprintable() and value.strip() == value


def _source_rows(originals, cutoff):
    require(type(originals) is dict and bool(originals), _CODE + "_ORIGINAL_ROSTER")
    sources, clocks, total_bytes = {}, {}, 0
    for name, row in originals.items():
        require(is_pin(name) and type(row) is dict and row.keys() == _DESCRIPTOR
                and all(is_pin(row[key]) for key in ("scope", "origin", "receipt"))
                and _principal(row["observer"]) and type(row["size"]) is int and row["size"] > 0,
                _CODE + "_ORIGINAL_DESCRIPTOR")
        source = Source.from_wire(row["source"])
        require(source.original == name and source.role in _ROLES and not source.missing(), _CODE + "_SOURCE")
        support = ClockWindow.from_wire(row["support_utc_s"])
        applicability = source.event if source.kind == "observation" else source.validity
        if source.kind == "configuration":
            require(applicability is None or applicability.earliest <= support.earliest
                    <= support.latest <= applicability.latest, _CODE + "_SOURCE_SUPPORT")
        else:
            require(applicability == support, _CODE + "_SOURCE_SUPPORT")
        require(source.kind != "observation" or support.latest <= cutoff, _CODE + "_SOURCE_SUPPORT")
        require(type(row["clocks"]) is dict and row["clocks"].keys() == {"delivered", "received", "usable"},
                _CODE + "_CLOCKS")
        clocks[name] = ConsumerClock(**{key: None if value is None else ClockWindow.from_wire(value)
                                        for key, value in row["clocks"].items()})
        require(clocks[name].received is not None and clocks[name].usable is not None
                and clocks[name].usable.latest <= cutoff, _CODE + "_AS_OF")
        sources[name] = source
        total_bytes += row["size"]
    require(total_bytes <= WireLimits().bytes, _CODE + "_ORIGINAL_SIZE")
    require(all(set(source.ancestors) <= sources.keys() for source in sources.values()), _CODE + "_ANCESTOR_ROSTER")
    return sources, clocks


def _freeze_fields(value):
    return _FIELDS | ({"raw_transforms", "antecedent", "evidence_originals"} & value.keys())


def _argument_rows(compiled, arguments, output_binding, sources, groups, antecedent_roots, evidence_roots):
    require(type(arguments) is dict and type(output_binding) is str
            and compiled["bindings"].get(output_binding, {}).get("name") not in (None, "Function", "GenericFunction"),
            _CODE + "_TRANSFORM_BINDING")
    direct, used_groups = set(), set()
    for name, row in arguments.items():
        require(type(name) is str and type(row) is dict and row.keys() in ({"original", "path"}, {"group", "path"})
                and type(row["path"]) is list and len(row["path"]) <= WireLimits().depth
                and all(type(edge) is str or type(edge) is int and edge >= 0 for edge in row["path"]),
                _CODE + "_ARGUMENT")
        if "original" in row:
            require(is_pin(row["original"]) and row["original"] in sources, _CODE + "_ARGUMENT")
            direct.add(row["original"])
        else:
            require(type(row["group"]) is str and row["group"] in groups, _CODE + "_ARGUMENT")
            used_groups.add(row["group"])
    require(_resolve_input_names(compiled, arguments).keys() == compiled["inputs"].keys()
            and used_groups == groups.keys(), _CODE + "_ARGUMENT_ROSTER")
    # A pre-frozen ancestor is still evidence, even when no argument selects its contents.
    selected_values = direct | antecedent_roots | {entry["original"] for group in groups.values() for entry in group["inputs"]}
    require(evidence_roots.isdisjoint(selected_values), _CODE + "_EVIDENCE_ALIAS")
    parents = selected_values | evidence_roots
    pending = [(pin, False) for pin in parents]
    active, visited = set(), set()
    while pending:
        pin, leaving = pending.pop()
        if leaving:
            active.remove(pin)
            visited.add(pin)
            continue
        require(pin not in active, _CODE + "_ANCESTOR_CYCLE")
        if pin not in visited:
            active.add(pin)
            pending.append((pin, True))
            pending.extend((ancestor, False) for ancestor in sources[pin].ancestors)
    require(visited == sources.keys(), _CODE + "_UNUSED_ORIGINAL")


def _freeze(source, artifact, dependencies, selected):
    require(type(source) is bytes and type(selected) is dict and selected.keys() == _freeze_fields(selected), _CODE + "_FREEZE")
    selected = decode(canonical(selected))
    for field in ("evaluation", "target_support", "custody_head"):
        require(is_pin(selected[field]), _CODE + "_SCOPE")
    for field in ("author", "producer"):
        require(_principal(selected[field]), _CODE + "_PRINCIPAL")
    cutoff, issue, deadline = (selected[key] for key in ("cutoff_utc_s", "issue_utc_s", "deadline_utc_s"))
    require(all(map(_epoch, (cutoff, issue, deadline))) and cutoff <= issue <= deadline, _CODE + "_AS_OF")
    forbidden = selected["forbidden_lineage"]
    require(type(forbidden) is list and all(map(is_pin, forbidden)) and forbidden == sorted(set(forbidden)),
            _CODE + "_FORBIDDEN_LINEAGE")
    compiled = validate_compilation(source, artifact, dependencies)
    require(not {"scientific", "questions", "foreign_bindings"} & compiled.keys()
            and all(row["kind"] != "foreign" for row in compiled["typed_ir"]), _CODE + "_PURE_TRANSFORM")
    limits = _limits(selected["limits"])
    sources, clocks = _source_rows(selected["originals"], cutoff)
    if "raw_transforms" in selected:
        check_groups(selected["raw_transforms"], selected["originals"])
    antecedent_roots = frozenset()
    if "antecedent" in selected:
        antecedent = selected["antecedent"]
        check_antecedent(antecedent, originals=selected["originals"], sources=sources,
                         target_support=selected["target_support"], issue_utc_s=issue, cutoff_utc_s=cutoff)
        antecedent_roots = selected_antecedent_originals(antecedent)
        require(antecedent_roots <= sources.keys(), _CODE + "_ANTECEDENT_ROSTER")
    evidence_roots = frozenset()
    if "evidence_originals" in selected:
        evidence = selected["evidence_originals"]
        require(type(evidence) is list and bool(evidence) and all(map(is_pin, evidence))
                and evidence == sorted(set(evidence)) and set(evidence) <= sources.keys(),
                _CODE + "_EVIDENCE_ROSTER")
        evidence_roots = frozenset(evidence)
    _argument_rows(compiled, selected["arguments"], selected["output_binding"], sources,
                   selected.get("raw_transforms", {}), antecedent_roots, evidence_roots)
    lineage = frozenset().union(*(item.lineage for item in sources.values()))
    code_pins = {row["source_sha256"] for row in compiled["lock"]["modules"]}
    require((lineage | code_pins).isdisjoint(forbidden), _CODE + "_FORBIDDEN_LINEAGE")
    freeze = {**selected, "format": FREEZE, "scope": SCOPE, "limits": asdict(limits),
              "source": compiled["source_sha256"], "compilation": compiled["identity"],
              "module_lock": digest(compiled["lock"]), "claim": "INDEPENDENTLY_FROZEN_ORIGINALS_AND_PURE_TRANSFORM"}
    return freeze, compiled, sources, clocks, limits, lineage


def freeze_statement(source, artifact, *, evaluation, target_support, cutoff_utc_s, issue_utc_s, deadline_utc_s,
                     originals, arguments, output_binding, limits, forbidden_lineage, author, producer,
                     custody_head, dependencies=(), raw_transforms=None, antecedent=None, evidence_originals=None):
    """Select exact original proofs, storage lengths, supports and transform before a modern run."""
    selected = {"evaluation": evaluation, "target_support": target_support, "cutoff_utc_s": cutoff_utc_s,
                "issue_utc_s": issue_utc_s, "deadline_utc_s": deadline_utc_s, "originals": originals,
                "arguments": arguments, "output_binding": output_binding, "limits": asdict(_limits(limits)),
                "forbidden_lineage": forbidden_lineage, "author": author, "producer": producer,
                "custody_head": custody_head}
    if raw_transforms is not None:
        selected["raw_transforms"] = raw_transforms
    if antecedent is not None:
        selected["antecedent"] = antecedent
    if evidence_originals is not None:
        selected["evidence_originals"] = evidence_originals
    freeze, _, _, _, _, _ = _freeze(source, artifact, dependencies, selected)
    return freeze


def _proofs(freeze, sources, clocks, proofs, trust, now, max_age, basis):
    require(type(proofs) is dict and proofs.keys() == sources.keys(), _CODE + "_PROOF_ROSTER")
    cutoff = freeze["cutoff_utc_s"]
    ready = {}
    for pin, source in sources.items():
        entry, proofs_for_pin = freeze["originals"][pin], proofs[pin]
        require(type(proofs_for_pin) is dict and proofs_for_pin.keys() == {"origin", "receipt", "attachments"},
                _CODE + "_PROOF")
        origin, receipt, attachments = (proofs_for_pin[key] for key in ("origin", "receipt", "attachments"))
        require(type(origin) is dict and type(receipt) is dict and type(attachments) is dict,
                _CODE + "_PROOF")
        require(all(raw_digest(canonical(item)) == entry[key] and _epoch(item.get("issued_at"))
                    and item["issued_at"] <= cutoff for key, item in (("origin", origin), ("receipt", receipt))),
                _CODE + "_LATE_SOURCE_PROOF")
        require_independent_reviewer(trust.issuers, entry["observer"], freeze["author"], freeze["producer"])
        provenance = authenticate(source, clocks[pin], scope=entry["scope"], observer=entry["observer"],
                                  origin=origin, receipt=receipt, attachments=attachments,
                                  trust=trust, now=now, max_age=max_age, historical_cutoff_utc_s=cutoff)
        require(eligibility(provenance, cutoff=cutoff, phase="predict")["status"] == "AVAILABLE",
                _CODE + "_AS_OF", pin)
        ready[pin] = provenance.availability, tuple(provenance.evidence), origin["issued_at"], receipt["issued_at"]
        for key, item in (("origin", origin), ("receipt", receipt)):
            basis.update({entry[key], item["subject"], *attestation_dependencies(item, trust.issuers[item["signer_id"]])})
        basis.update({source.identity, entry["scope"], *provenance.lineage, *provenance.evidence})
    require(all(ready[parent][0].latest <= ready[pin][0].latest for pin, item in sources.items() for parent in item.ancestors),
            _CODE + "_ANCESTOR_CLOCK")
    return ready


def _value(document, path):
    for edge in path:
        require((type(document) is dict and type(edge) is str and edge in document)
                or (type(document) is list and type(edge) is int and edge < len(document)), _CODE + "_ARGUMENT_PATH")
        document = document[edge]
    return decode_value(document)


def _argument_originals(freeze):
    direct = {row["original"] for row in freeze["arguments"].values() if "original" in row}
    if "antecedent" in freeze:
        direct.update(selected_antecedent_originals(freeze["antecedent"]))
    grouped = {item["original"] for group in freeze.get("raw_transforms", {}).values() for item in group["inputs"]}
    return direct, grouped


def _antecedent_basis(freeze, sources, trust):
    return check_antecedent_authority(freeze["antecedent"], sources=sources, trust=trust,
                                      author=freeze["author"], producer=freeze["producer"])


def _antecedent_report(freeze, sources, documents, availability):
    selection = freeze["antecedent"]
    inputs = {pin: {"source": sources[pin], "document": documents[pin]}
              for pin in sorted(selected_antecedent_originals(selection))}
    return antecedent_report(selection, inputs, availability)


def _arguments(freeze, documents, grouped, selection):
    decoded, audits = run_groups(freeze, selection, grouped, Budget())
    return {name: _value(documents[row["original"]] if "original" in row else decoded[row["group"]], row["path"])
            for name, row in freeze["arguments"].items()}, audits


def derive_prepared_inputs(source, artifact, *, freeze, adoption, adopter, proofs, reopen, clock, trust, max_age,
                           journal, forbidden_lineage, dependencies=(), decoders=None):
    """Reserve and open only frozen originals, then run the isolated pure transform on exact input values."""
    require(type(freeze) is dict and _FIELDS <= freeze.keys() and type(trust) is TrustSnapshot
            and type(journal) is CustodyJournal and callable(reopen) and callable(clock)
            and _principal(adopter) and type(forbidden_lineage) is frozenset and all(map(is_pin, forbidden_lineage)),
            _CODE + "_AUTHORITY")
    dependencies = tuple(dependencies)
    selected = {key: freeze[key] for key in _freeze_fields(freeze)}
    expected, compiled, sources, clocks, limits, lineage = _freeze(source, artifact, dependencies, selected)
    require(canonical(freeze) == canonical(expected) and expected["forbidden_lineage"] == sorted(forbidden_lineage),
            _CODE + "_FREEZE")
    require(type(adoption) in (tuple, list) and len(adoption) == 2 and all(type(item) is dict for item in adoption),
            _CODE + "_ADOPTION")
    issuers = trust.issuers
    started = clock()
    principals = {expected["author"], expected["producer"],
                  *(role for material in sources.values() for role in (material.provider, material.consumer)),
                  *(row["observer"] for row in expected["originals"].values())}
    require(_epoch(started) and trust.fresh(started, max_age) and (principals | {adopter}) <= issuers.keys(),
            _CODE + "_TRUST")
    require_independent_reviewer(issuers, adopter, *principals)
    envelope = adoption[0]
    adopted = _signed(expected, adoption, adopter, "review", trust, started, max_age)
    require(expected["deadline_utc_s"] < adopted < started, _CODE + "_FREEZE_CLOCK")
    freeze_pin = raw_digest(canonical(expected))
    adoption_pin = raw_digest(canonical(envelope))
    head = expected["custody_head"]
    basis = {freeze_pin, adoption_pin, head, expected["evaluation"], expected["target_support"],
             expected["source"], expected["compilation"], expected["module_lock"], trust.identity(),
             *(row["source_sha256"] for row in compiled["lock"]["modules"]),
             *attestation_dependencies(envelope, issuers[adopter]), *lineage, *principals}
    availability = _proofs(expected, sources, clocks, proofs, trust, started, max_age, basis)
    if "antecedent" in expected:
        basis.update(_antecedent_basis(expected, sources, trust))
    decoder_selection, decoder_basis = decoder_plan(expected, decoders)
    basis.update(decoder_basis)
    for party in principals:
        key = issuers[party]["public_key"]
        basis.update({f"issuer:{party}", key, f"issuer-key:{key}"})

    def check_live(previous):
        # Only the adoption ages during replay. Historical proof time is frozen.
        at = clock()
        current, _, revoked = journal.snapshot()
        require(_epoch(at) and previous <= at and trust.fresh(at, max_age)
                and at - adopted <= max_age and current == head, _CODE + "_CUSTODY_CHANGED")
        require(basis.isdisjoint(trust.withdrawn | trust.advisories | revoked | forbidden_lineage), _CODE + "_RESTRICTED")
        return at

    docs, grouped, reads = {}, {}, []
    selected_values, raw_pins = _argument_originals(expected)
    checked_at = started
    for pin, row in expected["originals"].items():
        at = check_live(checked_at)
        selection = raw_digest(canonical({"freeze": freeze_pin, "original": pin, "source": sources[pin].identity}))
        require(selection not in trust.withdrawn | trust.advisories | forbidden_lineage, _CODE + "_RESTRICTED")
        basis.add(selection)
        ready, provenance, origin, receipt = availability[pin]
        read_basis = {freeze_pin, adoption_pin, selection, row["scope"], row["origin"], row["receipt"],
                      sources[pin].identity, *sources[pin].lineage, *provenance}
        head = journal.reserve(selection=selection, lineage=sources[pin].lineage, private=False, basis=read_basis,
                               at=at, exposure=forbidden_lineage, expected_head=head, released_originals=(pin,))
        basis.add(head)
        raw = reopen(pin)
        require(type(raw) is bytes and len(raw) == row["size"] and raw_digest(raw) == pin, _CODE + "_ORIGINAL_BYTES", pin)
        checked_at = check_live(at)
        if pin in selected_values:
            docs[pin] = decode_json(raw)
        if pin in raw_pins:
            grouped[pin] = raw
        reads.append({"original": pin, "source": sources[pin].identity, "role": sources[pin].role,
                      "support_utc_s": row["support_utc_s"], "historical_ready_utc_s": ready.wire(),
                      "historical_origin_signed_at": origin, "historical_receipt_signed_at": receipt,
                      "chronology_evidence": list(provenance), "selection": selection, "access_head": head,
                      "basis": sorted(read_basis), "at": at, "checked_at": checked_at})
    arguments, decoded = _arguments(expected, docs, grouped, decoder_selection)
    if decoded:
        basis.update(pin for row in decoded for pin in (row["request"], row["output"]))
        checked_at = check_live(checked_at)
    execution = run_compiled(source, compiled, dependencies=dependencies, inputs=arguments,
                             binding=expected["output_binding"], limits=limits)
    require(execution["outcome"] == "SUCCESS", _CODE + "_TRANSFORM_EXECUTION",
            execution["diagnostic"]["code"] if execution["diagnostic"] is not None else "")
    antecedent = None
    if "antecedent" in expected:
        antecedent = _antecedent_report(expected, sources, docs, availability)
        basis.add(raw_digest(canonical(antecedent)))
    completed = check_live(checked_at)
    result = {"format": RECEIPT, "scope": SCOPE, "evaluation": expected["evaluation"],
              "target_support": expected["target_support"], "freeze": freeze_pin, "adoption": adoption_pin,
              "historical_cutoff_utc_s": expected["cutoff_utc_s"], "historical_issue_utc_s": expected["issue_utc_s"],
              "historical_deadline_utc_s": expected["deadline_utc_s"], "started_utc_s": started,
              "completed_utc_s": completed, "custody_anchor": expected["custody_head"], "access_head": head,
              "input_reads": reads, "source": expected["source"],
              "compilation": expected["compilation"], "execution": execution["identity"], "value": execution["value"],
              "authority": digest(sorted(basis)), "historical_delivery_established": False,
              "external_validation_established": False}
    if decoded:
        result["raw_transforms"] = decoded
    if "evidence_originals" in expected:
        result["evidence_originals"] = expected["evidence_originals"]
    if "antecedent" in expected:
        result["antecedent"] = antecedent
    return {**result, "identity": raw_digest(canonical_artifact(result))}
