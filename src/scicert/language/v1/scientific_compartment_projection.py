"""Authenticate an exact forecast-side projection of one normal compartment run."""

from fractions import Fraction as Q

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import attestation_dependencies, attachment_bytes, require_independent_reviewer
from scicert.numerics import compartment_proof, compartment_continuous_error as continuous
from scicert.numerics.conservative_compartment_relaxation import COMPLETE
from scicert.numerics.rational import format_q
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import validate_compilation
from .scientific_access import _closure, _signed
from .scientific_compartment_forecast import FORMAT as NORMAL_RECEIPT, compartment_slab_subject
from .scientific_conserved_outlet import verify_outlet_original, verify_outlet_reviewer

POLICY = "scicert-compartment-projection-policy/1"
WITNESS = "scicert-compartment-native-projection-witness/1"
PROJECTION = "scicert-checked-compartment-projection/1"
DISCRETE = "sample_held_outer"
CONTINUOUS = "conditional_continuous_outer"
_CODE = "SCI_RSI_COMPARTMENT_PROJECTION"


def _epoch(value):
    return type(value) is int and 0 <= value < 2**63


def _principal(value):
    return (type(value) is str and 0 < len(value) <= 160 and value.isascii()
            and value.isprintable() and value.strip() == value)


def _select(source, artifact, dependencies):
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled.get("scientific")
    require(type(graph) is dict, _CODE + "_COMPILATION")
    nodes = {row["identity"]: row for row in graph["nodes"]}
    study = nodes[graph["study"]]
    predictions = [item["producer"] for item in study["reference_sites"] if item["field"] == "prediction"]
    require(len(predictions) == 1 and nodes[predictions[0]]["category"] == "experiment", _CODE + "_EXPERIMENT")
    experiment = nodes[predictions[0]]
    plan = experiment["experiment"].get("compartment")
    require(type(plan) is dict and plan.get("identity") == digest({k: v for k, v in plan.items() if k != "identity"}),
            _CODE + "_PLAN")
    sources = {}
    for key in _closure(nodes, experiment["identity"]):
        row = nodes[key]
        if row["category"] == "dataset":
            role = row["data_role"]
            permitted = {"training", "calibration", "selection", "issue"}
            require(role in permitted and set(row["effective_roles"]) <= permitted, _CODE + "_PREDICTIVE_ROLE")
            if "source_contract" in row:
                selected = Source.from_wire(row["source_contract"])
                require(selected.role == role, _CODE + "_PREDICTIVE_ROLE")
                sources[key] = selected
    return compiled, experiment, plan, sources


def _policy(selected, *, scenario, deadline_utc_s, author, producer, reviewer, review_procedure,
            semantics=DISCRETE, continuous_warrant=None):
    compiled, experiment, plan, _ = selected
    measurement = plan["measurement"]
    issue, cutoff = plan["issue_utc_s"], plan["cutoff_utc_s"]
    grid = [{"label_utc_s": label, "support_utc_s": [label - measurement["window_s"], label]}
            for label in measurement["labels"]]
    require(all(map(is_pin, (scenario, review_procedure)))
            and all(map(_principal, (author, producer, reviewer))) and reviewer not in {author, producer}
            and _epoch(deadline_utc_s) and cutoff <= issue <= deadline_utc_s <= grid[0]["support_utc_s"][0]
            and ((semantics == DISCRETE and continuous_warrant is None)
                 or (semantics == CONTINUOUS and is_pin(continuous_warrant))), _CODE + "_POLICY")
    observable = {key: measurement[key] for key in ("operator", "space", "unit", "sampling")}
    if "outlet_map" in measurement:
        observable["outlet_correspondence"] = measurement["outlet_map"]["identity"]
    return {"format": POLICY, "compilation": compiled["identity"], "source": compiled["source_sha256"],
            "experiment": experiment["identity"], "contract": plan["identity"], "model": plan["model"],
            "scenario": scenario, "target": plan["target"], "input_mode": plan["input_mode"],
            "observable": observable,
            "readouts": grid, "issue_utc_s": issue, "cutoff_utc_s": cutoff, "deadline_utc_s": deadline_utc_s,
            "author": author, "producer": producer, "reviewer": reviewer, "review_procedure": review_procedure,
            "semantics": semantics, "continuous_warrant": continuous_warrant}


def policy_statement(source, artifact, *, dependencies=(), **selection):
    """Construct the exact prospectively adopted projection policy."""
    return _policy(_select(source, artifact, dependencies), **selection)


def _check_policy(selected, policy):
    keys = ("scenario", "deadline_utc_s", "author", "producer", "reviewer", "review_procedure",
            "semantics", "continuous_warrant")
    require(type(policy) is dict and set(keys) <= policy.keys(), _CODE + "_POLICY")
    require(canonical(policy) == canonical(_policy(selected, **{k: policy[k] for k in keys})), _CODE + "_POLICY")


def _read(original, binding, sources, cutoff):
    source = sources.get(binding["node"])
    require(source is not None and source.role == "issue" and source.identity == binding["source"]
            and source.original == binding["original"] and type(original) is dict
            and original.get("source_contract_sha256") == source.identity
            and original.get("role") == "issue" and original.get("original") == source.original
            and (original.get("family"), original.get("version")) == (source.family, source.version)
            and type(original.get("authority")) is list and bool(original["authority"])
            and all(map(is_pin, original["authority"])), _CODE + "_ISSUE_INPUT")
    require(ClockWindow.from_wire(original.get("ready")).latest <= cutoff, _CODE + "_INPUT_CLOCK")


def _normal(selected, policy, original):
    _, _, plan, sources = selected
    require(type(original) is bytes, _CODE + "_RECEIPT")
    report = decode(original)
    keys = ("compilation", "experiment", "contract", "issue_utc_s", "cutoff_utc_s", "input_mode")
    require(type(report) is dict and canonical(report) == original and report.get("format") == NORMAL_RECEIPT
            and all(report.get(key) == policy[key] for key in keys)
            and report.get("validation_established") is False and report.get("status") == COMPLETE
            and report.get("receipt_sha256") == raw_digest(canonical(
                {k: v for k, v in report.items() if k != "receipt_sha256"})), _CODE + "_RECEIPT")
    family, evidence, rollout = report.get("family"), report.get("slab_evidence"), report.get("rollout")
    require(type(family) is dict and family.get("regional") is not None
            and all(family.get(key) == policy[key] for key in
                    ("compilation", "source", "experiment", "model", "issue_utc_s"))
            and family.get("target") == plan["target"]["id"]
            and family.get("target_support") == plan["target"]["support"]
            and family.get("inference") == plan["inference"], _CODE + "_FAMILY")
    antecedent = family.get("antecedent")
    require(plan["opening_mode"] != "reviewed_antecedent" or
            (type(antecedent) is dict and antecedent.get("mode") == plan["input_mode"]), _CODE + "_OPENING")
    require(type(evidence) is list and len(evidence) == len(plan["slabs"]), _CODE + "_COVERAGE")
    for item, slab in zip(evidence, plan["slabs"], strict=True):
        expected = compartment_slab_subject(
            model=plan["model"], target_support=plan["target"]["support"], issue=plan["issue_utc_s"],
            cutoff=plan["cutoff_utc_s"], support=slab["support"], procedure=plan["review_procedure"],
            mode=plan["input_mode"])
        require(type(item) is dict and item.get("support") == slab["support"]
                and item.get("status") == "ADOPTED_OUTER_INPUT_BANDS"
                and item.get("input_subject") == digest(expected), _CODE + "_COVERAGE")
        for role in ("forcing", "review"):
            _read(item.get(role), slab[role], sources, policy["cutoff_utc_s"])
        source = sources[slab["forcing"]["node"]]
        require(item.get("lineage") is not None and type(item["lineage"]) is list
                and all(map(is_pin, item["lineage"])) and sorted(item["lineage"]) == list(source.ancestors),
                _CODE + "_INPUT_LINEAGE")
    threshold = report.get("threshold_evidence")
    if threshold is not None:
        require("threshold" in plan, _CODE + "_THRESHOLD")
        _read(threshold, plan["threshold"], sources, policy["cutoff_utc_s"])
    identities = {"family": digest(family), "contract": plan["identity"], "slab_evidence": evidence}
    scope = plan["measurement"].get("outlet_map")
    if scope is not None:
        binding, mapped = scope["binding"], report.get("outlet_evidence")
        require(type(mapped) is dict and mapped.keys() == {"status", "original", "correspondence",
                                                          "reviewer", "applicability_originals"}
                and mapped["status"] == "CONDITIONAL_SAME_EXTERNAL_RATE"
                and mapped["correspondence"] == scope["identity"] and mapped["reviewer"] == binding["provider"],
                _CODE + "_OUTLET_CORRESPONDENCE")
        _read(mapped["original"], binding, sources, policy["cutoff_utc_s"])
        verify_outlet_original(scope, sources[binding["node"]], mapped["applicability_originals"])
        identities["outlet_evidence"] = mapped
    else:
        require("outlet_evidence" not in report, _CODE + "_OUTLET_CORRESPONDENCE")
    supports = [slab["support"] for slab in plan["slabs"]]
    require(type(rollout) is dict and rollout.get("status") == COMPLETE and is_pin(rollout.get("identity"))
            and rollout.get("input_subject") == digest(identities)
            and rollout.get("support") == [supports[0][0], supports[-1][1]]
            and type(rollout.get("slabs")) is list
            and all(type(s) is dict for s in rollout["slabs"])
            and [s.get("support") for s in rollout["slabs"]] == supports, _CODE + "_ROLLOUT")
    return report, rollout


def _readout_rows(plan, policy, report, rollout, proof):
    published = report.get("readouts")
    grid = policy["readouts"]
    require(type(published) is list and len(published) == len(grid)
            and set(rollout["readouts"]) == {str(row["label_utc_s"]) for row in grid}, _CODE + "_READOUT_ROSTER")
    endpoints = {row["path"][1]: row for row in proof["projections"] if row["path"][0] == "readouts"}
    columns = rollout["proof_system"]["columns"]
    roles = []
    for ordinal, slab in enumerate(rollout["slabs"]):
        flux = slab.get("flux_coordinates")
        require(type(flux) is dict, _CODE + "_OUTLET")
        index = flux.get(plan["outlet"])
        require(type(index) is int and 0 <= index < len(columns)
                and columns[index] == {"kind": "transfer_rate", "name": plan["outlet"], "slab": ordinal},
                _CODE + "_OUTLET")
        roles.append((*slab["support"], index))
    for target, row in zip(grid, published, strict=True):
        label = str(target["label_utc_s"])
        start, end = target["support_utc_s"]
        terms = {}
        for left, right, index in roles:
            if start == end and left <= start < right:
                terms[index] = Q(1)
            elif start < end and (overlap := min(end, right) - max(start, left)) > 0:
                terms[index] = Q(overlap, end - start)
        objective = [[key, format_q(q)] for key, q in sorted(terms.items())]
        readout = rollout["readouts"][label]
        require(sum(terms.values(), Q(0)) == 1 and readout["objective"] == objective and readout["offset"] == "0/1"
                and canonical(row) == canonical({**target, "bounds_si": endpoints[label]["bounds"]}),
                _CODE + "_READOUT_BINDING")
    return [{**row, "lp_prefix_objective": endpoints[str(row["label_utc_s"])]["subject"]} for row in published]


def _amount_group(record, names, operands, indices, system, size, count, budget):
    require(type(record) is dict and record.get("ports") == sorted(names), _CODE + "_CONTINUOUS_AMOUNT_ROSTER")
    endpoints = record.get("bounds_si")
    require(type(endpoints) is list and len(endpoints) == 2, _CODE + "_CONTINUOUS_AMOUNT_BOUNDS")
    lo, hi = (compartment_proof.wire_rational(value, budget) for value in endpoints)
    box = tuple(sum((operands[name][i] for name in names), Q(0)) for i in (0, 1))
    require(Q(0) <= box[0] <= lo <= hi <= box[1], _CODE + "_CONTINUOUS_AMOUNT_BOUNDS")
    if record["method"] == "ADOPTED_OPERAND_BOUNDS":
        require((lo, hi) == box and "projection" not in record, _CODE + "_CONTINUOUS_AMOUNT_BOUNDS")
    else:
        require(record["method"] == "CHECKED_INPUT_PREFIX_PROJECTION" and names <= indices.keys(),
                _CODE + "_CONTINUOUS_AMOUNT_CERTIFICATE")
        cert = record.get("projection")
        objective = [[i, "1/1"] for i in sorted(indices[name] for name in names)]
        require(type(cert) is dict and (cert["columns"], cert["rows"]) == (size, count)
                and cert["objective"] == objective and cert["offset"] == "0/1"
                and [cert["endpoints"][name]["value"] for name in ("lower", "upper")] == endpoints,
                _CODE + "_CONTINUOUS_AMOUNT_CERTIFICATE")
        compartment_proof.check_projection(system, cert, budget=budget)
    return hi


def _continuous(policy, plan, report, rollout, readouts, budget, sources):
    if policy["semantics"] == DISCRETE:
        return None, readouts
    from .scientific_compartment_continuous import compartment_continuous_warrant_statement

    evidence = report.get("continuous_evidence")
    warrant = plan.get("continuous_warrant")
    require(type(evidence) is dict and evidence.get("status") == "ADOPTED_CONDITIONAL_WARRANT"
            and type(warrant) is dict and policy["continuous_warrant"] == warrant["original"],
            _CODE + "_CONTINUOUS_WARRANT")
    _read(evidence["read"], warrant, sources, policy["cutoff_utc_s"])
    statement = compartment_continuous_warrant_statement(plan, applicability_originals=evidence["applicability_originals"])
    require(evidence["subject"] == digest(statement) and evidence["reviewer"] == warrant["provider"],
            _CODE + "_CONTINUOUS_WARRANT")
    records = evidence["amounts"]
    slabs = report["slab_evidence"]
    require(type(records) is list and len(records) == len(slabs), _CODE + "_CONTINUOUS_AMOUNT_ROSTER")
    system = rollout["proof_system"]
    size = sum(row["kind"] == "latent" for row in system["columns"])
    count = sum(row["origin"]["kind"] == "input_family" for row in system["inequalities"])
    require(all(row["kind"] == "latent" for row in system["columns"][:size])
            and all(row["origin"]["kind"] == "input_family" for row in system["inequalities"][:count]),
            _CODE + "_CONTINUOUS_AMOUNT_PREFIX")
    ports = {k for group in plan["supply"].values() for k in group}
    totals = []
    for selected, record in zip(slabs, records, strict=True):
        raw = selected.get("adopted_amount_bounds_si")
        require(type(raw) is dict and raw.keys() == ports
                and all(type(row) is list and len(row) == 2 for row in raw.values()), _CODE + "_CONTINUOUS_AMOUNT_ROSTER")
        operands = {k: tuple(compartment_proof.wire_rational(q, budget) for q in band) for k, band in raw.items()}
        require(all(0 <= a <= b for a, b in operands.values()), _CODE + "_CONTINUOUS_AMOUNT_BOUNDS")
        timing = selected.get("supply_timing", {})
        uniform = set(timing.get("ports", ()))
        require(uniform <= ports and (not timing or timing.get("warrant") in selected["lineage"]),
                _CODE + "_TIMING")
        require(type(record) is dict and record.get("support_utc_s") == selected["support"]
                and record.get("input_subject") == rollout["input_subject"]
                and record.get("issued_input_evidence") == digest(selected)
                and record.get("identity") == digest({k: v for k, v in record.items() if k != "identity"}),
                _CODE + "_CONTINUOUS_AMOUNT_BINDING")
        indices = {row["name"]: row["index"] for row in selected.get("affine_input_columns", ()) if row["kind"] == "amount"}
        hi_u = _amount_group(record["uniform"], uniform, operands, indices, system, size, count, budget)
        hi_a = _amount_group(record["amount_only"], ports - uniform, operands, indices, system, size, count, budget)
        totals.append(continuous.InputAmount(record["identity"], hi_u, hi_a))
    donors = [edge["source"] for edge in plan["transfers"] if edge["id"] == plan["outlet"] and edge["target"] is None]
    require(len(donors) == 1, _CODE + "_OUTLET")
    comparison = continuous.continuous_enclosure(
        rollout, totals, readouts=[(str(row["label_utc_s"]), *row["support_utc_s"]) for row in readouts],
        outlet=plan["outlet"], outlet_stock=donors[0], warrant=policy["continuous_warrant"], budget=budget)
    require(comparison["status"] == "CONDITIONAL_CONTINUOUS_LAW_COMPARISON"
            and comparison == report.get("continuous_comparison"), _CODE + "_CONTINUOUS_BINDING")
    rows = []
    for row in readouts:
        matched = comparison["readouts"][str(row["label_utc_s"])]
        require(matched["sample_held"] == row["bounds_si"] and matched["support"] == row["support_utc_s"],
                _CODE + "_CONTINUOUS_BINDING")
        rows.append({**row, "sample_held_bounds_si": row["bounds_si"], "bounds_si": matched["continuous_outer"],
                     "numerical_radius_si": matched["numerical_radius"]})
    return comparison["identity"], rows

def _checked_rollout(selected, policy, original, budget):
    """Recompute the forecast-side enclosure without assigning issue authority."""
    _, _, plan, sources = selected
    report, rollout = _normal(selected, policy, original)
    proof = compartment_proof.check_rollout(rollout, expected_identity=rollout["identity"], budget=budget)
    readouts = _readout_rows(plan, policy, report, rollout, proof)
    continuous_pin, readouts = _continuous(policy, plan, report, rollout, readouts, budget, sources)
    return report, rollout["identity"], proof["identity"], continuous_pin, readouts


def _statement(selected, policy, original, completed_utc_s, budget):
    require(_epoch(completed_utc_s) and policy["cutoff_utc_s"] <= completed_utc_s <= policy["deadline_utc_s"],
            _CODE + "_COMPLETION_CLOCK")
    report, rollout, affine, continuous_pin, readouts = _checked_rollout(selected, policy, original, budget)
    sources = selected[3]
    projection = {"format": PROJECTION, "policy": raw_digest(canonical(policy)), "scenario": policy["scenario"],
                  "observable": policy["observable"], "semantics": policy["semantics"],
                  "readouts": readouts, "continuous_comparison": continuous_pin}
    statement = {"format": WITNESS, "policy": projection["policy"], "scenario": policy["scenario"],
                 "source": policy["source"], "compilation": policy["compilation"], "contract": policy["contract"],
                 "experiment": policy["experiment"], "cutoff_utc_s": policy["cutoff_utc_s"],
                 "issue_utc_s": policy["issue_utc_s"], "deadline_utc_s": policy["deadline_utc_s"],
                 "completed_utc_s": completed_utc_s, "review_procedure": policy["review_procedure"],
                 "normal_original": raw_digest(original), "normal_receipt": report["receipt_sha256"],
                 "rollout": rollout, "affine_check": affine,
                 "ordered_projection": raw_digest(canonical(projection)),
                 "predictive_sources": digest({key: source.identity for key, source in sources.items()}),
                 "claim": "OBSERVED_ORDINARY_NATIVE_EXECUTION_AND_EXACT_SOURCE_CORRESPONDENCE"}
    return statement, projection, report


def witness_statement(source, artifact, policy, original, *, completed_utc_s, dependencies=(), budget=None):
    """Describe the exact statement for an independent observer of the normal run."""
    selected = _select(source, artifact, dependencies)
    _check_policy(selected, policy)
    statement, _, _ = _statement(selected, policy, original, completed_utc_s, budget or Budget())
    return statement


def _pins(document):
    pending, found = [document], set()
    while pending:
        value = pending.pop()
        if is_pin(value):
            found.add(value)
        elif type(value) is list:
            pending.extend(value)
        elif type(value) is dict:
            for key, item in value.items():
                pending.extend((key, item))
    return found


def _review(statement, proof, signer, trust, now, max_age):
    require(type(proof) in (tuple, list) and len(proof) == 2 and all(type(part) is dict for part in proof),
            _CODE + "_SIGNATURE")
    at = _signed(statement, proof, signer, "review", trust, now, max_age)
    envelope, attachments = proof
    require(attachment_bytes(envelope["payload"], attachments) == canonical(statement), _CODE + "_SIGNED_BYTES")
    return at


def _check_projection_authority(source, artifact, policy, original, *, adoption, witness, adopter, completed_utc_s,
                                trust, now, max_age, journal, dependencies=(), budget=None):
    """Keep the exact revocation basis and signed clocks for authorization within Core."""
    selected = _select(source, artifact, dependencies)
    _check_policy(selected, policy)
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age)
            and type(journal) is CustodyJournal, _CODE + "_TRUST")
    issuers = trust.issuers
    reviewer = policy["reviewer"]
    require(_principal(adopter) and adopter in issuers and reviewer in issuers, _CODE + "_TRUST")
    sources = selected[3]
    parties = {policy["author"], policy["producer"],
               *(principal for material in sources.values() for principal in (material.provider, material.consumer))}
    for signer in (adopter, reviewer):
        require_independent_reviewer(issuers, signer, *parties)
    if "outlet_map" in selected[2]["measurement"]:
        verify_outlet_reviewer(selected[2], trust, policy["author"], policy["producer"])
    adopted = _review(policy, adoption, adopter, trust, now, max_age)
    require(adopted <= policy["cutoff_utc_s"], _CODE + "_LATE_ADOPTION")
    statement, projection, report = _statement(selected, policy, original, completed_utc_s, budget or Budget())
    reviewed = _review(statement, witness, reviewer, trust, now, max_age)
    require(completed_utc_s <= reviewed <= policy["deadline_utc_s"], _CODE + "_LATE_WITNESS")
    envelopes = (adoption[0], witness[0])
    envelope_pins = tuple(raw_digest(canonical(item)) for item in envelopes)
    basis = _pins(report) | _pins(policy) | _pins(statement) | set(envelope_pins) | parties
    for item, signer in zip(envelopes, (adopter, reviewer), strict=True):
        basis.update(attestation_dependencies(item, issuers[signer]))
    for party in parties & issuers.keys():
        key = issuers[party]["public_key"]
        basis.update({f"issuer:{party}", key, f"issuer-key:{key}"})
    for key, material in sources.items():
        basis.update({key, material.identity, *material.lineage})
    _, _, revoked = journal.snapshot()
    require(basis.isdisjoint(trust.withdrawn | trust.advisories | revoked), _CODE + "_WITHDRAWN")
    result = {**projection, "native_witness": envelope_pins[1], "adoption": envelope_pins[0],
              "native_receipt": statement["normal_receipt"], "rollout": statement["rollout"],
              "affine_check": statement["affine_check"], "reviewed_utc_s": reviewed,
              "authority": digest(sorted(basis)), "validation_established": False}
    return {**result, "identity": digest(result)}, frozenset(basis), (adopted, reviewed)


def check_projection(source, artifact, policy, original, *, adoption, witness, adopter, completed_utc_s,
                     trust, now, max_age, journal, dependencies=(), budget=None):
    """Verify a preadopted projection using forecast-side metadata and signed evidence only."""
    projection, _, _ = _check_projection_authority(
        source, artifact, policy, original, adoption=adoption, witness=witness, adopter=adopter,
        completed_utc_s=completed_utc_s, trust=trust, now=now, max_age=max_age, journal=journal,
        dependencies=dependencies, budget=budget,
    )
    return projection
