"""Execute a distinct retrospective sample-held enclosure from authenticated originals."""

from fractions import Fraction as Q

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import HELD, Source, is_pin
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.core.types import ZERO, unit_type
from scicert.evidence.attestations import attachment_bytes, attestation_dependencies, require_independent_reviewer
from scicert.numerics import compartment_proof
from scicert.numerics.antecedent_state import RESULT as ANTECEDENT_REPORT
from scicert.numerics.conservative_compartment_relaxation import COMPLETE, Slab, rollout
from scicert.numerics.rational import format_q, rational
from scicert.policy.trust_snapshot import TrustSnapshot

from .compiler import validate_compilation
from .scientific_access import _signed
from .scientific_compartment_continuous import adopted_readout_supports
from .scientific_compartment_contract import RETROSPECTIVE
from .scientific_compartment_forecast import _intersect, _IssuedInputs, _model_inputs, _readouts
from .scientific_compartment_projection import _epoch, _pins, _principal, _readout_rows
from .scientific_prepared_forecast_inputs import FREEZE as PREPARED_FREEZE, RECEIPT as PREPARED_RECEIPT, derive_prepared_inputs
from .types import unit_info

FREEZE = "scicert-retrospective-compartment-producer-freeze/1"
WARRANT = "scicert-retrospective-compartment-prepared-family-warrant/1"
RECEIPT = "scicert-retrospective-compartment-enclosure/1"
WITNESS = "scicert-retrospective-compartment-enclosure-witness/1"
SCOPE = "exposed_historical_ungauged_sample_held_model_outlet"
_CODE = "SCI_RSI_RETROSPECTIVE_COMPARTMENT_PRODUCER"
_RATE_UNIT = list(unit_info("s^-1")[0])
_TIME_UNIT = list(unit_info("s")[0])
_PREPARED = {"source", "artifact", "freeze", "adoption", "adopter", "proofs", "reopen"}
_PREPARED_OPTIONS = {"dependencies", "decoders"}
_FORCING_CLAIMS = {
    None: "FROZEN_METHOD_ENCLOSES_UNGAUGED_JOINT_OPENING_AND_PHYSICAL_SLAB_OPERANDS_ON_EXACT_SUPPORT",
    "conditional": "FROZEN_METHOD_ENCLOSES_UNGAUGED_JOINT_OPENING_AND_SPECIFIED_MODEL_INPUT_FAMILY_ON_EXACT_SUPPORT",
    "reviewed_physical": "FROZEN_METHOD_ENCLOSES_UNGAUGED_JOINT_OPENING_AND_PHYSICAL_SLAB_OPERANDS_ON_EXACT_SUPPORT",
}


def _forcing_warrant(mode):
    require(mode is None or (type(mode) is str and mode in _FORCING_CLAIMS), _CODE + "_FORCING_CLAIM")
    return _FORCING_CLAIMS[mode]


def _select(source, artifact, dependencies):
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled.get("scientific")
    require(type(graph) is dict, _CODE + "_STUDY")
    nodes = {row["identity"]: row for row in graph["nodes"]}
    study = nodes[graph["study"]]
    predictions = [row["producer"] for row in study["reference_sites"] if row["field"] == "prediction"]
    require(len(predictions) == 1, _CODE + "_STUDY")
    experiment = nodes[predictions[0]]
    plan = experiment.get("experiment", {}).get("retrospective_compartment")
    require(type(plan) is dict and plan.get("format") == RETROSPECTIVE
            and plan["identity"] == digest({key: value for key, value in plan.items() if key != "identity"}),
            _CODE + "_PLAN")
    held = set()
    for row in nodes.values():
        if row.get("data_role") in HELD:
            require("source_contract" in row, _CODE + "_HELD_SOURCE")
            held.update(Source.from_wire(row["source_contract"]).lineage)
    return compiled, experiment, plan, frozenset(held)


def _antecedent_scope(selection, plan):
    require(type(selection) is dict and type(selection.get("request")) is dict,
            _CODE + "_ANTECEDENT_SCOPE")
    request = selection["request"]
    require(selection.get("target_support") == plan["target"]["support"]
            and request.get("model") == plan["model"] and request.get("mode") == plan["input_mode"]
            and request.get("cutoff_utc_s") == plan["cutoff_utc_s"] and request.get("issue_utc_s") == plan["issue_utc_s"]
            and type(request.get("states")) is list and len(request["states"]) == len(plan["stocks"]),
            _CODE + "_ANTECEDENT_SCOPE")
    names = set()
    for state in request["states"]:
        require(type(state) is dict and {"id", "port", "support", "unit", "admissible_si"} <= state.keys()
                and type(state["id"]) is str and state["id"] in plan["stocks"] and state["id"] not in names
                and type(state["admissible_si"]) is list and len(state["admissible_si"]) == 2,
                _CODE + "_ANTECEDENT_STOCK")
        expected = plan["stocks"][state["id"]]
        lo, hi = map(rational, state["admissible_si"])
        require(state["port"] == expected["port"] and state["support"] == plan["target"]["support"]
                and state["unit"] == plan["stock_unit"] and lo == 0 and hi == rational(expected["admissible_si"][1]),
                _CODE + "_ANTECEDENT_STOCK")
        names.add(state["id"])


def _forward_originals(preparation, parents):
    """An antecedent-only original cannot qualify the native forecast inputs."""
    if "antecedent" not in preparation:
        return parents.keys()
    arguments, groups = preparation.get("arguments"), preparation.get("raw_transforms", {})
    require(type(arguments) is dict and all(type(row) is dict for row in arguments.values()) and type(groups) is dict
            and all(type(row) is dict and type(row.get("inputs")) is list
                    and all(type(item) is dict for item in row["inputs"]) for row in groups.values()),
            _CODE + "_FORWARD_INPUT_ROSTER")
    pending = [row["original"] for row in arguments.values() if "original" in row]
    pending.extend(item.get("original") for row in groups.values() for item in row["inputs"])
    included = set()
    while pending:
        pin = pending.pop()
        require(is_pin(pin) and pin in parents, _CODE + "_FORWARD_INPUT_ROSTER")
        if pin not in included:
            included.add(pin)
            pending.extend(parents[pin].ancestors)
    return included


def _freeze(selected, preparation, evaluation, deadline, assumptions, forbidden_lineage, author, producer, reviewer,
            *, forcing_claim=None):
    _forcing_warrant(forcing_claim)
    compiled, experiment, plan, held = selected
    require(is_pin(evaluation) and all(map(_principal, (author, producer, reviewer)))
            and _epoch(deadline) and plan["issue_utc_s"] <= deadline <= min(
                left for _, left, _ in adopted_readout_supports(plan))
            and type(assumptions) is list and bool(assumptions) and all(map(is_pin, assumptions))
            and assumptions == sorted(set(assumptions))
            and type(forbidden_lineage) is frozenset and all(map(is_pin, forbidden_lineage)), _CODE + "_SCOPE")
    require(type(preparation) is dict and preparation.get("format") == PREPARED_FREEZE
            and preparation.get("evaluation") == evaluation and preparation.get("deadline_utc_s") == deadline
            and preparation.get("target_support") == plan["target"]["support"]
            and all(preparation.get(key) == plan[key] for key in ("issue_utc_s", "cutoff_utc_s"))
            and preparation.get("forbidden_lineage") == sorted(forbidden_lineage | held)
            and is_pin(preparation.get("custody_head")), _CODE + "_PREPARATION")
    if "antecedent" in preparation:
        _antecedent_scope(preparation["antecedent"], plan)
    # Forecast forcing must have an original forecast parent. The reviewer binds its method,
    # applicability, and opening/parameter family to this complete immutable input roster.
    roster = preparation.get("originals")
    require(type(roster) is dict and bool(roster), _CODE + "_ORIGINAL_ROSTER")
    require(all(is_pin(pin) and type(row) is dict and {"source", "observer"} <= row.keys() for pin, row in roster.items()),
            _CODE + "_ORIGINAL_ROSTER")
    parents = {pin: Source.from_wire(row["source"]) for pin, row in roster.items()}
    forward = _forward_originals(preparation, parents)
    if original := plan.get("lumped_support_original"):
        require(original in forward and parents[original].kind == "configuration",
                _CODE + "_LUMPED_SUPPORT_ORIGINAL")
    require(not any(item.kind == "observation" and item.role == "issue" for item in parents.values())
            and any(parents[pin].kind == "forecast" and parents[pin].role == "issue"
                    and ("antecedent" not in preparation or parents[pin].validity is not None
                         and parents[pin].validity.earliest < plan["slabs"][-1]["support"][1]
                         and plan["issue_utc_s"] < parents[pin].validity.latest) for pin in forward),
            _CODE + "_UNGAUGED_ROLES")
    restricted = forbidden_lineage | held
    preparation_pins = _pins({key: value for key, value in preparation.items() if key != "forbidden_lineage"})
    require((preparation_pins | set(assumptions) | {compiled["source_sha256"], compiled["identity"]}).isdisjoint(restricted),
            _CODE + "_FORBIDDEN_LINEAGE")
    statement = {"format": FREEZE, "scope": SCOPE, "evaluation": evaluation, "source": compiled["source_sha256"],
                 "compilation": compiled["identity"], "experiment": experiment["identity"], "plan": plan["identity"],
                 "model": plan["model"], "method": plan["method"], "target": plan["target"],
                 "historical_cutoff_utc_s": plan["cutoff_utc_s"], "historical_issue_utc_s": plan["issue_utc_s"],
                 "historical_deadline_utc_s": deadline, "procedure": plan["review_procedure"],
                 "prepared_freeze": raw_digest(canonical(preparation)), "custody_anchor": preparation["custody_head"],
                 "originals": sorted(roster), "assumptions": assumptions, "forbidden_lineage": digest(sorted(restricted)),
                 "author": author, "producer": producer, "reviewer": reviewer}
    if forcing_claim is not None:
        statement["forcing_claim"] = forcing_claim
    parties = {author, producer, preparation["author"], preparation["producer"],
               *(party for item in parents.values() for party in (item.provider, item.consumer)),
               *(row["observer"] for row in roster.values())}
    require(all(map(_principal, parties)), _CODE + "_PRINCIPAL")
    return decode(canonical(statement)), frozenset(restricted), parties


def freeze_statement(source, artifact, *, preparation, evaluation, deadline_utc_s, assumptions, forbidden_lineage,
                     author, producer, reviewer, dependencies=(), forcing_claim=None):
    """Freeze the exact outlet calculation and whether physical forcing is warranted."""
    selected = _select(source, artifact, dependencies)
    statement, _, _ = _freeze(selected, preparation, evaluation, deadline_utc_s, assumptions, forbidden_lineage,
                               author, producer, reviewer, forcing_claim=forcing_claim)
    return statement


def warrant_statement(freeze):
    """Physical applicability statement for an independent model and input reviewer."""
    require(type(freeze) is dict and freeze.get("format") == FREEZE, _CODE + "_WARRANT")
    mode = freeze.get("forcing_claim")
    result = {"format": WARRANT, "freeze": raw_digest(canonical(freeze)), "prepared_freeze": freeze["prepared_freeze"],
              "procedure": freeze["procedure"], "assumptions": freeze["assumptions"], "originals": freeze["originals"],
              "historical_cutoff_utc_s": freeze["historical_cutoff_utc_s"],
              "model": freeze["model"], "target": freeze["target"], "claim": _forcing_warrant(mode)}
    if mode is not None:
        result["forcing_claim"] = mode
    return result


def _signed_review(statement, proof, signer, trust, at, max_age):
    require(type(proof) in (tuple, list) and len(proof) == 2 and all(type(part) is dict for part in proof),
            _CODE + "_REVIEW")
    stamp = _signed(statement, proof, signer, "review", trust, at, max_age)
    require(attachment_bytes(proof[0]["payload"], proof[1]) == canonical(statement), _CODE + "_SIGNED_BYTES")
    return stamp


def _record(value, names=None):
    require(type(value) is dict and value.get("kind") == "record" and type(value.get("fields")) is dict
            and (names is None or set(names) == value["fields"].keys()), _CODE + "_TYPED_RECORD")
    return value["fields"]


def _array(value, count=None):
    require(type(value) is dict and value.get("kind") == "array" and type(value.get("items")) is list
            and (count is None or len(value["items"]) == count), _CODE + "_TYPED_ARRAY")
    return value["items"]


def _quantity(value, budget, dimension=None):
    require(type(value) is dict, _CODE + "_QUANTITY")
    if value.get("kind") == "number" and set(value) == {"kind", "value"}:
        units = ZERO
    else:
        require(set(value) == {"kind", "value", "dimension"} and value.get("kind") == "quantity", _CODE + "_QUANTITY")
        units = unit_type(value["dimension"])
    require(dimension is None or tuple(dimension) == units, _CODE + "_QUANTITY_UNIT")
    return budget.fraction(rational(value["value"])), units


def _bands(value, names, unit, work):
    bands = {}
    for name, item in _record(value, names).items():
        left, right = (_quantity(endpoint, work, unit)[0] for endpoint in _array(item, 2))
        require(0 <= left <= right, _CODE + "_BANDS")
        bands[name] = left, right
    return bands


def _inside(band, domain):
    limit_low, limit_high = map(rational, domain)
    return limit_low <= band[0] <= band[1] <= limit_high


def _antecedent_opening(result, plan):
    require(type(result) is dict
            and result.get("format") in {ANTECEDENT_REPORT, "scicert-prepared-antecedent-resource-open/1"}
            and result.get("model") == plan["model"] and result.get("mode") == plan["input_mode"]
            and result.get("cutoff_utc_s") == plan["cutoff_utc_s"] and result.get("issue_utc_s") == plan["issue_utc_s"]
            and result.get("identity") == digest({key: value for key, value in result.items() if key != "identity"}),
            _CODE + "_ANTECEDENT_REPORT")
    opening = result.get("opening_state_si")
    if result.get("status") in {"OPEN_DATED_OPENING_INTERVAL", "OPEN_PREPARED_ANTECEDENT_RESOURCE_LIMIT"}:
        require(opening is None, _CODE + "_ANTECEDENT_OPEN_REPORT")
        return None
    require(result.get("format") == ANTECEDENT_REPORT and result.get("status") == "CONDITIONAL_DATED_OPENING_INTERVAL"
            and type(opening) is dict and opening.keys() == plan["stocks"].keys(), _CODE + "_ANTECEDENT_TERMINAL")
    return opening


def _intersect_opening(initial, terminal, work):
    result = {}
    for name, (lower, upper) in initial.items():
        band = terminal[name]
        require(type(band) is list and len(band) == 2, _CODE + "_ANTECEDENT_BAND")
        lo, hi = (work.fraction(rational(value)) for value in band)
        require(0 <= lo <= hi, _CODE + "_ANTECEDENT_BAND")
        result[name] = max(lower, lo), min(upper, hi)
    return result if all(lo <= hi for lo, hi in result.values()) else None


def _family(plan, value, work, *, terminal=None):
    stocks, parameters = sorted(plan["stocks"]), sorted(plan["parameter_ranges"])
    stock_unit, rate_unit = plan["stock_unit"], _RATE_UNIT
    initial = _bands(value["opening"], stocks, stock_unit, work)
    if terminal is not None:
        initial = _intersect_opening(initial, terminal, work)
        if initial is None:
            return None
    rates = _bands(value["parameters"], parameters, rate_unit, work)
    if (any(not _inside(band, plan["stocks"][name][key]) for name, band in initial.items()
            for key in ("admissible_si", "planned_si"))
            or any(not _inside(band, plan["parameter_ranges"][name]) for name, band in rates.items())):
        return None
    size = len(stocks) + len(parameters)
    matrix = []
    for index, band in enumerate([*(initial[name] for name in stocks), *(rates[name] for name in parameters)]):
        _intersect(matrix, size, index, tuple(map(format_q, band)))
    constraints = _array(value["joint"])
    require((2 * size + len(constraints)) * (2 * size + 1) <= work.limits.nodes, "RESOURCE_LIMIT",
            "Prepared compartment family size")
    for row in constraints:
        work.tick(size)
        terms = _record(row, {"opening", "parameters", "upper"})
        ceiling, dimension = _quantity(terms["upper"], work)
        coeffs = []
        for band, units, names in (("opening", stock_unit, stocks), ("parameters", rate_unit, parameters)):
            coefficient_unit = tuple(a - b for a, b in zip(dimension, units, strict=True))
            fields = _record(terms[band], names)
            coeffs.extend(_quantity(fields[name], work, coefficient_unit)[0] for name in names)
        require(any(coeffs), _CODE + "_JOINT_CONSTRAINT")
        matrix.append((tuple(coeffs), ceiling))
    return {"size": size, "inequalities": matrix, "opening_columns": {name: i for i, name in enumerate(stocks)},
            "rate_columns": {name: len(stocks) + i for i, name in enumerate(parameters)}}


def _slabs(plan, values, work):
    amounts = {name for roster in plan["supply"].values() for name in roster}
    result, issued = [], []
    for item, slab in zip(_array(values, len(plan["slabs"])), plan["slabs"], strict=True):
        row = _record(item, {"amounts", "rates"})
        bands = _bands(row["amounts"], amounts, plan["stock_unit"], work)
        rates = _bands(row["rates"], plan["variable_rates"], _RATE_UNIT, work)
        supply = {stock: tuple(sum((bands[name][edge] for name in names), Q(0)) for edge in (0, 1))
                  for stock, names in plan["supply"].items()}
        result.append(Slab(*slab["support"], supply))
        issued.append(_IssuedInputs(rates, bands, None))
    return result, issued


def _supply_sums(plan, value, work):
    """Read exact bands on sums of named external amounts across complete model slabs."""
    rows = _array(value)
    require(len(rows) <= 64, "RESOURCE_LIMIT", "Prepared compartment supply sum roster")
    starts = {slab["support"][0]: i for i, slab in enumerate(plan["slabs"])}
    stops = {slab["support"][1]: i + 1 for i, slab in enumerate(plan["slabs"])}
    supply = {port for ports in plan["supply"].values() for port in ports}
    sums = []
    for row in rows:
        fields = _record(row, {"starts_utc_s", "ends_utc_s", "ports", "amount"})
        start, stop = (_quantity(fields[key], work, _TIME_UNIT)[0] for key in ("starts_utc_s", "ends_utc_s"))
        first, after = starts.get(start), stops.get(stop)
        require(first is not None and after is not None and first < after, _CODE + "_SUPPLY_SUM_SUPPORT")
        selected = _array(fields["ports"])
        require(1 <= len(selected) <= len(supply)
                and all(type(item) is dict and item.keys() == {"kind", "value"}
                        and item["kind"] == "string" and type(item["value"]) is str for item in selected),
                _CODE + "_SUPPLY_SUM_PORTS")
        ports = tuple(item["value"] for item in selected)
        require(ports == tuple(sorted(set(ports))) and set(ports) <= supply, _CODE + "_SUPPLY_SUM_PORTS")
        low, high = (_quantity(endpoint, work, plan["stock_unit"])[0] for endpoint in _array(fields["amount"], 2))
        require(0 <= low <= high, _CODE + "_SUPPLY_SUM_BAND")
        work.tick((after - first) * len(ports))
        sums.append((tuple(range(first, after)), ports, (low, high)))
    return tuple(sums)


def _enclosure(plan, prepared, input_subject, work):
    value = prepared["value"]
    if type(value) is dict and value.get("kind") == "enum":
        require(value.keys() == {"kind", "type", "case", "values"} and value["type"] == "CompartmentPreparation"
                and value["case"] in {"Ready", "Open"} and type(value["values"]) is list
                and len(value["values"]) == 1, _CODE + "_PREPARATION_DOMAIN")
        outcome, value = value["case"], value["values"][0]
        if outcome == "Open":
            require(type(value) is dict and value.keys() == {"kind", "value"} and value["kind"] == "string"
                    and _principal(value["value"]), _CODE + "_PREPARATION_DOMAIN")
            return {"status": "OPEN_RETROSPECTIVE_PREPARED_FAMILY", "reason": value["value"]}, None, None
    fields = _record(value)
    required = {"opening", "parameters", "joint", "slabs"}
    require(required <= fields.keys() <= required | {"supply_sums"}, _CODE + "_TYPED_RECORD")
    terminal = None
    if "antecedent" in prepared:
        terminal = _antecedent_opening(prepared["antecedent"], plan)
        if terminal is None:
            return {"status": "OPEN_RETROSPECTIVE_DATED_OPENING", "reason": prepared["antecedent"]["status"]}, None, None
    family = _family(plan, fields, work, terminal=terminal)
    if family is None:
        status = ("OPEN_RETROSPECTIVE_ANTECEDENT_FAMILY_OR_DOMAIN" if terminal is not None
                  else "OPEN_RETROSPECTIVE_FAMILY_OUTSIDE_MODEL_DOMAIN")
        return {"status": status}, None, None
    slabs, issued = _slabs(plan, fields["slabs"], work)
    sums = _supply_sums(plan, fields["supply_sums"], work) if "supply_sums" in fields else ()
    matrix, dimension, edges, slabs, _ = _model_inputs(plan, family, slabs, issued, work, supply_sums=sums)
    caps = {name: tuple(map(rational, row["admissible_si"])) for name, row in plan["stocks"].items()}
    report = rollout(matrix, dimension, family["opening_columns"], edges, slabs, input_subject=input_subject,
                     caps=caps, readouts=_readouts(plan, slabs), budget=work)
    if report["status"] != COMPLETE:
        return report, None, None
    proof = compartment_proof.check_rollout(report, expected_identity=report["identity"], budget=work)
    supports = [{"label_utc_s": int(label), "support_utc_s": [left, right]}
                for label, left, right in adopted_readout_supports(plan)]
    rows = [{**entry, "bounds_si": [report["readouts"][str(entry["label_utc_s"])]["endpoints"][side]["value"]
                                   for side in ("lower", "upper")]} for entry in supports]
    checked = _readout_rows(plan, {"readouts": supports}, {"readouts": rows}, report, proof)
    return report, proof["identity"], checked


def _receipt(body):
    return {**body, "identity": digest(body)}


def execute_retrospective_compartment(source, artifact, *, dependencies=(), prepared=None, freeze=None,
                                      adoption=None, adopter=None, warrant=None, clock=None, trust=None,
                                      max_age=None, journal=None, forbidden_lineage=frozenset()):
    """Prepare and enclose the native model directly under the isolated replay authority."""
    selected = _select(source, artifact, dependencies)
    compiled, experiment, plan, _ = selected
    base = {"format": RECEIPT, "scope": SCOPE, "source": compiled["source_sha256"],
            "compilation": compiled["identity"], "experiment": experiment["identity"], "plan": plan["identity"],
            "model": plan["model"], "method": plan["method"], "target": plan["target"],
            "historical_cutoff_utc_s": plan["cutoff_utc_s"], "historical_issue_utc_s": plan["issue_utc_s"],
            "observable": plan["measurement"], "readouts": None, "prepared": None, "rollout": None,
            "actual_historical_delivery_established": False, "field_validation_established": False}
    if prepared is None or warrant is None:
        reason = "OPEN_RETROSPECTIVE_FORCING_FAMILY" if prepared is None else "OPEN_RETROSPECTIVE_OPENING_AND_FORCING_WARRANT"
        return _receipt({**base, "status": reason})
    require(type(prepared) is dict and _PREPARED <= prepared.keys() <= _PREPARED | _PREPARED_OPTIONS
            and type(freeze) is dict and freeze.get("format") == FREEZE and _principal(adopter)
            and callable(clock) and type(trust) is TrustSnapshot and type(journal) is CustodyJournal,
            _CODE + "_AUTHORITY")
    expected, restricted, parties = _freeze(
        selected, prepared["freeze"], freeze["evaluation"], freeze["historical_deadline_utc_s"], freeze["assumptions"],
        forbidden_lineage, freeze["author"], freeze["producer"], freeze["reviewer"],
        forcing_claim=freeze.get("forcing_claim"),
    )
    require(canonical(freeze) == canonical(expected), _CODE + "_FREEZE")
    start = clock()
    issuers, reviewer = trust.issuers, expected["reviewer"]
    require(_epoch(start) and trust.fresh(start, max_age) and (parties | {adopter, reviewer}) <= issuers.keys(),
            _CODE + "_TRUST")
    for signer in (adopter, reviewer):
        require_independent_reviewer(issuers, signer, *parties)
    adopted = _signed_review(expected, adoption, adopter, trust, start, max_age)
    warranted = _signed_review(warrant_statement(expected), warrant, reviewer, trust, start, max_age)
    deadline = expected["historical_deadline_utc_s"]
    require(deadline < adopted <= warranted < start, _CODE + "_MODERN_CLOCK")
    freeze_pin = raw_digest(canonical(expected))
    adoption_pin, warrant_pin = (raw_digest(canonical(proof[0])) for proof in (adoption, warrant))
    basis = _pins(expected) | {freeze_pin, adoption_pin, warrant_pin, trust.identity(), *parties}
    basis.update(item["source_sha256"] for item in compiled["lock"]["modules"])
    for party in parties:
        key = issuers[party]["public_key"]
        basis.update({f"issuer:{party}", key, f"issuer-key:{key}"})
    for proof, signer in ((adoption, adopter), (warrant, reviewer)):
        basis.update(attestation_dependencies(proof[0], issuers[signer]))
    head, _, revoked = journal.snapshot()
    require(head == expected["custody_anchor"] and basis.isdisjoint(trust.withdrawn | trust.advisories | revoked | restricted),
            _CODE + "_RESTRICTED")
    base.update(freeze=freeze_pin, adoption=adoption_pin, warrant=warrant_pin, custody_anchor=head, started_utc_s=start,
                historical_deadline_utc_s=deadline)
    if "forcing_claim" in expected:
        base["forcing_claim"] = expected["forcing_claim"]
    try:
        operands = derive_prepared_inputs(**prepared, clock=clock, trust=trust, max_age=max_age, journal=journal,
                                          forbidden_lineage=restricted)
    except FileNotFoundError:
        return _receipt({**base, "status": "OPEN_RETROSPECTIVE_ORIGINAL_UNAVAILABLE"})
    require(operands["format"] == PREPARED_RECEIPT and operands["freeze"] == expected["prepared_freeze"]
            and start <= operands["started_utc_s"] <= operands["completed_utc_s"], _CODE + "_PREPARATION")
    base["prepared"] = operands
    subject = digest({"freeze": freeze_pin, "opening_and_forcing_warrant": warrant_pin,
                      "prepared_derivation": operands["identity"], "plan": plan["identity"]})
    work = Budget(Limits(steps=plan["work"]))
    try:
        report, affine, readouts = _enclosure(plan, operands, subject, work)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        report, affine, readouts = {"status": "OPEN_COMPARTMENT_BUDGET", "reason": error.code}, None, None
    end = clock()
    head, _, revoked = journal.snapshot()
    require(_epoch(end) and end >= operands["completed_utc_s"] and trust.fresh(end, max_age)
            and end - min(adopted, warranted) <= max_age and head == operands["access_head"]
            and (basis | _pins(operands)).isdisjoint(trust.withdrawn | trust.advisories | revoked | restricted),
            _CODE + "_RESTRICTED")
    return _receipt({**base, "status": report["status"], "rollout": report, "affine_check": affine, "readouts": readouts,
                     "access_head": head, "completed_utc_s": end, "authority": digest(sorted(basis))})


def witness_statement(original, *, freeze, journal, current_head):
    """Reopen the exact forecast access slice before producing a modern execution witness subject."""
    report = decode(original)
    require(type(report) is dict and canonical(report) == original and report.get("format") == RECEIPT
            and report.get("scope") == SCOPE and report.get("status") == COMPLETE and report.get("readouts")
            and report.get("identity") == digest({key: value for key, value in report.items() if key != "identity"}),
            _CODE + "_WITNESS_SUBJECT")
    require(type(freeze) is dict and freeze.get("format") == FREEZE and type(journal) is CustodyJournal
            and raw_digest(canonical(freeze)) == report["freeze"] and freeze["custody_anchor"] == report["custody_anchor"]
            and report.get("forcing_claim") == freeze.get("forcing_claim"), _CODE + "_WITNESS_SUBJECT")
    permitted = frozenset(freeze["originals"])
    held, revoked, events = journal.reviewed_forecast_reads(
        anchor=report["custody_anchor"], execution_head=report["access_head"], current_head=current_head,
        started_at=report["started_utc_s"], completed_at=report["completed_utc_s"], allowed_originals=permitted,
    )
    reads = report["prepared"]["input_reads"]
    require(len(reads) == len(events) == len(permitted) and {row["original"] for row in reads} == permitted
            and {row["access_head"] for row in reads} == events.keys() and permitted.isdisjoint(held)
            and (_pins(report) | _pins(freeze)).isdisjoint(revoked), _CODE + "_WITNESS_CUSTODY")
    for row in reads:
        event = events[row["access_head"]]
        require(event["released_originals"] == [row["original"]] and event["at"] == row["at"]
                and event["basis"] == row["basis"] and event["selection"] == row["selection"],
                _CODE + "_WITNESS_CUSTODY")
    subject = {"format": WITNESS, "scope": SCOPE, "original": raw_digest(original), "enclosure": report["identity"],
               "freeze": report["freeze"], "warrant": report["warrant"], "prepared": report["prepared"]["identity"],
               "custody_anchor": report["custody_anchor"], "access_head": report["access_head"],
               "started_utc_s": report["started_utc_s"], "completed_utc_s": report["completed_utc_s"],
               "claim": "OBSERVED_EXACT_MODERN_REPLAY_ON_FROZEN_HISTORICAL_INPUTS_AND_WARRANTED_DISCRETE_MODEL"}
    if "forcing_claim" in freeze:
        subject["forcing_claim"] = freeze["forcing_claim"]
    return subject
