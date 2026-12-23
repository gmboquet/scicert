"""Execute a compiled conservative compartment forecast using predictive custody."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics import compartment_threshold, compartment_continuous_error
from scicert.numerics.conservative_compartment_relaxation import AmountCoordinates, COMPLETE, Readout, Slab, Transfer, rollout
from scicert.numerics.rational import format_q, rational

from .compiler import validate_compilation
from .scientific_access import scientific_asset_reader
from .scientific_compartment_affine_inputs import check_field_roster, slab_affine_statement
from .scientific_compartment_contract import FORCING, REVIEW
from .scientific_compartment_continuous import (adopted_readout_supports, open_warrant,
                                              supply_amount_certificates)
from .scientific_compartment_family import COMPLETE as FAMILY_COMPLETE, admit_compartment_family
from .scientific_conserved_outlet import open_outlet
from .studies.archive_support import open_prediction_archive

FORMAT = "scicert-normal-compartment-forecast/1"
THRESHOLD = "scicert-compartment-observation-threshold/1"
_SCOPE = "scicert-compartment-slab-subject/1"
_UNIFORM = "uniform_in_slab/1"
_FORCING_FIELDS = {"format", "subject", "rate_unit", "amount_unit", "rates", "amounts", "lineage"}
_OPTIONAL_FORCING_FIELDS = {"supply_timing", "affine_inputs"}
_OPEN = {"SCI_RSI_CUTOFF_OPEN", "SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE",
         "SCI_RSI_FORECAST_ANTECEDENT_RECEIPT_OPEN", "SCI_RSI_FORECAST_COMPARTMENT_RECEIPT_OPEN",
         "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT",
         "CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE", "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED",
         "CUSTODY_TOO_EARLY", "CUSTODY_LATE_INPUT", "CUSTODY_EXPIRED"}


@dataclass(frozen=True)
class _IssuedInputs:
    rates: dict
    amounts: dict
    affine: dict | None


def _receipt(body):
    return {**body, "receipt_sha256": raw_digest(canonical(body))}


def compartment_slab_subject(*, model, target_support, issue, cutoff, support, procedure, mode):
    """Build the physical subject before serializing the original or assigning review pins."""
    require(all(is_pin(pin) for pin in (model, target_support, procedure))
            and type(issue) is type(cutoff) is int and 0 <= cutoff <= issue
            and type(support) in (tuple, list) and len(support) == 2
            and all(type(t) is int for t in support) and issue <= support[0] < support[1] < 2**63
            and mode in ("ungauged", "assisted"), "SCI_RSI_COMPARTMENT_SLAB_SUBJECT")
    return {"format": _SCOPE, "model": model, "target": target_support, "issue_utc_s": issue,
            "cutoff_utc_s": cutoff, "support": list(support), "construction": procedure, "mode": mode}


def _uniform_statement(timing):
    require(type(timing) is dict and timing.keys() == {"format", "ports", "warrant"}
            and timing["format"] == _UNIFORM and is_pin(timing["warrant"])
            and type(timing["ports"]) is list and bool(timing["ports"])
            and all(type(name) is str and bool(name) for name in timing["ports"])
            and timing["ports"] == sorted(set(timing["ports"])), "SCI_RSI_COMPARTMENT_SUPPLY_TIMING")
    return {"format": _UNIFORM, "ports": list(timing["ports"]), "warrant": timing["warrant"]}


def compartment_slab_review_statement(subject, original, *, supply_timing=None, affine_inputs=None):
    """Bind the exact forcing original and its reviewed optional premises."""
    require(type(subject) is dict and subject.get("format") == _SCOPE and is_pin(original),
            "SCI_RSI_COMPARTMENT_SLAB_REVIEW")
    review = {"format": REVIEW, "subject": digest({**subject, "forcing_original": original}),
              "original": original, "procedure": subject["construction"], "status": "ADOPTED_OUTER_INPUT_BANDS"}
    if supply_timing is not None:
        review["supply_timing"] = _uniform_statement(supply_timing)
    if affine_inputs is not None:
        review["affine_inputs"] = slab_affine_statement(affine_inputs)
    return review


def _subject(plan, slab):
    return compartment_slab_subject(model=plan["model"], target_support=plan["target"]["support"],
                                    issue=plan["issue_utc_s"], cutoff=plan["cutoff_utc_s"], support=slab["support"],
                                    procedure=plan["review_procedure"], mode=plan["input_mode"])


def _decoded(reader, binding, nodes, cutoff):
    source = Source.from_wire(nodes[binding["node"]]["source_contract"])
    require((source.identity, source.original, source.provider, source.consumer) ==
            (binding["source"], binding["original"], binding["provider"], binding["consumer"]),
            "SCI_RSI_COMPARTMENT_SOURCE")
    opened = open_prediction_archive(reader, binding["node"], source, cutoff=cutoff)
    require(len(opened.raw) <= 512_000, "RESOURCE_LIMIT", "Compartment input size")
    document = decode(opened.raw)
    require(type(document) is dict and canonical(document) == opened.raw, "SCI_RSI_COMPARTMENT_ORIGINAL")
    return document, opened.wire()


def _bands(values, names):
    require(type(values) is dict and values.keys() == set(names), "SCI_RSI_COMPARTMENT_OPERAND_ROSTER")
    result = {}
    for name, band in values.items():
        require(type(band) is list and len(band) == 2, "SCI_RSI_COMPARTMENT_OPERAND_BAND")
        lo, hi = map(rational, band)
        require(0 <= lo <= hi, "SCI_RSI_COMPARTMENT_OPERAND_BAND")
        result[name] = lo, hi
    return result


def _slab(reader, plan, selected, nodes, custody):
    source, review = selected["forcing"], selected["review"]
    issuers = custody["access"]["trust"].issuers
    reviewer = review["provider"]
    require(reviewer in issuers and "review" in issuers[reviewer]["purposes"],
            "SCI_RSI_COMPARTMENT_SLAB_REVIEWER")
    require_independent_reviewer(issuers, reviewer, custody["author"], source["provider"], source["consumer"])
    reviewed, review_read = _decoded(reader, review, nodes, plan["cutoff_utc_s"])
    subject = _subject(plan, selected)
    amount_names = {name for sources in plan["supply"].values() for name in sources}
    timing = _uniform_statement(reviewed["supply_timing"]) if "supply_timing" in reviewed else None
    affine = slab_affine_statement(reviewed["affine_inputs"]) if "affine_inputs" in reviewed else None
    require(reviewed == compartment_slab_review_statement(subject, source["original"],
                                                           supply_timing=timing, affine_inputs=affine),
            "SCI_RSI_COMPARTMENT_SLAB_REVIEW")
    require(timing is None or set(timing["ports"]) <= amount_names, "SCI_RSI_COMPARTMENT_SUPPLY_TIMING")
    if affine is not None:
        check_field_roster(affine, amount_names=amount_names, rate_names=plan["variable_rates"],
                          stock_unit=plan["stock_unit"])
    document, input_read = _decoded(reader, source, nodes, plan["cutoff_utc_s"])
    require(_FORCING_FIELDS <= document.keys() <= _FORCING_FIELDS | _OPTIONAL_FORCING_FIELDS
            and document["format"] == FORCING and document["subject"] == digest(subject)
            and document["rate_unit"] == "s^-1" and document["amount_unit"] == plan["stock_unit"]
            and type(document["lineage"]) is list and 1 <= len(document["lineage"]) <= 128
            and all(map(is_pin, document["lineage"])) and len(set(document["lineage"])) == len(document["lineage"]),
            "SCI_RSI_COMPARTMENT_SLAB_ORIGINAL")
    declared = _uniform_statement(document["supply_timing"]) if "supply_timing" in document else None
    require(declared == timing and (timing is None or timing["warrant"] in document["lineage"]),
            "SCI_RSI_COMPARTMENT_SUPPLY_TIMING")
    declared_affine = slab_affine_statement(document["affine_inputs"]) if "affine_inputs" in document else None
    require(declared_affine == affine and (affine is None or affine["warrant"] in document["lineage"]),
            "SCI_RSI_COMPARTMENT_AFFINE_INPUTS")
    amounts = _bands(document["amounts"], amount_names)
    rates = _bands(document["rates"], plan["variable_rates"])
    grouped = {state: tuple(sum((amounts[name][i] for name in sources), Q(0)) for i in (0, 1))
               for state, sources in plan["supply"].items()}
    lineage = Source.from_wire(nodes[source["node"]]["source_contract"]).ancestors
    require(set(document["lineage"]) == set(lineage), "SCI_RSI_COMPARTMENT_INPUT_LINEAGE")
    evidence = {"support": list(selected["support"]), "status": "ADOPTED_OUTER_INPUT_BANDS",
                "forcing": input_read, "review": review_read, "lineage": document["lineage"],
                "input_subject": digest(subject)}
    if "continuous_warrant" in plan:
        evidence["adopted_amount_bounds_si"] = {name: [format_q(q) for q in band] for name, band in amounts.items()}
    uniform_stocks = frozenset()
    if timing is not None or affine is not None:
        access = custody["access"]
        trust = access["trust"]
        _, _, withdrawn = access["journal"].snapshot()
        barred = trust.withdrawn | trust.advisories | withdrawn
        if timing is not None:
            require(timing["warrant"] not in barred, "SCI_RSI_COMPARTMENT_SUPPLY_TIMING_WITHDRAWN")
            uniform_ports = set(timing["ports"])
            uniform_stocks = frozenset(state for state, sources in plan["supply"].items()
                                       if sources and set(sources) <= uniform_ports)
            evidence.update(supply_timing=timing, uniform_supply_stocks=sorted(uniform_stocks))
        if affine is not None:
            require(affine["warrant"] not in barred, "SCI_RSI_COMPARTMENT_AFFINE_INPUTS_WITHDRAWN")
            evidence["affine_inputs"] = affine
    return Slab(*selected["support"], grouped, uniform_supply=uniform_stocks), _IssuedInputs(rates, amounts, affine), evidence


def _intersect(rows, dimension, index, band):
    lo, hi = map(rational, band)
    require(lo <= hi, "SCI_RSI_COMPARTMENT_OPERAND_BAND")
    weights = tuple(Q(i == index) for i in range(dimension))
    rows.append((weights, hi))
    rows.append((tuple(-q for q in weights), -lo))


def _supply_sum_slabs(plan, slabs, issued, sums, budget):
    """Validate the cross-slab amount subjects before allocating latent columns."""
    code = "SCI_RSI_COMPARTMENT_SUPPLY_SUM"
    require(type(sums) is tuple and len(slabs) == len(issued), code)
    require(2 * len(sums) <= budget.limits.nodes, "RESOURCE_LIMIT", "Compartment supply sum roster")
    supplies = {name for names in plan["supply"].values() for name in names}
    affected = set()
    for row in sums:
        budget.tick()
        require(type(row) is tuple and len(row) == 3, code)
        ordinals, ports, band = row
        require(type(ordinals) is tuple and 0 < len(ordinals) <= len(slabs)
                and all(type(index) is int and 0 <= index < len(slabs) for index in ordinals)
                and len(set(ordinals)) == len(ordinals)
                and type(ports) is tuple and 0 < len(ports) <= len(supplies)
                and all(type(name) is str and name in supplies for name in ports)
                and len(set(ports)) == len(ports)
                and type(band) is tuple and len(band) == 2 and all(type(value) is Q for value in band), code)
        lo, hi = (budget.fraction(value) for value in band)
        budget.tick(len(ordinals) * len(ports))
        require(0 <= lo <= hi and all(name in issued[index].amounts for index in ordinals for name in ports), code)
        affected.update(ordinals)
    return affected


def _affine_layout(issued, rate_columns, dimension, amount_slabs=()):
    layouts, next_column = {}, dimension
    for index, stage in enumerate(issued):
        if stage.affine is None and index not in amount_slabs:
            continue
        slots = {("rate", name): columns[index] for name, columns in rate_columns.items()}
        bands = {("amount", name): tuple(map(format_q, stage.amounts[name])) for name in sorted(stage.amounts)}
        if stage.affine is not None:
            bands.update({("auxiliary", field["name"]): field["bounds_si"] for field in stage.affine["auxiliary"]})
        for field in bands:
            slots[field] = next_column
            next_column += 1
        layouts[index] = slots, bands
    return layouts, next_column


def _model_inputs(plan, regional, slabs, issued, budget, *, supply_sums=()):
    """Assemble the joint inputs, including independently admitted cross-slab amount bands."""
    amount_slabs = _supply_sum_slabs(plan, slabs, issued, supply_sums, budget) if supply_sums != () else ()
    names = plan["variable_rates"]
    rates = {name: tuple(regional["size"] + i * len(names) + offset for i in range(len(issued)))
             for offset, name in enumerate(names)}
    base_size = regional["size"] + len(names) * len(issued)
    layouts, dimension = _affine_layout(issued, rates, base_size, amount_slabs)
    require(dimension <= 256, "RESOURCE_LIMIT", "Compartment issued input coordinate roster")
    if layouts:
        extra_rows = 2 * len(supply_sums) + sum(
            2 * len(bands) + (0 if issued[i].affine is None else len(issued[i].affine["inequalities"]))
            for i, (_, bands) in layouts.items()
        )
        base_rows = len(regional["inequalities"]) + 2 * (len(plan["stocks"]) + len(plan["parameter_ranges"])
                                                       + len(names) * len(issued))
        require((base_rows + extra_rows + 1) * (2 * dimension + 1) <= budget.limits.nodes,
                "RESOURCE_LIMIT", "Compartment issued affine input system size")
    inputs = [((*row, *(Q(0) for _ in range(dimension - regional["size"]))), bound)
              for row, bound in regional["inequalities"]]
    for name, stock in plan["stocks"].items():
        _intersect(inputs, dimension, regional["opening_columns"][name], stock["planned_si"])
    for name, band in plan["parameter_ranges"].items():
        _intersect(inputs, dimension, regional["rate_columns"][name], band)
    for index, stage in enumerate(issued):
        for name in names:
            _intersect(inputs, dimension, rates[name][index], [format_q(q) for q in stage.rates[name]])
    bound_slabs, column_receipts = list(slabs), {}
    for index, (slots, bands) in layouts.items():
        for field, band in bands.items():
            _intersect(inputs, dimension, slots[field], band)
        affine = issued[index].affine
        for statement in (() if affine is None else affine["inequalities"]):
            budget.tick(dimension)
            terms = {slots[term["kind"], term["name"]]: rational(term["coefficient_si"])
                     for term in statement["terms"]}
            inputs.append((tuple(terms.get(j, Q(0)) for j in range(dimension)), rational(statement["upper_si"])))
        slab = slabs[index]
        supplies = {state: AmountCoordinates(tuple(slots["amount", name] for name in sources))
                    if sources else slab.external_amounts[state] for state, sources in plan["supply"].items()}
        bound_slabs[index] = replace(slab, external_amounts=supplies)
        column_receipts[index] = [{"kind": kind, "name": name, "index": slots[kind, name]}
                                  for kind, name in sorted(slots)]
    for ordinals, ports, (lo, hi) in supply_sums:
        columns = {layouts[index][0]["amount", name] for index in ordinals for name in ports}
        budget.tick(2 * dimension)
        weights = tuple(Q(j in columns) for j in range(dimension))
        inputs.append((weights, hi))
        inputs.append((tuple(-weight for weight in weights), -lo))
    transfers = [Transfer(edge["id"], edge["source"], edge["target"],
                          regional["rate_columns"][edge["rate"]] if edge["role"] == "parameter" else rates[edge["rate"]])
                 for edge in plan["transfers"]]
    return inputs, dimension, transfers, bound_slabs, column_receipts


def _readouts(plan, slabs):
    edge = plan["outlet"]
    targets = []
    for readout, left, right in adopted_readout_supports(plan):
        terms = []
        for i, slab in enumerate(slabs):
            if left < right:
                overlap = max(0, min(right, slab.end) - max(left, slab.start))
                if overlap:
                    terms.append((i, edge, Q(overlap, right-left)))
            elif slab.start <= right < slab.end:
                terms.append((i, edge, Q(1)))
        require(terms and sum(q for _, _, q in terms) == 1, "SCI_RSI_COMPARTMENT_OBSERVATION_SUPPORT")
        targets.append(Readout(readout, tuple(terms)))
    return targets


def _threshold(plan, reader, nodes):
    binding = plan.get("threshold")
    if binding is None:
        return None, None
    document, material = _decoded(reader, binding, nodes, plan["cutoff_utc_s"])
    require(document.keys() == {"format", "operator", "site", "unit", "inclusive_low", "inclusive_high"}
            and document["format"] == THRESHOLD and document["operator"] == plan["measurement"]["operator"]
            and document["site"] == plan["measurement"]["space"]["id"] and document["unit"] == plan["measurement"]["unit"],
            "SCI_RSI_COMPARTMENT_THRESHOLD")
    lo, hi = (rational(document[key]) for key in ("inclusive_low", "inclusive_high"))
    require(lo <= hi, "SCI_RSI_COMPARTMENT_THRESHOLD")
    return (lo, hi), material


def _published(report, plan, thresholds, threshold_evidence, budget):
    samples = tuple(compartment_threshold.Sample(label, str(label)) for label in plan["measurement"]["labels"])
    decision = compartment_threshold.first_sampled(report, samples, thresholds, budget=budget)
    by_label = []
    for row in samples:
        bounds = report["readouts"].get(str(row.label))
        values = None if bounds is None else [bounds["endpoints"][key]["value"] for key in ("lower", "upper")]
        by_label.append({"label_utc_s": row.label, "bounds_si": values,
                         "support_utc_s": [row.label-plan["measurement"]["window_s"], row.label]})
    return {"readouts": by_label, "first_sampled": decision, "threshold_evidence": threshold_evidence}


def _continuous(report, plan, thresholds, reader, nodes, custody, matrix, dimension,
                issued, slab_evidence, budget):
    edge = next(row for row in plan["transfers"] if row["id"] == plan["outlet"])
    supports = adopted_readout_supports(plan)
    material, warrant, amounts, certificates = None, None, (), []
    evidence = {"status": "OPEN", "reason": "INCOMPLETE_DISCRETE_ROLLOUT"}
    if report["status"] == COMPLETE:
        try:
            material = open_warrant(reader, plan, nodes, custody, read_original=_decoded)
            amounts, certificates = supply_amount_certificates(
                report, matrix, dimension, issued, slab_evidence, budget=budget)
            warrant = material["read"]["original"]
            evidence = {"status": "ADOPTED_CONDITIONAL_WARRANT", **material, "amounts": certificates}
        except VerificationError as error:
            evidence = {"status": "OPEN", "reason": error.code}
            if material is not None:
                evidence["opened_warrant"] = material
    def enclose(approved):
        return compartment_continuous_error.continuous_enclosure(
            report, amounts, readouts=supports, outlet=edge["id"], outlet_stock=edge["source"],
            warrant=approved, budget=budget)

    try:
        comparison = enclose(warrant)
    except VerificationError as error:
        if warrant is None:
            raise
        comparison = enclose(None)
        evidence = {**evidence, "status": "OPEN", "reason": error.code}
    samples = tuple(compartment_threshold.Sample(right, name) for name, _, right in supports)
    first = compartment_threshold.first_sampled(report, samples, thresholds, continuous=comparison, budget=budget)
    return {"continuous_comparison": comparison, "continuous_first_sampled": first,
            "continuous_evidence": evidence}


def execute_compartment(source, artifact, *, dependencies=(), custody=None, regional_custody=None, archive_custody=None):
    """Open a selected forecast only through the ordinary predictive input boundary."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    study = nodes[graph["study"]]
    edges = [edge["producer"] for edge in study["reference_sites"] if edge["field"] == "prediction"]
    require(len(edges) == 1, "SCI_RSI_COMPARTMENT_EXPERIMENT")
    experiment = nodes[edges[0]]
    plan = experiment["experiment"].get("compartment")
    require(type(plan) is dict and plan["identity"] == digest({k: v for k, v in plan.items() if k != "identity"}),
            "SCI_RSI_COMPARTMENT_PLAN")
    body = {"format": FORMAT, "compilation": compiled["identity"], "experiment": experiment["identity"],
            "contract": plan["identity"], "issue_utc_s": plan["issue_utc_s"], "cutoff_utc_s": plan["cutoff_utc_s"],
            "status": "OPEN_COMPARTMENT_CUSTODY", "family": None, "slab_evidence": [],
            "rollout": None, "readouts": [{"label_utc_s": t, "bounds_si": None,
                "support_utc_s": [t-plan["measurement"]["window_s"], t]} for t in plan["measurement"]["labels"]],
            "input_mode": plan["input_mode"],
            "first_sampled": compartment_threshold.first_sampled(None, tuple(
                compartment_threshold.Sample(t, str(t)) for t in plan["measurement"]["labels"]), None),
            "validation_established": False}
    mapped = "outlet_map" in plan["measurement"]
    if mapped:
        body["outlet_evidence"] = {"status": "OPEN", "reason": "OUTLET_CORRESPONDENCE_CUSTODY_REQUIRED"}
    if "continuous_warrant" in plan:
        body["continuous_evidence"] = {"status": "OPEN", "reason": "DISCRETE_PREREQUISITE_OPEN"}
    if custody is None or regional_custody is None:
        return _receipt(body)
    work = Budget(Limits(steps=plan["work"]))
    opening = [state["port"] for state in plan["stocks"].values()]
    rates = sorted({e["rate_port"] for e in plan["transfers"] if e["role"] == "parameter"})
    family = admit_compartment_family(source, compiled, model=plan["model"], target=plan["target"]["id"],
                                     target_support=plan["target"]["support"], issue_utc_s=plan["issue_utc_s"],
                                     opening_ports=opening, rate_ports=rates, regional_custody=regional_custody,
                                     archive_custody=archive_custody,
                                     require_antecedent=plan["opening_mode"] == "reviewed_antecedent",
                                     dependencies=dependencies, budget=work)
    body["family"] = family["subject"]
    if family["status"] != FAMILY_COMPLETE:
        return _receipt({**body, "status": family["status"], "reason": family["reason"]})
    opening_receipt = family["subject"]["antecedent"]
    if opening_receipt is not None and opening_receipt["mode"] != plan["input_mode"]:
        return _receipt({**body, "status": "OPEN_COMPARTMENT_INFORMATION_MODE",
                         "reason": "ANTECEDENT_MODE_DIFFERS_FROM_SELECTED_FORECAST"})
    custody_access = custody["access"]
    require(custody_access["cutoff"] == plan["cutoff_utc_s"], "SCI_RSI_COMPARTMENT_CLOCK")
    slabs, issued = [], []
    try:
        reader = scientific_asset_reader(source, compiled, dependencies=dependencies, phase="predict",
                                         root=experiment["identity"], **custody)
        for period in plan["slabs"]:
            slab, operands, evidence = _slab(reader, plan, period, nodes, custody)
            body["slab_evidence"].append(evidence)
            slabs.append(slab)
            issued.append(operands)
    except VerificationError as error:
        if error.code not in _OPEN | RESOURCE_CODES:
            raise
        first = len(slabs)
        body["slab_evidence"].extend({"support": period["support"], "status": "OPEN", "reason":
                                     error.code if i == 0 else "OPEN_AFTER_UNQUALIFIED_PREFIX"}
                                    for i, period in enumerate(plan["slabs"][first:]))
        return _receipt({**body, "status": "OPEN_COMPARTMENT_FORCING", "reason": error.code})
    publish_outlet = True
    if mapped:
        try:
            body["outlet_evidence"] = open_outlet(reader, plan, nodes, custody, read_original=_decoded)
        except VerificationError as error:
            if error.code not in _OPEN | {"SCI_RSI_FORECAST_COMPARTMENT_OUTLET_OPEN",
                                         "SCI_RSI_OUTLET_WITHDRAWN", "CUSTODY_REVOKED"}:
                raise
            body["outlet_evidence"] = {"status": "OPEN", "reason": error.code}
            publish_outlet = False

    threshold, threshold_read = None, None
    if publish_outlet:
        try:
            threshold, threshold_read = _threshold(plan, reader, nodes)
        except VerificationError as error:
            if error.code not in _OPEN:
                raise
            body["threshold_reason"] = error.code
    caps = {name: tuple(map(rational, stock["admissible_si"])) for name, stock in plan["stocks"].items()}
    try:
        matrix, dimension, transfers, bound_slabs, column_receipts = _model_inputs(plan, family, slabs, issued, work)
        for index, columns in column_receipts.items():
            body["slab_evidence"][index]["affine_input_columns"] = columns
        identities = {"family": family["input_subject"], "contract": plan["identity"],
                      "slab_evidence": body["slab_evidence"]}
        if mapped:
            identities["outlet_evidence"] = body["outlet_evidence"]
        report = rollout(matrix, dimension, family["opening_columns"], transfers, bound_slabs,
                         caps=caps, readouts=_readouts(plan, slabs) if publish_outlet else (),
                         input_subject=digest(identities), budget=work)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        return _receipt({**body, "status": "OPEN_COMPARTMENT_BUDGET", "reason": error.code})
    body.update(status=report["status"], rollout=report)
    if not publish_outlet:
        body.update(status="OPEN_COMPARTMENT_OUTLET_CORRESPONDENCE", reason=body["outlet_evidence"]["reason"])
        if "continuous_warrant" in plan:
            body["continuous_evidence"] = {"status": "OPEN", "reason": "OUTLET_CORRESPONDENCE_OPEN"}
        return _receipt(body)
    if report["status"] == COMPLETE:
        body.update(_published(report, plan, threshold, threshold_read, work))
    if "continuous_warrant" in plan:
        body.update(_continuous(report, plan, threshold, reader, nodes, custody, matrix, dimension,
                                issued, body["slab_evidence"], work))
    return _receipt(body)
