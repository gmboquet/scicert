"""Bind a separate continuous counterpart to the ordinary forecast-time compartment ledger."""

from dataclasses import replace
from fractions import Fraction as Q

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics import affine_projection
from scicert.numerics.compartment_continuous_error import InputAmount
from scicert.numerics.rational import format_q

FORMAT = "scicert-compartment-continuous-warrant/1"


def adopted_readout_supports(plan):
    width = plan["measurement"]["window_s"]
    return tuple((str(label), label-width, label) for label in plan["measurement"]["labels"])


def compartment_continuous_warrant_statement(plan, *, applicability_originals):
    """Construct the independent config before adding its own original to the plan."""
    require(type(applicability_originals) in (list, tuple) and 1 <= len(applicability_originals) <= 128
            and all(map(is_pin, applicability_originals))
            and list(applicability_originals) == sorted(set(applicability_originals)),
            "SCI_RSI_COMPARTMENT_CONTINUOUS_APPLICABILITY")
    edge = next(row for row in plan["transfers"] if row["id"] == plan["outlet"])
    require(edge["target"] is None, "SCI_RSI_COMPARTMENT_CONTINUOUS_OUTLET")
    schedule = [{"support_utc_s": row["support"],
                 "forcing": row["forcing"]["source"], "forcing_original": row["forcing"]["original"],
                 "review": row["review"]["source"], "review_original": row["review"]["original"]}
                for row in plan["slabs"]]
    return {
        "format": FORMAT, "model": plan["model"], "target": plan["target"],
        "opening": {"inference": plan["inference"], "mode": plan["opening_mode"],
                    "input_mode": plan["input_mode"]},
        "issue_utc_s": plan["issue_utc_s"], "cutoff_utc_s": plan["cutoff_utc_s"],
        "quantity": plan["quantity"], "stock_unit": plan["stock_unit"], "stocks": plan["stocks"],
        "schedule": schedule, "generator": plan["transfers"], "supply": plan["supply"],
        "outlet": {"edge": edge["id"], "port": edge["flux_port"], "donor": edge["source"],
                   "donor_port": plan["stocks"][edge["source"]]["port"]},
        "measurement": plan["measurement"],
        "readout_supports": [list(row) for row in adopted_readout_supports(plan)],
        "premises": {
            "opening_and_rates": "same_opening_and_same_rate_world_as_sample_held_ledger",
            "transfer_law": "constant_nonnegative_transfer_coefficients_per_slab",
            "supply_law": "locally_integrable_nonnegative_same_amount_per_port_and_slab",
            "uniform_timing": "only_independently_adopted_uniform_ports_are_uniform",
            "scope": "solution_exists_within_declared_closure_domain_without_unregistered_transfers_or_jumps",
        },
        "applicability_originals": list(applicability_originals),
    }


def open_warrant(reader, plan, nodes, custody, *, read_original):
    selected = plan["continuous_warrant"]
    access, inventory = custody["access"], custody["inventory"]
    issuers = access["trust"].issuers
    reviewer = selected["provider"]
    require(reviewer in issuers and "review" in issuers[reviewer]["purposes"],
            "SCI_RSI_COMPARTMENT_CONTINUOUS_REVIEWER")
    # Compare keys with the physical operand producers as well as graph declarations.
    producers = {custody["author"], selected["consumer"]}
    omitted = {selected["node"]}
    if "threshold" in plan:
        omitted.add(plan["threshold"]["node"])
    for key, slot in custody["slots"].items():
        if key in omitted:
            continue
        source = Source.from_wire(nodes[key]["source_contract"])
        producer = inventory.statement(slot)["asset"]["producer"]
        producers.update(name for name in (source.provider, source.consumer, producer) if name is not None)
    require_independent_reviewer(issuers, reviewer, *producers)
    body, read = read_original(reader, selected, nodes, plan["cutoff_utc_s"])
    selected_source = Source.from_wire(nodes[selected["node"]]["source_contract"])
    expected = compartment_continuous_warrant_statement(plan, applicability_originals=body.get("applicability_originals"))
    require(canonical(body) == canonical(expected)
            and set(body["applicability_originals"]) <= set(selected_source.ancestors),
            "SCI_RSI_COMPARTMENT_CONTINUOUS_WARRANT")
    _, _, journal_withdrawn = access["journal"].snapshot()
    trust = access["trust"]
    require(selected_source.lineage.isdisjoint(trust.withdrawn | trust.advisories | journal_withdrawn),
            "SCI_RSI_COMPARTMENT_CONTINUOUS_WITHDRAWN")
    return {"subject": digest(expected), "read": read,
            "reviewer": reviewer, "applicability_originals": body["applicability_originals"]}


def _sparse(vector):
    return [[i, format_q(q)] for i, q in enumerate(vector) if q]


def _class_amount(names, stage, columns, rows, dimension, projection_work):
    band = tuple(sum((stage.amounts[name][i] for name in names), Q(0)) for i in (0, 1))
    result = {"ports": names, "bounds_si": list(map(format_q, band)), "method": "ADOPTED_OPERAND_BOUNDS"}
    if not names or stage.affine is None:
        return band[1], result
    if projection_work is None:
        return band[1], {**result, "projection_open": "RESOURCE_LIMIT"}
    try:
        projection_work.tick(dimension)
        indices = {columns[name] for name in names}
        objective = tuple(Q(i in indices) for i in range(dimension))
        endpoints = affine_projection.project(rows, dimension, Q(0), objective, budget=projection_work)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES | {"AFFINE_PROJECTION_NO_FINITE_OPTIMUM"}:
            raise
        return band[1], {**result, "projection_open": error.code}
    lo, hi = endpoints["lower"][0], endpoints["upper"][0]
    require(band[0] <= lo <= hi <= band[1], "SCI_RSI_COMPARTMENT_CONTINUOUS_AMOUNT_PROJECTION")
    certificate = {"columns": dimension, "rows": len(rows), "objective": _sparse(objective), "offset": "0/1",
                   "endpoints": {side: {"value": format_q(value), "point": _sparse(point), "dual": _sparse(dual)}
                                 for side, (value, point, dual) in endpoints.items()}}
    return hi, {**result, "bounds_si": [format_q(lo), format_q(hi)],
                "method": "CHECKED_INPUT_PREFIX_PROJECTION", "projection": certificate}


def supply_amount_certificates(report, rows, dimension, issued, evidence, *, budget):
    """Bound two timing-class sums from the exact authenticated inputs used by rollout."""
    require(len(issued) == len(evidence) == len(report["slabs"]),
            "SCI_RSI_COMPARTMENT_CONTINUOUS_AMOUNT_SCOPE")
    # Reserve the majority of remaining work for the enclosure and threshold. Failed
    # optional LP sharpening falls back to the independently reviewed interval sums.
    steps = max(0, budget.limits.steps - budget.steps) // 4
    seconds = budget.remaining_seconds()
    seconds = budget.limits.seconds if seconds is None else int(max(0, seconds) / 4)
    sharpening = Budget(replace(budget.limits, steps=steps, seconds=seconds)) if steps and seconds else None
    amounts, certificates = [], []
    for stage, slab, review in zip(issued, report["slabs"], evidence, strict=True):
        budget.tick(1 + len(stage.amounts))
        require(slab["support"] == review["support"], "SCI_RSI_COMPARTMENT_CONTINUOUS_AMOUNT_SCOPE")
        uniform = set(review.get("supply_timing", {}).get("ports", ()))
        names = set(stage.amounts)
        require(uniform <= names, "SCI_RSI_COMPARTMENT_CONTINUOUS_AMOUNT_SCOPE")
        columns = {entry["name"]: entry["index"] for entry in review.get("affine_input_columns", ())
                   if entry["kind"] == "amount"}
        require(columns.keys() == (names if stage.affine is not None else set()),
                "SCI_RSI_COMPARTMENT_CONTINUOUS_AMOUNT_SCOPE")
        u, u_cert = _class_amount(sorted(uniform), stage, columns, rows, dimension, sharpening)
        a, a_cert = _class_amount(sorted(names-uniform), stage, columns, rows, dimension, sharpening)
        record = {"support_utc_s": slab["support"], "input_subject": report["input_subject"],
                  "issued_input_evidence": digest(review), "uniform": u_cert, "amount_only": a_cert}
        pin = digest(record)
        certificates.append({**record, "identity": pin})
        amounts.append(InputAmount(pin, u, a))
    budget.tick(min(steps, sharpening.steps) if sharpening is not None else 0)
    return amounts, certificates
