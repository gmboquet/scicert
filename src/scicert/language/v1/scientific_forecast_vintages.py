"""Independently adopted, as-of-cutoff vintage selection for native forecast archives."""

from dataclasses import dataclass

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require

POLICY = "latest_complete_consumer_ready/1"
SNAPSHOT = "scicert-scientific-forecast-vintage-snapshot/1"
STATES = frozenset({"READY", "INELIGIBLE", "UNKNOWN"})


def edition_identity(edition):
    return raw_digest(canonical(edition))


def editions(request):
    return tuple(edition for product in request["products"] for edition in product.get("revisions", (product,)))


def vintage_statement(compilation, experiment, request, *, inventory, selected, states):
    """Exact subject for the independent observer of the cutoff inventory."""
    require(request.get("revision_policy") == POLICY and is_pin(compilation) and is_pin(experiment),
            "SCI_RSI_FORECAST_VINTAGE_SCOPE")
    roster = [edition_identity(item) for item in editions(request)]
    require(len(set(roster)) == len(roster) and type(states) is dict and states.keys() == set(roster)
            and all(type(state) is str and state in STATES for state in states.values()), "SCI_RSI_FORECAST_VINTAGE_ROSTER")
    return {"format": SNAPSHOT, "policy": POLICY, "compilation": compilation, "experiment": experiment,
            "archive_request_sha256": raw_digest(canonical(request)), "cutoff_utc_s": request["cutoff_utc_s"],
            "input_plan": inventory.identity, "input_selections_sha256": raw_digest(canonical(selected)),
            "edition_states": dict(states), "complete_inventory_as_of_cutoff": True,
            "provider_order_oldest_to_newest": True}


def vintage_choices(request, states):
    """Find the latest complete edition without passing an unresolved newer one."""
    result = []
    for group in request["products"]:
        for edition in reversed(group["revisions"]):
            identity = edition_identity(edition)
            state = states[identity]
            if state == "READY":
                reason = None
                break
            if state == "UNKNOWN":
                reason = "newer_edition_readiness_open"
                break
        else:
            identity, reason = None, "no_eligible_edition_at_cutoff"
        result.append({"support_utc_s": group["support_utc_s"], "edition": identity if reason is None else None,
                       "reason": reason})
    return result


@dataclass(frozen=True)
class VintageReader:
    """An adopted reader whose inactive alternatives have no read capability."""

    read_original: object
    choices: tuple[dict, ...]
    snapshot_sha256: str

    def __call__(self, dataset):
        return self.read_original(dataset)


def admit_fixed_inputs(files, fixed, optional, inventory, proofs, check_readiness, *, on_open):
    """Reconcile ordinary forecast originals while retaining explicitly unavailable slots."""
    available = set(fixed)
    for key in sorted(fixed):
        if key not in optional:
            check_readiness(key)
            continue
        status = inventory.statement(files[key]["slot"])["asset"]["status"]
        try:
            require(status == "released", "CUSTODY_" + status.upper())
            require(key in proofs, optional[key])
            check_readiness(key)
        except VerificationError as error:
            if error.code not in {"SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE",
                                  "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT",
                                  optional[key], "CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE",
                                  "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED", "CUSTODY_LATE_INPUT", "CUSTODY_TOO_EARLY",
                                  "CUSTODY_EXPIRED"}:
                raise
            available.remove(key)
            on_open(key, error.code)
    return available


def admit_vintages(request, states, alternatives, files, inventory, proofs, check_readiness, *,
                   partial_open=(), on_open=None):
    """Check authenticated operands and retain unavailable explicitly enrolled originals."""
    optional = (dict(partial_open) if type(partial_open) is dict else
                {key: "SCI_RSI_FORECAST_ANTECEDENT_RECEIPT_OPEN" for key in partial_open})
    choices = vintage_choices(request, states)
    fixed = set(files) - {key for pair in alternatives.values() for key in pair}
    possible = {key for pick in choices if pick["edition"] is not None for key in alternatives[pick["edition"]]}
    require(optional.keys() <= fixed and (not optional or callable(on_open))
            and fixed - optional.keys() <= proofs.keys() <= fixed | possible, "SCI_RSI_FORECAST_RECEIPT_ROSTER")
    active = admit_fixed_inputs(files, fixed, optional, inventory, proofs, check_readiness, on_open=on_open)
    for pick in choices:
        if pick["edition"] is None:
            continue
        keys = alternatives[pick["edition"]]
        if not set(keys) <= proofs.keys():
            pick.update(edition=None, reason="selected_edition_consumer_receipt_missing")
            continue
        try:
            for key in keys:
                status = inventory.statement(files[key]["slot"])["asset"]["status"]
                require(status == "released", "SCI_RSI_FORECAST_VINTAGE_SLOT_OPEN")
                check_readiness(key)
        except VerificationError as error:
            if error.code not in {"SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE",
                                  "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT", "SCI_RSI_FORECAST_VINTAGE_SLOT_OPEN",
                                  "CUSTODY_LATE_INPUT", "CUSTODY_TOO_EARLY", "CUSTODY_EXPIRED"}:
                raise
            pick.update(edition=None, reason=error.code)
        else:
            active.update(keys)
    return active, tuple(choices)
